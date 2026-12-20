import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup7
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank1
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank10
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank5
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank7
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g8_4_10 : List AQInterval := [⟨8, 249, 4, 1291967, 2670593, 27982873267, 27202717288, 0⟩, ⟨8, 249, 4, 2670594, 2684763, 0, 0, 0⟩, ⟨8, 202, 1, 2684764, 4486000, 314207708544, 314029630224, 0⟩, ⟨8, 202, 1, 4486001, 4550000, 314207708544, 314029630224, 0⟩]
private def mask_g8_4_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_4_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_39, tailRank_80_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (394800, 61748260, 20514820, 11529702940)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_10 : checkProfileCanon true 10 8 4 ivs_g8_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_10) (ySt := yStLit)
    (pSt := pSt_g8_4_10) (mask := mask_g8_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_39.symm)
    (by
      intro i hi
      simp only [mask_g8_4_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_80_39.symm)
    (by decide +kernel)

private def ivs_g9_3_10 : List AQInterval := [⟨13, 266, 4, 1288219, 1736838, 50529715608, 49617796683, 0⟩, ⟨8, 231, 3, 1736839, 2870611, 81065871413, 80468828803, 0⟩, ⟨8, 232, 3, 2870612, 2933352, 0, 0, 0⟩, ⟨8, 188, 0, 2933353, 4486000, 434600000000, 434513731900, 0⟩, ⟨8, 188, 0, 4486001, 4550000, 434600000000, 434513731900, 0⟩]
private def mask_g9_3_10 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g9_3_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | 13 => (baseRank_84_40, tailRank_84_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (386220, 60315920, 19828420, 11257121540)
  | 13 => (459405, 75976485, 25055100, 15009322845)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_10 : checkProfileCanon true 10 9 3 ivs_g9_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_10) (ySt := yStLit)
    (pSt := pSt_g9_3_10) (mask := mask_g9_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_10, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_79_40.symm
      · exact rank_eq_84_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_10, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_274_79_40.symm
      · exact groupStats_290_84_40.symm)
    (by decide +kernel)

private def ivs_g8_4_11 : List AQInterval := [⟨8, 252, 4, 1423038, 2812342, 10266290711, 9489651473, 0⟩, ⟨8, 252, 4, 2812343, 2825042, 0, 0, 0⟩, ⟨8, 203, 1, 2825043, 4486000, 307487708544, 307310964144, 0⟩, ⟨8, 203, 1, 4486001, 4550000, 307487708544, 307310964144, 0⟩]
private def mask_g8_4_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_4_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_39, tailRank_80_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (393120, 61287940, 20425520, 11403575260)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_11 : checkProfileCanon true 11 8 4 ivs_g8_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_11) (ySt := yStLit)
    (pSt := pSt_g8_4_11) (mask := mask_g8_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_39.symm)
    (by
      intro i hi
      simp only [mask_g8_4_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_80_39.symm)
    (by decide +kernel)

private def ivs_g9_3_11 : List AQInterval := [⟨13, 269, 4, 1419290, 2811734, 3493109827, 2585859285, 0⟩, ⟨13, 269, 4, 2811735, 2825039, 0, 0, 0⟩, ⟨13, 269, 3, 2825040, 2832025, 0, 0, 0⟩, ⟨13, 234, 2, 2832026, 4486000, 275098048713, 274617293306, 0⟩, ⟨13, 234, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_3_11 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_3_11 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_40, tailRank_84_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_11 : Nat → Nat × Nat × Nat × Nat
  | 13 => (457560, 75441435, 24952190, 14854158345)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_11 : checkProfileCanon true 11 9 3 ivs_g9_3_11 = true :=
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

private def ivs_g8_4_12 : List AQInterval := [⟨8, 256, 4, 1554109, 2916999, 767968120, 0, 0⟩, ⟨8, 256, 3, 2917000, 2921980, 0, 0, 0⟩, ⟨8, 206, 1, 2921981, 4486000, 306111704496, 305933626176, 0⟩, ⟨8, 206, 1, 4486001, 4550000, 306111704496, 305933626176, 0⟩]
private def mask_g8_4_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_4_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_39, tailRank_80_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391440, 60829300, 20336220, 11278366540)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_12 : checkProfileCanon true 12 8 4 ivs_g8_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_12) (ySt := yStLit)
    (pSt := pSt_g8_4_12) (mask := mask_g8_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_39.symm)
    (by
      intro i hi
      simp only [mask_g8_4_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_80_39.symm)
    (by decide +kernel)

private def ivs_g9_3_12 : List AQInterval := [⟨13, 266, 4, 1550361, 2655542, 0, 0, 0⟩, ⟨13, 266, 3, 2655543, 2665945, 165398812618, 164911006014, 0⟩, ⟨13, 265, 3, 2665946, 4486000, 30118119621, 29434952509, 0⟩, ⟨13, 284, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_3_12 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_3_12 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_40, tailRank_84_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_12 : Nat → Nat × Nat × Nat × Nat
  | 13 => (455715, 74908230, 24849280, 14700062100)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_12 : checkProfileCanon true 12 9 3 ivs_g9_3_12 = true :=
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

private def ivs_g8_4_13 : List AQInterval := [⟨8, 257, 4, 1685180, 2785346, 0, 0, 0⟩, ⟨8, 256, 4, 2785347, 2789367, 0, 0, 0⟩, ⟨8, 257, 3, 2789368, 2804871, 63154986656, 62740152622, 0⟩, ⟨8, 223, 2, 2804872, 4486000, 142753974223, 142338336869, 0⟩, ⟨8, 223, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_4_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_4_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_39, tailRank_80_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (389760, 60372340, 20246920, 11154073420)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_13 : checkProfileCanon true 13 8 4 ivs_g8_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_13) (ySt := yStLit)
    (pSt := pSt_g8_4_13) (mask := mask_g8_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_39.symm)
    (by
      intro i hi
      simp only [mask_g8_4_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_80_39.symm)
    (by decide +kernel)

private def ivs_g9_3_13 : List AQInterval := [⟨13, 263, 4, 1681432, 2335079, 0, 0, 0⟩, ⟨13, 258, 3, 2335080, 2357172, 179974845748, 179498745086, 0⟩, ⟨13, 258, 3, 2357173, 3880856, 134605410781, 133911873306, 0⟩, ⟨13, 258, 3, 3880857, 3892573, 0, 0, 0⟩, ⟨13, 189, 0, 3892574, 4486000, 929880000000, 929787709410, 0⟩, ⟨13, 189, 0, 4486001, 4550000, 929880000000, 929787709410, 0⟩]
private def mask_g9_3_13 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_3_13 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_40, tailRank_84_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_13 : Nat → Nat × Nat × Nat × Nat
  | 13 => (453870, 74376870, 24746370, 14547030420)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_13 : checkProfileCanon true 13 9 3 ivs_g9_3_13 = true :=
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

private def ivs_g8_4_14 : List AQInterval := [⟨8, 253, 4, 1816251, 2343655, 0, 0, 0⟩, ⟨8, 244, 3, 2343656, 2368596, 79917028600, 79515519077, 0⟩, ⟨8, 244, 3, 2368597, 3805763, 62206483410, 61613184388, 0⟩, ⟨8, 244, 3, 3805764, 3816664, 0, 0, 0⟩, ⟨8, 177, 0, 3816665, 4486000, 389760000000, 389682632640, 0⟩, ⟨8, 177, 0, 4486001, 4550000, 389760000000, 389682632640, 0⟩]
private def mask_g8_4_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_4_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_39, tailRank_80_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (388080, 59917060, 20157620, 11030692540)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_14 : checkProfileCanon true 14 8 4 ivs_g8_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_14) (ySt := yStLit)
    (pSt := pSt_g8_4_14) (mask := mask_g8_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_39.symm)
    (by
      intro i hi
      simp only [mask_g8_4_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_80_39.symm)
    (by decide +kernel)

private def ivs_g9_3_14 : List AQInterval := [⟨12, 278, 4, 1812503, 3137836, 7175128209, 6120695238, 0⟩, ⟨12, 278, 4, 3137837, 3157089, 0, 0, 0⟩, ⟨12, 278, 3, 3157090, 3158294, 165290633195, 164731606379, 0⟩, ⟨12, 240, 2, 3158295, 4486000, 383808618268, 383243664843, 0⟩, ⟨12, 240, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_3_14 (i : Nat) : Bool := (i == 12)
private def pTbl_g9_3_14 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_91_44, tailRank_91_44)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_14 : Nat → Nat × Nat × Nat × Nat
  | 12 => (532440, 89193600, 31418970, 17733272760)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_14 : checkProfileCanon true 14 9 3 ivs_g9_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_14) (ySt := yStLit)
    (pSt := pSt_g9_3_14) (mask := mask_g9_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_91_44.symm)
    (by
      intro i hi
      simp only [mask_g9_3_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_291_91_44.symm)
    (by decide +kernel)

private def ivs_g8_4_15 : List AQInterval := [⟨13, 277, 4, 1947322, 3238042, 888274130, 0, 0⟩, ⟨13, 277, 3, 3238043, 3244213, 119650819214, 119170171711, 0⟩, ⟨13, 236, 2, 3244214, 4486000, 310509745007, 310025474989, 0⟩, ⟨13, 236, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_4_15 (i : Nat) : Bool := (i == 13)
private def pTbl_g8_4_15 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_85_39, tailRank_85_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_15 : Nat → Nat × Nat × Nat × Nat
  | 13 => (457780, 74663260, 25190220, 14511753840)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_15 : checkProfileCanon true 15 8 4 ivs_g8_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_15) (ySt := yStLit)
    (pSt := pSt_g8_4_15) (mask := mask_g8_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_39.symm)
    (by
      intro i hi
      simp only [mask_g8_4_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_285_85_39.symm)
    (by decide +kernel)

private def ivs_g9_3_15 : List AQInterval := [⟨12, 279, 4, 1943574, 3047526, 0, 0, 0⟩, ⟨12, 277, 3, 3047527, 3064461, 160910640740, 160355044004, 0⟩, ⟨12, 268, 3, 3064462, 4486000, 0, 0, 0⟩, ⟨12, 286, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_3_15 (i : Nat) : Bool := (i == 12)
private def pTbl_g9_3_15 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_91_44, tailRank_91_44)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_15 : Nat → Nat × Nat × Nat × Nat
  | 12 => (530280, 88565040, 31288350, 17550361800)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_15 : checkProfileCanon true 15 9 3 ivs_g9_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_15) (ySt := yStLit)
    (pSt := pSt_g9_3_15) (mask := mask_g9_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_91_44.symm)
    (by
      intro i hi
      simp only [mask_g9_3_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_290_91_44.symm)
    (by decide +kernel)

private def ivs_g8_4_16 : List AQInterval := [⟨13, 275, 4, 2078393, 3052468, 0, 0, 0⟩, ⟨13, 273, 3, 3052469, 3068385, 146030825826, 145550185072, 0⟩, ⟨13, 264, 3, 3068386, 4486000, 0, 0, 0⟩, ⟨13, 282, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_4_16 (i : Nat) : Bool := (i == 13)
private def pTbl_g8_4_16 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_85_39, tailRank_85_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_16 : Nat → Nat × Nat × Nat × Nat
  | 13 => (455900, 74127460, 25084320, 14359050840)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_16 : checkProfileCanon true 16 8 4 ivs_g8_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_16) (ySt := yStLit)
    (pSt := pSt_g8_4_16) (mask := mask_g8_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_39.symm)
    (by
      intro i hi
      simp only [mask_g8_4_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_284_85_39.symm)
    (by decide +kernel)

private def ivs_g9_3_16 : List AQInterval := [⟨8, 248, 3, 2074645, 3476692, 68493346160, 67898799196, 0⟩, ⟨8, 248, 3, 3476693, 3568302, 0, 0, 0⟩, ⟨8, 224, 2, 3568303, 4486000, 25947983978, 25555532613, 0⟩, ⟨8, 224, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_3_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_16 : checkProfileCanon true 16 9 3 ivs_g9_3_16 = true :=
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

private def ivs_g8_4_17 : List AQInterval := [⟨12, 285, 4, 2209464, 2684001, 75165345792, 74104164792, 0⟩, ⟨13, 260, 3, 2684002, 3935197, 177746181638, 177048362442, 0⟩, ⟨13, 260, 3, 3935198, 3955239, 0, 0, 0⟩, ⟨13, 199, 0, 3955240, 4486000, 1011440000000, 1011339614580, 0⟩, ⟨13, 199, 0, 4486001, 4550000, 1011440000000, 1011339614580, 0⟩]
private def mask_g8_4_17 (i : Nat) : Bool := (i == 12) || (i == 13)
private def pTbl_g8_4_17 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_92_43, tailRank_92_43)
  | 13 => (baseRank_85_39, tailRank_85_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_17 : Nat → Nat × Nat × Nat × Nat
  | 12 => (534600, 88871750, 31824430, 17503060850)
  | 13 => (454020, 73593540, 24978420, 14207417560)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_17 : checkProfileCanon true 17 8 4 ivs_g8_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_17) (ySt := yStLit)
    (pSt := pSt_g8_4_17) (mask := mask_g8_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_17, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_92_43.symm
      · exact rank_eq_85_39.symm)
    (by
      intro i hi
      simp only [mask_g8_4_17, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_288_92_43.symm
      · exact groupStats_283_85_39.symm)
    (by decide +kernel)

private def ivs_g9_3_17 : List AQInterval := [⟨8, 252, 3, 2205716, 3787165, 47733820115, 47143393917, 0⟩, ⟨8, 252, 3, 3787166, 3815399, 0, 0, 0⟩, ⟨8, 208, 1, 3815400, 4486000, 247695710568, 247531638408, 0⟩, ⟨8, 208, 1, 4486001, 4550000, 247695710568, 247531638408, 0⟩]
private def mask_g9_3_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_17 : checkProfileCanon true 17 9 3 ivs_g9_3_17 = true :=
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

private def ivs_g8_4_18 : List AQInterval := [⟨12, 288, 4, 2340535, 3617594, 0, 0, 0⟩, ⟨12, 288, 3, 3617595, 3623342, 150542625672, 149982075964, 0⟩, ⟨12, 242, 2, 3623343, 4486000, 407448109100, 406880809456, 0⟩, ⟨12, 242, 2, 4486001, 4550000, 233855266464, 233540842464, 0⟩]
private def mask_g8_4_18 (i : Nat) : Bool := (i == 12)
private def pTbl_g8_4_18 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_92_43, tailRank_92_43)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_18 : Nat → Nat × Nat × Nat × Nat
  | 12 => (532400, 88238150, 31690120, 17320584050)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_18 : checkProfileCanon true 18 8 4 ivs_g8_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_18) (ySt := yStLit)
    (pSt := pSt_g8_4_18) (mask := mask_g8_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_92_43.symm)
    (by
      intro i hi
      simp only [mask_g8_4_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_287_92_43.symm)
    (by decide +kernel)

private def ivs_g9_3_18 : List AQInterval := [⟨8, 255, 3, 2336787, 3982628, 32499447742, 31912045567, 0⟩, ⟨8, 255, 3, 3982629, 4002633, 0, 0, 0⟩, ⟨8, 207, 1, 4002634, 4486000, 236111714616, 235951548936, 0⟩, ⟨8, 207, 1, 4486001, 4550000, 236111714616, 235951548936, 0⟩]
private def mask_g9_3_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_18 : checkProfileCanon true 18 9 3 ivs_g9_3_18 = true :=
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

private def ivs_g8_4_19 : List AQInterval := [⟨12, 289, 4, 2471606, 3503950, 0, 0, 0⟩, ⟨12, 285, 3, 3503951, 3520912, 184766625672, 184202679232, 0⟩, ⟨12, 268, 3, 3520913, 4486000, 0, 0, 0⟩, ⟨12, 284, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_4_19 (i : Nat) : Bool := (i == 12)
private def pTbl_g8_4_19 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_92_43, tailRank_92_43)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_19 : Nat → Nat × Nat × Nat × Nat
  | 12 => (530200, 87606750, 31555810, 17139372250)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_19 : checkProfileCanon true 19 8 4 ivs_g8_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_19) (ySt := yStLit)
    (pSt := pSt_g8_4_19) (mask := mask_g8_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_92_43.symm)
    (by
      intro i hi
      simp only [mask_g8_4_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_286_92_43.symm)
    (by decide +kernel)

private def ivs_g9_3_19 : List AQInterval := [⟨8, 258, 3, 2467858, 4144817, 20395372100, 19810372585, 0⟩, ⟨8, 258, 3, 4144818, 4163044, 0, 0, 0⟩, ⟨8, 208, 1, 4163045, 4486000, 229551714616, 229392851096, 0⟩, ⟨8, 208, 1, 4486001, 4550000, 229551714616, 229392851096, 0⟩]
private def mask_g9_3_19 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_19 : checkProfileCanon true 19 9 3 ivs_g9_3_19 = true :=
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

private def ivs_g8_4_20 : List AQInterval := [⟨9, 283, 4, 2602677, 3072792, 0, 0, 0⟩, ⟨12, 270, 3, 3072793, 4392189, 173922403306, 173114850878, 0⟩, ⟨12, 270, 3, 4392190, 4412371, 0, 0, 0⟩, ⟨12, 203, 0, 4412372, 4486000, 1170400000000, 1170283837800, 0⟩, ⟨12, 203, 0, 4486001, 4550000, 1170400000000, 1170283837800, 0⟩]
private def mask_g8_4_20 (i : Nat) : Bool := (i == 9) || (i == 12)
private def pTbl_g8_4_20 : Nat → BTree Nat × BTree Nat
  | 9 => (baseRank_96_45, tailRank_96_45)
  | 12 => (baseRank_92_43, tailRank_92_43)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_20 : Nat → Nat × Nat × Nat × Nat
  | 9 => (562120, 92269606, 34858547, 17844974810)
  | 12 => (528000, 86977550, 31421500, 16959421050)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_20 : checkProfileCanon true 20 8 4 ivs_g8_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_20) (ySt := yStLit)
    (pSt := pSt_g8_4_20) (mask := mask_g8_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_20, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_96_45.symm
      · exact rank_eq_92_43.symm)
    (by
      intro i hi
      simp only [mask_g8_4_20, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_282_96_45.symm
      · exact groupStats_285_92_43.symm)
    (by decide +kernel)

private def ivs_g9_3_20 : List AQInterval := [⟨8, 261, 3, 2598929, 4274624, 11111795469, 10528638743, 0⟩, ⟨8, 261, 3, 4274625, 4303772, 0, 0, 0⟩, ⟨8, 208, 1, 4303773, 4486000, 220479716640, 220323457440, 0⟩, ⟨8, 208, 1, 4486001, 4550000, 220479716640, 220323457440, 0⟩]
private def mask_g9_3_20 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_20 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_20 : Nat → Nat × Nat × Nat × Nat
  | 8 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_20 : checkProfileCanon true 20 9 3 ivs_g9_3_20 = true :=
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

private def ivs_g8_4_21 : List AQInterval := [⟨10, 278, 4, 2733748, 2736751, 0, 0, 0⟩, ⟨10, 279, 4, 2736752, 3036686, 0, 0, 0⟩, ⟨10, 280, 4, 3036687, 3298318, 0, 0, 0⟩, ⟨10, 270, 3, 3298319, 4052943, 245938553600, 245339923255, 0⟩, ⟨8, 227, 2, 4052944, 4486000, 54047799427, 53649770249, 0⟩, ⟨8, 227, 2, 4486001, 4550000, 54047799427, 53649770249, 0⟩]
private def mask_g8_4_21 (i : Nat) : Bool := (i == 8) || (i == 10)
private def pTbl_g8_4_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_39, tailRank_80_39)
  | 10 => (baseRank_100_45, tailRank_100_45)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376320, 56777140, 19532520, 10192286860)
  | 10 => (589904, 96180756, 37927805, 18388151964)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_21 : checkProfileCanon true 21 8 4 ivs_g8_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_21) (ySt := yStLit)
    (pSt := pSt_g8_4_21) (mask := mask_g8_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_21, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_80_39.symm
      · exact rank_eq_100_45.symm)
    (by
      intro i hi
      simp only [mask_g8_4_21, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_263_80_39.symm
      · exact groupStats_278_100_45.symm)
    (by decide +kernel)

private def ivs_g9_3_21 : List AQInterval := [⟨8, 264, 3, 2730000, 4384570, 3031710850, 2450158021, 0⟩, ⟨8, 264, 3, 4384571, 4410099, 0, 0, 0⟩, ⟨8, 265, 3, 4410100, 4412832, 871393782, 271150635, 0⟩, ⟨8, 210, 1, 4412833, 4486000, 225503712592, 225344849072, 0⟩, ⟨8, 210, 1, 4486001, 4550000, 225503712592, 225344849072, 0⟩]
private def mask_g9_3_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_21 : checkProfileCanon true 21 9 3 ivs_g9_3_21 = true :=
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

private def ivs_g8_4_22 : List AQInterval := [⟨8, 260, 3, 2864819, 4304413, 44662708729, 44072892147, 0⟩, ⟨8, 260, 3, 4304414, 4339476, 0, 0, 0⟩, ⟨8, 215, 1, 4339477, 4486000, 255023702472, 254854961592, 0⟩, ⟨8, 215, 1, 4486001, 4550000, 255023702472, 254854961592, 0⟩]
private def mask_g8_4_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_4_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_39, tailRank_80_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374640, 56335300, 19443220, 10076082940)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_22 : checkProfileCanon true 22 8 4 ivs_g8_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_22) (ySt := yStLit)
    (pSt := pSt_g8_4_22) (mask := mask_g8_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_39.symm)
    (by
      intro i hi
      simp only [mask_g8_4_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_80_39.symm)
    (by decide +kernel)

private def ivs_g9_3_22 : List AQInterval := [⟨8, 268, 3, 2861071, 4312357, 4777774879, 4195875456, 0⟩, ⟨8, 268, 3, 4312358, 4422951, 0, 0, 0⟩, ⟨8, 269, 3, 4422952, 4425425, 992569201, 408668527, 0⟩, ⟨8, 215, 1, 4425426, 4486000, 225870978847, 225578216907, 0⟩, ⟨8, 215, 1, 4486001, 4550000, 225870978847, 225578216907, 0⟩]
private def mask_g9_3_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (366540, 55031840, 18795220, 9838111540)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_22 : checkProfileCanon true 22 9 3 ivs_g9_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_22) (ySt := yStLit)
    (pSt := pSt_g9_3_22) (mask := mask_g9_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_79_40.symm)
    (by decide +kernel)

private def ivs_g8_4_23 : List AQInterval := [⟨8, 262, 3, 2995890, 4486000, 24773918438, 24188049781, 0⟩, ⟨8, 262, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_4_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_4_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_39, tailRank_80_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (372960, 55895140, 19353920, 9960761020)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_23 : checkProfileCanon true 23 8 4 ivs_g8_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_23) (ySt := yStLit)
    (pSt := pSt_g8_4_23) (mask := mask_g8_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_39.symm)
    (by
      intro i hi
      simp only [mask_g8_4_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_80_39.symm)
    (by decide +kernel)

private def ivs_g9_3_23 : List AQInterval := [⟨8, 265, 3, 2992142, 4111437, 0, 0, 0⟩, ⟨8, 264, 3, 4111438, 4142971, 0, 0, 0⟩, ⟨8, 253, 2, 4142972, 4167294, 96769342366, 96489052823, 0⟩, ⟨8, 229, 2, 4167295, 4486000, 27927455544, 27705762804, 0⟩, ⟨8, 229, 2, 4486001, 4550000, 27927455544, 27705762804, 0⟩]
private def mask_g9_3_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (364900, 54602160, 18709120, 9725535380)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_23 : checkProfileCanon true 23 9 3 ivs_g9_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_23) (ySt := yStLit)
    (pSt := pSt_g9_3_23) (mask := mask_g9_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_79_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_79_40.symm)
    (by decide +kernel)

private def ivs_g8_4_24 : List AQInterval := [⟨8, 261, 3, 3126961, 4486000, 0, 0, 0⟩, ⟨8, 270, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_4_24 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_4_24 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_39, tailRank_80_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_24 : Nat → Nat × Nat × Nat × Nat
  | 8 => (371280, 55456660, 19264620, 9846317740)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_24 : checkProfileCanon true 24 8 4 ivs_g8_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_24) (ySt := yStLit)
    (pSt := pSt_g8_4_24) (mask := mask_g8_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_39.symm)
    (by
      intro i hi
      simp only [mask_g8_4_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_260_80_39.symm)
    (by decide +kernel)

private def ivs_g9_3_24 : List AQInterval := [⟨13, 274, 3, 3123213, 4486000, 0, 0, 0⟩, ⟨13, 283, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_3_24 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_3_24 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_40, tailRank_84_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_24 : Nat → Nat × Nat × Nat × Nat
  | 13 => (433575, 68653680, 23614360, 12932887890)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_24 : checkProfileCanon true 24 9 3 ivs_g9_3_24 = true :=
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

private def ivs_g8_4_25 : List AQInterval := [⟨8, 262, 3, 3258032, 4486000, 0, 0, 0⟩, ⟨8, 270, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_4_25 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_4_25 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_39, tailRank_80_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_25 : Nat → Nat × Nat × Nat × Nat
  | 8 => (369600, 55019860, 19175320, 9732749740)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_25 : checkProfileCanon true 25 8 4 ivs_g8_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_25) (ySt := yStLit)
    (pSt := pSt_g8_4_25) (mask := mask_g8_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_39.symm)
    (by
      intro i hi
      simp only [mask_g8_4_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_259_80_39.symm)
    (by decide +kernel)

private def ivs_g9_3_25 : List AQInterval := [⟨13, 275, 3, 3254284, 4486000, 0, 0, 0⟩, ⟨13, 283, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_3_25 (i : Nat) : Bool := (i == 13)
private def pTbl_g9_3_25 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_84_40, tailRank_84_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_25 : Nat → Nat × Nat × Nat × Nat
  | 13 => (431730, 68144460, 23511450, 12792343170)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_25 : checkProfileCanon true 25 9 3 ivs_g9_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_25) (ySt := yStLit)
    (pSt := pSt_g9_3_25) (mask := mask_g9_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_40.symm)
    (by
      intro i hi
      simp only [mask_g9_3_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_84_40.symm)
    (by decide +kernel)

private def ivs_g8_4_26 : List AQInterval := [⟨8, 263, 3, 3389103, 4486000, 0, 0, 0⟩, ⟨8, 270, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_4_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_4_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_39, tailRank_80_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (367920, 54584740, 19086020, 9620053660)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_26 : checkProfileCanon true 26 8 4 ivs_g8_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_26) (ySt := yStLit)
    (pSt := pSt_g8_4_26) (mask := mask_g8_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_39.symm)
    (by
      intro i hi
      simp only [mask_g8_4_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_258_80_39.symm)
    (by decide +kernel)

private def ivs_g9_3_26 : List AQInterval := [⟨2, 195, 2, 3385355, 4486000, 20282693111, 20097856744, 0⟩, ⟨2, 195, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_3_26 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_3_26 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_28, tailRank_62_28)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_26 : Nat → Nat × Nat × Nat × Nat
  | 2 => (156310, 16716035, 6234130, 2109940385)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_26 : checkProfileCanon true 26 9 3 ivs_g9_3_26 = true :=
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

private def ivs_g8_4_27 : List AQInterval := [⟨8, 265, 3, 3520174, 4486000, 0, 0, 0⟩, ⟨8, 270, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_4_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_4_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_39, tailRank_80_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (366240, 54151300, 18996720, 9508226140)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_27 : checkProfileCanon true 27 8 4 ivs_g8_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_27) (ySt := yStLit)
    (pSt := pSt_g8_4_27) (mask := mask_g8_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_39.symm)
    (by
      intro i hi
      simp only [mask_g8_4_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_257_80_39.symm)
    (by decide +kernel)

private def ivs_g9_3_27 : List AQInterval := [⟨2, 194, 2, 3516426, 4486000, 0, 0, 0⟩, ⟨2, 194, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_3_27 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_3_27 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_28, tailRank_62_28)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_27 : Nat → Nat × Nat × Nat × Nat
  | 2 => (155295, 16529275, 6192515, 2075576545)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_27 : checkProfileCanon true 27 9 3 ivs_g9_3_27 = true :=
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

private def ivs_g8_4_28 : List AQInterval := [⟨2, 192, 2, 3651245, 4486000, 0, 0, 0⟩, ⟨2, 192, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_4_28 (i : Nat) : Bool := (i == 2)
private def pTbl_g8_4_28 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_63_27, tailRank_63_27)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_28 : Nat → Nat × Nat × Nat × Nat
  | 2 => (156954, 16661988, 6323646, 2083013198)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_28 : checkProfileCanon true 28 8 4 ivs_g8_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_28) (ySt := yStLit)
    (pSt := pSt_g8_4_28) (mask := mask_g8_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_63_27.symm)
    (by
      intro i hi
      simp only [mask_g8_4_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_182_63_27.symm)
    (by decide +kernel)

private def ivs_g9_3_28 : List AQInterval := [⟨2, 195, 2, 3647497, 4486000, 0, 0, 0⟩, ⟨2, 198, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_3_28 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_3_28 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_28, tailRank_62_28)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_28 : Nat → Nat × Nat × Nat × Nat
  | 2 => (154280, 16343530, 6150900, 2041585210)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_28 : checkProfileCanon true 28 9 3 ivs_g9_3_28 = true :=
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

private def ivs_g8_4_29 : List AQInterval := [⟨2, 192, 2, 3782316, 4486000, 0, 0, 0⟩, ⟨2, 198, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_4_29 (i : Nat) : Bool := (i == 2)
private def pTbl_g8_4_29 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_63_27, tailRank_63_27)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_29 : Nat → Nat × Nat × Nat × Nat
  | 2 => (155918, 16473436, 6280680, 2048696734)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_29 : checkProfileCanon true 29 8 4 ivs_g8_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_29) (ySt := yStLit)
    (pSt := pSt_g8_4_29) (mask := mask_g8_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_63_27.symm)
    (by
      intro i hi
      simp only [mask_g8_4_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_181_63_27.symm)
    (by decide +kernel)

private def ivs_g9_3_29 : List AQInterval := [⟨2, 197, 2, 3778568, 4486000, 0, 0, 0⟩, ⟨2, 200, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_3_29 (i : Nat) : Bool := (i == 2)
private def pTbl_g9_3_29 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_62_28, tailRank_62_28)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_29 : Nat → Nat × Nat × Nat × Nat
  | 2 => (153265, 16158800, 6109285, 2007964350)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_29 : checkProfileCanon true 29 9 3 ivs_g9_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_29) (ySt := yStLit)
    (pSt := pSt_g9_3_29) (mask := mask_g9_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_62_28.symm)
    (by
      intro i hi
      simp only [mask_g9_3_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_181_62_28.symm)
    (by decide +kernel)

private def ivs_g8_4_30 : List AQInterval := [⟨2, 193, 2, 3913387, 4486000, 0, 0, 0⟩, ⟨2, 198, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_4_30 (i : Nat) : Bool := (i == 2)
private def pTbl_g8_4_30 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_63_27, tailRank_63_27)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_30 : Nat → Nat × Nat × Nat × Nat
  | 2 => (154882, 16285920, 6237714, 2014756338)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_30 : checkProfileCanon true 30 8 4 ivs_g8_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_30) (ySt := yStLit)
    (pSt := pSt_g8_4_30) (mask := mask_g8_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_63_27.symm)
    (by
      intro i hi
      simp only [mask_g8_4_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_180_63_27.symm)
    (by decide +kernel)

private def ivs_g9_3_30 : List AQInterval := [⟨12, 281, 3, 3909639, 4486000, 0, 0, 0⟩, ⟨12, 290, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_3_30 (i : Nat) : Bool := (i == 12)
private def pTbl_g9_3_30 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_91_44, tailRank_91_44)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_30 : Nat → Nat × Nat × Nat × Nat
  | 12 => (497880, 79395840, 29329050, 14954873400)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_30 : checkProfileCanon true 30 9 3 ivs_g9_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_30) (ySt := yStLit)
    (pSt := pSt_g9_3_30) (mask := mask_g9_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_91_44.symm)
    (by
      intro i hi
      simp only [mask_g9_3_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_91_44.symm)
    (by decide +kernel)

private def ivs_g8_4_31 : List AQInterval := [⟨2, 194, 2, 4044458, 4486000, 0, 0, 0⟩, ⟨2, 200, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_4_31 (i : Nat) : Bool := (i == 2)
private def pTbl_g8_4_31 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_63_27, tailRank_63_27)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_31 : Nat → Nat × Nat × Nat × Nat
  | 2 => (153846, 16099440, 6194748, 1981189938)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_31 : checkProfileCanon true 31 8 4 ivs_g8_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_31) (ySt := yStLit)
    (pSt := pSt_g8_4_31) (mask := mask_g8_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_63_27.symm)
    (by
      intro i hi
      simp only [mask_g8_4_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_179_63_27.symm)
    (by decide +kernel)

private def ivs_g9_3_31 : List AQInterval := [⟨12, 284, 3, 4040710, 4486000, 0, 0, 0⟩, ⟨12, 292, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_3_31 (i : Nat) : Bool := (i == 12)
private def pTbl_g9_3_31 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_91_44, tailRank_91_44)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_31 : Nat → Nat × Nat × Nat × Nat
  | 12 => (495720, 78801840, 29198430, 14791523400)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_31 : checkProfileCanon true 31 9 3 ivs_g9_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_31) (ySt := yStLit)
    (pSt := pSt_g9_3_31) (mask := mask_g9_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_91_44.symm)
    (by
      intro i hi
      simp only [mask_g9_3_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_91_44.symm)
    (by decide +kernel)

private def ivs_g8_4_32 : List AQInterval := [⟨2, 197, 2, 4175529, 4486000, 0, 0, 0⟩, ⟨2, 197, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_4_32 (i : Nat) : Bool := (i == 2)
private def pTbl_g8_4_32 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_63_27, tailRank_63_27)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_32 : Nat → Nat × Nat × Nat × Nat
  | 2 => (152810, 15913996, 6151782, 1947995462)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_32 : checkProfileCanon true 32 8 4 ivs_g8_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_32) (ySt := yStLit)
    (pSt := pSt_g8_4_32) (mask := mask_g8_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_63_27.symm)
    (by
      intro i hi
      simp only [mask_g8_4_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_178_63_27.symm)
    (by decide +kernel)

private def ivs_g9_3_32 : List AQInterval := [⟨12, 289, 3, 4171781, 4486000, 0, 0, 0⟩, ⟨12, 297, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_3_32 (i : Nat) : Bool := (i == 12)
private def pTbl_g9_3_32 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_91_44, tailRank_91_44)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_32 : Nat → Nat × Nat × Nat × Nat
  | 12 => (493560, 78210000, 29067810, 14629359240)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_32 : checkProfileCanon true 32 9 3 ivs_g9_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_32) (ySt := yStLit)
    (pSt := pSt_g9_3_32) (mask := mask_g9_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_91_44.symm)
    (by
      intro i hi
      simp only [mask_g9_3_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_91_44.symm)
    (by decide +kernel)

private def ivs_g8_4_4 : List AQInterval := [⟨8, 232, 5, 505541, 1372107, 0, 0, 0⟩, ⟨8, 232, 4, 1372108, 1383112, 0, 0, 0⟩, ⟨8, 243, 4, 1383113, 2786169, 14760480675, 13982949341, 0⟩, ⟨8, 243, 4, 2786170, 2794735, 0, 0, 0⟩, ⟨8, 174, 0, 2794736, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_4_4 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_4_4 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_39, tailRank_80_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_4 : Nat → Nat × Nat × Nat × Nat
  | 8 => (404880, 64545460, 21050620, 12305955340)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_4 : checkProfileCanon true 4 8 4 ivs_g8_4_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_4) (ySt := yStLit)
    (pSt := pSt_g8_4_4) (mask := mask_g8_4_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_39.symm)
    (by
      intro i hi
      simp only [mask_g8_4_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_80_39.symm)
    (by decide +kernel)

private def ivs_g8_4_5 : List AQInterval := [⟨8, 233, 5, 636612, 1093535, 0, 0, 0⟩, ⟨8, 233, 4, 1093536, 1104577, 58258676740, 57721777910, 0⟩, ⟨8, 235, 4, 1104578, 2359569, 39356109828, 38573696261, 0⟩, ⟨8, 235, 4, 2359570, 2366083, 0, 0, 0⟩, ⟨8, 176, 0, 2366084, 4486000, 0, 0, 0⟩, ⟨8, 176, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_4_5 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_4_5 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_39, tailRank_80_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_5 : Nat → Nat × Nat × Nat × Nat
  | 8 => (403200, 64075060, 20961320, 12174243340)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_5 : checkProfileCanon true 5 8 4 ivs_g8_4_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_5) (ySt := yStLit)
    (pSt := pSt_g8_4_5) (mask := mask_g8_4_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_39.symm)
    (by
      intro i hi
      simp only [mask_g8_4_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_80_39.symm)
    (by decide +kernel)

private def ivs_g8_4_6 : List AQInterval := [⟨8, 236, 5, 767683, 1027432, 0, 0, 0⟩, ⟨8, 235, 4, 1027433, 1035011, 79916629138, 79356533201, 0⟩, ⟨8, 235, 4, 1035012, 2171383, 71656957695, 70868132410, 0⟩, ⟨8, 235, 4, 2171384, 2234524, 0, 0, 0⟩, ⟨8, 184, 0, 2234525, 4486000, 443520000000, 443431961280, 0⟩, ⟨8, 184, 0, 4486001, 4550000, 443520000000, 443431961280, 0⟩]
private def mask_g8_4_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_4_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_39, tailRank_80_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (401520, 63606340, 20872020, 12043470460)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_6 : checkProfileCanon true 6 8 4 ivs_g8_4_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_6) (ySt := yStLit)
    (pSt := pSt_g8_4_6) (mask := mask_g8_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_39.symm)
    (by
      intro i hi
      simp only [mask_g8_4_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_80_39.symm)
    (by decide +kernel)

private def ivs_g9_3_6 : List AQInterval := [⟨8, 241, 4, 763935, 2327160, 4445520495, 3670036679, 0⟩, ⟨8, 241, 4, 2327161, 2336762, 0, 0, 0⟩, ⟨8, 186, 0, 2336763, 4486000, 437880000000, 437793080820, 0⟩, ⟨8, 186, 0, 4486001, 4550000, 437880000000, 437793080820, 0⟩]
private def mask_g9_3_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (392780, 62129760, 20172820, 11758656500)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_6 : checkProfileCanon true 6 9 3 ivs_g9_3_6 = true :=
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

private def ivs_g8_4_7 : List AQInterval := [⟨8, 234, 4, 898754, 2028616, 78317571864, 77527424446, 0⟩, ⟨8, 235, 4, 2028617, 2067772, 0, 0, 0⟩, ⟨8, 221, 2, 2067773, 4486000, 199700797726, 199273856428, 0⟩, ⟨8, 221, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_4_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_4_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_39, tailRank_80_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (399840, 63139300, 20782720, 11913633340)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_7 : checkProfileCanon true 7 8 4 ivs_g8_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_7) (ySt := yStLit)
    (pSt := pSt_g8_4_7) (mask := mask_g8_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_39.symm)
    (by
      intro i hi
      simp only [mask_g8_4_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_80_39.symm)
    (by decide +kernel)

private def ivs_g9_3_7 : List AQInterval := [⟨8, 246, 4, 895006, 2378019, 2945534681, 2170348613, 0⟩, ⟨8, 246, 4, 2378020, 2398925, 0, 0, 0⟩, ⟨8, 192, 0, 2398926, 4486000, 457560000000, 457469174340, 0⟩, ⟨8, 192, 0, 4486001, 4550000, 457560000000, 457469174340, 0⟩]
private def mask_g9_3_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391140, 61673840, 20086720, 11631910740)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_7 : checkProfileCanon true 7 9 3 ivs_g9_3_7 = true :=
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

private def ivs_g8_4_8 : List AQInterval := [⟨8, 241, 4, 1029825, 2311166, 62905633065, 62118544917, 0⟩, ⟨8, 241, 4, 2311167, 2330439, 0, 0, 0⟩, ⟨8, 202, 1, 2330440, 4486000, 323599706520, 323418960360, 0⟩, ⟨8, 202, 1, 4486001, 4550000, 323599706520, 323418960360, 0⟩]
private def mask_g8_4_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_4_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_39, tailRank_80_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (398160, 62673940, 20693420, 11784728620)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_8 : checkProfileCanon true 8 8 4 ivs_g8_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_8) (ySt := yStLit)
    (pSt := pSt_g8_4_8) (mask := mask_g8_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_39.symm)
    (by
      intro i hi
      simp only [mask_g8_4_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_80_39.symm)
    (by decide +kernel)

private def ivs_g9_3_8 : List AQInterval := [⟨8, 245, 4, 1026077, 2245674, 0, 0, 0⟩, ⟨8, 244, 4, 2245675, 2246367, 0, 0, 0⟩, ⟨8, 245, 3, 2246368, 2259093, 0, 0, 0⟩, ⟨8, 222, 2, 2259094, 4486000, 145663810096, 145247595140, 0⟩, ⟨8, 222, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_3_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_8 : checkProfileCanon true 8 9 3 ivs_g9_3_8 = true :=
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

private def ivs_g8_4_9 : List AQInterval := [⟨8, 245, 4, 1160896, 2507969, 43437531463, 42654307734, 0⟩, ⟨8, 245, 4, 2507970, 2523729, 0, 0, 0⟩, ⟨8, 201, 1, 2523730, 4486000, 311535710568, 311358966168, 0⟩, ⟨8, 201, 1, 4486001, 4550000, 311535710568, 311358966168, 0⟩]
private def mask_g8_4_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_4_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_39, tailRank_80_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (396480, 62210260, 20604120, 11656752940)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_9 : checkProfileCanon true 9 8 4 ivs_g8_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_9) (ySt := yStLit)
    (pSt := pSt_g8_4_9) (mask := mask_g8_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_39.symm)
    (by
      intro i hi
      simp only [mask_g8_4_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_80_39.symm)
    (by decide +kernel)

private def ivs_g9_3_9 : List AQInterval := [⟨8, 239, 4, 1157148, 1930058, 0, 0, 0⟩, ⟨8, 239, 3, 1930059, 1951652, 82063004556, 81651523584, 0⟩, ⟨8, 241, 3, 1951653, 3649406, 48249733782, 47659205175, 0⟩, ⟨8, 241, 3, 3649407, 3658645, 0, 0, 0⟩, ⟨8, 174, 0, 3658646, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g9_3_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g9_3_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_79_40, tailRank_79_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_9 : checkProfileCanon true 9 9 3 ivs_g9_3_9 = true :=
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

private def ivs_g8_4_33 : List AQInterval := [⟨2, 202, 2, 4306600, 4550000, 0, 0, 0⟩]
private def mask_g8_4_33 (i : Nat) : Bool := (i == 2)
private def pTbl_g8_4_33 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_63_27, tailRank_63_27)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_4_33 : Nat → Nat × Nat × Nat × Nat
  | 2 => (151774, 15729588, 6108816, 1915170838)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g8_4_33 : checkProfileCanon true 33 8 4 ivs_g8_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4_33) (ySt := yStLit)
    (pSt := pSt_g8_4_33) (mask := mask_g8_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_4_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_63_27.symm)
    (by
      intro i hi
      simp only [mask_g8_4_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_177_63_27.symm)
    (by decide +kernel)

private def ivs_g9_3_33 : List AQInterval := [⟨12, 299, 3, 4302852, 4550000, 0, 0, 0⟩]
private def mask_g9_3_33 (i : Nat) : Bool := (i == 12)
private def pTbl_g9_3_33 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_91_44, tailRank_91_44)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g9_3_33 : Nat → Nat × Nat × Nat × Nat
  | 12 => (491400, 77620320, 28937190, 14468376600)
  | _ => (0, 0, 0, 0)
theorem standard_H9_g9_3_33 : checkProfileCanon true 33 9 3 ivs_g9_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3_33) (ySt := yStLit)
    (pSt := pSt_g9_3_33) (mask := mask_g9_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g9_3_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_91_44.symm)
    (by
      intro i hi
      simp only [mask_g9_3_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_91_44.symm)
    (by decide +kernel)

theorem groupHi_9_3_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 9 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g9_3_6, standard_H9_g9_3_6⟩
  | 7 => exact ⟨ivs_g9_3_7, standard_H9_g9_3_7⟩
  | 8 => exact ⟨ivs_g9_3_8, standard_H9_g9_3_8⟩
  | 9 => exact ⟨ivs_g9_3_9, standard_H9_g9_3_9⟩
  | 10 => exact ⟨ivs_g9_3_10, standard_H9_g9_3_10⟩
  | 11 => exact ⟨ivs_g9_3_11, standard_H9_g9_3_11⟩
  | 12 => exact ⟨ivs_g9_3_12, standard_H9_g9_3_12⟩
  | 13 => exact ⟨ivs_g9_3_13, standard_H9_g9_3_13⟩
  | 14 => exact ⟨ivs_g9_3_14, standard_H9_g9_3_14⟩
  | 15 => exact ⟨ivs_g9_3_15, standard_H9_g9_3_15⟩
  | 16 => exact ⟨ivs_g9_3_16, standard_H9_g9_3_16⟩
  | 17 => exact ⟨ivs_g9_3_17, standard_H9_g9_3_17⟩
  | 18 => exact ⟨ivs_g9_3_18, standard_H9_g9_3_18⟩
  | 19 => exact ⟨ivs_g9_3_19, standard_H9_g9_3_19⟩
  | 20 => exact ⟨ivs_g9_3_20, standard_H9_g9_3_20⟩
  | 21 => exact ⟨ivs_g9_3_21, standard_H9_g9_3_21⟩
  | 22 => exact ⟨ivs_g9_3_22, standard_H9_g9_3_22⟩
  | 23 => exact ⟨ivs_g9_3_23, standard_H9_g9_3_23⟩
  | 24 => exact ⟨ivs_g9_3_24, standard_H9_g9_3_24⟩
  | 25 => exact ⟨ivs_g9_3_25, standard_H9_g9_3_25⟩
  | 26 => exact ⟨ivs_g9_3_26, standard_H9_g9_3_26⟩
  | 27 => exact ⟨ivs_g9_3_27, standard_H9_g9_3_27⟩
  | 28 => exact ⟨ivs_g9_3_28, standard_H9_g9_3_28⟩
  | 29 => exact ⟨ivs_g9_3_29, standard_H9_g9_3_29⟩
  | 30 => exact ⟨ivs_g9_3_30, standard_H9_g9_3_30⟩
  | 31 => exact ⟨ivs_g9_3_31, standard_H9_g9_3_31⟩
  | 32 => exact ⟨ivs_g9_3_32, standard_H9_g9_3_32⟩
  | 33 => exact ⟨ivs_g9_3_33, standard_H9_g9_3_33⟩
  | _ + 34 => omega

theorem groupHi_8_4_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 8 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g8_4_4, standard_H9_g8_4_4⟩
  | 5 => exact ⟨ivs_g8_4_5, standard_H9_g8_4_5⟩
  | 6 => exact ⟨ivs_g8_4_6, standard_H9_g8_4_6⟩
  | 7 => exact ⟨ivs_g8_4_7, standard_H9_g8_4_7⟩
  | 8 => exact ⟨ivs_g8_4_8, standard_H9_g8_4_8⟩
  | 9 => exact ⟨ivs_g8_4_9, standard_H9_g8_4_9⟩
  | 10 => exact ⟨ivs_g8_4_10, standard_H9_g8_4_10⟩
  | 11 => exact ⟨ivs_g8_4_11, standard_H9_g8_4_11⟩
  | 12 => exact ⟨ivs_g8_4_12, standard_H9_g8_4_12⟩
  | 13 => exact ⟨ivs_g8_4_13, standard_H9_g8_4_13⟩
  | 14 => exact ⟨ivs_g8_4_14, standard_H9_g8_4_14⟩
  | 15 => exact ⟨ivs_g8_4_15, standard_H9_g8_4_15⟩
  | 16 => exact ⟨ivs_g8_4_16, standard_H9_g8_4_16⟩
  | 17 => exact ⟨ivs_g8_4_17, standard_H9_g8_4_17⟩
  | 18 => exact ⟨ivs_g8_4_18, standard_H9_g8_4_18⟩
  | 19 => exact ⟨ivs_g8_4_19, standard_H9_g8_4_19⟩
  | 20 => exact ⟨ivs_g8_4_20, standard_H9_g8_4_20⟩
  | 21 => exact ⟨ivs_g8_4_21, standard_H9_g8_4_21⟩
  | 22 => exact ⟨ivs_g8_4_22, standard_H9_g8_4_22⟩
  | 23 => exact ⟨ivs_g8_4_23, standard_H9_g8_4_23⟩
  | 24 => exact ⟨ivs_g8_4_24, standard_H9_g8_4_24⟩
  | 25 => exact ⟨ivs_g8_4_25, standard_H9_g8_4_25⟩
  | 26 => exact ⟨ivs_g8_4_26, standard_H9_g8_4_26⟩
  | 27 => exact ⟨ivs_g8_4_27, standard_H9_g8_4_27⟩
  | 28 => exact ⟨ivs_g8_4_28, standard_H9_g8_4_28⟩
  | 29 => exact ⟨ivs_g8_4_29, standard_H9_g8_4_29⟩
  | 30 => exact ⟨ivs_g8_4_30, standard_H9_g8_4_30⟩
  | 31 => exact ⟨ivs_g8_4_31, standard_H9_g8_4_31⟩
  | 32 => exact ⟨ivs_g8_4_32, standard_H9_g8_4_32⟩
  | 33 => exact ⟨ivs_g8_4_33, standard_H9_g8_4_33⟩
  | _ + 34 => omega

end Koala7000.Anchor25QCert
