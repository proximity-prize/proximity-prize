import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorRankGroup48
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup9
import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private abbrev pB_g6_1_0 := baseRank_65_31
private abbrev pT_g6_1_0 := tailRank_65_31
private theorem hpT_g6_1_0 : buildWUTables 65 31 = (pB_g6_1_0, pT_g6_1_0) := rank_eq_65_31
private abbrev pB_g6_1_1 := baseRank_67_35
private abbrev pT_g6_1_1 := tailRank_67_35
private theorem hpT_g6_1_1 : buildWUTables 67 35 = (pB_g6_1_1, pT_g6_1_1) := rank_eq_67_35
private abbrev pB_g6_1_2 := baseRank_64_33
private abbrev pT_g6_1_2 := tailRank_64_33
private theorem hpT_g6_1_2 : buildWUTables 64 33 = (pB_g6_1_2, pT_g6_1_2) := rank_eq_64_33
private abbrev pB_g6_1_4 := baseRank_68_35
private abbrev pT_g6_1_4 := tailRank_68_35
private theorem hpT_g6_1_4 : buildWUTables 68 35 = (pB_g6_1_4, pT_g6_1_4) := rank_eq_68_35
private abbrev pB_g6_1_5 := baseRank_82_42
private abbrev pT_g6_1_5 := tailRank_82_42
private theorem hpT_g6_1_5 : buildWUTables 82 42 = (pB_g6_1_5, pT_g6_1_5) := rank_eq_82_42
private abbrev pB_g6_1_6 := baseRank_71_37
private abbrev pT_g6_1_6 := tailRank_71_37
private theorem hpT_g6_1_6 : buildWUTables 71 37 = (pB_g6_1_6, pT_g6_1_6) := rank_eq_71_37
private abbrev pB_g6_1_13 := baseRank_74_35
private abbrev pT_g6_1_13 := tailRank_74_35
private theorem hpT_g6_1_13 : buildWUTables 74 35 = (pB_g6_1_13, pT_g6_1_13) := rank_eq_74_35
private abbrev pB_g6_1_14 := baseRank_73_35
private abbrev pT_g6_1_14 := tailRank_73_35
private theorem hpT_g6_1_14 : buildWUTables 73 35 = (pB_g6_1_14, pT_g6_1_14) := rank_eq_73_35
private abbrev pB_g6_1_16 := baseRank_54_26
private abbrev pT_g6_1_16 := tailRank_54_26
private theorem hpT_g6_1_16 : buildWUTables 54 26 = (pB_g6_1_16, pT_g6_1_16) := rank_eq_54_26
private abbrev pB_g6_1_17 := baseRank_63_30
private abbrev pT_g6_1_17 := tailRank_63_30
private theorem hpT_g6_1_17 : buildWUTables 63 30 = (pB_g6_1_17, pT_g6_1_17) := rank_eq_63_30
private abbrev pB_g6_1_18 := baseRank_60_29
private abbrev pT_g6_1_18 := tailRank_60_29
private theorem hpT_g6_1_18 : buildWUTables 60 29 = (pB_g6_1_18, pT_g6_1_18) := rank_eq_60_29
private abbrev pB_g6_1_19 := baseRank_78_37
private abbrev pT_g6_1_19 := tailRank_78_37
private theorem hpT_g6_1_19 : buildWUTables 78 37 = (pB_g6_1_19, pT_g6_1_19) := rank_eq_78_37
private abbrev pB_g6_1_20 := baseRank_77_37
private abbrev pT_g6_1_20 := tailRank_77_37
private theorem hpT_g6_1_20 : buildWUTables 77 37 = (pB_g6_1_20, pT_g6_1_20) := rank_eq_77_37
private abbrev pB_g6_1_36 := baseRank_94_46
private abbrev pT_g6_1_36 := tailRank_94_46
private theorem hpT_g6_1_36 : buildWUTables 94 46 = (pB_g6_1_36, pT_g6_1_36) := rank_eq_94_46
private abbrev pB_g6_1_40 := baseRank_68_33
private abbrev pT_g6_1_40 := tailRank_68_33
private theorem hpT_g6_1_40 : buildWUTables 68 33 = (pB_g6_1_40, pT_g6_1_40) := rank_eq_68_33
private abbrev pB_g6_1_51 := baseRank_87_42
private abbrev pT_g6_1_51 := tailRank_87_42
private theorem hpT_g6_1_51 : buildWUTables 87 42 = (pB_g6_1_51, pT_g6_1_51) := rank_eq_87_42
private abbrev pB_g6_1_54 := baseRank_85_42
private abbrev pT_g6_1_54 := tailRank_85_42
private theorem hpT_g6_1_54 : buildWUTables 85 42 = (pB_g6_1_54, pT_g6_1_54) := rank_eq_85_42
private abbrev pB_g6_1_55 := baseRank_65_30
private abbrev pT_g6_1_55 := tailRank_65_30
private theorem hpT_g6_1_55 : buildWUTables 65 30 = (pB_g6_1_55, pT_g6_1_55) := rank_eq_65_30
private abbrev pB_g6_1_56 := baseRank_52_24
private abbrev pT_g6_1_56 := tailRank_52_24
private theorem hpT_g6_1_56 : buildWUTables 52 24 = (pB_g6_1_56, pT_g6_1_56) := rank_eq_52_24
private abbrev pB_g6_1_58 := baseRank_85_41
private abbrev pT_g6_1_58 := tailRank_85_41
private theorem hpT_g6_1_58 : buildWUTables 85 41 = (pB_g6_1_58, pT_g6_1_58) := rank_eq_85_41
private def pTbl_g6_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g6_1_0, pT_g6_1_0)
  | 1 => (pB_g6_1_1, pT_g6_1_1)
  | 2 => (pB_g6_1_2, pT_g6_1_2)
  | 4 => (pB_g6_1_4, pT_g6_1_4)
  | 5 => (pB_g6_1_5, pT_g6_1_5)
  | 6 => (pB_g6_1_6, pT_g6_1_6)
  | 13 => (pB_g6_1_13, pT_g6_1_13)
  | 14 => (pB_g6_1_14, pT_g6_1_14)
  | 16 => (pB_g6_1_16, pT_g6_1_16)
  | 17 => (pB_g6_1_17, pT_g6_1_17)
  | 18 => (pB_g6_1_18, pT_g6_1_18)
  | 19 => (pB_g6_1_19, pT_g6_1_19)
  | 20 => (pB_g6_1_20, pT_g6_1_20)
  | 36 => (pB_g6_1_36, pT_g6_1_36)
  | 40 => (pB_g6_1_40, pT_g6_1_40)
  | 51 => (pB_g6_1_51, pT_g6_1_51)
  | 54 => (pB_g6_1_54, pT_g6_1_54)
  | 55 => (pB_g6_1_55, pT_g6_1_55)
  | 56 => (pB_g6_1_56, pT_g6_1_56)
  | 58 => (pB_g6_1_58, pT_g6_1_58)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_1_5_14 : statsWU 269 73 35 = (327834, 49911966, 15559386, 9126843804) := groupStats_269_73_35
private def ivs_g6_1_5 : List AQInterval := [⟨14, 235, 6, 647549, 1040759, 0, 0, 0⟩, ⟨14, 232, 5, 1040760, 1304976, 35924414212, 34746708757, 0⟩, ⟨14, 240, 5, 1304977, 1602224, 887690826, 0, 0⟩, ⟨14, 249, 5, 1602225, 1843786, 0, 0, 0⟩, ⟨14, 231, 3, 1843787, 2336970, 175468383998, 174881705394, 0⟩, ⟨14, 225, 2, 2336971, 6000000, 0, 0, 0⟩]
private def mask_g6_1_5 (i : Nat) : Bool := (i == 14)
private def pSt_g6_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (327834, 49911966, 15559386, 9126843804)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_5 : checkProfileCanon false 5 6 1 ivs_g6_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_5) (mask := mask_g6_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_14.symm)
    (by intro i hi; unfold mask_g6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_5_14.symm)
    (by decide +kernel)

private theorem hst_g6_1_6_1 : statsWU 263 67 35 = (274295, 40546275, 11970210, 7235111345) := groupStats_263_67_35
private theorem hst_g6_1_6_5 : statsWU 278 82 42 = (419832, 66704043, 22364188, 12641350995) := groupStats_278_82_42
private theorem hst_g6_1_6_14 : statsWU 268 73 35 = (326430, 49534290, 15491340, 9025248960) := groupStats_268_73_35
private theorem hst_g6_1_6_16 : statsWU 185 54 26 = (124497, 13145526, 4356684, 1658410704) := groupStats_185_54_26
private theorem hst_g6_1_6_17 : statsWU 233 63 30 = (213435, 28133895, 8734560, 4456562325) := groupStats_233_63_30
private def ivs_g6_1_6 : List AQInterval := [⟨1, 231, 5, 778620, 1308823, 0, 0, 0⟩, ⟨14, 240, 5, 1308824, 1594241, 1041507341, 113595401, 0⟩, ⟨17, 213, 4, 1594242, 1900759, 12031581878, 11289700705, 0⟩, ⟨16, 173, 3, 1900760, 2249263, 8195004911, 7973412097, 0⟩, ⟨5, 232, 2, 2249264, 6000000, 0, 0, 0⟩]
private def mask_g6_1_6 (i : Nat) : Bool := (i == 1) || ((i == 5) || ((i == 14) || ((i == 16) || ((i == 17)))))
private def pSt_g6_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (274295, 40546275, 11970210, 7235111345)
  | 5 => (419832, 66704043, 22364188, 12641350995)
  | 14 => (326430, 49534290, 15491340, 9025248960)
  | 16 => (124497, 13145526, 4356684, 1658410704)
  | 17 => (213435, 28133895, 8734560, 4456562325)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_6 : checkProfileCanon false 6 6 1 ivs_g6_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_6) (mask := mask_g6_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_16.symm | inr hi => subst hi; exact hpT_g6_1_17.symm)
    (by intro i hi; unfold mask_g6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_6_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_6_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_6_16.symm | inr hi => subst hi; exact hst_g6_1_6_17.symm)
    (by decide +kernel)

private theorem hst_g6_1_7_5 : statsWU 277 82 42 = (418068, 66213651, 22268043, 12505022019) := groupStats_277_82_42
private theorem hst_g6_1_7_6 : statsWU 262 71 37 = (303030, 44927916, 13997322, 8001615930) := groupStats_262_71_37
private theorem hst_g6_1_7_14 : statsWU 267 73 35 = (325026, 49158018, 15423294, 8924408064) := groupStats_267_73_35
private theorem hst_g6_1_7_17 : statsWU 232 63 30 = (212381, 27888313, 8690509, 4399341719) := groupStats_232_63_30
private theorem hst_g6_1_7_19 : statsWU 260 78 37 = (354312, 52756445, 17917684, 9357675313) := groupStats_260_78_37
private theorem hst_g6_1_7_40 : statsWU 248 68 33 = (263160, 36980610, 11632505, 6237204630) := groupStats_248_68_33
private def ivs_g6_1_7 : List AQInterval := [⟨6, 233, 5, 909691, 1383641, 17513375426, 16352321771, 0⟩, ⟨14, 242, 5, 1383642, 1648754, 0, 0, 0⟩, ⟨17, 214, 4, 1648755, 1933029, 8445307303, 7954083213, 0⟩, ⟨40, 232, 4, 1933030, 2250400, 7941716827, 7333330512, 0⟩, ⟨19, 220, 2, 2250401, 3525510, 284078422974, 283594544967, 0⟩, ⟨5, 282, 3, 3525511, 6000000, 0, 0, 0⟩]
private def mask_g6_1_7 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 14) || ((i == 17) || ((i == 19) || ((i == 40))))))
private def pSt_g6_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (418068, 66213651, 22268043, 12505022019)
  | 6 => (303030, 44927916, 13997322, 8001615930)
  | 14 => (325026, 49158018, 15423294, 8924408064)
  | 17 => (212381, 27888313, 8690509, 4399341719)
  | 19 => (354312, 52756445, 17917684, 9357675313)
  | 40 => (263160, 36980610, 11632505, 6237204630)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_7 : checkProfileCanon false 7 6 1 ivs_g6_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_7) (mask := mask_g6_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_19.symm | inr hi => subst hi; exact hpT_g6_1_40.symm)
    (by intro i hi; unfold mask_g6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_7_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_7_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_7_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_7_19.symm | inr hi => subst hi; exact hst_g6_1_7_40.symm)
    (by decide +kernel)

private theorem hst_g6_1_8_2 : statsWU 251 64 33 = (239580, 33801834, 9985888, 5756996322) := groupStats_251_64_33
private theorem hst_g6_1_8_5 : statsWU 276 82 42 = (416304, 65725023, 22171898, 12369672063) := groupStats_276_82_42
private theorem hst_g6_1_8_6 : statsWU 261 71 37 = (301698, 44578932, 13934496, 7910182122) := groupStats_261_71_37
private theorem hst_g6_1_8_16 : statsWU 183 54 26 = (122931, 12856599, 4300596, 1605103281) := groupStats_183_54_26
private theorem hst_g6_1_8_18 : statsWU 183 60 29 = (147840, 15668080, 5732890, 1964471120) := groupStats_183_60_29
private def ivs_g6_1_8 : List AQInterval := [⟨6, 237, 5, 1040762, 1489772, 4581106365, 3721359672, 0⟩, ⟨2, 224, 4, 1489773, 1729223, 17471357796, 16671021881, 0⟩, ⟨2, 230, 4, 1729224, 1995261, 0, 0, 0⟩, ⟨16, 174, 3, 1995262, 2292926, 2668348207, 2449722187, 0⟩, ⟨18, 180, 3, 2292927, 2686582, 2343987166, 2085838647, 0⟩, ⟨5, 235, 2, 2686583, 6000000, 0, 0, 0⟩]
private def mask_g6_1_8 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 16) || ((i == 18)))))
private def pSt_g6_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (239580, 33801834, 9985888, 5756996322)
  | 5 => (416304, 65725023, 22171898, 12369672063)
  | 6 => (301698, 44578932, 13934496, 7910182122)
  | 16 => (122931, 12856599, 4300596, 1605103281)
  | 18 => (147840, 15668080, 5732890, 1964471120)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_8 : checkProfileCanon false 8 6 1 ivs_g6_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_8) (mask := mask_g6_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_16.symm | inr hi => subst hi; exact hpT_g6_1_18.symm)
    (by intro i hi; unfold mask_g6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_8_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_8_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_8_16.symm | inr hi => subst hi; exact hst_g6_1_8_18.symm)
    (by decide +kernel)

private theorem hst_g6_1_9_2 : statsWU 250 64 33 = (238491, 33528495, 9939600, 5688388233) := groupStats_250_64_33
private theorem hst_g6_1_9_4 : statsWU 250 68 35 = (265825, 37622200, 11757795, 6394820950) := groupStats_250_68_35
private theorem hst_g6_1_9_5 : statsWU 275 82 42 = (414540, 65238159, 22075753, 12235297599) := groupStats_275_82_42
private theorem hst_g6_1_9_14 : statsWU 265 73 35 = (322218, 48409686, 15287202, 8724976884) := groupStats_265_73_35
private theorem hst_g6_1_9_16 : statsWU 182 54 26 = (122148, 12713310, 4272552, 1578881394) := groupStats_182_54_26
private theorem hst_g6_1_9_18 : statsWU 182 60 29 = (146880, 15492400, 5694665, 1932321680) := groupStats_182_60_29
private def ivs_g6_1_9 : List AQInterval := [⟨14, 242, 5, 1171833, 1577642, 26052732003, 24516334779, 0⟩, ⟨2, 226, 4, 1577643, 1812307, 10687757847, 10138057327, 0⟩, ⟨4, 231, 4, 1812308, 2059271, 5532568358, 4693725767, 0⟩, ⟨16, 175, 3, 2059272, 2346362, 0, 0, 0⟩, ⟨18, 181, 3, 2346363, 2734386, 681215908, 424200498, 0⟩, ⟨5, 237, 2, 2734387, 6000000, 0, 0, 0⟩]
private def mask_g6_1_9 (i : Nat) : Bool := (i == 2) || ((i == 4) || ((i == 5) || ((i == 14) || ((i == 16) || ((i == 18))))))
private def pSt_g6_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (238491, 33528495, 9939600, 5688388233)
  | 4 => (265825, 37622200, 11757795, 6394820950)
  | 5 => (414540, 65238159, 22075753, 12235297599)
  | 14 => (322218, 48409686, 15287202, 8724976884)
  | 16 => (122148, 12713310, 4272552, 1578881394)
  | 18 => (146880, 15492400, 5694665, 1932321680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_9 : checkProfileCanon false 9 6 1 ivs_g6_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_9) (mask := mask_g6_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_16.symm | inr hi => subst hi; exact hpT_g6_1_18.symm)
    (by intro i hi; unfold mask_g6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_9_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_9_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_9_16.symm | inr hi => subst hi; exact hst_g6_1_9_18.symm)
    (by decide +kernel)

private theorem hst_g6_1_10_0 : statsWU 181 65 31 = (167440, 17769360, 7011728, 2213208480) := groupStats_181_65_31
private theorem hst_g6_1_10_2 : statsWU 249 64 33 = (237402, 33256245, 9893312, 5620325733) := groupStats_249_64_33
private theorem hst_g6_1_10_4 : statsWU 249 68 35 = (264600, 37315950, 11702460, 6318258450) := groupStats_249_68_35
private theorem hst_g6_1_10_14 : statsWU 264 73 35 = (320814, 48037626, 15219156, 8626380984) := groupStats_264_73_35
private theorem hst_g6_1_10_16 : statsWU 181 54 26 = (121365, 12570804, 4244508, 1552945302) := groupStats_181_54_26
private theorem hst_g6_1_10_36 : statsWU 295 94 46 = (573447, 97617261, 34950234, 19689850859) := groupStats_295_94_46
private def ivs_g6_1_10 : List AQInterval := [⟨14, 245, 5, 1302904, 1695756, 4145382261, 2825961971, 0⟩, ⟨2, 229, 4, 1695757, 1905474, 10762715331, 10237701648, 0⟩, ⟨4, 233, 4, 1905475, 2138149, 2404132262, 2096193268, 0⟩, ⟨16, 177, 3, 2138150, 2427227, 1689124202, 1469142540, 0⟩, ⟨0, 182, 3, 2427228, 2810453, 7346027610, 7062215252, 0⟩, ⟨36, 239, 1, 2810454, 6000000, 687737217864, 687132649248, 0⟩]
private def mask_g6_1_10 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 4) || ((i == 14) || ((i == 16) || ((i == 36))))))
private def pSt_g6_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (167440, 17769360, 7011728, 2213208480)
  | 2 => (237402, 33256245, 9893312, 5620325733)
  | 4 => (264600, 37315950, 11702460, 6318258450)
  | 14 => (320814, 48037626, 15219156, 8626380984)
  | 16 => (121365, 12570804, 4244508, 1552945302)
  | 36 => (573447, 97617261, 34950234, 19689850859)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_10 : checkProfileCanon false 10 6 1 ivs_g6_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_10) (mask := mask_g6_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_16.symm | inr hi => subst hi; exact hpT_g6_1_36.symm)
    (by intro i hi; unfold mask_g6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_10_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_10_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_10_16.symm | inr hi => subst hi; exact hst_g6_1_10_36.symm)
    (by decide +kernel)

private theorem hst_g6_1_11_2 : statsWU 248 64 33 = (236313, 32985084, 9847024, 5552806644) := groupStats_248_64_33
private theorem hst_g6_1_11_4 : statsWU 248 68 35 = (263375, 37010925, 11647125, 6242307225) := groupStats_248_68_35
private theorem hst_g6_1_11_5 : statsWU 273 82 42 = (411012, 64269723, 21883463, 11969461035) := groupStats_273_82_42
private theorem hst_g6_1_11_14 : statsWU 263 73 35 = (319410, 47666970, 15151110, 8528527800) := groupStats_263_73_35
private theorem hst_g6_1_11_16 : statsWU 180 54 26 = (120582, 12429081, 4216464, 1527293439) := groupStats_180_54_26
private theorem hst_g6_1_11_18 : statsWU 180 60 29 = (144960, 15143920, 5618215, 1869072080) := groupStats_180_60_29
private theorem hst_g6_1_11_20 : statsWU 212 77 37 = (271871, 33849108, 13496422, 4939441134) := groupStats_212_77_37
private def ivs_g6_1_11 : List AQInterval := [⟨14, 249, 5, 1433975, 1757821, 0, 0, 0⟩, ⟨2, 230, 4, 1757822, 1936630, 5274539782, 4848290549, 0⟩, ⟨4, 234, 4, 1936631, 2162814, 1790416128, 1172955797, 0⟩, ⟨16, 177, 3, 2162815, 2411059, 616601309, 397837813, 0⟩, ⟨18, 182, 3, 2411060, 2762418, 252403221, 1398, 0⟩, ⟨20, 212, 3, 2762419, 3290076, 58347004424, 57634966025, 0⟩, ⟨5, 240, 2, 3290077, 6000000, 0, 0, 0⟩]
private def mask_g6_1_11 (i : Nat) : Bool := (i == 2) || ((i == 4) || ((i == 5) || ((i == 14) || ((i == 16) || ((i == 18) || ((i == 20)))))))
private def pSt_g6_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (236313, 32985084, 9847024, 5552806644)
  | 4 => (263375, 37010925, 11647125, 6242307225)
  | 5 => (411012, 64269723, 21883463, 11969461035)
  | 14 => (319410, 47666970, 15151110, 8528527800)
  | 16 => (120582, 12429081, 4216464, 1527293439)
  | 18 => (144960, 15143920, 5618215, 1869072080)
  | 20 => (271871, 33849108, 13496422, 4939441134)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_11 : checkProfileCanon false 11 6 1 ivs_g6_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_11) (mask := mask_g6_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_16.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_18.symm | inr hi => subst hi; exact hpT_g6_1_20.symm)
    (by intro i hi; unfold mask_g6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_11_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_11_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_11_16.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_11_18.symm | inr hi => subst hi; exact hst_g6_1_11_20.symm)
    (by decide +kernel)

private theorem hst_g6_1_12_0 : statsWU 179 65 31 = (165200, 17365040, 6915120, 2140228160) := groupStats_179_65_31
private theorem hst_g6_1_12_4 : statsWU 247 68 35 = (262150, 36707125, 11591790, 6166964825) := groupStats_247_68_35
private theorem hst_g6_1_12_5 : statsWU 272 82 42 = (409248, 63788151, 21787318, 11837991879) := groupStats_272_82_42
private theorem hst_g6_1_12_6 : statsWU 257 71 37 = (296370, 43196316, 13683192, 7551386610) := groupStats_257_71_37
private theorem hst_g6_1_12_18 : statsWU 179 60 29 = (144000, 14971120, 5579990, 1837968080) := groupStats_179_60_29
private theorem hst_g6_1_12_40 : statsWU 243 68 33 = (257040, 35475090, 11356170, 5866834470) := groupStats_243_68_33
private def ivs_g6_1_12 : List AQInterval := [⟨5, 257, 5, 1565046, 1827645, 24981107844, 22276141167, 0⟩, ⟨4, 231, 4, 1827646, 2001025, 16810839400, 15947084762, 0⟩, ⟨40, 232, 4, 2001026, 2188587, 6058471364, 5454183315, 0⟩, ⟨6, 247, 4, 2188588, 2406096, 3167124398, 2472983676, 0⟩, ⟨18, 181, 3, 2406097, 2691551, 0, 0, 0⟩, ⟨0, 188, 3, 2691552, 3132423, 0, 0, 0⟩, ⟨0, 155, 1, 3132424, 6000000, 93474919321, 93414134353, 0⟩]
private def mask_g6_1_12 (i : Nat) : Bool := (i == 0) || ((i == 4) || ((i == 5) || ((i == 6) || ((i == 18) || ((i == 40))))))
private def pSt_g6_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (165200, 17365040, 6915120, 2140228160)
  | 4 => (262150, 36707125, 11591790, 6166964825)
  | 5 => (409248, 63788151, 21787318, 11837991879)
  | 6 => (296370, 43196316, 13683192, 7551386610)
  | 18 => (144000, 14971120, 5579990, 1837968080)
  | 40 => (257040, 35475090, 11356170, 5866834470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_12 : checkProfileCanon false 12 6 1 ivs_g6_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_12) (mask := mask_g6_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_18.symm | inr hi => subst hi; exact hpT_g6_1_40.symm)
    (by intro i hi; unfold mask_g6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_12_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_12_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_12_18.symm | inr hi => subst hi; exact hst_g6_1_12_40.symm)
    (by decide +kernel)

private theorem hst_g6_1_13_0 : statsWU 178 65 31 = (164080, 17164560, 6866816, 2104342240) := groupStats_178_65_31
private theorem hst_g6_1_13_4 : statsWU 246 68 35 = (260925, 36404550, 11536455, 6092228800) := groupStats_246_68_35
private theorem hst_g6_1_13_5 : statsWU 271 82 42 = (407484, 63308343, 21691173, 11707484103) := groupStats_271_82_42
private theorem hst_g6_1_13_13 : statsWU 204 74 35 = (241920, 28977720, 11532000, 4069038840) := groupStats_204_74_35
private theorem hst_g6_1_13_36 : statsWU 292 94 46 = (566538, 95586015, 34518492, 19092659929) := groupStats_292_94_46
private theorem hst_g6_1_13_51 : statsWU 287 87 42 = (483621, 79591753, 27302162, 15587629989) := groupStats_287_87_42
private def ivs_g6_1_13 : List AQInterval := [⟨5, 262, 5, 1696117, 1974204, 7808811305, 6602278021, 0⟩, ⟨4, 234, 4, 1974205, 2130228, 3377074321, 2892704275, 0⟩, ⟨51, 281, 5, 2130229, 2313861, 0, 0, 0⟩, ⟨36, 290, 5, 2313862, 2528449, 215810487, 0, 0⟩, ⟨0, 183, 3, 2528450, 2843120, 910017, 0, 0⟩, ⟨13, 209, 3, 2843121, 3346468, 34305527015, 33767051748, 0⟩, ⟨36, 239, 1, 3346469, 6000000, 611386322841, 610853777191, 0⟩]
private def mask_g6_1_13 (i : Nat) : Bool := (i == 0) || ((i == 4) || ((i == 5) || ((i == 13) || ((i == 36) || ((i == 51))))))
private def pSt_g6_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (164080, 17164560, 6866816, 2104342240)
  | 4 => (260925, 36404550, 11536455, 6092228800)
  | 5 => (407484, 63308343, 21691173, 11707484103)
  | 13 => (241920, 28977720, 11532000, 4069038840)
  | 36 => (566538, 95586015, 34518492, 19092659929)
  | 51 => (483621, 79591753, 27302162, 15587629989)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_13 : checkProfileCanon false 13 6 1 ivs_g6_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_13) (mask := mask_g6_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_36.symm | inr hi => subst hi; exact hpT_g6_1_51.symm)
    (by intro i hi; unfold mask_g6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_13_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_13_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_13_36.symm | inr hi => subst hi; exact hst_g6_1_13_51.symm)
    (by decide +kernel)

private theorem hst_g6_1_14_0 : statsWU 177 65 31 = (162960, 16965200, 6818512, 2068856160) := groupStats_177_65_31
private theorem hst_g6_1_14_5 : statsWU 270 82 42 = (405720, 62830299, 21595028, 11577934179) := groupStats_270_82_42
private theorem hst_g6_1_14_13 : statsWU 203 74 35 = (240480, 28683960, 11461290, 4009111800) := groupStats_203_74_35
private theorem hst_g6_1_14_36 : statsWU 291 94 46 = (564235, 94913539, 34374578, 18896296937) := groupStats_291_94_46
private theorem hst_g6_1_14_51 : statsWU 286 87 42 = (481643, 79024067, 27187825, 15424704107) := groupStats_286_87_42
private def ivs_g6_1_14 : List AQInterval := [⟨5, 264, 5, 1827188, 2015081, 0, 0, 0⟩, ⟨51, 278, 5, 2015082, 2186240, 26933521765, 25498901575, 0⟩, ⟨51, 283, 5, 2186241, 2368481, 0, 0, 0⟩, ⟨36, 292, 5, 2368482, 2585913, 5673199120, 4000940252, 0⟩, ⟨0, 185, 3, 2585914, 2904957, 9695400767, 9425371714, 0⟩, ⟨13, 210, 3, 2904958, 3425057, 23858777568, 23273319926, 0⟩, ⟨0, 158, 1, 3425058, 6000000, 110343162468, 110248643886, 0⟩]
private def mask_g6_1_14 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 36) || ((i == 51)))))
private def pSt_g6_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (162960, 16965200, 6818512, 2068856160)
  | 5 => (405720, 62830299, 21595028, 11577934179)
  | 13 => (240480, 28683960, 11461290, 4009111800)
  | 36 => (564235, 94913539, 34374578, 18896296937)
  | 51 => (481643, 79024067, 27187825, 15424704107)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_14 : checkProfileCanon false 14 6 1 ivs_g6_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_14) (mask := mask_g6_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_36.symm | inr hi => subst hi; exact hpT_g6_1_51.symm)
    (by intro i hi; unfold mask_g6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_14_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_14_36.symm | inr hi => subst hi; exact hst_g6_1_14_51.symm)
    (by decide +kernel)

private theorem hst_g6_1_15_0 : statsWU 176 65 31 = (161840, 16766960, 6770208, 2033767680) := groupStats_176_65_31
private theorem hst_g6_1_15_5 : statsWU 269 82 42 = (403956, 62354019, 21498883, 11449338579) := groupStats_269_82_42
private theorem hst_g6_1_15_19 : statsWU 252 78 37 = (341544, 49481453, 17256636, 8517572833) := groupStats_252_78_37
private theorem hst_g6_1_15_20 : statsWU 208 77 37 = (265639, 32537272, 13177754, 4663291866) := groupStats_208_77_37
private theorem hst_g6_1_15_36 : statsWU 290 94 46 = (561932, 94243366, 34230664, 18701276594) := groupStats_290_94_46
private theorem hst_g6_1_15_51 : statsWU 285 87 42 = (479665, 78458359, 27073488, 15262911619) := groupStats_285_87_42
private def ivs_g6_1_15 : List AQInterval := [⟨51, 277, 5, 1958259, 2144489, 27712570317, 25606168692, 0⟩, ⟨51, 282, 5, 2144490, 2331755, 0, 0, 0⟩, ⟨36, 290, 5, 2331756, 2515474, 0, 0, 0⟩, ⟨19, 253, 4, 2515475, 2769106, 18412418942, 17592764673, 0⟩, ⟨0, 189, 3, 2769107, 3131829, 1378338521, 1108355516, 0⟩, ⟨20, 219, 3, 3131830, 3754312, 12065838687, 11506884354, 0⟩, ⟨5, 246, 2, 3754313, 6000000, 0, 0, 0⟩]
private def mask_g6_1_15 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 19) || ((i == 20) || ((i == 36) || ((i == 51))))))
private def pSt_g6_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (161840, 16766960, 6770208, 2033767680)
  | 5 => (403956, 62354019, 21498883, 11449338579)
  | 19 => (341544, 49481453, 17256636, 8517572833)
  | 20 => (265639, 32537272, 13177754, 4663291866)
  | 36 => (561932, 94243366, 34230664, 18701276594)
  | 51 => (479665, 78458359, 27073488, 15262911619)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_15 : checkProfileCanon false 15 6 1 ivs_g6_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_15) (mask := mask_g6_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_36.symm | inr hi => subst hi; exact hpT_g6_1_51.symm)
    (by intro i hi; unfold mask_g6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_15_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_15_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_15_36.symm | inr hi => subst hi; exact hst_g6_1_15_51.symm)
    (by decide +kernel)

private theorem hst_g6_1_16_0 : statsWU 175 65 31 = (160720, 16569840, 6721904, 1999074560) := groupStats_175_65_31
private theorem hst_g6_1_16_5 : statsWU 268 82 42 = (402192, 61879503, 21402738, 11321693775) := groupStats_268_82_42
private theorem hst_g6_1_16_19 : statsWU 251 78 37 = (339948, 49079261, 17174005, 8416220449) := groupStats_251_78_37
private theorem hst_g6_1_16_20 : statsWU 207 77 37 = (264081, 32213208, 13098087, 4595886554) := groupStats_207_77_37
private theorem hst_g6_1_16_36 : statsWU 289 94 46 = (559629, 93575496, 34086750, 18507594294) := groupStats_289_94_46
private theorem hst_g6_1_16_51 : statsWU 284 87 42 = (477687, 77894629, 26959151, 15102248569) := groupStats_284_87_42
private def ivs_g6_1_16 : List AQInterval := [⟨51, 283, 5, 2089330, 2334295, 10277876884, 7467845042, 0⟩, ⟨36, 291, 5, 2334296, 2539458, 10774896903, 9116955821, 0⟩, ⟨19, 253, 4, 2539459, 2760511, 12874059212, 12054652658, 0⟩, ⟨0, 188, 3, 2760512, 3075428, 0, 0, 0⟩, ⟨20, 217, 3, 3075429, 3636575, 10896743484, 10438274407, 0⟩, ⟨20, 206, 2, 3636576, 4788653, 101550145598, 101227254701, 0⟩, ⟨5, 301, 3, 4788654, 6000000, 0, 0, 0⟩]
private def mask_g6_1_16 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 19) || ((i == 20) || ((i == 36) || ((i == 51))))))
private def pSt_g6_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (160720, 16569840, 6721904, 1999074560)
  | 5 => (402192, 61879503, 21402738, 11321693775)
  | 19 => (339948, 49079261, 17174005, 8416220449)
  | 20 => (264081, 32213208, 13098087, 4595886554)
  | 36 => (559629, 93575496, 34086750, 18507594294)
  | 51 => (477687, 77894629, 26959151, 15102248569)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_16 : checkProfileCanon false 16 6 1 ivs_g6_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_16) (mask := mask_g6_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_36.symm | inr hi => subst hi; exact hpT_g6_1_51.symm)
    (by intro i hi; unfold mask_g6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_16_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_16_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_16_36.symm | inr hi => subst hi; exact hst_g6_1_16_51.symm)
    (by decide +kernel)

private theorem hst_g6_1_17_0 : statsWU 174 65 31 = (159600, 16373840, 6673600, 1964774560) := groupStats_174_65_31
private theorem hst_g6_1_17_13 : statsWU 200 74 35 = (236160, 27811320, 11249160, 3832835640) := groupStats_200_74_35
private theorem hst_g6_1_17_20 : statsWU 206 77 37 = (262523, 31890702, 13018420, 4529127812) := groupStats_206_77_37
private theorem hst_g6_1_17_36 : statsWU 288 94 46 = (557326, 92909929, 33942836, 18315245431) := groupStats_288_94_46
private theorem hst_g6_1_17_54 : statsWU 257 85 42 = (407726, 60758742, 22440066, 10696104144) := groupStats_257_85_42
private def ivs_g6_1_17 : List AQInterval := [⟨36, 290, 5, 2220401, 2448429, 46243604502, 43686456557, 0⟩, ⟨36, 295, 5, 2448430, 2646024, 10288560536, 8530914125, 0⟩, ⟨54, 261, 4, 2646025, 2865117, 39662541714, 37224368667, 0⟩, ⟨13, 208, 3, 2865118, 3251356, 30828166785, 30284273266, 0⟩, ⟨20, 221, 3, 3251357, 3872821, 0, 0, 0⟩, ⟨0, 159, 1, 3872822, 6000000, 103201527249, 103104849414, 0⟩]
private def mask_g6_1_17 (i : Nat) : Bool := (i == 0) || ((i == 13) || ((i == 20) || ((i == 36) || ((i == 54)))))
private def pSt_g6_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (159600, 16373840, 6673600, 1964774560)
  | 13 => (236160, 27811320, 11249160, 3832835640)
  | 20 => (262523, 31890702, 13018420, 4529127812)
  | 36 => (557326, 92909929, 33942836, 18315245431)
  | 54 => (407726, 60758742, 22440066, 10696104144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_17 : checkProfileCanon false 17 6 1 ivs_g6_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_17) (mask := mask_g6_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_36.symm | inr hi => subst hi; exact hpT_g6_1_54.symm)
    (by intro i hi; unfold mask_g6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_17_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_17_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_17_36.symm | inr hi => subst hi; exact hst_g6_1_17_54.symm)
    (by decide +kernel)

private theorem hst_g6_1_18_0 : statsWU 173 65 31 = (158480, 16178960, 6625296, 1930865440) := groupStats_173_65_31
private theorem hst_g6_1_18_5 : statsWU 266 82 42 = (398664, 60935763, 21210448, 11069242443) := groupStats_266_82_42
private theorem hst_g6_1_18_19 : statsWU 249 78 37 = (336756, 48279665, 17008743, 8215920853) := groupStats_249_78_37
private theorem hst_g6_1_18_20 : statsWU 205 77 37 = (260965, 31569754, 12938753, 4463012524) := groupStats_205_77_37
private theorem hst_g6_1_18_36 : statsWU 287 94 46 = (555023, 92246665, 33798922, 18124225399) := groupStats_287_94_46
private theorem hst_g6_1_18_54 : statsWU 256 85 42 = (405834, 60272498, 22333168, 10571139436) := groupStats_256_85_42
private def ivs_g6_1_18 : List AQInterval := [⟨36, 296, 5, 2351472, 2646628, 18131106499, 16457333848, 0⟩, ⟨19, 255, 4, 2646629, 2834539, 0, 0, 0⟩, ⟨54, 266, 4, 2834540, 3125564, 1067852878, 93472409, 0⟩, ⟨20, 218, 3, 3125565, 3671110, 12014596094, 11555734604, 0⟩, ⟨0, 183, 2, 3671111, 4586904, 22572500820, 22298796793, 0⟩, ⟨5, 250, 2, 4586905, 6000000, 0, 0, 0⟩]
private def mask_g6_1_18 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 19) || ((i == 20) || ((i == 36) || ((i == 54))))))
private def pSt_g6_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (158480, 16178960, 6625296, 1930865440)
  | 5 => (398664, 60935763, 21210448, 11069242443)
  | 19 => (336756, 48279665, 17008743, 8215920853)
  | 20 => (260965, 31569754, 12938753, 4463012524)
  | 36 => (555023, 92246665, 33798922, 18124225399)
  | 54 => (405834, 60272498, 22333168, 10571139436)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_18 : checkProfileCanon false 18 6 1 ivs_g6_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_18) (mask := mask_g6_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_36.symm | inr hi => subst hi; exact hpT_g6_1_54.symm)
    (by intro i hi; unfold mask_g6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_18_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_18_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_18_36.symm | inr hi => subst hi; exact hst_g6_1_18_54.symm)
    (by decide +kernel)

private theorem hst_g6_1_19_0 : statsWU 172 65 31 = (157360, 15985200, 6576992, 1897344960) := groupStats_172_65_31
private theorem hst_g6_1_19_5 : statsWU 265 82 42 = (396900, 60466539, 21114303, 10944428859) := groupStats_265_82_42
private theorem hst_g6_1_19_13 : statsWU 198 74 35 = (233280, 27236760, 11107740, 3718210200) := groupStats_198_74_35
private theorem hst_g6_1_19_20 : statsWU 204 77 37 = (259407, 31250364, 12859086, 4397537574) := groupStats_204_77_37
private theorem hst_g6_1_19_36 : statsWU 286 94 46 = (552720, 91585704, 33655008, 17934529592) := groupStats_286_94_46
private theorem hst_g6_1_19_54 : statsWU 255 85 42 = (403942, 59788146, 22226270, 10447145324) := groupStats_255_85_42
private def ivs_g6_1_19 : List AQInterval := [⟨36, 299, 5, 2482543, 2713390, 0, 0, 0⟩, ⟨54, 262, 4, 2713391, 2921483, 17510043734, 16529819789, 0⟩, ⟨13, 208, 3, 2921484, 3254327, 18699304460, 18110378401, 0⟩, ⟨20, 221, 3, 3254328, 3847971, 3652402370, 3189667218, 0⟩, ⟨0, 186, 2, 3847972, 4851901, 14998393336, 14779082839, 0⟩, ⟨5, 252, 2, 4851902, 6000000, 0, 0, 0⟩]
private def mask_g6_1_19 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 20) || ((i == 36) || ((i == 54))))))
private def pSt_g6_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (157360, 15985200, 6576992, 1897344960)
  | 5 => (396900, 60466539, 21114303, 10944428859)
  | 13 => (233280, 27236760, 11107740, 3718210200)
  | 20 => (259407, 31250364, 12859086, 4397537574)
  | 36 => (552720, 91585704, 33655008, 17934529592)
  | 54 => (403942, 59788146, 22226270, 10447145324)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_19 : checkProfileCanon false 19 6 1 ivs_g6_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_19) (mask := mask_g6_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_36.symm | inr hi => subst hi; exact hpT_g6_1_54.symm)
    (by intro i hi; unfold mask_g6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_19_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_19_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_19_36.symm | inr hi => subst hi; exact hst_g6_1_19_54.symm)
    (by decide +kernel)

private theorem hst_g6_1_20_0 : statsWU 171 65 31 = (156240, 15792560, 6528688, 1864210880) := groupStats_171_65_31
private theorem hst_g6_1_20_5 : statsWU 264 82 42 = (395136, 59999079, 21018158, 10820551959) := groupStats_264_82_42
private theorem hst_g6_1_20_13 : statsWU 197 74 35 = (231840, 26951640, 11037030, 3661756440) := groupStats_197_74_35
private theorem hst_g6_1_20_36 : statsWU 285 94 46 = (550417, 90927046, 33511094, 17746153404) := groupStats_285_94_46
private theorem hst_g6_1_20_54 : statsWU 254 85 42 = (402050, 59305686, 22119372, 10324118024) := groupStats_254_85_42
private def ivs_g6_1_20 : List AQInterval := [⟨36, 299, 5, 2613614, 2674286, 0, 0, 0⟩, ⟨54, 260, 4, 2674287, 2804954, 22813885128, 21863981437, 0⟩, ⟨54, 265, 4, 2804955, 3063896, 4588281764, 2653218950, 0⟩, ⟨13, 212, 3, 3063897, 3502736, 11536682617, 10977496708, 0⟩, ⟨0, 179, 2, 3502737, 4148523, 34275329760, 33962996429, 0⟩, ⟨0, 191, 2, 4148524, 5252592, 5580934002, 5353098432, 0⟩, ⟨5, 253, 2, 5252593, 6000000, 0, 0, 0⟩]
private def mask_g6_1_20 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 36) || ((i == 54)))))
private def pSt_g6_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (156240, 15792560, 6528688, 1864210880)
  | 5 => (395136, 59999079, 21018158, 10820551959)
  | 13 => (231840, 26951640, 11037030, 3661756440)
  | 36 => (550417, 90927046, 33511094, 17746153404)
  | 54 => (402050, 59305686, 22119372, 10324118024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_20 : checkProfileCanon false 20 6 1 ivs_g6_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_20) (mask := mask_g6_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_36.symm | inr hi => subst hi; exact hpT_g6_1_54.symm)
    (by intro i hi; unfold mask_g6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_20_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_20_36.symm | inr hi => subst hi; exact hst_g6_1_20_54.symm)
    (by decide +kernel)

private theorem hst_g6_1_21_0 : statsWU 170 65 31 = (155120, 15601040, 6480384, 1831460960) := groupStats_170_65_31
private theorem hst_g6_1_21_5 : statsWU 263 82 42 = (393372, 59533383, 20922013, 10697608215) := groupStats_263_82_42
private theorem hst_g6_1_21_13 : statsWU 196 74 35 = (230400, 26667960, 10966320, 3605871480) := groupStats_196_74_35
private theorem hst_g6_1_21_20 : statsWU 202 77 37 = (256291, 30616258, 12699752, 4268496224) := groupStats_202_77_37
private theorem hst_g6_1_21_54 : statsWU 253 85 42 = (400158, 58825118, 22012474, 10202053752) := groupStats_253_85_42
private def ivs_g6_1_21 : List AQInterval := [⟨54, 266, 4, 2744685, 3034809, 32045528964, 30588297151, 0⟩, ⟨13, 211, 3, 3034810, 3423021, 14693696418, 14283692127, 0⟩, ⟨20, 225, 3, 3423022, 4014310, 5801754188, 5344213658, 0⟩, ⟨0, 188, 2, 4014311, 5053454, 3300787452, 3107987877, 0⟩, ⟨5, 255, 2, 5053455, 6000000, 0, 0, 0⟩]
private def mask_g6_1_21 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 20) || ((i == 54)))))
private def pSt_g6_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (155120, 15601040, 6480384, 1831460960)
  | 5 => (393372, 59533383, 20922013, 10697608215)
  | 13 => (230400, 26667960, 10966320, 3605871480)
  | 20 => (256291, 30616258, 12699752, 4268496224)
  | 54 => (400158, 58825118, 22012474, 10202053752)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_21 : checkProfileCanon false 21 6 1 ivs_g6_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_21) (mask := mask_g6_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_20.symm | inr hi => subst hi; exact hpT_g6_1_54.symm)
    (by intro i hi; unfold mask_g6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_21_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_21_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_21_20.symm | inr hi => subst hi; exact hst_g6_1_21_54.symm)
    (by decide +kernel)

private theorem hst_g6_1_22_0 : statsWU 169 65 31 = (154000, 15410640, 6432080, 1799092960) := groupStats_169_65_31
private theorem hst_g6_1_22_5 : statsWU 262 82 42 = (391608, 59069451, 20825868, 10575594099) := groupStats_262_82_42
private theorem hst_g6_1_22_20 : statsWU 201 77 37 = (254733, 30301542, 12620085, 4204923592) := groupStats_201_77_37
private theorem hst_g6_1_22_54 : statsWU 252 85 42 = (398266, 58346442, 21905576, 10080948724) := groupStats_252_85_42
private theorem hst_g6_1_22_55 : statsWU 188 65 30 = (174654, 19150746, 7310110, 2472677304) := groupStats_188_65_30
private def ivs_g6_1_22 : List AQInterval := [⟨54, 270, 4, 2875756, 3221896, 7465208264, 6475526238, 0⟩, ⟨20, 220, 3, 3221897, 3733884, 12124300512, 11667970850, 0⟩, ⟨0, 183, 2, 3733885, 4571328, 18263545424, 18043485153, 0⟩, ⟨55, 208, 2, 4571329, 5345225, 14359352195, 14086798354, 0⟩, ⟨5, 257, 2, 5345226, 6000000, 0, 0, 0⟩]
private def mask_g6_1_22 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20) || ((i == 54) || ((i == 55)))))
private def pSt_g6_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (154000, 15410640, 6432080, 1799092960)
  | 5 => (391608, 59069451, 20825868, 10575594099)
  | 20 => (254733, 30301542, 12620085, 4204923592)
  | 54 => (398266, 58346442, 21905576, 10080948724)
  | 55 => (174654, 19150746, 7310110, 2472677304)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_22 : checkProfileCanon false 22 6 1 ivs_g6_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_22) (mask := mask_g6_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_54.symm | inr hi => subst hi; exact hpT_g6_1_55.symm)
    (by intro i hi; unfold mask_g6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_22_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_22_54.symm | inr hi => subst hi; exact hst_g6_1_22_55.symm)
    (by decide +kernel)

private theorem hst_g6_1_23_0 : statsWU 168 65 31 = (152880, 15221360, 6383776, 1767104640) := groupStats_168_65_31
private theorem hst_g6_1_23_5 : statsWU 261 82 42 = (389844, 58607283, 20729723, 10454506083) := groupStats_261_82_42
private theorem hst_g6_1_23_20 : statsWU 200 77 37 = (253175, 29988384, 12540418, 4141978834) := groupStats_200_77_37
private theorem hst_g6_1_23_55 : statsWU 187 65 30 = (173538, 18940938, 7262060, 2433233400) := groupStats_187_65_30
private theorem hst_g6_1_23_58 : statsWU 251 85 41 = (395955, 57808170, 21763273, 9950243310) := groupStats_251_85_41
private def ivs_g6_1_23 : List AQInterval := [⟨58, 274, 4, 3006827, 3337767, 1477475001, 479440400, 0⟩, ⟨20, 223, 3, 3337768, 3903681, 3618130898, 3156673721, 0⟩, ⟨0, 186, 2, 3903682, 4836638, 11287994393, 11067451533, 0⟩, ⟨55, 212, 2, 4836639, 5679444, 3379680968, 3156453689, 0⟩, ⟨5, 258, 2, 5679445, 6000000, 0, 0, 0⟩]
private def mask_g6_1_23 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20) || ((i == 55) || ((i == 58)))))
private def pSt_g6_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (152880, 15221360, 6383776, 1767104640)
  | 5 => (389844, 58607283, 20729723, 10454506083)
  | 20 => (253175, 29988384, 12540418, 4141978834)
  | 55 => (173538, 18940938, 7262060, 2433233400)
  | 58 => (395955, 57808170, 21763273, 9950243310)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_23 : checkProfileCanon false 23 6 1 ivs_g6_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_23) (mask := mask_g6_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_55.symm | inr hi => subst hi; exact hpT_g6_1_58.symm)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_23_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_23_55.symm | inr hi => subst hi; exact hst_g6_1_23_58.symm)
    (by decide +kernel)

private theorem hst_g6_1_24_0 : statsWU 167 65 31 = (151760, 15033200, 6335472, 1735493760) := groupStats_167_65_31
private theorem hst_g6_1_24_5 : statsWU 260 82 42 = (388080, 58146879, 20633578, 10334340639) := groupStats_260_82_42
private theorem hst_g6_1_24_13 : statsWU 193 74 35 = (226080, 25825560, 10754190, 3441600600) := groupStats_193_74_35
private def ivs_g6_1_24 : List AQInterval := [⟨13, 215, 3, 3137898, 3613719, 7763526680, 7075909956, 0⟩, ⟨0, 180, 2, 3613720, 4219608, 28545922611, 28148551968, 0⟩, ⟨0, 191, 2, 4219609, 5256923, 0, 0, 0⟩, ⟨5, 262, 2, 5256924, 6000000, 70396415257, 69920535806, 0⟩]
private def mask_g6_1_24 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13)))
private def pSt_g6_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (151760, 15033200, 6335472, 1735493760)
  | 5 => (388080, 58146879, 20633578, 10334340639)
  | 13 => (226080, 25825560, 10754190, 3441600600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_24 : checkProfileCanon false 24 6 1 ivs_g6_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_24) (mask := mask_g6_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => subst hi; exact hpT_g6_1_13.symm)
    (by intro i hi; unfold mask_g6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_24_5.symm | inr hi => subst hi; exact hst_g6_1_24_13.symm)
    (by decide +kernel)

private theorem hst_g6_1_25_5 : statsWU 259 82 42 = (386316, 57688239, 20537433, 10215094239) := groupStats_259_82_42
private theorem hst_g6_1_25_36 : statsWU 280 94 46 = (538902, 87668301, 32791524, 16823905539) := groupStats_280_94_46
private theorem hst_g6_1_25_55 : statsWU 185 65 30 = (171306, 18524670, 7165960, 2355598860) := groupStats_185_65_30
private def ivs_g6_1_25 : List AQInterval := [⟨36, 301, 4, 3268969, 3638655, 49858924820, 47940109006, 0⟩, ⟨36, 309, 4, 3638656, 4006095, 0, 0, 0⟩, ⟨5, 275, 3, 4006096, 4240565, 55344017629, 53886525123, 0⟩, ⟨55, 202, 2, 4240566, 4772169, 31235218394, 30905970642, 0⟩, ⟨55, 211, 2, 4772170, 5578606, 7495711145, 7219738561, 0⟩, ⟨5, 262, 2, 5578607, 6000000, 0, 0, 0⟩]
private def mask_g6_1_25 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g6_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (386316, 57688239, 20537433, 10215094239)
  | 36 => (538902, 87668301, 32791524, 16823905539)
  | 55 => (171306, 18524670, 7165960, 2355598860)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_25 : checkProfileCanon false 25 6 1 ivs_g6_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_25) (mask := mask_g6_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_36.symm | inr hi => subst hi; exact hpT_g6_1_55.symm)
    (by intro i hi; unfold mask_g6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_25_36.symm | inr hi => subst hi; exact hst_g6_1_25_55.symm)
    (by decide +kernel)

private theorem hst_g6_1_26_5 : statsWU 258 82 42 = (384552, 57231363, 20441288, 10096763355) := groupStats_258_82_42
private theorem hst_g6_1_26_36 : statsWU 279 94 46 = (536599, 87023461, 32647610, 16643350339) := groupStats_279_94_46
private theorem hst_g6_1_26_55 : statsWU 184 65 30 = (170190, 18318210, 7117910, 2317403760) := groupStats_184_65_30
private def ivs_g6_1_26 : List AQInterval := [⟨36, 306, 4, 3400040, 3844014, 30245774521, 28900735640, 0⟩, ⟨36, 313, 4, 3844015, 4107749, 0, 0, 0⟩, ⟨5, 277, 3, 4107750, 4406060, 33148929897, 32207540078, 0⟩, ⟨55, 205, 2, 4406061, 5059450, 22720358340, 22395670342, 0⟩, ⟨55, 215, 2, 5059451, 5870091, 0, 0, 0⟩, ⟨5, 264, 2, 5870092, 6000000, 0, 0, 0⟩]
private def mask_g6_1_26 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g6_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (384552, 57231363, 20441288, 10096763355)
  | 36 => (536599, 87023461, 32647610, 16643350339)
  | 55 => (170190, 18318210, 7117910, 2317403760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_26 : checkProfileCanon false 26 6 1 ivs_g6_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_26) (mask := mask_g6_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_36.symm | inr hi => subst hi; exact hpT_g6_1_55.symm)
    (by intro i hi; unfold mask_g6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_26_36.symm | inr hi => subst hi; exact hst_g6_1_26_55.symm)
    (by decide +kernel)

private theorem hst_g6_1_27_36 : statsWU 278 94 46 = (534296, 86380924, 32503696, 16464082516) := groupStats_278_94_46
private theorem hst_g6_1_27_55 : statsWU 183 65 30 = (169074, 18112866, 7069860, 2279620464) := groupStats_183_65_30
private theorem hst_g6_1_27_56 : statsWU 153 52 24 = (92800, 8261375, 3105150, 867790925) := groupStats_153_52_24
private def ivs_g6_1_27 : List AQInterval := [⟨36, 309, 4, 3531111, 3991672, 0, 0, 0⟩, ⟨56, 177, 2, 3991673, 4181727, 0, 0, 0⟩, ⟨55, 200, 2, 4181728, 4537861, 36166842210, 35629935811, 0⟩, ⟨55, 207, 2, 4537862, 5254399, 14789863018, 14523462750, 0⟩, ⟨36, 317, 3, 5254400, 6000000, 0, 0, 0⟩]
private def mask_g6_1_27 (i : Nat) : Bool := (i == 36) || ((i == 55) || ((i == 56)))
private def pSt_g6_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (534296, 86380924, 32503696, 16464082516)
  | 55 => (169074, 18112866, 7069860, 2279620464)
  | 56 => (92800, 8261375, 3105150, 867790925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_27 : checkProfileCanon false 27 6 1 ivs_g6_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_27) (mask := mask_g6_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_55.symm | inr hi => subst hi; exact hpT_g6_1_56.symm)
    (by intro i hi; unfold mask_g6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_27_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_27_55.symm | inr hi => subst hi; exact hst_g6_1_27_56.symm)
    (by decide +kernel)

private theorem hst_g6_1_28_5 : statsWU 256 82 42 = (381024, 56322903, 20248998, 9862834023) := groupStats_256_82_42
private theorem hst_g6_1_28_36 : statsWU 277 94 46 = (531993, 85740690, 32359782, 16286097464) := groupStats_277_94_46
private theorem hst_g6_1_28_55 : statsWU 182 65 30 = (167958, 17908638, 7021810, 2242246740) := groupStats_182_65_30
private def ivs_g6_1_28 : List AQInterval := [⟨36, 313, 4, 3662182, 4082665, 0, 0, 0⟩, ⟨5, 275, 3, 4082666, 4239495, 36346444758, 33275982464, 0⟩, ⟨55, 201, 2, 4239496, 4687493, 28257081471, 27932253439, 0⟩, ⟨55, 209, 2, 4687494, 5459307, 4314644327, 4092254913, 0⟩, ⟨36, 317, 3, 5459308, 6000000, 0, 0, 0⟩]
private def mask_g6_1_28 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g6_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (381024, 56322903, 20248998, 9862834023)
  | 36 => (531993, 85740690, 32359782, 16286097464)
  | 55 => (167958, 17908638, 7021810, 2242246740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_28 : checkProfileCanon false 28 6 1 ivs_g6_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_28) (mask := mask_g6_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_36.symm | inr hi => subst hi; exact hpT_g6_1_55.symm)
    (by intro i hi; unfold mask_g6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_28_36.symm | inr hi => subst hi; exact hst_g6_1_28_55.symm)
    (by decide +kernel)

private theorem hst_g6_1_29_0 : statsWU 162 65 31 = (146160, 14109200, 6093952, 1583022560) := groupStats_162_65_31
private def ivs_g6_1_29 : List AQInterval := [⟨0, 184, 2, 3793253, 4473775, 27641381544, 27305604529, 0⟩, ⟨0, 195, 2, 4473776, 5451893, 0, 0, 0⟩, ⟨0, 163, 1, 5451894, 6000000, 50963256200, 50863424521, 0⟩]
private def mask_g6_1_29 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (146160, 14109200, 6093952, 1583022560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_29 : checkProfileCanon false 29 6 1 ivs_g6_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_29) (mask := mask_g6_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_29_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_30_0 : statsWU 161 65 31 = (145040, 13927760, 6045648, 1553629280) := groupStats_161_65_31
private def ivs_g6_1_30 : List AQInterval := [⟨0, 187, 2, 3924324, 4765235, 18080411439, 17775781328, 0⟩, ⟨0, 199, 2, 4765236, 5656128, 0, 0, 0⟩, ⟨0, 163, 1, 5656129, 6000000, 39903709665, 39812004002, 0⟩]
private def mask_g6_1_30 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (145040, 13927760, 6045648, 1553629280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_30 : checkProfileCanon false 30 6 1 ivs_g6_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_30) (mask := mask_g6_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_30_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_31_0 : statsWU 160 65 31 = (143920, 13747440, 5997344, 1524597760) := groupStats_160_65_31
private def ivs_g6_1_31 : List AQInterval := [⟨0, 190, 2, 4055395, 5007029, 12025663747, 11786684418, 0⟩, ⟨0, 202, 2, 5007030, 5770726, 0, 0, 0⟩, ⟨0, 163, 1, 5770727, 6000000, 36928964115, 36840386496, 0⟩]
private def mask_g6_1_31 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (143920, 13747440, 5997344, 1524597760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_31 : checkProfileCanon false 31 6 1 ivs_g6_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_31) (mask := mask_g6_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_31_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_32_0 : statsWU 159 65 31 = (142800, 13568240, 5949040, 1495925760) := groupStats_159_65_31
private def ivs_g6_1_32 : List AQInterval := [⟨0, 193, 2, 4186466, 5213554, 8073922599, 7841167331, 0⟩, ⟨0, 204, 2, 5213555, 5815793, 0, 0, 0⟩, ⟨0, 163, 1, 5815794, 6000000, 40291643300, 40174167263, 0⟩]
private def mask_g6_1_32 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (142800, 13568240, 5949040, 1495925760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_32 : checkProfileCanon false 32 6 1 ivs_g6_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_32) (mask := mask_g6_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_32_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_33_0 : statsWU 158 65 31 = (141680, 13390160, 5900736, 1467611040) := groupStats_158_65_31
private def ivs_g6_1_33 : List AQInterval := [⟨0, 195, 2, 4317537, 5390224, 0, 0, 0⟩, ⟨0, 205, 2, 5390225, 5800787, 0, 0, 0⟩, ⟨0, 164, 1, 5800788, 6000000, 36241919949, 36128659247, 0⟩]
private def mask_g6_1_33 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (141680, 13390160, 5900736, 1467611040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_33 : checkProfileCanon false 33 6 1 ivs_g6_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_33) (mask := mask_g6_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_33_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_34_0 : statsWU 157 65 31 = (140560, 13213200, 5852432, 1439651360) := groupStats_157_65_31
private def ivs_g6_1_34 : List AQInterval := [⟨0, 198, 2, 4448608, 5526837, 0, 0, 0⟩, ⟨0, 205, 2, 5526838, 5747409, 0, 0, 0⟩, ⟨0, 164, 1, 5747410, 6000000, 44376091633, 44224076052, 0⟩]
private def mask_g6_1_34 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (140560, 13213200, 5852432, 1439651360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_34 : checkProfileCanon false 34 6 1 ivs_g6_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_34) (mask := mask_g6_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_34_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_35_0 : statsWU 156 65 31 = (139440, 13037360, 5804128, 1412044480) := groupStats_156_65_31
private def ivs_g6_1_35 : List AQInterval := [⟨0, 200, 2, 4579679, 5587510, 0, 0, 0⟩, ⟨0, 166, 1, 5587511, 6000000, 59207167729, 58831815281, 0⟩]
private def mask_g6_1_35 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (139440, 13037360, 5804128, 1412044480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_35 : checkProfileCanon false 35 6 1 ivs_g6_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_35) (mask := mask_g6_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_35_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_36_0 : statsWU 155 65 31 = (138320, 12862640, 5755824, 1384788160) := groupStats_155_65_31
private def ivs_g6_1_36 : List AQInterval := [⟨0, 202, 2, 4710750, 5609225, 0, 0, 0⟩, ⟨0, 166, 1, 5609226, 6000000, 58697331959, 58274327075, 0⟩]
private def mask_g6_1_36 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (138320, 12862640, 5755824, 1384788160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_36 : checkProfileCanon false 36 6 1 ivs_g6_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_36) (mask := mask_g6_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_36_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_37_55 : statsWU 173 65 30 = (157914, 16120806, 6589360, 1923945684) := groupStats_173_65_30
private def ivs_g6_1_37 : List AQInterval := [⟨55, 213, 2, 4841821, 5675160, 2790675188, 2567351552, 0⟩, ⟨55, 220, 2, 5675161, 6000000, 0, 0, 0⟩]
private def mask_g6_1_37 (i : Nat) : Bool := (i == 55)
private def pSt_g6_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (157914, 16120806, 6589360, 1923945684)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_37 : checkProfileCanon false 37 6 1 ivs_g6_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_37) (mask := mask_g6_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_55.symm)
    (by intro i hi; unfold mask_g6_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_37_55.symm)
    (by decide +kernel)

private theorem hst_g6_1_38_55 : statsWU 172 65 30 = (156798, 15927738, 6541310, 1890544920) := groupStats_172_65_30
private def ivs_g6_1_38 : List AQInterval := [⟨55, 216, 2, 4972892, 5795433, 4883418861, 4664284915, 0⟩, ⟨55, 220, 2, 5795434, 6000000, 0, 0, 0⟩]
private def mask_g6_1_38 (i : Nat) : Bool := (i == 55)
private def pSt_g6_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (156798, 15927738, 6541310, 1890544920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_38 : checkProfileCanon false 38 6 1 ivs_g6_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_38) (mask := mask_g6_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_55.symm)
    (by intro i hi; unfold mask_g6_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_38_55.symm)
    (by decide +kernel)

private theorem hst_g6_1_39_55 : statsWU 171 65 30 = (155682, 15735786, 6493260, 1857529176) := groupStats_171_65_30
private def ivs_g6_1_39 : List AQInterval := [⟨55, 218, 2, 5103963, 5924558, 0, 0, 0⟩, ⟨55, 221, 2, 5924559, 6000000, 0, 0, 0⟩]
private def mask_g6_1_39 (i : Nat) : Bool := (i == 55)
private def pSt_g6_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (155682, 15735786, 6493260, 1857529176)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_39 : checkProfileCanon false 39 6 1 ivs_g6_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_39) (mask := mask_g6_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_55.symm)
    (by intro i hi; unfold mask_g6_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_39_55.symm)
    (by decide +kernel)

private theorem hst_g6_1_40_36 : statsWU 265 94 46 = (504357, 78237516, 30632814, 14248656394) := groupStats_265_94_46
private def ivs_g6_1_40 : List AQInterval := [⟨36, 319, 3, 5235034, 6000000, 0, 0, 0⟩]
private def mask_g6_1_40 (i : Nat) : Bool := (i == 36)
private def pSt_g6_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (504357, 78237516, 30632814, 14248656394)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_40 : checkProfileCanon false 40 6 1 ivs_g6_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_40) (mask := mask_g6_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_36.symm)
    (by intro i hi; unfold mask_g6_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_40_36.symm)
    (by decide +kernel)

private theorem hst_g6_1_41_36 : statsWU 264 94 46 = (502054, 77627221, 30488900, 14086928219) := groupStats_264_94_46
private def ivs_g6_1_41 : List AQInterval := [⟨36, 319, 3, 5366105, 6000000, 0, 0, 0⟩]
private def mask_g6_1_41 (i : Nat) : Bool := (i == 36)
private def pSt_g6_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (502054, 77627221, 30488900, 14086928219)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_41 : checkProfileCanon false 41 6 1 ivs_g6_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_41) (mask := mask_g6_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_36.symm)
    (by intro i hi; unfold mask_g6_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_41_36.symm)
    (by decide +kernel)

theorem groupLo_6_1_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 6 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g6_1_5, hpr_g6_1_5⟩
  | 6 => exact ⟨ivs_g6_1_6, hpr_g6_1_6⟩
  | 7 => exact ⟨ivs_g6_1_7, hpr_g6_1_7⟩
  | 8 => exact ⟨ivs_g6_1_8, hpr_g6_1_8⟩
  | 9 => exact ⟨ivs_g6_1_9, hpr_g6_1_9⟩
  | 10 => exact ⟨ivs_g6_1_10, hpr_g6_1_10⟩
  | 11 => exact ⟨ivs_g6_1_11, hpr_g6_1_11⟩
  | 12 => exact ⟨ivs_g6_1_12, hpr_g6_1_12⟩
  | 13 => exact ⟨ivs_g6_1_13, hpr_g6_1_13⟩
  | 14 => exact ⟨ivs_g6_1_14, hpr_g6_1_14⟩
  | 15 => exact ⟨ivs_g6_1_15, hpr_g6_1_15⟩
  | 16 => exact ⟨ivs_g6_1_16, hpr_g6_1_16⟩
  | 17 => exact ⟨ivs_g6_1_17, hpr_g6_1_17⟩
  | 18 => exact ⟨ivs_g6_1_18, hpr_g6_1_18⟩
  | 19 => exact ⟨ivs_g6_1_19, hpr_g6_1_19⟩
  | 20 => exact ⟨ivs_g6_1_20, hpr_g6_1_20⟩
  | 21 => exact ⟨ivs_g6_1_21, hpr_g6_1_21⟩
  | 22 => exact ⟨ivs_g6_1_22, hpr_g6_1_22⟩
  | 23 => exact ⟨ivs_g6_1_23, hpr_g6_1_23⟩
  | 24 => exact ⟨ivs_g6_1_24, hpr_g6_1_24⟩
  | 25 => exact ⟨ivs_g6_1_25, hpr_g6_1_25⟩
  | 26 => exact ⟨ivs_g6_1_26, hpr_g6_1_26⟩
  | 27 => exact ⟨ivs_g6_1_27, hpr_g6_1_27⟩
  | 28 => exact ⟨ivs_g6_1_28, hpr_g6_1_28⟩
  | 29 => exact ⟨ivs_g6_1_29, hpr_g6_1_29⟩
  | 30 => exact ⟨ivs_g6_1_30, hpr_g6_1_30⟩
  | 31 => exact ⟨ivs_g6_1_31, hpr_g6_1_31⟩
  | 32 => exact ⟨ivs_g6_1_32, hpr_g6_1_32⟩
  | 33 => exact ⟨ivs_g6_1_33, hpr_g6_1_33⟩
  | 34 => exact ⟨ivs_g6_1_34, hpr_g6_1_34⟩
  | 35 => exact ⟨ivs_g6_1_35, hpr_g6_1_35⟩
  | 36 => exact ⟨ivs_g6_1_36, hpr_g6_1_36⟩
  | 37 => exact ⟨ivs_g6_1_37, hpr_g6_1_37⟩
  | 38 => exact ⟨ivs_g6_1_38, hpr_g6_1_38⟩
  | 39 => exact ⟨ivs_g6_1_39, hpr_g6_1_39⟩
  | 40 => exact ⟨ivs_g6_1_40, hpr_g6_1_40⟩
  | 41 => exact ⟨ivs_g6_1_41, hpr_g6_1_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
