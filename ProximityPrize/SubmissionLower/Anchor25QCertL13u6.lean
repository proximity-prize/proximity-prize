import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup48
import ProximityPrize.SubmissionLower.AnchorRankGroup5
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

private abbrev pB_g13_6_0 := baseRank_58_26
private abbrev pT_g13_6_0 := tailRank_58_26
private theorem hpT_g13_6_0 : buildWUTables 58 26 = (pB_g13_6_0, pT_g13_6_0) := rank_eq_58_26
private abbrev pB_g13_6_1 := baseRank_60_30
private abbrev pT_g13_6_1 := tailRank_60_30
private theorem hpT_g13_6_1 : buildWUTables 60 30 = (pB_g13_6_1, pT_g13_6_1) := rank_eq_60_30
private abbrev pB_g13_6_3 := baseRank_42_19
private abbrev pT_g13_6_3 := tailRank_42_19
private theorem hpT_g13_6_3 : buildWUTables 42 19 = (pB_g13_6_3, pT_g13_6_3) := rank_eq_42_19
private abbrev pB_g13_6_5 := baseRank_75_37
private abbrev pT_g13_6_5 := tailRank_75_37
private theorem hpT_g13_6_5 : buildWUTables 75 37 = (pB_g13_6_5, pT_g13_6_5) := rank_eq_75_37
private abbrev pB_g13_6_6 := baseRank_64_32
private abbrev pT_g13_6_6 := tailRank_64_32
private theorem hpT_g13_6_6 : buildWUTables 64 32 = (pB_g13_6_6, pT_g13_6_6) := rank_eq_64_32
private abbrev pB_g13_6_14 := baseRank_66_30
private abbrev pT_g13_6_14 := tailRank_66_30
private theorem hpT_g13_6_14 : buildWUTables 66 30 = (pB_g13_6_14, pT_g13_6_14) := rank_eq_66_30
private abbrev pB_g13_6_16 := baseRank_47_21
private abbrev pT_g13_6_16 := tailRank_47_21
private theorem hpT_g13_6_16 : buildWUTables 47 21 = (pB_g13_6_16, pT_g13_6_16) := rank_eq_47_21
private abbrev pB_g13_6_18 := baseRank_53_24
private abbrev pT_g13_6_18 := tailRank_53_24
private theorem hpT_g13_6_18 : buildWUTables 53 24 = (pB_g13_6_18, pT_g13_6_18) := rank_eq_53_24
private abbrev pB_g13_6_19 := baseRank_71_32
private abbrev pT_g13_6_19 := tailRank_71_32
private theorem hpT_g13_6_19 : buildWUTables 71 32 = (pB_g13_6_19, pT_g13_6_19) := rank_eq_71_32
private abbrev pB_g13_6_36 := baseRank_87_41
private abbrev pT_g13_6_36 := tailRank_87_41
private theorem hpT_g13_6_36 : buildWUTables 87 41 = (pB_g13_6_36, pT_g13_6_36) := rank_eq_87_41
private abbrev pB_g13_6_51 := baseRank_80_37
private abbrev pT_g13_6_51 := tailRank_80_37
private theorem hpT_g13_6_51 : buildWUTables 80 37 = (pB_g13_6_51, pT_g13_6_51) := rank_eq_80_37
private abbrev pB_g13_6_55 := baseRank_58_25
private abbrev pT_g13_6_55 := tailRank_58_25
private theorem hpT_g13_6_55 : buildWUTables 58 25 = (pB_g13_6_55, pT_g13_6_55) := rank_eq_58_25
private def pTbl_g13_6 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g13_6_0, pT_g13_6_0)
  | 1 => (pB_g13_6_1, pT_g13_6_1)
  | 3 => (pB_g13_6_3, pT_g13_6_3)
  | 5 => (pB_g13_6_5, pT_g13_6_5)
  | 6 => (pB_g13_6_6, pT_g13_6_6)
  | 14 => (pB_g13_6_14, pT_g13_6_14)
  | 16 => (pB_g13_6_16, pT_g13_6_16)
  | 18 => (pB_g13_6_18, pT_g13_6_18)
  | 19 => (pB_g13_6_19, pT_g13_6_19)
  | 36 => (pB_g13_6_36, pT_g13_6_36)
  | 51 => (pB_g13_6_51, pT_g13_6_51)
  | 55 => (pB_g13_6_55, pT_g13_6_55)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g13_6_7_14 : statsWU 267 66 30 = (269545, 40320491, 11550042, 7297976755) := groupStats_267_66_30
private def ivs_g13_6_7 : List AQInterval := [⟨14, 218, 2, 891484, 1972051, 72772768248, 71824997139, 0⟩, ⟨14, 229, 2, 1972052, 3090391, 14177752628, 13762482572, 0⟩, ⟨14, 241, 2, 3090392, 3673045, 0, 0, 0⟩, ⟨14, 211, 1, 3673046, 6000000, 0, 0, 0⟩]
private def mask_g13_6_7 (i : Nat) : Bool := (i == 14)
private def pSt_g13_6_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (269545, 40320491, 11550042, 7297976755)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_7 : checkProfileCanon false 7 13 6 ivs_g13_6_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_7) (mask := mask_g13_6_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_7_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_8_14 : statsWU 266 66 30 = (268398, 40014242, 11499946, 7216208272) := groupStats_266_66_30
private def ivs_g13_6_8 : List AQInterval := [⟨14, 220, 2, 1022555, 2191801, 61433884245, 60696067575, 0⟩, ⟨14, 231, 2, 2191802, 3277530, 0, 0, 0⟩, ⟨14, 241, 2, 3277531, 3660015, 0, 0, 0⟩, ⟨14, 215, 1, 3660016, 6000000, 115436359800, 115272682890, 0⟩]
private def mask_g13_6_8 (i : Nat) : Bool := (i == 14)
private def pSt_g13_6_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (268398, 40014242, 11499946, 7216208272)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_8 : checkProfileCanon false 8 13 6 ivs_g13_6_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_8) (mask := mask_g13_6_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_8_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_9_14 : statsWU 265 66 30 = (267251, 39709140, 11449850, 7135051140) := groupStats_265_66_30
private def ivs_g13_6_9 : List AQInterval := [⟨14, 223, 2, 1153626, 2397023, 56630720289, 55974955590, 0⟩, ⟨14, 234, 2, 2397024, 3426781, 0, 0, 0⟩, ⟨14, 241, 2, 3426782, 3646527, 0, 0, 0⟩, ⟨14, 221, 1, 3646528, 6000000, 165662509417, 165444957830, 0⟩]
private def mask_g13_6_9 (i : Nat) : Bool := (i == 14)
private def pSt_g13_6_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (267251, 39709140, 11449850, 7135051140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_9 : checkProfileCanon false 9 13 6 ivs_g13_6_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_9) (mask := mask_g13_6_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_9_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_10_1 : statsWU 259 60 30 = (221030, 31861955, 8651790, 5584981235) := groupStats_259_60_30
private theorem hst_g13_6_10_3 : statsWU 181 42 19 = (77280, 7785800, 2103950, 954459400) := groupStats_181_42_19
private theorem hst_g13_6_10_5 : statsWU 274 75 37 = (351975, 54637141, 17174157, 10179128609) := groupStats_274_75_37
private theorem hst_g13_6_10_19 : statsWU 257 71 32 = (293700, 42805840, 13498540, 7483263700) := groupStats_257_71_32
private def ivs_g13_6_10 : List AQInterval := [⟨1, 225, 2, 1284697, 2738075, 0, 0, 0⟩, ⟨19, 231, 2, 2738076, 3673438, 2740777838, 2331317104, 0⟩, ⟨3, 163, 1, 3673439, 4898946, 2202454300, 2140778082, 0⟩, ⟨5, 215, 1, 4898947, 6000000, 0, 0, 0⟩]
private def mask_g13_6_10 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 5) || ((i == 19))))
private def pSt_g13_6_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (221030, 31861955, 8651790, 5584981235)
  | 3 => (77280, 7785800, 2103950, 954459400)
  | 5 => (351975, 54637141, 17174157, 10179128609)
  | 19 => (293700, 42805840, 13498540, 7483263700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_10 : checkProfileCanon false 10 13 6 ivs_g13_6_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_10) (mask := mask_g13_6_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_5.symm | inr hi => subst hi; exact hpT_g13_6_19.symm)
    (by intro i hi; unfold mask_g13_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_10_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_10_5.symm | inr hi => subst hi; exact hst_g13_6_10_19.symm)
    (by decide +kernel)

private theorem hst_g13_6_11_3 : statsWU 180 42 19 = (76800, 7698920, 2090640, 938734120) := groupStats_180_42_19
private theorem hst_g13_6_11_5 : statsWU 273 75 37 = (350493, 54231073, 17100304, 10067865977) := groupStats_273_75_37
private theorem hst_g13_6_11_6 : statsWU 258 64 32 = (247203, 35745699, 10309904, 6252712389) := groupStats_258_64_32
private theorem hst_g13_6_11_19 : statsWU 256 71 32 = (292380, 42466600, 13436544, 7396079020) := groupStats_256_71_32
private def ivs_g13_6_11 : List AQInterval := [⟨6, 224, 2, 1415768, 2820524, 19483757685, 19025131249, 0⟩, ⟨19, 232, 2, 2820525, 3735440, 0, 0, 0⟩, ⟨3, 163, 1, 3735441, 4906818, 1000585185, 938375251, 0⟩, ⟨5, 217, 1, 4906819, 6000000, 0, 0, 0⟩]
private def mask_g13_6_11 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 6) || ((i == 19))))
private def pSt_g13_6_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (76800, 7698920, 2090640, 938734120)
  | 5 => (350493, 54231073, 17100304, 10067865977)
  | 6 => (247203, 35745699, 10309904, 6252712389)
  | 19 => (292380, 42466600, 13436544, 7396079020)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_11 : checkProfileCanon false 11 13 6 ivs_g13_6_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_11) (mask := mask_g13_6_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_6.symm | inr hi => subst hi; exact hpT_g13_6_19.symm)
    (by intro i hi; unfold mask_g13_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_11_6.symm | inr hi => subst hi; exact hst_g13_6_11_19.symm)
    (by decide +kernel)

private theorem hst_g13_6_12_3 : statsWU 179 42 19 = (76320, 7612520, 2077330, 923182120) := groupStats_179_42_19
private theorem hst_g13_6_12_5 : statsWU 272 75 37 = (349011, 53826487, 17026451, 9957413999) := groupStats_272_75_37
private theorem hst_g13_6_12_6 : statsWU 257 64 32 = (246114, 35464737, 10263616, 6180224193) := groupStats_257_64_32
private theorem hst_g13_6_12_19 : statsWU 255 71 32 = (291060, 42128680, 13374548, 7309571500) := groupStats_255_71_32
private def ivs_g13_6_12 : List AQInterval := [⟨6, 226, 2, 1546839, 2937390, 15166121567, 14750014120, 0⟩, ⟨19, 234, 2, 2937391, 3805264, 5598663874, 5187400423, 0⟩, ⟨3, 164, 1, 3805265, 4929649, 2496970345, 2427379112, 0⟩, ⟨5, 220, 1, 4929650, 6000000, 0, 0, 0⟩]
private def mask_g13_6_12 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 6) || ((i == 19))))
private def pSt_g13_6_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (76320, 7612520, 2077330, 923182120)
  | 5 => (349011, 53826487, 17026451, 9957413999)
  | 6 => (246114, 35464737, 10263616, 6180224193)
  | 19 => (291060, 42128680, 13374548, 7309571500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_12 : checkProfileCanon false 12 13 6 ivs_g13_6_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_12) (mask := mask_g13_6_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_6.symm | inr hi => subst hi; exact hpT_g13_6_19.symm)
    (by intro i hi; unfold mask_g13_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_12_6.symm | inr hi => subst hi; exact hst_g13_6_12_19.symm)
    (by decide +kernel)

private theorem hst_g13_6_13_3 : statsWU 178 42 19 = (75840, 7526600, 2064020, 907802440) := groupStats_178_42_19
private theorem hst_g13_6_13_5 : statsWU 271 75 37 = (347529, 53423383, 16952598, 9847769711) := groupStats_271_75_37
private theorem hst_g13_6_13_6 : statsWU 256 64 32 = (245025, 35184864, 10217328, 6108296832) := groupStats_256_64_32
private def ivs_g13_6_13 : List AQInterval := [⟨6, 227, 2, 1677910, 3048353, 6561135756, 6181220847, 0⟩, ⟨5, 246, 2, 3048354, 3890303, 16985795528, 16450640163, 0⟩, ⟨3, 164, 1, 3890304, 4995332, 0, 0, 0⟩, ⟨5, 222, 1, 4995333, 6000000, 0, 0, 0⟩]
private def mask_g13_6_13 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 6)))
private def pSt_g13_6_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (75840, 7526600, 2064020, 907802440)
  | 5 => (347529, 53423383, 16952598, 9847769711)
  | 6 => (245025, 35184864, 10217328, 6108296832)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_13 : checkProfileCanon false 13 13 6 ivs_g13_6_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_13) (mask := mask_g13_6_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_5.symm | inr hi => subst hi; exact hpT_g13_6_6.symm)
    (by intro i hi; unfold mask_g13_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_13_5.symm | inr hi => subst hi; exact hst_g13_6_13_6.symm)
    (by decide +kernel)

private theorem hst_g13_6_14_3 : statsWU 177 42 19 = (75360, 7441160, 2050710, 892594120) := groupStats_177_42_19
private theorem hst_g13_6_14_5 : statsWU 270 75 37 = (346047, 53021761, 16878745, 9738930149) := groupStats_270_75_37
private theorem hst_g13_6_14_6 : statsWU 255 64 32 = (243936, 34906080, 10171040, 6036928128) := groupStats_255_64_32
private def ivs_g13_6_14 : List AQInterval := [⟨6, 229, 2, 1808981, 3154662, 2740067484, 2392158764, 0⟩, ⟨5, 248, 2, 3154663, 4001772, 19419994974, 18868565777, 0⟩, ⟨3, 165, 1, 4001773, 5056403, 0, 0, 0⟩, ⟨5, 224, 1, 5056404, 6000000, 0, 0, 0⟩]
private def mask_g13_6_14 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 6)))
private def pSt_g13_6_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (75360, 7441160, 2050710, 892594120)
  | 5 => (346047, 53021761, 16878745, 9738930149)
  | 6 => (243936, 34906080, 10171040, 6036928128)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_14 : checkProfileCanon false 14 13 6 ivs_g13_6_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_14) (mask := mask_g13_6_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_5.symm | inr hi => subst hi; exact hpT_g13_6_6.symm)
    (by intro i hi; unfold mask_g13_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_14_5.symm | inr hi => subst hi; exact hst_g13_6_14_6.symm)
    (by decide +kernel)

private theorem hst_g13_6_15_5 : statsWU 269 75 37 = (344565, 52621621, 16804892, 9630892349) := groupStats_269_75_37
private theorem hst_g13_6_15_14 : statsWU 259 66 30 = (260369, 37902615, 11149274, 6660818255) := groupStats_259_66_30
private theorem hst_g13_6_15_16 : statsWU 176 47 21 = (91179, 9065133, 2768293, 1084882293) := groupStats_176_47_21
private def ivs_g13_6_15 : List AQInterval := [⟨14, 233, 2, 1940052, 3253537, 9661827897, 9253341623, 0⟩, ⟨5, 249, 2, 3253538, 4098104, 10375261931, 9804212664, 0⟩, ⟨16, 164, 1, 4098105, 5164570, 8026853495, 7919326176, 0⟩, ⟨5, 226, 1, 5164571, 6000000, 0, 0, 0⟩]
private def mask_g13_6_15 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 16)))
private def pSt_g13_6_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (344565, 52621621, 16804892, 9630892349)
  | 14 => (260369, 37902615, 11149274, 6660818255)
  | 16 => (91179, 9065133, 2768293, 1084882293)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_15 : checkProfileCanon false 15 13 6 ivs_g13_6_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_15) (mask := mask_g13_6_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_14.symm | inr hi => subst hi; exact hpT_g13_6_16.symm)
    (by intro i hi; unfold mask_g13_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_15_14.symm | inr hi => subst hi; exact hst_g13_6_15_16.symm)
    (by decide +kernel)

private theorem hst_g13_6_16_5 : statsWU 268 75 37 = (343083, 52222963, 16731039, 9523653347) := groupStats_268_75_37
private theorem hst_g13_6_16_14 : statsWU 258 66 30 = (259222, 37605542, 11099178, 6583876348) := groupStats_258_66_30
private theorem hst_g13_6_16_16 : statsWU 175 47 21 = (90585, 8960589, 2749868, 1066482549) := groupStats_175_47_21
private def ivs_g13_6_16 : List AQInterval := [⟨14, 235, 2, 2071123, 3360400, 5579747718, 5210131640, 0⟩, ⟨5, 250, 2, 3360401, 4195067, 75639781, 0, 0⟩, ⟨16, 165, 1, 4195068, 5278454, 7359003160, 7266070125, 0⟩, ⟨5, 229, 1, 5278455, 6000000, 0, 0, 0⟩]
private def mask_g13_6_16 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 16)))
private def pSt_g13_6_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (343083, 52222963, 16731039, 9523653347)
  | 14 => (259222, 37605542, 11099178, 6583876348)
  | 16 => (90585, 8960589, 2749868, 1066482549)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_16 : checkProfileCanon false 16 13 6 ivs_g13_6_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_16) (mask := mask_g13_6_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_14.symm | inr hi => subst hi; exact hpT_g13_6_16.symm)
    (by intro i hi; unfold mask_g13_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_16_14.symm | inr hi => subst hi; exact hst_g13_6_16_16.symm)
    (by decide +kernel)

private theorem hst_g13_6_17_3 : statsWU 174 42 19 = (73920, 7187720, 2010780, 847987720) := groupStats_174_42_19
private theorem hst_g13_6_17_5 : statsWU 267 75 37 = (341601, 51825787, 16657186, 9417210179) := groupStats_267_75_37
private theorem hst_g13_6_17_14 : statsWU 257 66 30 = (258075, 37309616, 11049082, 6507527440) := groupStats_257_66_30
private theorem hst_g13_6_17_16 : statsWU 174 47 21 = (89991, 8856639, 2731443, 1048291299) := groupStats_174_47_21
private def ivs_g13_6_17 : List AQInterval := [⟨14, 237, 2, 2202194, 3449948, 2202822584, 1795212697, 0⟩, ⟨3, 160, 1, 3449949, 4251159, 7956289414, 7859821294, 0⟩, ⟨16, 165, 1, 4251160, 5315908, 5352081411, 5257342192, 0⟩, ⟨5, 232, 1, 5315909, 6000000, 135747563912, 135513897053, 0⟩]
private def mask_g13_6_17 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 14) || ((i == 16))))
private def pSt_g13_6_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (73920, 7187720, 2010780, 847987720)
  | 5 => (341601, 51825787, 16657186, 9417210179)
  | 14 => (258075, 37309616, 11049082, 6507527440)
  | 16 => (89991, 8856639, 2731443, 1048291299)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_17 : checkProfileCanon false 17 13 6 ivs_g13_6_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_17) (mask := mask_g13_6_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_14.symm | inr hi => subst hi; exact hpT_g13_6_16.symm)
    (by intro i hi; unfold mask_g13_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_17_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_17_14.symm | inr hi => subst hi; exact hst_g13_6_17_16.symm)
    (by decide +kernel)

private theorem hst_g13_6_18_5 : statsWU 266 75 37 = (340119, 51430093, 16583333, 9311559881) := groupStats_266_75_37
private theorem hst_g13_6_18_14 : statsWU 256 66 30 = (256928, 37014837, 10998986, 6431769237) := groupStats_256_66_30
private theorem hst_g13_6_18_16 : statsWU 173 47 21 = (89397, 8753283, 2713018, 1030307355) := groupStats_173_47_21
private def ivs_g13_6_18 : List AQInterval := [⟨14, 239, 2, 2333265, 3499298, 0, 0, 0⟩, ⟨5, 252, 2, 3499299, 4300331, 0, 0, 0⟩, ⟨16, 165, 1, 4300332, 5333251, 3930841695, 3849128394, 0⟩, ⟨5, 235, 1, 5333252, 6000000, 185033004273, 184752095965, 0⟩]
private def mask_g13_6_18 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 16)))
private def pSt_g13_6_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340119, 51430093, 16583333, 9311559881)
  | 14 => (256928, 37014837, 10998986, 6431769237)
  | 16 => (89397, 8753283, 2713018, 1030307355)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_18 : checkProfileCanon false 18 13 6 ivs_g13_6_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_18) (mask := mask_g13_6_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_14.symm | inr hi => subst hi; exact hpT_g13_6_16.symm)
    (by intro i hi; unfold mask_g13_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_18_14.symm | inr hi => subst hi; exact hst_g13_6_18_16.symm)
    (by decide +kernel)

private theorem hst_g13_6_19_5 : statsWU 265 75 37 = (338637, 51035881, 16509480, 9206699489) := groupStats_265_75_37
private theorem hst_g13_6_19_36 : statsWU 286 87 41 = (480669, 78863603, 27104553, 15393454993) := groupStats_286_87_41
private theorem hst_g13_6_19_51 : statsWU 281 80 37 = (404624, 64706818, 20988198, 12379290286) := groupStats_281_80_37
private def ivs_g13_6_19 : List AQInterval := [⟨5, 239, 2, 2464336, 2955922, 81947026970, 77593101062, 0⟩, ⟨5, 245, 2, 2955923, 3709558, 32739707107, 31943602298, 0⟩, ⟨51, 265, 2, 3709559, 4517958, 22901405905, 22249585573, 0⟩, ⟨36, 278, 2, 4517959, 5396175, 7044321262, 6380380259, 0⟩, ⟨36, 289, 2, 5396176, 6000000, 0, 0, 0⟩]
private def mask_g13_6_19 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_6_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (338637, 51035881, 16509480, 9206699489)
  | 36 => (480669, 78863603, 27104553, 15393454993)
  | 51 => (404624, 64706818, 20988198, 12379290286)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_19 : checkProfileCanon false 19 13 6 ivs_g13_6_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_19) (mask := mask_g13_6_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_36.symm | inr hi => subst hi; exact hpT_g13_6_51.symm)
    (by intro i hi; unfold mask_g13_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_19_36.symm | inr hi => subst hi; exact hst_g13_6_19_51.symm)
    (by decide +kernel)

private theorem hst_g13_6_20_5 : statsWU 264 75 37 = (337155, 50643151, 16435627, 9102626039) := groupStats_264_75_37
private theorem hst_g13_6_20_36 : statsWU 285 87 41 = (478695, 78299039, 26990558, 15231989689) := groupStats_285_87_41
private theorem hst_g13_6_20_51 : statsWU 280 80 37 = (402952, 64236986, 20899525, 12247267494) := groupStats_280_80_37
private def ivs_g13_6_20 : List AQInterval := [⟨5, 243, 2, 2595407, 3365751, 64518108878, 63522897796, 0⟩, ⟨5, 250, 2, 3365752, 4151290, 4347016771, 3861355186, 0⟩, ⟨51, 271, 2, 4151291, 4967035, 0, 0, 0⟩, ⟨36, 285, 2, 4967036, 5824805, 0, 0, 0⟩, ⟨5, 235, 1, 5824806, 6000000, 128049708863, 127806381733, 0⟩]
private def mask_g13_6_20 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_6_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (337155, 50643151, 16435627, 9102626039)
  | 36 => (478695, 78299039, 26990558, 15231989689)
  | 51 => (402952, 64236986, 20899525, 12247267494)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_20 : checkProfileCanon false 20 13 6 ivs_g13_6_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_20) (mask := mask_g13_6_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_36.symm | inr hi => subst hi; exact hpT_g13_6_51.symm)
    (by intro i hi; unfold mask_g13_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_20_36.symm | inr hi => subst hi; exact hst_g13_6_20_51.symm)
    (by decide +kernel)

private theorem hst_g13_6_21_5 : statsWU 263 75 37 = (335673, 50251903, 16361774, 8999336567) := groupStats_263_75_37
private theorem hst_g13_6_21_36 : statsWU 284 87 41 = (476721, 77736449, 26876563, 15071651539) := groupStats_284_87_41
private def ivs_g13_6_21 : List AQInterval := [⟨5, 245, 2, 2726478, 3582948, 50288752442, 49455254688, 0⟩, ⟨5, 253, 2, 3582949, 4333820, 0, 0, 0⟩, ⟨36, 275, 2, 4333821, 5129054, 21827079782, 21090262338, 0⟩, ⟨36, 287, 2, 5129055, 5910741, 0, 0, 0⟩, ⟨5, 237, 1, 5910742, 6000000, 144753497657, 144486870094, 0⟩]
private def mask_g13_6_21 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g13_6_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (335673, 50251903, 16361774, 8999336567)
  | 36 => (476721, 77736449, 26876563, 15071651539)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_21 : checkProfileCanon false 21 13 6 ivs_g13_6_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_21) (mask := mask_g13_6_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_5.symm | inr hi => subst hi; exact hpT_g13_6_36.symm)
    (by intro i hi; unfold mask_g13_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_21_5.symm | inr hi => subst hi; exact hst_g13_6_21_36.symm)
    (by decide +kernel)

private theorem hst_g13_6_22_5 : statsWU 262 75 37 = (334191, 49862137, 16287921, 8896828109) := groupStats_262_75_37
private theorem hst_g13_6_22_36 : statsWU 283 87 41 = (474747, 77175833, 26762568, 14912436595) := groupStats_283_87_41
private theorem hst_g13_6_22_51 : statsWU 278 80 37 = (399608, 63302338, 20722179, 11986032542) := groupStats_278_80_37
private def ivs_g13_6_22 : List AQInterval := [⟨5, 248, 2, 2857549, 3776876, 44398666582, 43685314225, 0⟩, ⟨51, 266, 2, 3776877, 4554749, 24837926722, 24075731404, 0⟩, ⟨36, 278, 2, 4554750, 5393894, 1484464979, 820598753, 0⟩, ⟨36, 290, 2, 5393895, 6000000, 0, 0, 0⟩]
private def mask_g13_6_22 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_6_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334191, 49862137, 16287921, 8896828109)
  | 36 => (474747, 77175833, 26762568, 14912436595)
  | 51 => (399608, 63302338, 20722179, 11986032542)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_22 : checkProfileCanon false 22 13 6 ivs_g13_6_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_22) (mask := mask_g13_6_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_36.symm | inr hi => subst hi; exact hpT_g13_6_51.symm)
    (by intro i hi; unfold mask_g13_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_22_36.symm | inr hi => subst hi; exact hst_g13_6_22_51.symm)
    (by decide +kernel)

private theorem hst_g13_6_23_5 : statsWU 261 75 37 = (332709, 49473853, 16214068, 8795097701) := groupStats_261_75_37
private theorem hst_g13_6_23_36 : statsWU 282 87 41 = (472773, 76617191, 26648573, 14754340909) := groupStats_282_87_41
private theorem hst_g13_6_23_51 : statsWU 277 80 37 = (397936, 62837522, 20633506, 11856813694) := groupStats_277_80_37
private def ivs_g13_6_23 : List AQInterval := [⟨5, 250, 2, 2988620, 3944173, 34253412358, 33633745588, 0⟩, ⟨51, 268, 2, 3944174, 4731726, 10623511218, 9959469181, 0⟩, ⟨36, 281, 2, 4731727, 5589214, 0, 0, 0⟩, ⟨36, 290, 2, 5589215, 6000000, 0, 0, 0⟩]
private def mask_g13_6_23 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_6_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332709, 49473853, 16214068, 8795097701)
  | 36 => (472773, 76617191, 26648573, 14754340909)
  | 51 => (397936, 62837522, 20633506, 11856813694)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_23 : checkProfileCanon false 23 13 6 ivs_g13_6_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_23) (mask := mask_g13_6_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_36.symm | inr hi => subst hi; exact hpT_g13_6_51.symm)
    (by intro i hi; unfold mask_g13_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_23_36.symm | inr hi => subst hi; exact hst_g13_6_23_51.symm)
    (by decide +kernel)

private theorem hst_g13_6_24_5 : statsWU 260 75 37 = (331227, 49087051, 16140215, 8694142379) := groupStats_260_75_37
private theorem hst_g13_6_24_36 : statsWU 281 87 41 = (470799, 76060523, 26534578, 14597360533) := groupStats_281_87_41
private theorem hst_g13_6_24_51 : statsWU 276 80 37 = (396264, 62374378, 20544833, 11728522806) := groupStats_276_80_37
private def ivs_g13_6_24 : List AQInterval := [⟨5, 251, 2, 3119691, 4089624, 19851938221, 19306975172, 0⟩, ⟨51, 270, 2, 4089625, 4869940, 4557552318, 3985579079, 0⟩, ⟨36, 283, 2, 4869941, 5698535, 0, 0, 0⟩, ⟨36, 291, 2, 5698536, 6000000, 0, 0, 0⟩]
private def mask_g13_6_24 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_6_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331227, 49087051, 16140215, 8694142379)
  | 36 => (470799, 76060523, 26534578, 14597360533)
  | 51 => (396264, 62374378, 20544833, 11728522806)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_24 : checkProfileCanon false 24 13 6 ivs_g13_6_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_24) (mask := mask_g13_6_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_36.symm | inr hi => subst hi; exact hpT_g13_6_51.symm)
    (by intro i hi; unfold mask_g13_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_24_36.symm | inr hi => subst hi; exact hst_g13_6_24_51.symm)
    (by decide +kernel)

private theorem hst_g13_6_25_5 : statsWU 259 75 37 = (329745, 48701731, 16066362, 8593959179) := groupStats_259_75_37
private theorem hst_g13_6_25_36 : statsWU 280 87 41 = (468825, 75505829, 26420583, 14441491519) := groupStats_280_87_41
private theorem hst_g13_6_25_51 : statsWU 275 80 37 = (394592, 61912906, 20456160, 11601156534) := groupStats_275_80_37
private def ivs_g13_6_25 : List AQInterval := [⟨5, 253, 2, 3250762, 4231416, 11838047530, 11354619274, 0⟩, ⟨51, 272, 2, 4231417, 4969792, 4096916679, 3520415542, 0⟩, ⟨36, 284, 2, 4969793, 5744693, 0, 0, 0⟩, ⟨36, 291, 2, 5744694, 6000000, 0, 0, 0⟩]
private def mask_g13_6_25 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_6_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329745, 48701731, 16066362, 8593959179)
  | 36 => (468825, 75505829, 26420583, 14441491519)
  | 51 => (394592, 61912906, 20456160, 11601156534)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_25 : checkProfileCanon false 25 13 6 ivs_g13_6_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_25) (mask := mask_g13_6_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_36.symm | inr hi => subst hi; exact hpT_g13_6_51.symm)
    (by intro i hi; unfold mask_g13_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_25_36.symm | inr hi => subst hi; exact hst_g13_6_25_51.symm)
    (by decide +kernel)

private theorem hst_g13_6_26_5 : statsWU 258 75 37 = (328263, 48317893, 15992509, 8494545137) := groupStats_258_75_37
private theorem hst_g13_6_26_36 : statsWU 279 87 41 = (466851, 74953109, 26306588, 14286729919) := groupStats_279_87_41
private theorem hst_g13_6_26_55 : statsWU 184 58 25 = (137904, 14619371, 5131906, 1839957379) := groupStats_184_58_25
private def ivs_g13_6_26 : List AQInterval := [⟨5, 254, 2, 3381833, 4343150, 0, 0, 0⟩, ⟨36, 275, 2, 4343151, 5064643, 30619646084, 29708592865, 0⟩, ⟨36, 285, 2, 5064644, 5787596, 0, 0, 0⟩, ⟨55, 185, 1, 5787597, 6000000, 11817071032, 11668362131, 0⟩]
private def mask_g13_6_26 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g13_6_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328263, 48317893, 15992509, 8494545137)
  | 36 => (466851, 74953109, 26306588, 14286729919)
  | 55 => (137904, 14619371, 5131906, 1839957379)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_26 : checkProfileCanon false 26 13 6 ivs_g13_6_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_26) (mask := mask_g13_6_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_36.symm | inr hi => subst hi; exact hpT_g13_6_55.symm)
    (by intro i hi; unfold mask_g13_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_26_36.symm | inr hi => subst hi; exact hst_g13_6_26_55.symm)
    (by decide +kernel)

private theorem hst_g13_6_27_5 : statsWU 257 75 37 = (326781, 47935537, 15918656, 8395897289) := groupStats_257_75_37
private theorem hst_g13_6_27_36 : statsWU 278 87 41 = (464877, 74402363, 26192593, 14133071785) := groupStats_278_87_41
private theorem hst_g13_6_27_55 : statsWU 183 58 25 = (137020, 14456715, 5098145, 1810028675) := groupStats_183_58_25
private def ivs_g13_6_27 : List AQInterval := [⟨5, 257, 2, 3512904, 4433503, 793418313, 316139890, 0⟩, ⟨36, 276, 2, 4433504, 5170540, 18332456432, 17572642297, 0⟩, ⟨36, 287, 2, 5170541, 5869432, 0, 0, 0⟩, ⟨55, 185, 1, 5869433, 6000000, 8126327891, 7965692094, 0⟩]
private def mask_g13_6_27 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g13_6_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (326781, 47935537, 15918656, 8395897289)
  | 36 => (464877, 74402363, 26192593, 14133071785)
  | 55 => (137020, 14456715, 5098145, 1810028675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_27 : checkProfileCanon false 27 13 6 ivs_g13_6_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_27) (mask := mask_g13_6_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_36.symm | inr hi => subst hi; exact hpT_g13_6_55.symm)
    (by intro i hi; unfold mask_g13_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_27_36.symm | inr hi => subst hi; exact hst_g13_6_27_55.symm)
    (by decide +kernel)

private theorem hst_g13_6_28_36 : statsWU 277 87 41 = (462903, 73853591, 26078598, 13980513169) := groupStats_277_87_41
private theorem hst_g13_6_28_51 : statsWU 272 80 37 = (389576, 60538522, 20190141, 11224571974) := groupStats_272_80_37
private theorem hst_g13_6_28_55 : statsWU 182 58 25 = (136136, 14294943, 5064384, 1780424399) := groupStats_182_58_25
private def ivs_g13_6_28 : List AQInterval := [⟨51, 267, 2, 3643975, 4542028, 31209375241, 30309203653, 0⟩, ⟨36, 278, 2, 4542029, 5300490, 18251936510, 17447480316, 0⟩, ⟨36, 288, 2, 5300491, 5899075, 0, 0, 0⟩, ⟨55, 185, 1, 5899076, 6000000, 7518988680, 7396219647, 0⟩]
private def mask_g13_6_28 (i : Nat) : Bool := (i == 36) || ((i == 51) || ((i == 55)))
private def pSt_g13_6_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (462903, 73853591, 26078598, 13980513169)
  | 51 => (389576, 60538522, 20190141, 11224571974)
  | 55 => (136136, 14294943, 5064384, 1780424399)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_28 : checkProfileCanon false 28 13 6 ivs_g13_6_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_28) (mask := mask_g13_6_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_51.symm | inr hi => subst hi; exact hpT_g13_6_55.symm)
    (by intro i hi; unfold mask_g13_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_28_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_28_51.symm | inr hi => subst hi; exact hst_g13_6_28_55.symm)
    (by decide +kernel)

private theorem hst_g13_6_29_36 : statsWU 276 87 41 = (460929, 73306793, 25964603, 13829050123) := groupStats_276_87_41
private theorem hst_g13_6_29_51 : statsWU 271 80 37 = (387904, 60083738, 20101468, 11100870726) := groupStats_271_80_37
private theorem hst_g13_6_29_55 : statsWU 181 58 25 = (135252, 14134055, 5030623, 1751142783) := groupStats_181_58_25
private def ivs_g13_6_29 : List AQInterval := [⟨51, 269, 2, 3775046, 4694372, 21512634765, 20753108939, 0⟩, ⟨36, 280, 2, 4694373, 5473088, 4548376942, 3874397006, 0⟩, ⟨36, 290, 2, 5473089, 5947108, 0, 0, 0⟩, ⟨55, 185, 1, 5947109, 6000000, 6542127580, 6418262938, 0⟩]
private def mask_g13_6_29 (i : Nat) : Bool := (i == 36) || ((i == 51) || ((i == 55)))
private def pSt_g13_6_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (460929, 73306793, 25964603, 13829050123)
  | 51 => (387904, 60083738, 20101468, 11100870726)
  | 55 => (135252, 14134055, 5030623, 1751142783)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_29 : checkProfileCanon false 29 13 6 ivs_g13_6_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_29) (mask := mask_g13_6_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_51.symm | inr hi => subst hi; exact hpT_g13_6_55.symm)
    (by intro i hi; unfold mask_g13_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_29_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_29_51.symm | inr hi => subst hi; exact hst_g13_6_29_55.symm)
    (by decide +kernel)

private theorem hst_g13_6_30_36 : statsWU 275 87 41 = (458955, 72761969, 25850608, 13678678699) := groupStats_275_87_41
private theorem hst_g13_6_30_51 : statsWU 270 80 37 = (386232, 59630626, 20012795, 10978077374) := groupStats_270_80_37
private theorem hst_g13_6_30_55 : statsWU 180 58 25 = (134368, 13974051, 4996862, 1722182059) := groupStats_180_58_25
private def ivs_g13_6_30 : List AQInterval := [⟨51, 271, 2, 3906117, 4834812, 12885461264, 12233212971, 0⟩, ⟨36, 282, 2, 4834813, 5606294, 0, 0, 0⟩, ⟨36, 291, 2, 5606295, 5944921, 0, 0, 0⟩, ⟨55, 185, 1, 5944922, 6000000, 7216973236, 7093036172, 0⟩]
private def mask_g13_6_30 (i : Nat) : Bool := (i == 36) || ((i == 51) || ((i == 55)))
private def pSt_g13_6_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (458955, 72761969, 25850608, 13678678699)
  | 51 => (386232, 59630626, 20012795, 10978077374)
  | 55 => (134368, 13974051, 4996862, 1722182059)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_30 : checkProfileCanon false 30 13 6 ivs_g13_6_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_30) (mask := mask_g13_6_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_51.symm | inr hi => subst hi; exact hpT_g13_6_55.symm)
    (by intro i hi; unfold mask_g13_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_30_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_30_51.symm | inr hi => subst hi; exact hst_g13_6_30_55.symm)
    (by decide +kernel)

private theorem hst_g13_6_31_36 : statsWU 274 87 41 = (456981, 72219119, 25736613, 13529394949) := groupStats_274_87_41
private theorem hst_g13_6_31_51 : statsWU 269 80 37 = (384560, 59179186, 19924122, 10856188574) := groupStats_269_80_37
private theorem hst_g13_6_31_55 : statsWU 179 58 25 = (133484, 13814931, 4963101, 1693540459) := groupStats_179_58_25
private def ivs_g13_6_31 : List AQInterval := [⟨51, 273, 2, 4037188, 4964291, 4983414766, 4416025254, 0⟩, ⟨36, 284, 2, 4964292, 5704395, 0, 0, 0⟩, ⟨36, 291, 2, 5704396, 5929949, 0, 0, 0⟩, ⟨55, 185, 1, 5929950, 6000000, 8704088211, 8525403721, 0⟩]
private def mask_g13_6_31 (i : Nat) : Bool := (i == 36) || ((i == 51) || ((i == 55)))
private def pSt_g13_6_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (456981, 72219119, 25736613, 13529394949)
  | 51 => (384560, 59179186, 19924122, 10856188574)
  | 55 => (133484, 13814931, 4963101, 1693540459)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_31 : checkProfileCanon false 31 13 6 ivs_g13_6_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_31) (mask := mask_g13_6_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_51.symm | inr hi => subst hi; exact hpT_g13_6_55.symm)
    (by intro i hi; unfold mask_g13_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_31_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_31_51.symm | inr hi => subst hi; exact hst_g13_6_31_55.symm)
    (by decide +kernel)

private theorem hst_g13_6_32_36 : statsWU 273 87 41 = (455007, 71678243, 25622618, 13381194925) := groupStats_273_87_41
private theorem hst_g13_6_32_51 : statsWU 268 80 37 = (382888, 58729418, 19835449, 10735200982) := groupStats_268_80_37
private theorem hst_g13_6_32_55 : statsWU 178 58 25 = (132600, 13656695, 4929340, 1665216215) := groupStats_178_58_25
private def ivs_g13_6_32 : List AQInterval := [⟨51, 275, 2, 4168259, 5061314, 0, 0, 0⟩, ⟨36, 285, 2, 5061315, 5744570, 0, 0, 0⟩, ⟨36, 291, 2, 5744571, 5909921, 0, 0, 0⟩, ⟨55, 185, 1, 5909922, 6000000, 11003861018, 10831994485, 0⟩]
private def mask_g13_6_32 (i : Nat) : Bool := (i == 36) || ((i == 51) || ((i == 55)))
private def pSt_g13_6_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (455007, 71678243, 25622618, 13381194925)
  | 51 => (382888, 58729418, 19835449, 10735200982)
  | 55 => (132600, 13656695, 4929340, 1665216215)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_32 : checkProfileCanon false 32 13 6 ivs_g13_6_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_32) (mask := mask_g13_6_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_51.symm | inr hi => subst hi; exact hpT_g13_6_55.symm)
    (by intro i hi; unfold mask_g13_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_32_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_32_51.symm | inr hi => subst hi; exact hst_g13_6_32_55.symm)
    (by decide +kernel)

private theorem hst_g13_6_33_36 : statsWU 272 87 41 = (453033, 71139341, 25508623, 13234074679) := groupStats_272_87_41
private theorem hst_g13_6_33_55 : statsWU 177 58 25 = (131716, 13499343, 4895579, 1637207559) := groupStats_177_58_25
private def ivs_g13_6_33 : List AQInterval := [⟨36, 278, 2, 4299330, 5111540, 48543435887, 47221916793, 0⟩, ⟨36, 286, 2, 5111541, 5779227, 135976660, 0, 0⟩, ⟨36, 290, 2, 5779228, 5892348, 0, 0, 0⟩, ⟨55, 185, 1, 5892349, 6000000, 12805706805, 12638626823, 0⟩]
private def mask_g13_6_33 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g13_6_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (453033, 71139341, 25508623, 13234074679)
  | 55 => (131716, 13499343, 4895579, 1637207559)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_33 : checkProfileCanon false 33 13 6 ivs_g13_6_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_33) (mask := mask_g13_6_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_36.symm | inr hi => subst hi; exact hpT_g13_6_55.symm)
    (by intro i hi; unfold mask_g13_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_33_36.symm | inr hi => subst hi; exact hst_g13_6_33_55.symm)
    (by decide +kernel)

private theorem hst_g13_6_34_36 : statsWU 271 87 41 = (451059, 70602413, 25394628, 13088030263) := groupStats_271_87_41
private theorem hst_g13_6_34_55 : statsWU 176 58 25 = (130832, 13342875, 4861818, 1609512723) := groupStats_176_58_25
private def ivs_g13_6_34 : List AQInterval := [⟨36, 280, 2, 4430401, 5318639, 30731804375, 29908352724, 0⟩, ⟨36, 288, 2, 5318640, 5840117, 0, 0, 0⟩, ⟨55, 186, 1, 5840118, 6000000, 14192880835, 14013924107, 0⟩]
private def mask_g13_6_34 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g13_6_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (451059, 70602413, 25394628, 13088030263)
  | 55 => (130832, 13342875, 4861818, 1609512723)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_34 : checkProfileCanon false 34 13 6 ivs_g13_6_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_34) (mask := mask_g13_6_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_36.symm | inr hi => subst hi; exact hpT_g13_6_55.symm)
    (by intro i hi; unfold mask_g13_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_34_36.symm | inr hi => subst hi; exact hst_g13_6_34_55.symm)
    (by decide +kernel)

private theorem hst_g13_6_35_36 : statsWU 270 87 41 = (449085, 70067459, 25280633, 12943057729) := groupStats_270_87_41
private theorem hst_g13_6_35_55 : statsWU 175 58 25 = (129948, 13187291, 4828057, 1582129939) := groupStats_175_58_25
private def ivs_g13_6_35 : List AQInterval := [⟨36, 282, 2, 4561472, 5490335, 16884428991, 16136152281, 0⟩, ⟨36, 289, 2, 5490336, 5848508, 0, 0, 0⟩, ⟨55, 186, 1, 5848509, 6000000, 15524173411, 15112402402, 0⟩]
private def mask_g13_6_35 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g13_6_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (449085, 70067459, 25280633, 12943057729)
  | 55 => (129948, 13187291, 4828057, 1582129939)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_35 : checkProfileCanon false 35 13 6 ivs_g13_6_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_35) (mask := mask_g13_6_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_36.symm | inr hi => subst hi; exact hpT_g13_6_55.symm)
    (by intro i hi; unfold mask_g13_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_35_36.symm | inr hi => subst hi; exact hst_g13_6_35_55.symm)
    (by decide +kernel)

private theorem hst_g13_6_36_0 : statsWU 155 58 26 = (113157, 10343025, 4201704, 1106000973) := groupStats_155_58_26
private theorem hst_g13_6_36_36 : statsWU 269 87 41 = (447111, 69534479, 25166638, 12799153129) := groupStats_269_87_41
private def ivs_g13_6_36 : List AQInterval := [⟨36, 284, 2, 4692543, 5634605, 5985437707, 5200499622, 0⟩, ⟨36, 290, 2, 5634606, 5831416, 0, 0, 0⟩, ⟨0, 170, 1, 5831417, 6000000, 0, 0, 0⟩]
private def mask_g13_6_36 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_6_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (113157, 10343025, 4201704, 1106000973)
  | 36 => (447111, 69534479, 25166638, 12799153129)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_36 : checkProfileCanon false 36 13 6 ivs_g13_6_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_36) (mask := mask_g13_6_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_36.symm)
    (by intro i hi; unfold mask_g13_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_36_0.symm | inr hi => subst hi; exact hst_g13_6_36_36.symm)
    (by decide +kernel)

private theorem hst_g13_6_37_0 : statsWU 154 58 26 = (112266, 10204920, 4167558, 1084594698) := groupStats_154_58_26
private theorem hst_g13_6_37_36 : statsWU 268 87 41 = (445137, 69003473, 25052643, 12656312515) := groupStats_268_87_41
private def ivs_g13_6_37 : List AQInterval := [⟨36, 286, 2, 4823614, 5738534, 0, 0, 0⟩, ⟨0, 170, 1, 5738535, 6000000, 0, 0, 0⟩]
private def mask_g13_6_37 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_6_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (112266, 10204920, 4167558, 1084594698)
  | 36 => (445137, 69003473, 25052643, 12656312515)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_37 : checkProfileCanon false 37 13 6 ivs_g13_6_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_37) (mask := mask_g13_6_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_36.symm)
    (by intro i hi; unfold mask_g13_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_37_0.symm | inr hi => subst hi; exact hst_g13_6_37_36.symm)
    (by decide +kernel)

private theorem hst_g13_6_38_0 : statsWU 153 58 26 = (111375, 10067706, 4133412, 1063463742) := groupStats_153_58_26
private theorem hst_g13_6_38_36 : statsWU 267 87 41 = (443163, 68474441, 24938648, 12514531939) := groupStats_267_87_41
private def ivs_g13_6_38 : List AQInterval := [⟨36, 289, 2, 4954685, 5789227, 0, 0, 0⟩, ⟨0, 170, 1, 5789228, 6000000, 330467603, 274860407, 0⟩]
private def mask_g13_6_38 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_6_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (111375, 10067706, 4133412, 1063463742)
  | 36 => (443163, 68474441, 24938648, 12514531939)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_38 : checkProfileCanon false 38 13 6 ivs_g13_6_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_38) (mask := mask_g13_6_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_36.symm)
    (by intro i hi; unfold mask_g13_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_38_0.symm | inr hi => subst hi; exact hst_g13_6_38_36.symm)
    (by decide +kernel)

private theorem hst_g13_6_39_0 : statsWU 152 58 26 = (110484, 9931383, 4099266, 1042606323) := groupStats_152_58_26
private theorem hst_g13_6_39_36 : statsWU 266 87 41 = (441189, 67947383, 24824653, 12373807453) := groupStats_266_87_41
private def ivs_g13_6_39 : List AQInterval := [⟨36, 288, 2, 5085756, 5762644, 0, 0, 0⟩, ⟨0, 171, 1, 5762645, 6000000, 58821639, 0, 0⟩]
private def mask_g13_6_39 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_6_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (110484, 9931383, 4099266, 1042606323)
  | 36 => (441189, 67947383, 24824653, 12373807453)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_39 : checkProfileCanon false 39 13 6 ivs_g13_6_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_39) (mask := mask_g13_6_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_36.symm)
    (by intro i hi; unfold mask_g13_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_39_0.symm | inr hi => subst hi; exact hst_g13_6_39_36.symm)
    (by decide +kernel)

private theorem hst_g13_6_40_18 : statsWU 151 53 24 = (94125, 8306000, 3202325, 862439750) := groupStats_151_53_24
private theorem hst_g13_6_40_36 : statsWU 265 87 41 = (439215, 67422299, 24710658, 12234135109) := groupStats_265_87_41
private def ivs_g13_6_40 : List AQInterval := [⟨36, 288, 2, 5216827, 5739993, 0, 0, 0⟩, ⟨18, 172, 1, 5739994, 6000000, 0, 0, 0⟩]
private def mask_g13_6_40 (i : Nat) : Bool := (i == 18) || ((i == 36))
private def pSt_g13_6_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 18 => (94125, 8306000, 3202325, 862439750)
  | 36 => (439215, 67422299, 24710658, 12234135109)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_40 : checkProfileCanon false 40 13 6 ivs_g13_6_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_40) (mask := mask_g13_6_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_18.symm | inr hi => subst hi; exact hpT_g13_6_36.symm)
    (by intro i hi; unfold mask_g13_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_40_18.symm | inr hi => subst hi; exact hst_g13_6_40_36.symm)
    (by decide +kernel)

private theorem hst_g13_6_41_18 : statsWU 150 53 24 = (93375, 8192750, 3176050, 845339000) := groupStats_150_53_24
private theorem hst_g13_6_41_36 : statsWU 264 87 41 = (437241, 66899189, 24596663, 12095510959) := groupStats_264_87_41
private def ivs_g13_6_41 : List AQInterval := [⟨36, 288, 2, 5347898, 5713810, 0, 0, 0⟩, ⟨18, 172, 1, 5713811, 6000000, 0, 0, 0⟩]
private def mask_g13_6_41 (i : Nat) : Bool := (i == 18) || ((i == 36))
private def pSt_g13_6_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 18 => (93375, 8192750, 3176050, 845339000)
  | 36 => (437241, 66899189, 24596663, 12095510959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_41 : checkProfileCanon false 41 13 6 ivs_g13_6_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_41) (mask := mask_g13_6_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_18.symm | inr hi => subst hi; exact hpT_g13_6_36.symm)
    (by intro i hi; unfold mask_g13_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_41_18.symm | inr hi => subst hi; exact hst_g13_6_41_36.symm)
    (by decide +kernel)

theorem groupLo_13_6_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 13 6 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g13_6_7, hpr_g13_6_7⟩
  | 8 => exact ⟨ivs_g13_6_8, hpr_g13_6_8⟩
  | 9 => exact ⟨ivs_g13_6_9, hpr_g13_6_9⟩
  | 10 => exact ⟨ivs_g13_6_10, hpr_g13_6_10⟩
  | 11 => exact ⟨ivs_g13_6_11, hpr_g13_6_11⟩
  | 12 => exact ⟨ivs_g13_6_12, hpr_g13_6_12⟩
  | 13 => exact ⟨ivs_g13_6_13, hpr_g13_6_13⟩
  | 14 => exact ⟨ivs_g13_6_14, hpr_g13_6_14⟩
  | 15 => exact ⟨ivs_g13_6_15, hpr_g13_6_15⟩
  | 16 => exact ⟨ivs_g13_6_16, hpr_g13_6_16⟩
  | 17 => exact ⟨ivs_g13_6_17, hpr_g13_6_17⟩
  | 18 => exact ⟨ivs_g13_6_18, hpr_g13_6_18⟩
  | 19 => exact ⟨ivs_g13_6_19, hpr_g13_6_19⟩
  | 20 => exact ⟨ivs_g13_6_20, hpr_g13_6_20⟩
  | 21 => exact ⟨ivs_g13_6_21, hpr_g13_6_21⟩
  | 22 => exact ⟨ivs_g13_6_22, hpr_g13_6_22⟩
  | 23 => exact ⟨ivs_g13_6_23, hpr_g13_6_23⟩
  | 24 => exact ⟨ivs_g13_6_24, hpr_g13_6_24⟩
  | 25 => exact ⟨ivs_g13_6_25, hpr_g13_6_25⟩
  | 26 => exact ⟨ivs_g13_6_26, hpr_g13_6_26⟩
  | 27 => exact ⟨ivs_g13_6_27, hpr_g13_6_27⟩
  | 28 => exact ⟨ivs_g13_6_28, hpr_g13_6_28⟩
  | 29 => exact ⟨ivs_g13_6_29, hpr_g13_6_29⟩
  | 30 => exact ⟨ivs_g13_6_30, hpr_g13_6_30⟩
  | 31 => exact ⟨ivs_g13_6_31, hpr_g13_6_31⟩
  | 32 => exact ⟨ivs_g13_6_32, hpr_g13_6_32⟩
  | 33 => exact ⟨ivs_g13_6_33, hpr_g13_6_33⟩
  | 34 => exact ⟨ivs_g13_6_34, hpr_g13_6_34⟩
  | 35 => exact ⟨ivs_g13_6_35, hpr_g13_6_35⟩
  | 36 => exact ⟨ivs_g13_6_36, hpr_g13_6_36⟩
  | 37 => exact ⟨ivs_g13_6_37, hpr_g13_6_37⟩
  | 38 => exact ⟨ivs_g13_6_38, hpr_g13_6_38⟩
  | 39 => exact ⟨ivs_g13_6_39, hpr_g13_6_39⟩
  | 40 => exact ⟨ivs_g13_6_40, hpr_g13_6_40⟩
  | 41 => exact ⟨ivs_g13_6_41, hpr_g13_6_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
