import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup41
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

private abbrev pB_g13_1_0 := baseRank_58_31
private abbrev pT_g13_1_0 := tailRank_58_31
private theorem hpT_g13_1_0 : buildWUTables 58 31 = (pB_g13_1_0, pT_g13_1_0) := rank_eq_58_31
private abbrev pB_g13_1_3 := baseRank_42_24
private abbrev pT_g13_1_3 := tailRank_42_24
private theorem hpT_g13_1_3 : buildWUTables 42 24 = (pB_g13_1_3, pT_g13_1_3) := rank_eq_42_24
private abbrev pB_g13_1_5 := baseRank_75_42
private abbrev pT_g13_1_5 := tailRank_75_42
private theorem hpT_g13_1_5 : buildWUTables 75 42 = (pB_g13_1_5, pT_g13_1_5) := rank_eq_75_42
private abbrev pB_g13_1_6 := baseRank_64_37
private abbrev pT_g13_1_6 := tailRank_64_37
private theorem hpT_g13_1_6 : buildWUTables 64 37 = (pB_g13_1_6, pT_g13_1_6) := rank_eq_64_37
private abbrev pB_g13_1_14 := baseRank_66_35
private abbrev pT_g13_1_14 := tailRank_66_35
private theorem hpT_g13_1_14 : buildWUTables 66 35 = (pB_g13_1_14, pT_g13_1_14) := rank_eq_66_35
private abbrev pB_g13_1_18 := baseRank_53_29
private abbrev pT_g13_1_18 := tailRank_53_29
private theorem hpT_g13_1_18 : buildWUTables 53 29 = (pB_g13_1_18, pT_g13_1_18) := rank_eq_53_29
private abbrev pB_g13_1_19 := baseRank_71_37
private abbrev pT_g13_1_19 := tailRank_71_37
private theorem hpT_g13_1_19 : buildWUTables 71 37 = (pB_g13_1_19, pT_g13_1_19) := rank_eq_71_37
private abbrev pB_g13_1_36 := baseRank_87_46
private abbrev pT_g13_1_36 := tailRank_87_46
private theorem hpT_g13_1_36 : buildWUTables 87 46 = (pB_g13_1_36, pT_g13_1_36) := rank_eq_87_46
private abbrev pB_g13_1_51 := baseRank_80_42
private abbrev pT_g13_1_51 := tailRank_80_42
private theorem hpT_g13_1_51 : buildWUTables 80 42 = (pB_g13_1_51, pT_g13_1_51) := rank_eq_80_42
private abbrev pB_g13_1_55 := baseRank_58_30
private abbrev pT_g13_1_55 := tailRank_58_30
private theorem hpT_g13_1_55 : buildWUTables 58 30 = (pB_g13_1_55, pT_g13_1_55) := rank_eq_58_30
private def pTbl_g13_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g13_1_0, pT_g13_1_0)
  | 3 => (pB_g13_1_3, pT_g13_1_3)
  | 5 => (pB_g13_1_5, pT_g13_1_5)
  | 6 => (pB_g13_1_6, pT_g13_1_6)
  | 14 => (pB_g13_1_14, pT_g13_1_14)
  | 18 => (pB_g13_1_18, pT_g13_1_18)
  | 19 => (pB_g13_1_19, pT_g13_1_19)
  | 36 => (pB_g13_1_36, pT_g13_1_36)
  | 51 => (pB_g13_1_51, pT_g13_1_51)
  | 55 => (pB_g13_1_55, pT_g13_1_55)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g13_1_12_3 : statsWU 179 42 24 = (76956, 7676119, 2103563, 930881919) := groupStats_179_42_24
private theorem hst_g13_1_12_5 : statsWU 272 75 42 = (349011, 53826487, 17026451, 9957413999) := groupStats_272_75_42
private theorem hst_g13_1_12_6 : statsWU 257 64 37 = (246114, 35464737, 10263616, 6180224193) := groupStats_257_64_37
private theorem hst_g13_1_12_19 : statsWU 255 71 37 = (293706, 42513000, 13557540, 7376115390) := groupStats_255_71_37
private def ivs_g13_1_12 : List AQInterval := [⟨6, 226, 2, 1546839, 2937390, 15166121567, 14750014120, 0⟩, ⟨19, 233, 2, 2937391, 3842374, 6536076388, 6125663506, 0⟩, ⟨3, 163, 1, 3842375, 4975214, 579747257, 517438840, 0⟩, ⟨5, 219, 1, 4975215, 6000000, 0, 0, 0⟩]
private def mask_g13_1_12 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 6) || ((i == 19))))
private def pSt_g13_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (76956, 7676119, 2103563, 930881919)
  | 5 => (349011, 53826487, 17026451, 9957413999)
  | 6 => (246114, 35464737, 10263616, 6180224193)
  | 19 => (293706, 42513000, 13557540, 7376115390)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_12 : checkProfileCanon false 12 13 1 ivs_g13_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_12) (mask := mask_g13_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_1_6.symm | inr hi => subst hi; exact hpT_g13_1_19.symm)
    (by intro i hi; unfold mask_g13_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_1_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_1_12_6.symm | inr hi => subst hi; exact hst_g13_1_12_19.symm)
    (by decide +kernel)

private theorem hst_g13_1_13_3 : statsWU 178 42 24 = (76472, 7589483, 2090088, 915374075) := groupStats_178_42_24
private theorem hst_g13_1_13_5 : statsWU 271 75 42 = (347529, 53423383, 16952598, 9847769711) := groupStats_271_75_42
private theorem hst_g13_1_13_6 : statsWU 256 64 37 = (245025, 35184864, 10217328, 6108296832) := groupStats_256_64_37
private theorem hst_g13_1_13_19 : statsWU 254 71 37 = (292374, 42173340, 13494714, 7289502090) := groupStats_254_71_37
private def ivs_g13_1_13 : List AQInterval := [⟨6, 227, 2, 1677910, 3048353, 6561135756, 6181220847, 0⟩, ⟨19, 234, 2, 3048354, 3924776, 0, 0, 0⟩, ⟨3, 164, 1, 3924777, 5041533, 1092362178, 1030186743, 0⟩, ⟨5, 221, 1, 5041534, 6000000, 0, 0, 0⟩]
private def mask_g13_1_13 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 6) || ((i == 19))))
private def pSt_g13_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (76472, 7589483, 2090088, 915374075)
  | 5 => (347529, 53423383, 16952598, 9847769711)
  | 6 => (245025, 35184864, 10217328, 6108296832)
  | 19 => (292374, 42173340, 13494714, 7289502090)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_13 : checkProfileCanon false 13 13 1 ivs_g13_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_13) (mask := mask_g13_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_1_6.symm | inr hi => subst hi; exact hpT_g13_1_19.symm)
    (by intro i hi; unfold mask_g13_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_1_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_1_13_6.symm | inr hi => subst hi; exact hst_g13_1_13_19.symm)
    (by decide +kernel)

private theorem hst_g13_1_14_3 : statsWU 177 42 24 = (75988, 7503331, 2076613, 900039019) := groupStats_177_42_24
private theorem hst_g13_1_14_5 : statsWU 270 75 42 = (346047, 53021761, 16878745, 9738930149) := groupStats_270_75_42
private theorem hst_g13_1_14_6 : statsWU 255 64 37 = (243936, 34906080, 10171040, 6036928128) := groupStats_255_64_37
private theorem hst_g13_1_14_19 : statsWU 253 71 37 = (291042, 41835012, 13431888, 7203566778) := groupStats_253_71_37
private def ivs_g13_1_14 : List AQInterval := [⟨6, 229, 2, 1808981, 3154662, 2740067484, 2392158764, 0⟩, ⟨19, 236, 2, 3154663, 4013251, 3308843492, 2897290693, 0⟩, ⟨3, 165, 1, 4013252, 5081994, 1963877315, 1902109552, 0⟩, ⟨5, 224, 1, 5081995, 6000000, 0, 0, 0⟩]
private def mask_g13_1_14 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 6) || ((i == 19))))
private def pSt_g13_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (75988, 7503331, 2076613, 900039019)
  | 5 => (346047, 53021761, 16878745, 9738930149)
  | 6 => (243936, 34906080, 10171040, 6036928128)
  | 19 => (291042, 41835012, 13431888, 7203566778)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_14 : checkProfileCanon false 14 13 1 ivs_g13_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_14) (mask := mask_g13_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_1_6.symm | inr hi => subst hi; exact hpT_g13_1_19.symm)
    (by intro i hi; unfold mask_g13_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_1_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_1_14_6.symm | inr hi => subst hi; exact hst_g13_1_14_19.symm)
    (by decide +kernel)

private theorem hst_g13_1_15_3 : statsWU 176 42 24 = (75504, 7417663, 2063138, 884875783) := groupStats_176_42_24
private theorem hst_g13_1_15_5 : statsWU 269 75 42 = (344565, 52621621, 16804892, 9630892349) := groupStats_269_75_42
private theorem hst_g13_1_15_6 : statsWU 254 64 37 = (242847, 34628385, 10124752, 5966115903) := groupStats_254_64_37
private def ivs_g13_1_15 : List AQInterval := [⟨6, 231, 2, 1940052, 3229654, 149525077, 0, 0⟩, ⟨5, 249, 2, 3229655, 4062135, 17550824684, 16984538910, 0⟩, ⟨3, 165, 1, 4062136, 5105843, 696863101, 635770729, 0⟩, ⟨5, 227, 1, 5105844, 6000000, 0, 0, 0⟩]
private def mask_g13_1_15 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 6)))
private def pSt_g13_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (75504, 7417663, 2063138, 884875783)
  | 5 => (344565, 52621621, 16804892, 9630892349)
  | 6 => (242847, 34628385, 10124752, 5966115903)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_15 : checkProfileCanon false 15 13 1 ivs_g13_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_15) (mask := mask_g13_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_1_5.symm | inr hi => subst hi; exact hpT_g13_1_6.symm)
    (by intro i hi; unfold mask_g13_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_1_15_5.symm | inr hi => subst hi; exact hst_g13_1_15_6.symm)
    (by decide +kernel)

private theorem hst_g13_1_16_3 : statsWU 175 42 24 = (75020, 7332479, 2049663, 869883399) := groupStats_175_42_24
private theorem hst_g13_1_16_5 : statsWU 268 75 42 = (343083, 52222963, 16731039, 9523653347) := groupStats_268_75_42
private theorem hst_g13_1_16_14 : statsWU 258 66 35 = (261256, 37901483, 11230472, 6635593459) := groupStats_258_66_35
private def ivs_g13_1_16 : List AQInterval := [⟨14, 234, 2, 2071123, 3339700, 16307416119, 15898644320, 0⟩, ⟨5, 250, 2, 3339701, 4174274, 5260946731, 4775567865, 0⟩, ⟨3, 166, 1, 4174275, 5144505, 1181327690, 1118111353, 0⟩, ⟨5, 231, 1, 5144506, 6000000, 135427523964, 135199291762, 0⟩]
private def mask_g13_1_16 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 14)))
private def pSt_g13_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (75020, 7332479, 2049663, 869883399)
  | 5 => (343083, 52222963, 16731039, 9523653347)
  | 14 => (261256, 37901483, 11230472, 6635593459)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_16 : checkProfileCanon false 16 13 1 ivs_g13_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_16) (mask := mask_g13_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_1_5.symm | inr hi => subst hi; exact hpT_g13_1_14.symm)
    (by intro i hi; unfold mask_g13_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_16_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_1_16_5.symm | inr hi => subst hi; exact hst_g13_1_16_14.symm)
    (by decide +kernel)

private theorem hst_g13_1_17_3 : statsWU 174 42 24 = (74536, 7247779, 2036188, 855060899) := groupStats_174_42_24
private theorem hst_g13_1_17_5 : statsWU 267 75 42 = (341601, 51825787, 16657186, 9417210179) := groupStats_267_75_42
private theorem hst_g13_1_17_14 : statsWU 257 66 35 = (260100, 37603235, 11179795, 6558645475) := groupStats_257_66_35
private def ivs_g13_1_17 : List AQInterval := [⟨14, 236, 2, 2202194, 3452894, 11848140849, 11390998572, 0⟩, ⟨5, 251, 2, 3452895, 4249574, 0, 0, 0⟩, ⟨3, 166, 1, 4249575, 5169731, 0, 0, 0⟩, ⟨5, 234, 1, 5169732, 6000000, 189338220259, 189056113651, 0⟩]
private def mask_g13_1_17 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 14)))
private def pSt_g13_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (74536, 7247779, 2036188, 855060899)
  | 5 => (341601, 51825787, 16657186, 9417210179)
  | 14 => (260100, 37603235, 11179795, 6558645475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_17 : checkProfileCanon false 17 13 1 ivs_g13_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_17) (mask := mask_g13_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_1_5.symm | inr hi => subst hi; exact hpT_g13_1_14.symm)
    (by intro i hi; unfold mask_g13_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_17_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_1_17_5.symm | inr hi => subst hi; exact hst_g13_1_17_14.symm)
    (by decide +kernel)

private theorem hst_g13_1_18_5 : statsWU 266 75 42 = (340119, 51430093, 16583333, 9311559881) := groupStats_266_75_42
private theorem hst_g13_1_18_14 : statsWU 256 66 35 = (258944, 37306143, 11129118, 6482292831) := groupStats_256_66_35
private theorem hst_g13_1_18_36 : statsWU 287 87 46 = (484110, 79672560, 27344460, 15603419370) := groupStats_287_87_46
private def ivs_g13_1_18 : List AQInterval := [⟨14, 237, 2, 2333265, 3560480, 2980744854, 2571562429, 0⟩, ⟨5, 253, 2, 3560481, 4354785, 0, 0, 0⟩, ⟨36, 276, 2, 4354786, 5185319, 38164870472, 37239819921, 0⟩, ⟨36, 288, 2, 5185320, 6000000, 0, 0, 0⟩]
private def mask_g13_1_18 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 36)))
private def pSt_g13_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340119, 51430093, 16583333, 9311559881)
  | 14 => (258944, 37306143, 11129118, 6482292831)
  | 36 => (484110, 79672560, 27344460, 15603419370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_18 : checkProfileCanon false 18 13 1 ivs_g13_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_18) (mask := mask_g13_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_1_14.symm | inr hi => subst hi; exact hpT_g13_1_36.symm)
    (by intro i hi; unfold mask_g13_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_1_18_14.symm | inr hi => subst hi; exact hst_g13_1_18_36.symm)
    (by decide +kernel)

private theorem hst_g13_1_19_5 : statsWU 265 75 42 = (338637, 51035881, 16509480, 9206699489) := groupStats_265_75_42
private theorem hst_g13_1_19_36 : statsWU 286 87 46 = (482130, 79104300, 27229950, 15440328750) := groupStats_286_87_46
private theorem hst_g13_1_19_51 : statsWU 281 80 42 = (406802, 65056381, 21159280, 12446024821) := groupStats_281_80_42
private def ivs_g13_1_19 : List AQInterval := [⟨5, 239, 2, 2464336, 2955922, 81947026970, 77593101062, 0⟩, ⟨5, 245, 2, 2955923, 3709558, 32739707107, 31943602298, 0⟩, ⟨51, 265, 2, 3709559, 4467549, 44313973007, 43314373609, 0⟩, ⟨36, 277, 2, 4467550, 5323453, 17200948431, 16429041951, 0⟩, ⟨36, 288, 2, 5323454, 6000000, 0, 0, 0⟩]
private def mask_g13_1_19 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (338637, 51035881, 16509480, 9206699489)
  | 36 => (482130, 79104300, 27229950, 15440328750)
  | 51 => (406802, 65056381, 21159280, 12446024821)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_19 : checkProfileCanon false 19 13 1 ivs_g13_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_19) (mask := mask_g13_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_1_36.symm | inr hi => subst hi; exact hpT_g13_1_51.symm)
    (by intro i hi; unfold mask_g13_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_1_19_36.symm | inr hi => subst hi; exact hst_g13_1_19_51.symm)
    (by decide +kernel)

private theorem hst_g13_1_20_5 : statsWU 264 75 42 = (337155, 50643151, 16435627, 9102626039) := groupStats_264_75_42
private theorem hst_g13_1_20_36 : statsWU 285 87 46 = (480150, 78538020, 27115440, 15278372670) := groupStats_285_87_46
private theorem hst_g13_1_20_51 : statsWU 280 80 42 = (405121, 64584020, 21069900, 12313291380) := groupStats_280_80_42
private def ivs_g13_1_20 : List AQInterval := [⟨5, 243, 2, 2595407, 3365751, 64518108878, 63522897796, 0⟩, ⟨5, 250, 2, 3365752, 4151290, 4347016771, 3861355186, 0⟩, ⟨51, 271, 2, 4151291, 4972619, 12990065396, 12316563687, 0⟩, ⟨36, 285, 2, 4972620, 5846158, 5489607271, 4808833896, 0⟩, ⟨5, 235, 1, 5846159, 6000000, 95129685301, 94900829529, 0⟩]
private def mask_g13_1_20 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (337155, 50643151, 16435627, 9102626039)
  | 36 => (480150, 78538020, 27115440, 15278372670)
  | 51 => (405121, 64584020, 21069900, 12313291380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_20 : checkProfileCanon false 20 13 1 ivs_g13_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_20) (mask := mask_g13_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_1_36.symm | inr hi => subst hi; exact hpT_g13_1_51.symm)
    (by intro i hi; unfold mask_g13_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_1_20_36.symm | inr hi => subst hi; exact hst_g13_1_20_51.symm)
    (by decide +kernel)

private theorem hst_g13_1_21_5 : statsWU 263 75 42 = (335673, 50251903, 16361774, 8999336567) := groupStats_263_75_42
private theorem hst_g13_1_21_36 : statsWU 284 87 46 = (478170, 77973720, 27000930, 15117547170) := groupStats_284_87_46
private theorem hst_g13_1_21_51 : statsWU 279 80 42 = (403440, 64113340, 20980520, 12181500980) := groupStats_279_80_42
private def ivs_g13_1_21 : List AQInterval := [⟨5, 245, 2, 2726478, 3582948, 50288752442, 49455254688, 0⟩, ⟨5, 253, 2, 3582949, 4333820, 0, 0, 0⟩, ⟨51, 273, 2, 4333821, 5133701, 0, 0, 0⟩, ⟨36, 287, 2, 5133702, 5964706, 0, 0, 0⟩, ⟨5, 236, 1, 5964707, 6000000, 144400184627, 144146437923, 0⟩]
private def mask_g13_1_21 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (335673, 50251903, 16361774, 8999336567)
  | 36 => (478170, 77973720, 27000930, 15117547170)
  | 51 => (403440, 64113340, 20980520, 12181500980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_21 : checkProfileCanon false 21 13 1 ivs_g13_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_21) (mask := mask_g13_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_1_36.symm | inr hi => subst hi; exact hpT_g13_1_51.symm)
    (by intro i hi; unfold mask_g13_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_21_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_1_21_36.symm | inr hi => subst hi; exact hst_g13_1_21_51.symm)
    (by decide +kernel)

private theorem hst_g13_1_22_5 : statsWU 262 75 42 = (334191, 49862137, 16287921, 8896828109) := groupStats_262_75_42
private theorem hst_g13_1_22_36 : statsWU 283 87 46 = (476190, 77411400, 26886420, 14957848290) := groupStats_283_87_46
private theorem hst_g13_1_22_51 : statsWU 278 80 42 = (401759, 63644341, 20891140, 12050650259) := groupStats_278_80_42
private def ivs_g13_1_22 : List AQInterval := [⟨5, 248, 2, 2857549, 3776876, 44398666582, 43685314225, 0⟩, ⟨51, 265, 2, 3776877, 4516511, 28483832949, 27722240814, 0⟩, ⟨36, 278, 2, 4516512, 5346484, 24665810818, 23872224548, 0⟩, ⟨36, 288, 2, 5346485, 6000000, 0, 0, 0⟩]
private def mask_g13_1_22 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334191, 49862137, 16287921, 8896828109)
  | 36 => (476190, 77411400, 26886420, 14957848290)
  | 51 => (401759, 63644341, 20891140, 12050650259)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_22 : checkProfileCanon false 22 13 1 ivs_g13_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_22) (mask := mask_g13_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_1_36.symm | inr hi => subst hi; exact hpT_g13_1_51.symm)
    (by intro i hi; unfold mask_g13_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_1_22_36.symm | inr hi => subst hi; exact hst_g13_1_22_51.symm)
    (by decide +kernel)

private theorem hst_g13_1_23_5 : statsWU 261 75 42 = (332709, 49473853, 16214068, 8795097701) := groupStats_261_75_42
private theorem hst_g13_1_23_36 : statsWU 282 87 46 = (474210, 76851060, 26771910, 14799272070) := groupStats_282_87_46
private theorem hst_g13_1_23_51 : statsWU 277 80 42 = (400078, 63177023, 20801760, 11920735855) := groupStats_277_80_42
private def ivs_g13_1_23 : List AQInterval := [⟨5, 250, 2, 2988620, 3944173, 34253412358, 33633745588, 0⟩, ⟨51, 268, 2, 3944174, 4710227, 27993183913, 27194929765, 0⟩, ⟨36, 280, 2, 4710228, 5556451, 0, 0, 0⟩, ⟨36, 289, 2, 5556452, 6000000, 0, 0, 0⟩]
private def mask_g13_1_23 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332709, 49473853, 16214068, 8795097701)
  | 36 => (474210, 76851060, 26771910, 14799272070)
  | 51 => (400078, 63177023, 20801760, 11920735855)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_23 : checkProfileCanon false 23 13 1 ivs_g13_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_23) (mask := mask_g13_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_1_36.symm | inr hi => subst hi; exact hpT_g13_1_51.symm)
    (by intro i hi; unfold mask_g13_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_1_23_36.symm | inr hi => subst hi; exact hst_g13_1_23_51.symm)
    (by decide +kernel)

private theorem hst_g13_1_24_5 : statsWU 260 75 42 = (331227, 49087051, 16140215, 8694142379) := groupStats_260_75_42
private theorem hst_g13_1_24_36 : statsWU 281 87 46 = (472230, 76292700, 26657400, 14641814550) := groupStats_281_87_46
private theorem hst_g13_1_24_51 : statsWU 276 80 42 = (398397, 62711386, 20712380, 11791754406) := groupStats_276_80_42
private def ivs_g13_1_24 : List AQInterval := [⟨5, 251, 2, 3119691, 4089624, 19851938221, 19306975172, 0⟩, ⟨51, 269, 2, 4089625, 4865151, 3463347455, 2891867831, 0⟩, ⟨36, 283, 2, 4865152, 5718039, 5006910443, 4333417657, 0⟩, ⟨36, 289, 2, 5718040, 6000000, 0, 0, 0⟩]
private def mask_g13_1_24 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331227, 49087051, 16140215, 8694142379)
  | 36 => (472230, 76292700, 26657400, 14641814550)
  | 51 => (398397, 62711386, 20712380, 11791754406)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_24 : checkProfileCanon false 24 13 1 ivs_g13_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_24) (mask := mask_g13_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_1_36.symm | inr hi => subst hi; exact hpT_g13_1_51.symm)
    (by intro i hi; unfold mask_g13_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_1_24_36.symm | inr hi => subst hi; exact hst_g13_1_24_51.symm)
    (by decide +kernel)

private theorem hst_g13_1_25_5 : statsWU 259 75 42 = (329745, 48701731, 16066362, 8593959179) := groupStats_259_75_42
private theorem hst_g13_1_25_36 : statsWU 280 87 46 = (470250, 75736320, 26542890, 14485471770) := groupStats_280_87_46
private theorem hst_g13_1_25_51 : statsWU 275 80 42 = (396716, 62247430, 20623000, 11663702550) := groupStats_275_80_42
private def ivs_g13_1_25 : List AQInterval := [⟨5, 253, 2, 3250762, 4231416, 11838047530, 11354619274, 0⟩, ⟨51, 271, 2, 4231417, 4996037, 0, 0, 0⟩, ⟨36, 285, 2, 4996038, 5795182, 9867347545, 9182004051, 0⟩, ⟨36, 289, 2, 5795183, 6000000, 0, 0, 0⟩]
private def mask_g13_1_25 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329745, 48701731, 16066362, 8593959179)
  | 36 => (470250, 75736320, 26542890, 14485471770)
  | 51 => (396716, 62247430, 20623000, 11663702550)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_25 : checkProfileCanon false 25 13 1 ivs_g13_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_25) (mask := mask_g13_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_1_36.symm | inr hi => subst hi; exact hpT_g13_1_51.symm)
    (by intro i hi; unfold mask_g13_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_1_25_36.symm | inr hi => subst hi; exact hst_g13_1_25_51.symm)
    (by decide +kernel)

private theorem hst_g13_1_26_5 : statsWU 258 75 42 = (328263, 48317893, 15992509, 8494545137) := groupStats_258_75_42
private theorem hst_g13_1_26_36 : statsWU 279 87 46 = (468270, 75181920, 26428380, 14330239770) := groupStats_279_87_46
private theorem hst_g13_1_26_51 : statsWU 274 80 42 = (395035, 61785155, 20533620, 11536576925) := groupStats_274_80_42
private def ivs_g13_1_26 : List AQInterval := [⟨5, 254, 2, 3381833, 4343150, 0, 0, 0⟩, ⟨51, 273, 2, 4343151, 5087450, 3679478140, 3105278057, 0⟩, ⟨36, 286, 2, 5087451, 5884075, 0, 0, 0⟩, ⟨36, 289, 2, 5884076, 6000000, 0, 0, 0⟩]
private def mask_g13_1_26 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328263, 48317893, 15992509, 8494545137)
  | 36 => (468270, 75181920, 26428380, 14330239770)
  | 51 => (395035, 61785155, 20533620, 11536576925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_26 : checkProfileCanon false 26 13 1 ivs_g13_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_26) (mask := mask_g13_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_1_36.symm | inr hi => subst hi; exact hpT_g13_1_51.symm)
    (by intro i hi; unfold mask_g13_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_1_26_36.symm | inr hi => subst hi; exact hst_g13_1_26_51.symm)
    (by decide +kernel)

private theorem hst_g13_1_27_5 : statsWU 257 75 42 = (326781, 47935537, 15918656, 8395897289) := groupStats_257_75_42
private theorem hst_g13_1_27_36 : statsWU 278 87 46 = (466290, 74629500, 26313870, 14176114590) := groupStats_278_87_46
private def ivs_g13_1_27 : List AQInterval := [⟨5, 257, 2, 3512904, 4433503, 793418313, 316139890, 0⟩, ⟨36, 276, 2, 4433504, 5161089, 29314414295, 28552314288, 0⟩, ⟨36, 287, 2, 5161090, 5920109, 1599299996, 802344574, 0⟩, ⟨36, 289, 2, 5920110, 6000000, 0, 0, 0⟩]
private def mask_g13_1_27 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g13_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (326781, 47935537, 15918656, 8395897289)
  | 36 => (466290, 74629500, 26313870, 14176114590)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_27 : checkProfileCanon false 27 13 1 ivs_g13_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_27) (mask := mask_g13_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_5.symm | inr hi => subst hi; exact hpT_g13_1_36.symm)
    (by intro i hi; unfold mask_g13_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_27_5.symm | inr hi => subst hi; exact hst_g13_1_27_36.symm)
    (by decide +kernel)

private theorem hst_g13_1_28_36 : statsWU 277 87 46 = (464310, 74079060, 26199360, 14023092270) := groupStats_277_87_46
private theorem hst_g13_1_28_51 : statsWU 272 80 42 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_42
private def ivs_g13_1_28 : List AQInterval := [⟨51, 267, 2, 3643975, 4453787, 54567789271, 53662755779, 0⟩, ⟨36, 276, 2, 4453788, 5165198, 25475417467, 24708396875, 0⟩, ⟨36, 286, 2, 5165199, 5870641, 0, 0, 0⟩, ⟨36, 290, 2, 5870642, 6000000, 0, 0, 0⟩]
private def mask_g13_1_28 (i : Nat) : Bool := (i == 36) || ((i == 51))
private def pSt_g13_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (464310, 74079060, 26199360, 14023092270)
  | 51 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_28 : checkProfileCanon false 28 13 1 ivs_g13_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_28) (mask := mask_g13_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_36.symm | inr hi => subst hi; exact hpT_g13_1_51.symm)
    (by intro i hi; unfold mask_g13_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_28_36.symm | inr hi => subst hi; exact hst_g13_1_28_51.symm)
    (by decide +kernel)

private theorem hst_g13_1_29_36 : statsWU 276 87 46 = (462330, 73530600, 26084850, 13871168850) := groupStats_276_87_46
private theorem hst_g13_1_29_51 : statsWU 271 80 42 = (389992, 60408416, 20265480, 11160723816) := groupStats_271_80_42
private def ivs_g13_1_29 : List AQInterval := [⟨51, 269, 2, 3775046, 4641362, 41222660188, 40459031834, 0⟩, ⟨36, 279, 2, 4641363, 5407696, 13870609575, 13101089334, 0⟩, ⟨36, 289, 2, 5407697, 5988646, 0, 0, 0⟩, ⟨36, 290, 2, 5988647, 6000000, 0, 0, 0⟩]
private def mask_g13_1_29 (i : Nat) : Bool := (i == 36) || ((i == 51))
private def pSt_g13_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (462330, 73530600, 26084850, 13871168850)
  | 51 => (389992, 60408416, 20265480, 11160723816)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_29 : checkProfileCanon false 29 13 1 ivs_g13_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_29) (mask := mask_g13_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_36.symm | inr hi => subst hi; exact hpT_g13_1_51.symm)
    (by intro i hi; unfold mask_g13_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_29_36.symm | inr hi => subst hi; exact hst_g13_1_29_51.symm)
    (by decide +kernel)

private theorem hst_g13_1_30_36 : statsWU 275 87 46 = (460350, 72984120, 25970340, 13720340370) := groupStats_275_87_46
private theorem hst_g13_1_30_51 : statsWU 270 80 42 = (388311, 59952865, 20176100, 11037269495) := groupStats_270_80_42
private def ivs_g13_1_30 : List AQInterval := [⟨51, 271, 2, 3906117, 4803188, 30339795175, 29602580285, 0⟩, ⟨36, 281, 2, 4803189, 5576905, 0, 0, 0⟩, ⟨36, 290, 2, 5576906, 6000000, 0, 0, 0⟩]
private def mask_g13_1_30 (i : Nat) : Bool := (i == 36) || ((i == 51))
private def pSt_g13_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (460350, 72984120, 25970340, 13720340370)
  | 51 => (388311, 59952865, 20176100, 11037269495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_30 : checkProfileCanon false 30 13 1 ivs_g13_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_30) (mask := mask_g13_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_36.symm | inr hi => subst hi; exact hpT_g13_1_51.symm)
    (by intro i hi; unfold mask_g13_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_30_36.symm | inr hi => subst hi; exact hst_g13_1_30_51.symm)
    (by decide +kernel)

private theorem hst_g13_1_31_36 : statsWU 274 87 46 = (458370, 72439620, 25855830, 13570602870) := groupStats_274_87_46
private theorem hst_g13_1_31_51 : statsWU 269 80 42 = (386630, 59498995, 20086720, 10914724595) := groupStats_269_80_42
private def ivs_g13_1_31 : List AQInterval := [⟨51, 273, 2, 4037188, 4943787, 21328829980, 20512529536, 0⟩, ⟨36, 283, 2, 4943788, 5690268, 0, 0, 0⟩, ⟨36, 291, 2, 5690269, 6000000, 0, 0, 0⟩]
private def mask_g13_1_31 (i : Nat) : Bool := (i == 36) || ((i == 51))
private def pSt_g13_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (458370, 72439620, 25855830, 13570602870)
  | 51 => (386630, 59498995, 20086720, 10914724595)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_31 : checkProfileCanon false 31 13 1 ivs_g13_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_31) (mask := mask_g13_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_36.symm | inr hi => subst hi; exact hpT_g13_1_51.symm)
    (by intro i hi; unfold mask_g13_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_31_36.symm | inr hi => subst hi; exact hst_g13_1_31_51.symm)
    (by decide +kernel)

private theorem hst_g13_1_32_36 : statsWU 273 87 46 = (456390, 71897100, 25741320, 13421952390) := groupStats_273_87_46
private def ivs_g13_1_32 : List AQInterval := [⟨36, 274, 2, 4168259, 4733577, 77738738412, 75881218666, 0⟩, ⟨36, 280, 2, 4733578, 5491488, 3382340756, 2574164294, 0⟩, ⟨36, 290, 2, 5491489, 5987301, 0, 0, 0⟩, ⟨36, 291, 2, 5987302, 6000000, 0, 0, 0⟩]
private def mask_g13_1_32 (i : Nat) : Bool := (i == 36)
private def pSt_g13_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (456390, 71897100, 25741320, 13421952390)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_32 : checkProfileCanon false 32 13 1 ivs_g13_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_32) (mask := mask_g13_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_1_36.symm)
    (by intro i hi; unfold mask_g13_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_1_32_36.symm)
    (by decide +kernel)

private theorem hst_g13_1_33_36 : statsWU 272 87 46 = (454410, 71356560, 25626810, 13274384970) := groupStats_272_87_46
private theorem hst_g13_1_33_51 : statsWU 267 80 42 = (383268, 58596298, 19907960, 10672349610) := groupStats_267_80_42
private theorem hst_g13_1_33_55 : statsWU 177 58 30 = (134100, 13744875, 5028745, 1666908675) := groupStats_177_58_30
private def ivs_g13_1_33 : List AQInterval := [⟨51, 276, 2, 4299330, 5182614, 0, 0, 0⟩, ⟨36, 286, 2, 5182615, 5832913, 0, 0, 0⟩, ⟨36, 291, 2, 5832914, 5989621, 0, 0, 0⟩, ⟨55, 187, 1, 5989622, 6000000, 20882293681, 20522246331, 0⟩]
private def mask_g13_1_33 (i : Nat) : Bool := (i == 36) || ((i == 51) || ((i == 55)))
private def pSt_g13_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (454410, 71356560, 25626810, 13274384970)
  | 51 => (383268, 58596298, 19907960, 10672349610)
  | 55 => (134100, 13744875, 5028745, 1666908675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_33 : checkProfileCanon false 33 13 1 ivs_g13_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_33) (mask := mask_g13_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_1_51.symm | inr hi => subst hi; exact hpT_g13_1_55.symm)
    (by intro i hi; unfold mask_g13_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_33_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_1_33_51.symm | inr hi => subst hi; exact hst_g13_1_33_55.symm)
    (by decide +kernel)

private theorem hst_g13_1_34_0 : statsWU 157 58 31 = (116100, 10729875, 4335645, 1161297675) := groupStats_157_58_31
private theorem hst_g13_1_34_36 : statsWU 271 87 46 = (452430, 70818000, 25512300, 13127896650) := groupStats_271_87_46
private def ivs_g13_1_34 : List AQInterval := [⟨36, 279, 2, 4430401, 5276818, 35882510597, 34825796396, 0⟩, ⟨36, 287, 2, 5276819, 5870072, 0, 0, 0⟩, ⟨36, 291, 2, 5870073, 5974659, 0, 0, 0⟩, ⟨0, 169, 1, 5974660, 6000000, 0, 0, 0⟩]
private def mask_g13_1_34 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (116100, 10729875, 4335645, 1161297675)
  | 36 => (452430, 70818000, 25512300, 13127896650)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_34 : checkProfileCanon false 34 13 1 ivs_g13_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_34) (mask := mask_g13_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_0.symm | inr hi => subst hi; exact hpT_g13_1_36.symm)
    (by intro i hi; unfold mask_g13_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_34_0.symm | inr hi => subst hi; exact hst_g13_1_34_36.symm)
    (by decide +kernel)

private theorem hst_g13_1_35_0 : statsWU 156 58 31 = (115200, 10588575, 4300990, 1139113575) := groupStats_156_58_31
private theorem hst_g13_1_35_36 : statsWU 270 87 46 = (450450, 70281420, 25397790, 12982483470) := groupStats_270_87_46
private def ivs_g13_1_35 : List AQInterval := [⟨36, 281, 2, 4561472, 5456675, 21210123286, 20458291473, 0⟩, ⟨36, 289, 2, 5456676, 5930051, 0, 0, 0⟩, ⟨0, 170, 1, 5930052, 6000000, 0, 0, 0⟩]
private def mask_g13_1_35 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (115200, 10588575, 4300990, 1139113575)
  | 36 => (450450, 70281420, 25397790, 12982483470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_35 : checkProfileCanon false 35 13 1 ivs_g13_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_35) (mask := mask_g13_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_0.symm | inr hi => subst hi; exact hpT_g13_1_36.symm)
    (by intro i hi; unfold mask_g13_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_35_0.symm | inr hi => subst hi; exact hst_g13_1_35_36.symm)
    (by decide +kernel)

private theorem hst_g13_1_36_0 : statsWU 155 58 31 = (114300, 10448175, 4266335, 1117211175) := groupStats_155_58_31
private theorem hst_g13_1_36_36 : statsWU 269 87 46 = (448470, 69746820, 25283280, 12838141470) := groupStats_269_87_46
private def ivs_g13_1_36 : List AQInterval := [⟨36, 283, 2, 4692543, 5618340, 8639049096, 7851191926, 0⟩, ⟨36, 290, 2, 5618341, 5935511, 0, 0, 0⟩, ⟨0, 170, 1, 5935512, 6000000, 0, 0, 0⟩]
private def mask_g13_1_36 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (114300, 10448175, 4266335, 1117211175)
  | 36 => (448470, 69746820, 25283280, 12838141470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_36 : checkProfileCanon false 36 13 1 ivs_g13_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_36) (mask := mask_g13_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_0.symm | inr hi => subst hi; exact hpT_g13_1_36.symm)
    (by intro i hi; unfold mask_g13_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_36_0.symm | inr hi => subst hi; exact hst_g13_1_36_36.symm)
    (by decide +kernel)

private theorem hst_g13_1_37_0 : statsWU 154 58 31 = (113400, 10308675, 4231680, 1095588675) := groupStats_154_58_31
private theorem hst_g13_1_37_36 : statsWU 268 87 46 = (446490, 69214200, 25168770, 12694866690) := groupStats_268_87_46
private def ivs_g13_1_37 : List AQInterval := [⟨36, 286, 2, 4823614, 5764012, 5935786900, 5269997702, 0⟩, ⟨36, 290, 2, 5764013, 5920015, 0, 0, 0⟩, ⟨0, 170, 1, 5920016, 6000000, 0, 0, 0⟩]
private def mask_g13_1_37 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (113400, 10308675, 4231680, 1095588675)
  | 36 => (446490, 69214200, 25168770, 12694866690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_37 : checkProfileCanon false 37 13 1 ivs_g13_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_37) (mask := mask_g13_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_0.symm | inr hi => subst hi; exact hpT_g13_1_36.symm)
    (by intro i hi; unfold mask_g13_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_37_0.symm | inr hi => subst hi; exact hst_g13_1_37_36.symm)
    (by decide +kernel)

private theorem hst_g13_1_38_0 : statsWU 153 58 31 = (112500, 10170075, 4197025, 1074244275) := groupStats_153_58_31
private theorem hst_g13_1_38_36 : statsWU 267 87 46 = (444510, 68683560, 25054260, 12552655170) := groupStats_267_87_46
private def ivs_g13_1_38 : List AQInterval := [⟨36, 288, 2, 4954685, 5861601, 0, 0, 0⟩, ⟨0, 170, 1, 5861602, 6000000, 0, 0, 0⟩]
private def mask_g13_1_38 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (112500, 10170075, 4197025, 1074244275)
  | 36 => (444510, 68683560, 25054260, 12552655170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_38 : checkProfileCanon false 38 13 1 ivs_g13_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_38) (mask := mask_g13_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_0.symm | inr hi => subst hi; exact hpT_g13_1_36.symm)
    (by intro i hi; unfold mask_g13_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_38_0.symm | inr hi => subst hi; exact hst_g13_1_38_36.symm)
    (by decide +kernel)

private theorem hst_g13_1_39_0 : statsWU 152 58 31 = (111600, 10032375, 4162370, 1053176175) := groupStats_152_58_31
private theorem hst_g13_1_39_36 : statsWU 266 87 46 = (442530, 68154900, 24939750, 12411502950) := groupStats_266_87_46
private def ivs_g13_1_39 : List AQInterval := [⟨36, 290, 2, 5085756, 5879532, 0, 0, 0⟩, ⟨0, 171, 1, 5879533, 6000000, 0, 0, 0⟩]
private def mask_g13_1_39 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (111600, 10032375, 4162370, 1053176175)
  | 36 => (442530, 68154900, 24939750, 12411502950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_39 : checkProfileCanon false 39 13 1 ivs_g13_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_39) (mask := mask_g13_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_0.symm | inr hi => subst hi; exact hpT_g13_1_36.symm)
    (by intro i hi; unfold mask_g13_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_39_0.symm | inr hi => subst hi; exact hst_g13_1_39_36.symm)
    (by decide +kernel)

private theorem hst_g13_1_40_0 : statsWU 151 58 31 = (110700, 9895575, 4127715, 1032382575) := groupStats_151_58_31
private theorem hst_g13_1_40_36 : statsWU 265 87 46 = (440550, 67628220, 24825240, 12271406070) := groupStats_265_87_46
private def ivs_g13_1_40 : List AQInterval := [⟨36, 290, 2, 5216827, 5852269, 0, 0, 0⟩, ⟨0, 171, 1, 5852270, 6000000, 1140709509, 1062406121, 0⟩]
private def mask_g13_1_40 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (110700, 9895575, 4127715, 1032382575)
  | 36 => (440550, 67628220, 24825240, 12271406070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_40 : checkProfileCanon false 40 13 1 ivs_g13_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_40) (mask := mask_g13_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_0.symm | inr hi => subst hi; exact hpT_g13_1_36.symm)
    (by intro i hi; unfold mask_g13_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_40_0.symm | inr hi => subst hi; exact hst_g13_1_40_36.symm)
    (by decide +kernel)

private theorem hst_g13_1_41_18 : statsWU 150 53 29 = (94122, 8258670, 3214764, 852121368) := groupStats_150_53_29
private theorem hst_g13_1_41_36 : statsWU 264 87 46 = (438570, 67103520, 24710730, 12132360570) := groupStats_264_87_46
private def ivs_g13_1_41 : List AQInterval := [⟨36, 289, 2, 5347898, 5826330, 0, 0, 0⟩, ⟨18, 172, 1, 5826331, 6000000, 0, 0, 0⟩]
private def mask_g13_1_41 (i : Nat) : Bool := (i == 18) || ((i == 36))
private def pSt_g13_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 18 => (94122, 8258670, 3214764, 852121368)
  | 36 => (438570, 67103520, 24710730, 12132360570)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_1_41 : checkProfileCanon false 41 13 1 ivs_g13_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_1) (ySt := yStLit) (pSt := pSt_g13_1_41) (mask := mask_g13_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_1_18.symm | inr hi => subst hi; exact hpT_g13_1_36.symm)
    (by intro i hi; unfold mask_g13_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_1_41_18.symm | inr hi => subst hi; exact hst_g13_1_41_36.symm)
    (by decide +kernel)

theorem groupLo_13_1_ok (d : Nat) (hd1 : 12 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 13 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
  | 9 => omega
  | 10 => omega
  | 11 => omega
  | 12 => exact ⟨ivs_g13_1_12, hpr_g13_1_12⟩
  | 13 => exact ⟨ivs_g13_1_13, hpr_g13_1_13⟩
  | 14 => exact ⟨ivs_g13_1_14, hpr_g13_1_14⟩
  | 15 => exact ⟨ivs_g13_1_15, hpr_g13_1_15⟩
  | 16 => exact ⟨ivs_g13_1_16, hpr_g13_1_16⟩
  | 17 => exact ⟨ivs_g13_1_17, hpr_g13_1_17⟩
  | 18 => exact ⟨ivs_g13_1_18, hpr_g13_1_18⟩
  | 19 => exact ⟨ivs_g13_1_19, hpr_g13_1_19⟩
  | 20 => exact ⟨ivs_g13_1_20, hpr_g13_1_20⟩
  | 21 => exact ⟨ivs_g13_1_21, hpr_g13_1_21⟩
  | 22 => exact ⟨ivs_g13_1_22, hpr_g13_1_22⟩
  | 23 => exact ⟨ivs_g13_1_23, hpr_g13_1_23⟩
  | 24 => exact ⟨ivs_g13_1_24, hpr_g13_1_24⟩
  | 25 => exact ⟨ivs_g13_1_25, hpr_g13_1_25⟩
  | 26 => exact ⟨ivs_g13_1_26, hpr_g13_1_26⟩
  | 27 => exact ⟨ivs_g13_1_27, hpr_g13_1_27⟩
  | 28 => exact ⟨ivs_g13_1_28, hpr_g13_1_28⟩
  | 29 => exact ⟨ivs_g13_1_29, hpr_g13_1_29⟩
  | 30 => exact ⟨ivs_g13_1_30, hpr_g13_1_30⟩
  | 31 => exact ⟨ivs_g13_1_31, hpr_g13_1_31⟩
  | 32 => exact ⟨ivs_g13_1_32, hpr_g13_1_32⟩
  | 33 => exact ⟨ivs_g13_1_33, hpr_g13_1_33⟩
  | 34 => exact ⟨ivs_g13_1_34, hpr_g13_1_34⟩
  | 35 => exact ⟨ivs_g13_1_35, hpr_g13_1_35⟩
  | 36 => exact ⟨ivs_g13_1_36, hpr_g13_1_36⟩
  | 37 => exact ⟨ivs_g13_1_37, hpr_g13_1_37⟩
  | 38 => exact ⟨ivs_g13_1_38, hpr_g13_1_38⟩
  | 39 => exact ⟨ivs_g13_1_39, hpr_g13_1_39⟩
  | 40 => exact ⟨ivs_g13_1_40, hpr_g13_1_40⟩
  | 41 => exact ⟨ivs_g13_1_41, hpr_g13_1_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
