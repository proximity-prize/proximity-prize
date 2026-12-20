import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup8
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

private abbrev pB_g13_5_0 := baseRank_58_27
private abbrev pT_g13_5_0 := tailRank_58_27
private theorem hpT_g13_5_0 : buildWUTables 58 27 = (pB_g13_5_0, pT_g13_5_0) := rank_eq_58_27
private abbrev pB_g13_5_3 := baseRank_42_20
private abbrev pT_g13_5_3 := tailRank_42_20
private theorem hpT_g13_5_3 : buildWUTables 42 20 = (pB_g13_5_3, pT_g13_5_3) := rank_eq_42_20
private abbrev pB_g13_5_5 := baseRank_75_38
private abbrev pT_g13_5_5 := tailRank_75_38
private theorem hpT_g13_5_5 : buildWUTables 75 38 = (pB_g13_5_5, pT_g13_5_5) := rank_eq_75_38
private abbrev pB_g13_5_6 := baseRank_64_33
private abbrev pT_g13_5_6 := tailRank_64_33
private theorem hpT_g13_5_6 : buildWUTables 64 33 = (pB_g13_5_6, pT_g13_5_6) := rank_eq_64_33
private abbrev pB_g13_5_14 := baseRank_66_31
private abbrev pT_g13_5_14 := tailRank_66_31
private theorem hpT_g13_5_14 : buildWUTables 66 31 = (pB_g13_5_14, pT_g13_5_14) := rank_eq_66_31
private abbrev pB_g13_5_16 := baseRank_47_22
private abbrev pT_g13_5_16 := tailRank_47_22
private theorem hpT_g13_5_16 : buildWUTables 47 22 = (pB_g13_5_16, pT_g13_5_16) := rank_eq_47_22
private abbrev pB_g13_5_18 := baseRank_53_25
private abbrev pT_g13_5_18 := tailRank_53_25
private theorem hpT_g13_5_18 : buildWUTables 53 25 = (pB_g13_5_18, pT_g13_5_18) := rank_eq_53_25
private abbrev pB_g13_5_19 := baseRank_71_33
private abbrev pT_g13_5_19 := tailRank_71_33
private theorem hpT_g13_5_19 : buildWUTables 71 33 = (pB_g13_5_19, pT_g13_5_19) := rank_eq_71_33
private abbrev pB_g13_5_36 := baseRank_87_42
private abbrev pT_g13_5_36 := tailRank_87_42
private theorem hpT_g13_5_36 : buildWUTables 87 42 = (pB_g13_5_36, pT_g13_5_36) := rank_eq_87_42
private abbrev pB_g13_5_51 := baseRank_80_38
private abbrev pT_g13_5_51 := tailRank_80_38
private theorem hpT_g13_5_51 : buildWUTables 80 38 = (pB_g13_5_51, pT_g13_5_51) := rank_eq_80_38
private abbrev pB_g13_5_55 := baseRank_58_26
private abbrev pT_g13_5_55 := tailRank_58_26
private theorem hpT_g13_5_55 : buildWUTables 58 26 = (pB_g13_5_55, pT_g13_5_55) := rank_eq_58_26
private def pTbl_g13_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g13_5_0, pT_g13_5_0)
  | 3 => (pB_g13_5_3, pT_g13_5_3)
  | 5 => (pB_g13_5_5, pT_g13_5_5)
  | 6 => (pB_g13_5_6, pT_g13_5_6)
  | 14 => (pB_g13_5_14, pT_g13_5_14)
  | 16 => (pB_g13_5_16, pT_g13_5_16)
  | 18 => (pB_g13_5_18, pT_g13_5_18)
  | 19 => (pB_g13_5_19, pT_g13_5_19)
  | 36 => (pB_g13_5_36, pT_g13_5_36)
  | 51 => (pB_g13_5_51, pT_g13_5_51)
  | 55 => (pB_g13_5_55, pT_g13_5_55)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g13_5_8_14 : statsWU 266 66 31 = (269568, 40189152, 11574816, 7247696352) := groupStats_266_66_31
private def ivs_g13_5_8 : List AQInterval := [⟨14, 219, 2, 1022555, 2026174, 75597455203, 74498332078, 0⟩, ⟨14, 229, 2, 2026175, 3121713, 14322612486, 13859253745, 0⟩, ⟨14, 242, 2, 3121714, 3778563, 0, 0, 0⟩, ⟨14, 213, 1, 3778564, 6000000, 0, 0, 0⟩]
private def mask_g13_5_8 (i : Nat) : Bool := (i == 14)
private def pSt_g13_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (269568, 40189152, 11574816, 7247696352)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_8 : checkProfileCanon false 8 13 5 ivs_g13_5_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_8) (mask := mask_g13_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_8_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_9_14 : statsWU 265 66 31 = (268416, 39882720, 11524400, 7166185440) := groupStats_265_66_31
private def ivs_g13_5_9 : List AQInterval := [⟨14, 221, 2, 1153626, 2278219, 61972812165, 61170686247, 0⟩, ⟨14, 232, 2, 2278220, 3357071, 2705476097, 2332028410, 0⟩, ⟨14, 243, 2, 3357072, 3771100, 0, 0, 0⟩, ⟨14, 217, 1, 3771101, 6000000, 136213524784, 136019452839, 0⟩]
private def mask_g13_5_9 (i : Nat) : Bool := (i == 14)
private def pSt_g13_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (268416, 39882720, 11524400, 7166185440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_9 : checkProfileCanon false 9 13 5 ivs_g13_5_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_9) (mask := mask_g13_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_9_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_10_5 : statsWU 274 75 38 = (351975, 54637141, 17174157, 10179128609) := groupStats_274_75_38
private theorem hst_g13_5_10_36 : statsWU 295 87 42 = (499445, 84204449, 28216858, 16932313949) := groupStats_295_87_42
private def ivs_g13_5_10 : List AQInterval := [⟨36, 261, 3, 1284697, 2277430, 934677140, 0, 0⟩, ⟨36, 263, 3, 2277431, 2310503, 0, 0, 0⟩, ⟨5, 234, 2, 2310504, 2632686, 84310950119, 79333189571, 0⟩, ⟨5, 241, 2, 2632687, 3376508, 56771612523, 55760499909, 0⟩, ⟨5, 251, 2, 3376509, 4288897, 1467419358, 982364848, 0⟩, ⟨5, 221, 1, 4288898, 6000000, 0, 0, 0⟩]
private def mask_g13_5_10 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g13_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (351975, 54637141, 17174157, 10179128609)
  | 36 => (499445, 84204449, 28216858, 16932313949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_10 : checkProfileCanon false 10 13 5 ivs_g13_5_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_10) (mask := mask_g13_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_5.symm | inr hi => subst hi; exact hpT_g13_5_36.symm)
    (by intro i hi; unfold mask_g13_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_10_5.symm | inr hi => subst hi; exact hst_g13_5_10_36.symm)
    (by decide +kernel)

private theorem hst_g13_5_11_3 : statsWU 180 42 20 = (77280, 7747159, 2110318, 944606159) := groupStats_180_42_20
private theorem hst_g13_5_11_5 : statsWU 273 75 38 = (350493, 54231073, 17100304, 10067865977) := groupStats_273_75_38
private theorem hst_g13_5_11_6 : statsWU 258 64 33 = (247203, 35745699, 10309904, 6252712389) := groupStats_258_64_33
private theorem hst_g13_5_11_19 : statsWU 256 71 33 = (293709, 42660293, 13527563, 7429743971) := groupStats_256_71_33
private def ivs_g13_5_11 : List AQInterval := [⟨6, 224, 2, 1415768, 2820524, 19483757685, 19025131249, 0⟩, ⟨19, 232, 2, 2820525, 3733021, 9179417616, 8710683729, 0⟩, ⟨3, 163, 1, 3733022, 4907245, 2989525706, 2926889558, 0⟩, ⟨5, 217, 1, 4907246, 6000000, 0, 0, 0⟩]
private def mask_g13_5_11 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 6) || ((i == 19))))
private def pSt_g13_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (77280, 7747159, 2110318, 944606159)
  | 5 => (350493, 54231073, 17100304, 10067865977)
  | 6 => (247203, 35745699, 10309904, 6252712389)
  | 19 => (293709, 42660293, 13527563, 7429743971)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_11 : checkProfileCanon false 11 13 5 ivs_g13_5_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_11) (mask := mask_g13_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_6.symm | inr hi => subst hi; exact hpT_g13_5_19.symm)
    (by intro i hi; unfold mask_g13_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_11_6.symm | inr hi => subst hi; exact hst_g13_5_11_19.symm)
    (by decide +kernel)

private theorem hst_g13_5_12_3 : statsWU 179 42 20 = (76797, 7660219, 2096885, 928956959) := groupStats_179_42_20
private theorem hst_g13_5_12_5 : statsWU 272 75 38 = (349011, 53826487, 17026451, 9957413999) := groupStats_272_75_38
private theorem hst_g13_5_12_6 : statsWU 257 64 33 = (246114, 35464737, 10263616, 6180224193) := groupStats_257_64_33
private theorem hst_g13_5_12_19 : statsWU 255 71 33 = (292383, 42320837, 13465156, 7342843235) := groupStats_255_71_33
private def ivs_g13_5_12 : List AQInterval := [⟨6, 226, 2, 1546839, 2937390, 15166121567, 14750014120, 0⟩, ⟨19, 233, 2, 2937391, 3831171, 0, 0, 0⟩, ⟨3, 163, 1, 3831172, 4964007, 316534972, 254235331, 0⟩, ⟨5, 219, 1, 4964008, 6000000, 0, 0, 0⟩]
private def mask_g13_5_12 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 6) || ((i == 19))))
private def pSt_g13_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (76797, 7660219, 2096885, 928956959)
  | 5 => (349011, 53826487, 17026451, 9957413999)
  | 6 => (246114, 35464737, 10263616, 6180224193)
  | 19 => (292383, 42320837, 13465156, 7342843235)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_12 : checkProfileCanon false 12 13 5 ivs_g13_5_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_12) (mask := mask_g13_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_6.symm | inr hi => subst hi; exact hpT_g13_5_19.symm)
    (by intro i hi; unfold mask_g13_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_12_6.symm | inr hi => subst hi; exact hst_g13_5_12_19.symm)
    (by decide +kernel)

private theorem hst_g13_5_13_3 : statsWU 178 42 20 = (76314, 7573762, 2083452, 913481156) := groupStats_178_42_20
private theorem hst_g13_5_13_5 : statsWU 271 75 38 = (347529, 53423383, 16952598, 9847769711) := groupStats_271_75_38
private theorem hst_g13_5_13_6 : statsWU 256 64 33 = (245025, 35184864, 10217328, 6108296832) := groupStats_256_64_33
private theorem hst_g13_5_13_19 : statsWU 254 71 33 = (291057, 41982707, 13402749, 7256620085) := groupStats_254_71_33
private def ivs_g13_5_13 : List AQInterval := [⟨6, 227, 2, 1677910, 3048353, 6561135756, 6181220847, 0⟩, ⟨19, 235, 2, 3048354, 3916784, 3427252982, 3016366941, 0⟩, ⟨3, 164, 1, 3916785, 5031213, 763223407, 701075206, 0⟩, ⟨5, 221, 1, 5031214, 6000000, 0, 0, 0⟩]
private def mask_g13_5_13 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 6) || ((i == 19))))
private def pSt_g13_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (76314, 7573762, 2083452, 913481156)
  | 5 => (347529, 53423383, 16952598, 9847769711)
  | 6 => (245025, 35184864, 10217328, 6108296832)
  | 19 => (291057, 41982707, 13402749, 7256620085)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_13 : checkProfileCanon false 13 13 5 ivs_g13_5_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_13) (mask := mask_g13_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_6.symm | inr hi => subst hi; exact hpT_g13_5_19.symm)
    (by intro i hi; unfold mask_g13_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_13_6.symm | inr hi => subst hi; exact hst_g13_5_13_19.symm)
    (by decide +kernel)

private theorem hst_g13_5_14_3 : statsWU 177 42 20 = (75831, 7487788, 2070019, 898177784) := groupStats_177_42_20
private theorem hst_g13_5_14_5 : statsWU 270 75 38 = (346047, 53021761, 16878745, 9738930149) := groupStats_270_75_38
private theorem hst_g13_5_14_6 : statsWU 255 64 33 = (243936, 34906080, 10171040, 6036928128) := groupStats_255_64_33
private def ivs_g13_5_14 : List AQInterval := [⟨6, 229, 2, 1808981, 3154662, 2740067484, 2392158764, 0⟩, ⟨5, 248, 2, 3154663, 4001772, 19419994974, 18868565777, 0⟩, ⟨3, 165, 1, 4001773, 5064333, 1812006918, 1750186558, 0⟩, ⟨5, 224, 1, 5064334, 6000000, 0, 0, 0⟩]
private def mask_g13_5_14 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 6)))
private def pSt_g13_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (75831, 7487788, 2070019, 898177784)
  | 5 => (346047, 53021761, 16878745, 9738930149)
  | 6 => (243936, 34906080, 10171040, 6036928128)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_14 : checkProfileCanon false 14 13 5 ivs_g13_5_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_14) (mask := mask_g13_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_5.symm | inr hi => subst hi; exact hpT_g13_5_6.symm)
    (by intro i hi; unfold mask_g13_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_14_5.symm | inr hi => subst hi; exact hst_g13_5_14_6.symm)
    (by decide +kernel)

private theorem hst_g13_5_15_3 : statsWU 176 42 20 = (75348, 7402297, 2056586, 883045877) := groupStats_176_42_20
private theorem hst_g13_5_15_5 : statsWU 269 75 38 = (344565, 52621621, 16804892, 9630892349) := groupStats_269_75_38
private theorem hst_g13_5_15_14 : statsWU 259 66 31 = (261504, 38068320, 11221904, 6689885280) := groupStats_259_66_31
private def ivs_g13_5_15 : List AQInterval := [⟨14, 233, 2, 1940052, 3232069, 18913025699, 18464506686, 0⟩, ⟨5, 249, 2, 3232070, 4065427, 16869987872, 16303250124, 0⟩, ⟨3, 165, 1, 4065428, 5104360, 0, 0, 0⟩, ⟨5, 227, 1, 5104361, 6000000, 0, 0, 0⟩]
private def mask_g13_5_15 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 14)))
private def pSt_g13_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (75348, 7402297, 2056586, 883045877)
  | 5 => (344565, 52621621, 16804892, 9630892349)
  | 14 => (261504, 38068320, 11221904, 6689885280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_15 : checkProfileCanon false 15 13 5 ivs_g13_5_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_15) (mask := mask_g13_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_5.symm | inr hi => subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_15_5.symm | inr hi => subst hi; exact hst_g13_5_15_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_16_3 : statsWU 175 42 20 = (74865, 7317289, 2043153, 868084469) := groupStats_175_42_20
private theorem hst_g13_5_16_5 : statsWU 268 75 38 = (343083, 52222963, 16731039, 9523653347) := groupStats_268_75_38
private theorem hst_g13_5_16_14 : statsWU 258 66 31 = (260352, 37769952, 11171488, 6612607968) := groupStats_258_66_31
private def ivs_g13_5_16 : List AQInterval := [⟨14, 235, 2, 2071123, 3349172, 14145606349, 13701908633, 0⟩, ⟨5, 250, 2, 3349173, 4184237, 2951209131, 2466143852, 0⟩, ⟨3, 166, 1, 4184238, 5162215, 27211077, 0, 0⟩, ⟨5, 231, 1, 5162216, 6000000, 61304094800, 61114699540, 0⟩]
private def mask_g13_5_16 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 14)))
private def pSt_g13_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (74865, 7317289, 2043153, 868084469)
  | 5 => (343083, 52222963, 16731039, 9523653347)
  | 14 => (260352, 37769952, 11171488, 6612607968)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_16 : checkProfileCanon false 16 13 5 ivs_g13_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_16) (mask := mask_g13_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_5.symm | inr hi => subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_16_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_16_5.symm | inr hi => subst hi; exact hst_g13_5_16_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_17_3 : statsWU 174 42 20 = (74382, 7232764, 2029720, 853292594) := groupStats_174_42_20
private theorem hst_g13_5_17_5 : statsWU 267 75 38 = (341601, 51825787, 16657186, 9417210179) := groupStats_267_75_38
private theorem hst_g13_5_17_14 : statsWU 257 66 31 = (259200, 37472736, 11121072, 6535926240) := groupStats_257_66_31
private def ivs_g13_5_17 : List AQInterval := [⟨14, 236, 2, 2202194, 3461138, 5059130361, 4687689542, 0⟩, ⟨5, 252, 2, 3461139, 4262147, 8795681151, 8308093612, 0⟩, ⟨3, 166, 1, 4262148, 5141279, 0, 0, 0⟩, ⟨5, 235, 1, 5141280, 6000000, 194913545456, 194626721400, 0⟩]
private def mask_g13_5_17 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 14)))
private def pSt_g13_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (74382, 7232764, 2029720, 853292594)
  | 5 => (341601, 51825787, 16657186, 9417210179)
  | 14 => (259200, 37472736, 11121072, 6535926240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_17 : checkProfileCanon false 17 13 5 ivs_g13_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_17) (mask := mask_g13_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_5.symm | inr hi => subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_17_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_17_5.symm | inr hi => subst hi; exact hst_g13_5_17_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_18_5 : statsWU 266 75 38 = (340119, 51430093, 16583333, 9311559881) := groupStats_266_75_38
private theorem hst_g13_5_18_14 : statsWU 256 66 31 = (258048, 37176672, 11070656, 6459837792) := groupStats_256_66_31
private theorem hst_g13_5_18_16 : statsWU 173 47 22 = (89999, 8812427, 2740404, 1037254621) := groupStats_173_47_22
private def ivs_g13_5_18 : List AQInterval := [⟨14, 238, 2, 2333265, 3546135, 1975334226, 1609699903, 0⟩, ⟨5, 253, 2, 3546136, 4325347, 5327169649, 4839655124, 0⟩, ⟨16, 165, 1, 4325348, 5344841, 5630901782, 5548564615, 0⟩, ⟨5, 235, 1, 5344842, 6000000, 179993536153, 179713456629, 0⟩]
private def mask_g13_5_18 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 16)))
private def pSt_g13_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340119, 51430093, 16583333, 9311559881)
  | 14 => (258048, 37176672, 11070656, 6459837792)
  | 16 => (89999, 8812427, 2740404, 1037254621)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_18 : checkProfileCanon false 18 13 5 ivs_g13_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_18) (mask := mask_g13_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_14.symm | inr hi => subst hi; exact hpT_g13_5_16.symm)
    (by intro i hi; unfold mask_g13_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_18_14.symm | inr hi => subst hi; exact hst_g13_5_18_16.symm)
    (by decide +kernel)

private theorem hst_g13_5_19_5 : statsWU 265 75 38 = (338637, 51035881, 16509480, 9206699489) := groupStats_265_75_38
private theorem hst_g13_5_19_36 : statsWU 286 87 42 = (481643, 79024067, 27187825, 15424704107) := groupStats_286_87_42
private theorem hst_g13_5_19_51 : statsWU 281 80 38 = (405834, 64901018, 21082568, 12416364896) := groupStats_281_80_38
private def ivs_g13_5_19 : List AQInterval := [⟨5, 239, 2, 2464336, 2955922, 81947026970, 77593101062, 0⟩, ⟨5, 245, 2, 2955923, 3709558, 32739707107, 31943602298, 0⟩, ⟨51, 265, 2, 3709559, 4500225, 33351225635, 32621166427, 0⟩, ⟨36, 278, 2, 4500226, 5370903, 20212132475, 19426287331, 0⟩, ⟨36, 288, 2, 5370904, 6000000, 0, 0, 0⟩]
private def mask_g13_5_19 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (338637, 51035881, 16509480, 9206699489)
  | 36 => (481643, 79024067, 27187825, 15424704107)
  | 51 => (405834, 64901018, 21082568, 12416364896)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_19 : checkProfileCanon false 19 13 5 ivs_g13_5_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_19) (mask := mask_g13_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_36.symm | inr hi => subst hi; exact hpT_g13_5_51.symm)
    (by intro i hi; unfold mask_g13_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_19_36.symm | inr hi => subst hi; exact hst_g13_5_19_51.symm)
    (by decide +kernel)

private theorem hst_g13_5_20_5 : statsWU 264 75 38 = (337155, 50643151, 16435627, 9102626039) := groupStats_264_75_38
private theorem hst_g13_5_20_36 : statsWU 285 87 42 = (479665, 78458359, 27073488, 15262911619) := groupStats_285_87_42
private theorem hst_g13_5_20_51 : statsWU 280 80 38 = (404157, 64429781, 20993505, 12283947299) := groupStats_280_80_38
private def ivs_g13_5_20 : List AQInterval := [⟨5, 243, 2, 2595407, 3365751, 64518108878, 63522897796, 0⟩, ⟨5, 250, 2, 3365752, 4151290, 4347016771, 3861355186, 0⟩, ⟨51, 271, 2, 4151291, 4977391, 5917331009, 5343244909, 0⟩, ⟨36, 285, 2, 4977392, 5853853, 0, 0, 0⟩, ⟨5, 235, 1, 5853854, 6000000, 76826067879, 76605258220, 0⟩]
private def mask_g13_5_20 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (337155, 50643151, 16435627, 9102626039)
  | 36 => (479665, 78458359, 27073488, 15262911619)
  | 51 => (404157, 64429781, 20993505, 12283947299)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_20 : checkProfileCanon false 20 13 5 ivs_g13_5_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_20) (mask := mask_g13_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_36.symm | inr hi => subst hi; exact hpT_g13_5_51.symm)
    (by intro i hi; unfold mask_g13_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_20_36.symm | inr hi => subst hi; exact hst_g13_5_20_51.symm)
    (by decide +kernel)

private theorem hst_g13_5_21_5 : statsWU 263 75 38 = (335673, 50251903, 16361774, 8999336567) := groupStats_263_75_38
private theorem hst_g13_5_21_36 : statsWU 284 87 42 = (477687, 77894629, 26959151, 15102248569) := groupStats_284_87_42
private def ivs_g13_5_21 : List AQInterval := [⟨5, 245, 2, 2726478, 3582948, 50288752442, 49455254688, 0⟩, ⟨5, 253, 2, 3582949, 4333820, 0, 0, 0⟩, ⟨36, 275, 2, 4333821, 5116424, 30253649743, 29350105471, 0⟩, ⟨36, 286, 2, 5116425, 5898856, 0, 0, 0⟩, ⟨5, 237, 1, 5898857, 6000000, 150543246513, 150275286163, 0⟩]
private def mask_g13_5_21 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g13_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (335673, 50251903, 16361774, 8999336567)
  | 36 => (477687, 77894629, 26959151, 15102248569)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_21 : checkProfileCanon false 21 13 5 ivs_g13_5_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_21) (mask := mask_g13_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_5.symm | inr hi => subst hi; exact hpT_g13_5_36.symm)
    (by intro i hi; unfold mask_g13_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_21_5.symm | inr hi => subst hi; exact hst_g13_5_21_36.symm)
    (by decide +kernel)

private theorem hst_g13_5_22_5 : statsWU 262 75 38 = (334191, 49862137, 16287921, 8896828109) := groupStats_262_75_38
private theorem hst_g13_5_22_36 : statsWU 283 87 42 = (475709, 77332877, 26844814, 14942711001) := groupStats_283_87_42
private theorem hst_g13_5_22_51 : statsWU 278 80 38 = (400803, 63492338, 20815379, 12021931142) := groupStats_278_80_38
private def ivs_g13_5_22 : List AQInterval := [⟨5, 248, 2, 2857549, 3776876, 44398666582, 43685314225, 0⟩, ⟨51, 265, 2, 3776877, 4531573, 19930125975, 19170314291, 0⟩, ⟨36, 278, 2, 4531574, 5374945, 14613041860, 13947147388, 0⟩, ⟨36, 289, 2, 5374946, 6000000, 0, 0, 0⟩]
private def mask_g13_5_22 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334191, 49862137, 16287921, 8896828109)
  | 36 => (475709, 77332877, 26844814, 14942711001)
  | 51 => (400803, 63492338, 20815379, 12021931142)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_22 : checkProfileCanon false 22 13 5 ivs_g13_5_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_22) (mask := mask_g13_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_36.symm | inr hi => subst hi; exact hpT_g13_5_51.symm)
    (by intro i hi; unfold mask_g13_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_22_36.symm | inr hi => subst hi; exact hst_g13_5_22_51.symm)
    (by decide +kernel)

private theorem hst_g13_5_23_5 : statsWU 261 75 38 = (332709, 49473853, 16214068, 8795097701) := groupStats_261_75_38
private theorem hst_g13_5_23_36 : statsWU 282 87 42 = (473731, 76773103, 26730477, 14784294959) := groupStats_282_87_42
private theorem hst_g13_5_23_51 : statsWU 277 80 38 = (399126, 63026132, 20726316, 11892325874) := groupStats_277_80_38
private def ivs_g13_5_23 : List AQInterval := [⟨5, 250, 2, 2988620, 3944173, 34253412358, 33633745588, 0⟩, ⟨51, 268, 2, 3944174, 4718822, 20378152452, 19712079958, 0⟩, ⟨36, 281, 2, 4718823, 5574431, 9912030838, 9109728688, 0⟩, ⟨36, 289, 2, 5574432, 6000000, 0, 0, 0⟩]
private def mask_g13_5_23 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332709, 49473853, 16214068, 8795097701)
  | 36 => (473731, 76773103, 26730477, 14784294959)
  | 51 => (399126, 63026132, 20726316, 11892325874)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_23 : checkProfileCanon false 23 13 5 ivs_g13_5_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_23) (mask := mask_g13_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_36.symm | inr hi => subst hi; exact hpT_g13_5_51.symm)
    (by intro i hi; unfold mask_g13_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_23_36.symm | inr hi => subst hi; exact hst_g13_5_23_51.symm)
    (by decide +kernel)

private theorem hst_g13_5_24_5 : statsWU 260 75 38 = (331227, 49087051, 16140215, 8694142379) := groupStats_260_75_38
private theorem hst_g13_5_24_36 : statsWU 281 87 42 = (471753, 76215307, 26616140, 14626996487) := groupStats_281_87_42
private theorem hst_g13_5_24_51 : statsWU 276 80 38 = (397449, 62561603, 20637253, 11763651341) := groupStats_276_80_38
private def ivs_g13_5_24 : List AQInterval := [⟨5, 251, 2, 3119691, 4089624, 19851938221, 19306975172, 0⟩, ⟨51, 270, 2, 4089625, 4857916, 14281248677, 13545110597, 0⟩, ⟨36, 283, 2, 4857917, 5706099, 4829296586, 4156350935, 0⟩, ⟨36, 289, 2, 5706100, 6000000, 0, 0, 0⟩]
private def mask_g13_5_24 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331227, 49087051, 16140215, 8694142379)
  | 36 => (471753, 76215307, 26616140, 14626996487)
  | 51 => (397449, 62561603, 20637253, 11763651341)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_24 : checkProfileCanon false 24 13 5 ivs_g13_5_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_24) (mask := mask_g13_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_36.symm | inr hi => subst hi; exact hpT_g13_5_51.symm)
    (by intro i hi; unfold mask_g13_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_24_36.symm | inr hi => subst hi; exact hst_g13_5_24_51.symm)
    (by decide +kernel)

private theorem hst_g13_5_25_5 : statsWU 259 75 38 = (329745, 48701731, 16066362, 8593959179) := groupStats_259_75_38
private theorem hst_g13_5_25_36 : statsWU 280 87 42 = (469775, 75659489, 26501803, 14470811629) := groupStats_280_87_42
private theorem hst_g13_5_25_51 : statsWU 275 80 38 = (395772, 62098751, 20548190, 11635904189) := groupStats_275_80_38
private def ivs_g13_5_25 : List AQInterval := [⟨5, 253, 2, 3250762, 4231416, 11838047530, 11354619274, 0⟩, ⟨51, 271, 2, 4231417, 4970342, 0, 0, 0⟩, ⟨36, 284, 2, 4970343, 5771408, 0, 0, 0⟩, ⟨36, 289, 2, 5771409, 6000000, 0, 0, 0⟩]
private def mask_g13_5_25 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329745, 48701731, 16066362, 8593959179)
  | 36 => (469775, 75659489, 26501803, 14470811629)
  | 51 => (395772, 62098751, 20548190, 11635904189)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_25 : checkProfileCanon false 25 13 5 ivs_g13_5_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_25) (mask := mask_g13_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_36.symm | inr hi => subst hi; exact hpT_g13_5_51.symm)
    (by intro i hi; unfold mask_g13_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_25_36.symm | inr hi => subst hi; exact hst_g13_5_25_51.symm)
    (by decide +kernel)

private theorem hst_g13_5_26_5 : statsWU 258 75 38 = (328263, 48317893, 15992509, 8494545137) := groupStats_258_75_38
private theorem hst_g13_5_26_36 : statsWU 279 87 42 = (467797, 75105649, 26387466, 14315736429) := groupStats_279_87_42
private theorem hst_g13_5_26_51 : statsWU 274 80 38 = (394095, 61637576, 20459127, 11509081064) := groupStats_274_80_38
private def ivs_g13_5_26 : List AQInterval := [⟨5, 254, 2, 3381833, 4343150, 0, 0, 0⟩, ⟨51, 273, 2, 4343151, 5073763, 0, 0, 0⟩, ⟨36, 286, 2, 5073764, 5825001, 8468263504, 7768683664, 0⟩, ⟨36, 290, 2, 5825002, 6000000, 0, 0, 0⟩]
private def mask_g13_5_26 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328263, 48317893, 15992509, 8494545137)
  | 36 => (467797, 75105649, 26387466, 14315736429)
  | 51 => (394095, 61637576, 20459127, 11509081064)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_26 : checkProfileCanon false 26 13 5 ivs_g13_5_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_26) (mask := mask_g13_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_36.symm | inr hi => subst hi; exact hpT_g13_5_51.symm)
    (by intro i hi; unfold mask_g13_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_26_36.symm | inr hi => subst hi; exact hst_g13_5_26_51.symm)
    (by decide +kernel)

private theorem hst_g13_5_27_5 : statsWU 257 75 38 = (326781, 47935537, 15918656, 8395897289) := groupStats_257_75_38
private theorem hst_g13_5_27_36 : statsWU 278 87 42 = (465819, 74553787, 26273129, 14161766931) := groupStats_278_87_42
private def ivs_g13_5_27 : List AQInterval := [⟨5, 257, 2, 3512904, 4433503, 793418313, 316139890, 0⟩, ⟨36, 276, 2, 4433504, 5163683, 25737481691, 24976126220, 0⟩, ⟨36, 287, 2, 5163684, 5906633, 0, 0, 0⟩, ⟨36, 290, 2, 5906634, 6000000, 0, 0, 0⟩]
private def mask_g13_5_27 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g13_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (326781, 47935537, 15918656, 8395897289)
  | 36 => (465819, 74553787, 26273129, 14161766931)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_27 : checkProfileCanon false 27 13 5 ivs_g13_5_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_27) (mask := mask_g13_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_5.symm | inr hi => subst hi; exact hpT_g13_5_36.symm)
    (by intro i hi; unfold mask_g13_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_27_5.symm | inr hi => subst hi; exact hst_g13_5_27_36.symm)
    (by decide +kernel)

private theorem hst_g13_5_28_36 : statsWU 277 87 42 = (463841, 74003903, 26158792, 14008899179) := groupStats_277_87_42
private theorem hst_g13_5_28_51 : statsWU 272 80 38 = (390741, 60720257, 20281001, 11258193479) := groupStats_272_80_38
private def ivs_g13_5_28 : List AQInterval := [⟨51, 267, 2, 3643975, 4491250, 44398521055, 43495604243, 0⟩, ⟨36, 277, 2, 4491251, 5227777, 25344641914, 24562789577, 0⟩, ⟨36, 287, 2, 5227778, 5899152, 0, 0, 0⟩, ⟨36, 290, 2, 5899153, 6000000, 0, 0, 0⟩]
private def mask_g13_5_28 (i : Nat) : Bool := (i == 36) || ((i == 51))
private def pSt_g13_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (463841, 74003903, 26158792, 14008899179)
  | 51 => (390741, 60720257, 20281001, 11258193479)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_28 : checkProfileCanon false 28 13 5 ivs_g13_5_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_28) (mask := mask_g13_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_36.symm | inr hi => subst hi; exact hpT_g13_5_51.symm)
    (by intro i hi; unfold mask_g13_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_28_36.symm | inr hi => subst hi; exact hst_g13_5_28_51.symm)
    (by decide +kernel)

private theorem hst_g13_5_29_36 : statsWU 276 87 42 = (461863, 73455997, 26044455, 13857129217) := groupStats_276_87_42
private theorem hst_g13_5_29_51 : statsWU 271 80 38 = (389064, 60264113, 20191938, 11134122311) := groupStats_271_80_38
private def ivs_g13_5_29 : List AQInterval := [⟨51, 269, 2, 3775046, 4663933, 32645163920, 31883320934, 0⟩, ⟨36, 279, 2, 4663934, 5434698, 2911871433, 2241275425, 0⟩, ⟨36, 290, 2, 5434699, 5995643, 0, 0, 0⟩, ⟨36, 291, 2, 5995644, 6000000, 0, 0, 0⟩]
private def mask_g13_5_29 (i : Nat) : Bool := (i == 36) || ((i == 51))
private def pSt_g13_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (461863, 73455997, 26044455, 13857129217)
  | 51 => (389064, 60264113, 20191938, 11134122311)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_29 : checkProfileCanon false 29 13 5 ivs_g13_5_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_29) (mask := mask_g13_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_36.symm | inr hi => subst hi; exact hpT_g13_5_51.symm)
    (by intro i hi; unfold mask_g13_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_29_36.symm | inr hi => subst hi; exact hst_g13_5_29_51.symm)
    (by decide +kernel)

private theorem hst_g13_5_30_36 : statsWU 275 87 42 = (459885, 72910069, 25930118, 13706453089) := groupStats_275_87_42
private theorem hst_g13_5_30_51 : statsWU 270 80 38 = (387387, 59809646, 20102875, 11010961754) := groupStats_270_80_38
private def ivs_g13_5_30 : List AQInterval := [⟨51, 271, 2, 3906117, 4818854, 22449560621, 21795321619, 0⟩, ⟨36, 282, 2, 4818855, 5577293, 12318961690, 11438544591, 0⟩, ⟨36, 291, 2, 5577294, 6000000, 0, 0, 0⟩]
private def mask_g13_5_30 (i : Nat) : Bool := (i == 36) || ((i == 51))
private def pSt_g13_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (459885, 72910069, 25930118, 13706453089)
  | 51 => (387387, 59809646, 20102875, 11010961754)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_30 : checkProfileCanon false 30 13 5 ivs_g13_5_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_30) (mask := mask_g13_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_36.symm | inr hi => subst hi; exact hpT_g13_5_51.symm)
    (by intro i hi; unfold mask_g13_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_30_36.symm | inr hi => subst hi; exact hst_g13_5_30_51.symm)
    (by decide +kernel)

private theorem hst_g13_5_31_36 : statsWU 274 87 42 = (457907, 72366119, 25815781, 13556866839) := groupStats_274_87_42
private theorem hst_g13_5_31_51 : statsWU 269 80 38 = (385710, 59356856, 20013812, 10888708454) := groupStats_269_80_38
private theorem hst_g13_5_31_55 : statsWU 179 58 26 = (134541, 13924845, 5021208, 1706980473) := groupStats_179_58_26
private def ivs_g13_5_31 : List AQInterval := [⟨51, 273, 2, 4037188, 4959484, 13464718458, 12822312305, 0⟩, ⟨36, 284, 2, 4959485, 5698810, 8136817886, 7454508576, 0⟩, ⟨36, 291, 2, 5698811, 5988486, 0, 0, 0⟩, ⟨55, 185, 1, 5988487, 6000000, 15099641976, 14881187239, 0⟩]
private def mask_g13_5_31 (i : Nat) : Bool := (i == 36) || ((i == 51) || ((i == 55)))
private def pSt_g13_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (457907, 72366119, 25815781, 13556866839)
  | 51 => (385710, 59356856, 20013812, 10888708454)
  | 55 => (134541, 13924845, 5021208, 1706980473)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_31 : checkProfileCanon false 31 13 5 ivs_g13_5_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_31) (mask := mask_g13_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_51.symm | inr hi => subst hi; exact hpT_g13_5_55.symm)
    (by intro i hi; unfold mask_g13_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_31_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_31_51.symm | inr hi => subst hi; exact hst_g13_5_31_55.symm)
    (by decide +kernel)

private theorem hst_g13_5_32_36 : statsWU 273 87 42 = (455929, 71824147, 25701444, 13408366511) := groupStats_273_87_42
private theorem hst_g13_5_32_51 : statsWU 268 80 38 = (384033, 58905743, 19924749, 10767359057) := groupStats_268_80_38
private theorem hst_g13_5_32_55 : statsWU 178 58 26 = (133650, 13765356, 4987062, 1678431942) := groupStats_178_58_26
private def ivs_g13_5_32 : List AQInterval := [⟨51, 274, 2, 4168259, 5074005, 0, 0, 0⟩, ⟨36, 285, 2, 5074006, 5775317, 0, 0, 0⟩, ⟨36, 291, 2, 5775318, 5975020, 0, 0, 0⟩, ⟨55, 186, 1, 5975021, 6000000, 10635927958, 10486492030, 0⟩]
private def mask_g13_5_32 (i : Nat) : Bool := (i == 36) || ((i == 51) || ((i == 55)))
private def pSt_g13_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (455929, 71824147, 25701444, 13408366511)
  | 51 => (384033, 58905743, 19924749, 10767359057)
  | 55 => (133650, 13765356, 4987062, 1678431942)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_32 : checkProfileCanon false 32 13 5 ivs_g13_5_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_32) (mask := mask_g13_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_51.symm | inr hi => subst hi; exact hpT_g13_5_55.symm)
    (by intro i hi; unfold mask_g13_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_32_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_32_51.symm | inr hi => subst hi; exact hst_g13_5_32_55.symm)
    (by decide +kernel)

private theorem hst_g13_5_33_36 : statsWU 272 87 42 = (453951, 71284153, 25587107, 13260948149) := groupStats_272_87_42
private theorem hst_g13_5_33_51 : statsWU 267 80 38 = (382356, 58456307, 19835686, 10646910209) := groupStats_267_80_38
private theorem hst_g13_5_33_55 : statsWU 177 58 26 = (132759, 13606758, 4952916, 1650201498) := groupStats_177_58_26
private def ivs_g13_5_33 : List AQInterval := [⟨51, 277, 2, 4299330, 5155394, 1261252445, 699378502, 0⟩, ⟨36, 286, 2, 5155395, 5815025, 0, 0, 0⟩, ⟨36, 291, 2, 5815026, 5958422, 0, 0, 0⟩, ⟨55, 186, 1, 5958423, 6000000, 12349179893, 12102373868, 0⟩]
private def mask_g13_5_33 (i : Nat) : Bool := (i == 36) || ((i == 51) || ((i == 55)))
private def pSt_g13_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (453951, 71284153, 25587107, 13260948149)
  | 51 => (382356, 58456307, 19835686, 10646910209)
  | 55 => (132759, 13606758, 4952916, 1650201498)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_33 : checkProfileCanon false 33 13 5 ivs_g13_5_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_33) (mask := mask_g13_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_51.symm | inr hi => subst hi; exact hpT_g13_5_55.symm)
    (by intro i hi; unfold mask_g13_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_33_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_33_51.symm | inr hi => subst hi; exact hst_g13_5_33_55.symm)
    (by decide +kernel)

private theorem hst_g13_5_34_36 : statsWU 271 87 42 = (451973, 70746137, 25472770, 13114607797) := groupStats_271_87_42
private theorem hst_g13_5_34_55 : statsWU 176 58 26 = (131868, 13449051, 4918770, 1622287359) := groupStats_176_58_26
private def ivs_g13_5_34 : List AQInterval := [⟨36, 280, 2, 4430401, 5286359, 40692603284, 39582104282, 0⟩, ⟨36, 288, 2, 5286360, 5887305, 0, 0, 0⟩, ⟨36, 291, 2, 5887306, 5941299, 0, 0, 0⟩, ⟨55, 186, 1, 5941300, 6000000, 15379435504, 15147537286, 0⟩]
private def mask_g13_5_34 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g13_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (451973, 70746137, 25472770, 13114607797)
  | 55 => (131868, 13449051, 4918770, 1622287359)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_34 : checkProfileCanon false 34 13 5 ivs_g13_5_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_34) (mask := mask_g13_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_36.symm | inr hi => subst hi; exact hpT_g13_5_55.symm)
    (by intro i hi; unfold mask_g13_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_34_36.symm | inr hi => subst hi; exact hst_g13_5_34_55.symm)
    (by decide +kernel)

private theorem hst_g13_5_35_0 : statsWU 156 58 27 = (114688, 10541216, 4271680, 1134033824) := groupStats_156_58_27
private theorem hst_g13_5_35_36 : statsWU 270 87 42 = (449995, 70210099, 25358433, 12969341499) := groupStats_270_87_42
private def ivs_g13_5_35 : List AQInterval := [⟨36, 282, 2, 4561472, 5465536, 25944147686, 24995393137, 0⟩, ⟨36, 289, 2, 5465537, 5906580, 0, 0, 0⟩, ⟨0, 170, 1, 5906581, 6000000, 0, 0, 0⟩]
private def mask_g13_5_35 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_5_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (114688, 10541216, 4271680, 1134033824)
  | 36 => (449995, 70210099, 25358433, 12969341499)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_35 : checkProfileCanon false 35 13 5 ivs_g13_5_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_35) (mask := mask_g13_5_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_36.symm)
    (by intro i hi; unfold mask_g13_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_35_0.symm | inr hi => subst hi; exact hst_g13_5_35_36.symm)
    (by decide +kernel)

private theorem hst_g13_5_36_0 : statsWU 155 58 27 = (113792, 10401440, 4237254, 1112228768) := groupStats_155_58_27
private theorem hst_g13_5_36_36 : statsWU 269 87 42 = (448017, 69676039, 25244096, 12825145299) := groupStats_269_87_42
private def ivs_g13_5_36 : List AQInterval := [⟨36, 284, 2, 4692543, 5622148, 13630316321, 12843786917, 0⟩, ⟨36, 290, 2, 5622149, 5908745, 0, 0, 0⟩, ⟨0, 170, 1, 5908746, 6000000, 0, 0, 0⟩]
private def mask_g13_5_36 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_5_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (113792, 10401440, 4237254, 1112228768)
  | 36 => (448017, 69676039, 25244096, 12825145299)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_36 : checkProfileCanon false 36 13 5 ivs_g13_5_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_36) (mask := mask_g13_5_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_36.symm)
    (by intro i hi; unfold mask_g13_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_36_0.symm | inr hi => subst hi; exact hst_g13_5_36_36.symm)
    (by decide +kernel)

private theorem hst_g13_5_37_0 : statsWU 154 58 27 = (112896, 10262560, 4202828, 1090702368) := groupStats_154_58_27
private theorem hst_g13_5_37_36 : statsWU 268 87 42 = (446039, 69143957, 25129759, 12682015241) := groupStats_268_87_42
private def ivs_g13_5_37 : List AQInterval := [⟨36, 286, 2, 4823614, 5763367, 2840299253, 2175154411, 0⟩, ⟨36, 290, 2, 5763368, 5890186, 0, 0, 0⟩, ⟨0, 170, 1, 5890187, 6000000, 0, 0, 0⟩]
private def mask_g13_5_37 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_5_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (112896, 10262560, 4202828, 1090702368)
  | 36 => (446039, 69143957, 25129759, 12682015241)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_37 : checkProfileCanon false 37 13 5 ivs_g13_5_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_37) (mask := mask_g13_5_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_36.symm)
    (by intro i hi; unfold mask_g13_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_37_0.symm | inr hi => subst hi; exact hst_g13_5_37_36.symm)
    (by decide +kernel)

private theorem hst_g13_5_38_0 : statsWU 153 58 27 = (112000, 10124576, 4168402, 1069452832) := groupStats_153_58_27
private theorem hst_g13_5_38_36 : statsWU 267 87 42 = (444061, 68613853, 25015422, 12539947369) := groupStats_267_87_42
private def ivs_g13_5_38 : List AQInterval := [⟨36, 288, 2, 4954685, 5835749, 0, 0, 0⟩, ⟨0, 170, 1, 5835750, 6000000, 0, 0, 0⟩]
private def mask_g13_5_38 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_5_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (112000, 10124576, 4168402, 1069452832)
  | 36 => (444061, 68613853, 25015422, 12539947369)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_38 : checkProfileCanon false 38 13 5 ivs_g13_5_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_38) (mask := mask_g13_5_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_36.symm)
    (by intro i hi; unfold mask_g13_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_38_0.symm | inr hi => subst hi; exact hst_g13_5_38_36.symm)
    (by decide +kernel)

private theorem hst_g13_5_39_0 : statsWU 152 58 27 = (111104, 9987488, 4133976, 1048478368) := groupStats_152_58_27
private theorem hst_g13_5_39_36 : statsWU 266 87 42 = (442083, 68085727, 24901085, 12398937727) := groupStats_266_87_42
private def ivs_g13_5_39 : List AQInterval := [⟨36, 289, 2, 5085756, 5837935, 0, 0, 0⟩, ⟨0, 171, 1, 5837936, 6000000, 0, 0, 0⟩]
private def mask_g13_5_39 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (111104, 9987488, 4133976, 1048478368)
  | 36 => (442083, 68085727, 24901085, 12398937727)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_39 : checkProfileCanon false 39 13 5 ivs_g13_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_39) (mask := mask_g13_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_36.symm)
    (by intro i hi; unfold mask_g13_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_39_0.symm | inr hi => subst hi; exact hst_g13_5_39_36.symm)
    (by decide +kernel)

private theorem hst_g13_5_40_0 : statsWU 151 58 27 = (110208, 9851296, 4099550, 1027777184) := groupStats_151_58_27
private theorem hst_g13_5_40_36 : statsWU 265 87 42 = (440105, 67559579, 24786748, 12258982359) := groupStats_265_87_42
private def ivs_g13_5_40 : List AQInterval := [⟨36, 289, 2, 5216827, 5815161, 0, 0, 0⟩, ⟨0, 171, 1, 5815162, 6000000, 3164227858, 3052795594, 0⟩]
private def mask_g13_5_40 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (110208, 9851296, 4099550, 1027777184)
  | 36 => (440105, 67559579, 24786748, 12258982359)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_40 : checkProfileCanon false 40 13 5 ivs_g13_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_40) (mask := mask_g13_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_36.symm)
    (by intro i hi; unfold mask_g13_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_40_0.symm | inr hi => subst hi; exact hst_g13_5_40_36.symm)
    (by decide +kernel)

private theorem hst_g13_5_41_18 : statsWU 150 53 25 = (93873, 8236696, 3201692, 849860544) := groupStats_150_53_25
private theorem hst_g13_5_41_36 : statsWU 264 87 42 = (438127, 67035409, 24672411, 12120077309) := groupStats_264_87_42
private def ivs_g13_5_41 : List AQInterval := [⟨36, 289, 2, 5347898, 5784225, 0, 0, 0⟩, ⟨18, 172, 1, 5784226, 6000000, 0, 0, 0⟩]
private def mask_g13_5_41 (i : Nat) : Bool := (i == 18) || ((i == 36))
private def pSt_g13_5_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 18 => (93873, 8236696, 3201692, 849860544)
  | 36 => (438127, 67035409, 24672411, 12120077309)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_41 : checkProfileCanon false 41 13 5 ivs_g13_5_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_41) (mask := mask_g13_5_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_18.symm | inr hi => subst hi; exact hpT_g13_5_36.symm)
    (by intro i hi; unfold mask_g13_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_41_18.symm | inr hi => subst hi; exact hst_g13_5_41_36.symm)
    (by decide +kernel)

theorem groupLo_13_5_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 13 5 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g13_5_8, hpr_g13_5_8⟩
  | 9 => exact ⟨ivs_g13_5_9, hpr_g13_5_9⟩
  | 10 => exact ⟨ivs_g13_5_10, hpr_g13_5_10⟩
  | 11 => exact ⟨ivs_g13_5_11, hpr_g13_5_11⟩
  | 12 => exact ⟨ivs_g13_5_12, hpr_g13_5_12⟩
  | 13 => exact ⟨ivs_g13_5_13, hpr_g13_5_13⟩
  | 14 => exact ⟨ivs_g13_5_14, hpr_g13_5_14⟩
  | 15 => exact ⟨ivs_g13_5_15, hpr_g13_5_15⟩
  | 16 => exact ⟨ivs_g13_5_16, hpr_g13_5_16⟩
  | 17 => exact ⟨ivs_g13_5_17, hpr_g13_5_17⟩
  | 18 => exact ⟨ivs_g13_5_18, hpr_g13_5_18⟩
  | 19 => exact ⟨ivs_g13_5_19, hpr_g13_5_19⟩
  | 20 => exact ⟨ivs_g13_5_20, hpr_g13_5_20⟩
  | 21 => exact ⟨ivs_g13_5_21, hpr_g13_5_21⟩
  | 22 => exact ⟨ivs_g13_5_22, hpr_g13_5_22⟩
  | 23 => exact ⟨ivs_g13_5_23, hpr_g13_5_23⟩
  | 24 => exact ⟨ivs_g13_5_24, hpr_g13_5_24⟩
  | 25 => exact ⟨ivs_g13_5_25, hpr_g13_5_25⟩
  | 26 => exact ⟨ivs_g13_5_26, hpr_g13_5_26⟩
  | 27 => exact ⟨ivs_g13_5_27, hpr_g13_5_27⟩
  | 28 => exact ⟨ivs_g13_5_28, hpr_g13_5_28⟩
  | 29 => exact ⟨ivs_g13_5_29, hpr_g13_5_29⟩
  | 30 => exact ⟨ivs_g13_5_30, hpr_g13_5_30⟩
  | 31 => exact ⟨ivs_g13_5_31, hpr_g13_5_31⟩
  | 32 => exact ⟨ivs_g13_5_32, hpr_g13_5_32⟩
  | 33 => exact ⟨ivs_g13_5_33, hpr_g13_5_33⟩
  | 34 => exact ⟨ivs_g13_5_34, hpr_g13_5_34⟩
  | 35 => exact ⟨ivs_g13_5_35, hpr_g13_5_35⟩
  | 36 => exact ⟨ivs_g13_5_36, hpr_g13_5_36⟩
  | 37 => exact ⟨ivs_g13_5_37, hpr_g13_5_37⟩
  | 38 => exact ⟨ivs_g13_5_38, hpr_g13_5_38⟩
  | 39 => exact ⟨ivs_g13_5_39, hpr_g13_5_39⟩
  | 40 => exact ⟨ivs_g13_5_40, hpr_g13_5_40⟩
  | 41 => exact ⟨ivs_g13_5_41, hpr_g13_5_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
