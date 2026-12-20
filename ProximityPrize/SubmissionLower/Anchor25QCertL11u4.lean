import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup46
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

private abbrev pB_g11_4_2 := baseRank_59_30
private abbrev pT_g11_4_2 := tailRank_59_30
private theorem hpT_g11_4_2 : buildWUTables 59 30 = (pB_g11_4_2, pT_g11_4_2) := rank_eq_59_30
private abbrev pB_g11_4_4 := baseRank_63_32
private abbrev pT_g11_4_4 := tailRank_63_32
private theorem hpT_g11_4_4 : buildWUTables 63 32 = (pB_g11_4_4, pT_g11_4_4) := rank_eq_63_32
private abbrev pB_g11_4_5 := baseRank_77_39
private abbrev pT_g11_4_5 := tailRank_77_39
private theorem hpT_g11_4_5 : buildWUTables 77 39 = (pB_g11_4_5, pT_g11_4_5) := rank_eq_77_39
private abbrev pB_g11_4_6 := baseRank_66_34
private abbrev pT_g11_4_6 := tailRank_66_34
private theorem hpT_g11_4_6 : buildWUTables 66 34 = (pB_g11_4_6, pT_g11_4_6) := rank_eq_66_34
private abbrev pB_g11_4_14 := baseRank_68_32
private abbrev pT_g11_4_14 := tailRank_68_32
private theorem hpT_g11_4_14 : buildWUTables 68 32 = (pB_g11_4_14, pT_g11_4_14) := rank_eq_68_32
private abbrev pB_g11_4_15 := baseRank_54_25
private abbrev pT_g11_4_15 := tailRank_54_25
private theorem hpT_g11_4_15 : buildWUTables 54 25 = (pB_g11_4_15, pT_g11_4_15) := rank_eq_54_25
private abbrev pB_g11_4_19 := baseRank_73_34
private abbrev pT_g11_4_19 := tailRank_73_34
private theorem hpT_g11_4_19 : buildWUTables 73 34 = (pB_g11_4_19, pT_g11_4_19) := rank_eq_73_34
private abbrev pB_g11_4_36 := baseRank_89_43
private abbrev pT_g11_4_36 := tailRank_89_43
private theorem hpT_g11_4_36 : buildWUTables 89 43 = (pB_g11_4_36, pT_g11_4_36) := rank_eq_89_43
private abbrev pB_g11_4_40 := baseRank_63_30
private abbrev pT_g11_4_40 := tailRank_63_30
private theorem hpT_g11_4_40 : buildWUTables 63 30 = (pB_g11_4_40, pT_g11_4_40) := rank_eq_63_30
private abbrev pB_g11_4_51 := baseRank_82_39
private abbrev pT_g11_4_51 := tailRank_82_39
private theorem hpT_g11_4_51 : buildWUTables 82 39 = (pB_g11_4_51, pT_g11_4_51) := rank_eq_82_39
private abbrev pB_g11_4_54 := baseRank_80_39
private abbrev pT_g11_4_54 := tailRank_80_39
private theorem hpT_g11_4_54 : buildWUTables 80 39 = (pB_g11_4_54, pT_g11_4_54) := rank_eq_80_39
private def pTbl_g11_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (pB_g11_4_2, pT_g11_4_2)
  | 4 => (pB_g11_4_4, pT_g11_4_4)
  | 5 => (pB_g11_4_5, pT_g11_4_5)
  | 6 => (pB_g11_4_6, pT_g11_4_6)
  | 14 => (pB_g11_4_14, pT_g11_4_14)
  | 15 => (pB_g11_4_15, pT_g11_4_15)
  | 19 => (pB_g11_4_19, pT_g11_4_19)
  | 36 => (pB_g11_4_36, pT_g11_4_36)
  | 40 => (pB_g11_4_40, pT_g11_4_40)
  | 51 => (pB_g11_4_51, pT_g11_4_51)
  | 54 => (pB_g11_4_54, pT_g11_4_54)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g11_4_7_5 : statsWU 277 77 39 = (373620, 58735820, 18711420, 11068029440) := groupStats_277_77_39
private theorem hst_g11_4_7_36 : statsWU 298 89 43 = (526306, 89772914, 30410864, 18244034556) := groupStats_298_89_43
private theorem hst_g11_4_7_51 : statsWU 293 82 39 = (445280, 74102600, 23724140, 14772545480) := groupStats_293_82_39
private def ivs_g11_4_7 : List AQInterval := [⟨5, 236, 3, 896686, 1835135, 49035395580, 47971086340, 0⟩, ⟨51, 256, 3, 1835136, 2464257, 24593340582, 23584202901, 0⟩, ⟨36, 269, 3, 2464258, 3003159, 13496846878, 12238505230, 0⟩, ⟨51, 256, 2, 3003160, 4037446, 169115534767, 168499747038, 0⟩, ⟨5, 260, 2, 4037447, 6000000, 0, 0, 0⟩]
private def mask_g11_4_7 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (373620, 58735820, 18711420, 11068029440)
  | 36 => (526306, 89772914, 30410864, 18244034556)
  | 51 => (445280, 74102600, 23724140, 14772545480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_7 : checkProfileCanon false 7 11 4 ivs_g11_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_7) (mask := mask_g11_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_36.symm | inr hi => subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_7_36.symm | inr hi => subst hi; exact hst_g11_4_7_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_8_5 : statsWU 276 77 39 = (372060, 58303700, 18631600, 10948332200) := groupStats_276_77_39
private theorem hst_g11_4_8_36 : statsWU 297 89 43 = (524238, 89156650, 30288566, 18060387884) := groupStats_297_89_43
private theorem hst_g11_4_8_51 : statsWU 292 82 39 = (443520, 73586920, 23628320, 14621451240) := groupStats_292_82_39
private def ivs_g11_4_8 : List AQInterval := [⟨5, 239, 3, 1027757, 1987125, 37067993609, 36146397417, 0⟩, ⟨51, 259, 3, 1987126, 2612334, 15886679680, 14726045500, 0⟩, ⟨36, 272, 3, 2612335, 3157435, 3289151034, 2284553106, 0⟩, ⟨51, 257, 2, 3157436, 4114999, 153134415301, 152524617049, 0⟩, ⟨5, 261, 2, 4115000, 6000000, 0, 0, 0⟩]
private def mask_g11_4_8 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (372060, 58303700, 18631600, 10948332200)
  | 36 => (524238, 89156650, 30288566, 18060387884)
  | 51 => (443520, 73586920, 23628320, 14621451240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_8 : checkProfileCanon false 8 11 4 ivs_g11_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_8) (mask := mask_g11_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_36.symm | inr hi => subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_8_36.symm | inr hi => subst hi; exact hst_g11_4_8_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_9_5 : statsWU 275 77 39 = (370500, 57873140, 18551780, 10829497640) := groupStats_275_77_39
private theorem hst_g11_4_9_36 : statsWU 296 89 43 = (522170, 88542454, 30166268, 17877971672) := groupStats_296_89_43
private theorem hst_g11_4_9_51 : statsWU 291 82 39 = (441760, 73073000, 23532500, 14471386600) := groupStats_291_82_39
private def ivs_g11_4_9 : List AQInterval := [⟨5, 242, 3, 1158828, 2123807, 26589166782, 25781856022, 0⟩, ⟨51, 261, 3, 2123808, 2727630, 0, 0, 0⟩, ⟨36, 274, 3, 2727631, 3246544, 0, 0, 0⟩, ⟨5, 246, 2, 3246545, 4035551, 84459586954, 83957594025, 0⟩, ⟨5, 263, 2, 4035552, 6000000, 0, 0, 0⟩]
private def mask_g11_4_9 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (370500, 57873140, 18551780, 10829497640)
  | 36 => (522170, 88542454, 30166268, 17877971672)
  | 51 => (441760, 73073000, 23532500, 14471386600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_9 : checkProfileCanon false 9 11 4 ivs_g11_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_9) (mask := mask_g11_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_36.symm | inr hi => subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_9_36.symm | inr hi => subst hi; exact hst_g11_4_9_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_10_5 : statsWU 274 77 39 = (368940, 57444140, 18471960, 10711522640) := groupStats_274_77_39
private theorem hst_g11_4_10_36 : statsWU 295 89 43 = (520102, 87930326, 30043970, 17696781784) := groupStats_295_89_43
private theorem hst_g11_4_10_51 : statsWU 290 82 39 = (440000, 72560840, 23436680, 14322348040) := groupStats_290_82_39
private def ivs_g11_4_10 : List AQInterval := [⟨5, 244, 3, 1289899, 2251273, 11224280371, 10509005669, 0⟩, ⟨51, 263, 3, 2251274, 2803376, 0, 0, 0⟩, ⟨36, 275, 3, 2803377, 3283660, 0, 0, 0⟩, ⟨5, 245, 2, 3283661, 3814827, 92470271764, 91497413136, 0⟩, ⟨5, 221, 1, 3814828, 6000000, 0, 0, 0⟩]
private def mask_g11_4_10 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (368940, 57444140, 18471960, 10711522640)
  | 36 => (520102, 87930326, 30043970, 17696781784)
  | 51 => (440000, 72560840, 23436680, 14322348040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_10 : checkProfileCanon false 10 11 4 ivs_g11_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_10) (mask := mask_g11_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_36.symm | inr hi => subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_10_36.symm | inr hi => subst hi; exact hst_g11_4_10_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_11_5 : statsWU 273 77 39 = (367380, 57016700, 18392140, 10594404080) := groupStats_273_77_39
private theorem hst_g11_4_11_36 : statsWU 294 89 43 = (518034, 87320266, 29921672, 17516814084) := groupStats_294_89_43
private theorem hst_g11_4_11_51 : statsWU 289 82 39 = (438240, 72050440, 23340860, 14174332040) := groupStats_289_82_39
private def ivs_g11_4_11 : List AQInterval := [⟨5, 246, 3, 1420970, 2345565, 0, 0, 0⟩, ⟨51, 265, 3, 2345566, 2869905, 0, 0, 0⟩, ⟨36, 277, 3, 2869906, 3357052, 0, 0, 0⟩, ⟨36, 283, 3, 3357053, 3503236, 0, 0, 0⟩, ⟨5, 249, 2, 3503237, 4201709, 76273306504, 75664713503, 0⟩, ⟨5, 217, 1, 4201710, 6000000, 0, 0, 0⟩]
private def mask_g11_4_11 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (367380, 57016700, 18392140, 10594404080)
  | 36 => (518034, 87320266, 29921672, 17516814084)
  | 51 => (438240, 72050440, 23340860, 14174332040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_11 : checkProfileCanon false 11 11 4 ivs_g11_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_11) (mask := mask_g11_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_36.symm | inr hi => subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_11_36.symm | inr hi => subst hi; exact hst_g11_4_11_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_12_2 : statsWU 247 59 30 = (203205, 28021055, 7814790, 4688130155) := groupStats_247_59_30
private theorem hst_g11_4_12_5 : statsWU 272 77 39 = (365820, 56590820, 18312320, 10478138840) := groupStats_272_77_39
private theorem hst_g11_4_12_6 : statsWU 257 66 34 = (260100, 37603235, 11179795, 6558645475) := groupStats_257_66_34
private theorem hst_g11_4_12_15 : statsWU 211 54 25 = (144300, 17120545, 5056415, 2452264685) := groupStats_211_54_25
private def ivs_g11_4_12 : List AQInterval := [⟨15, 189, 2, 1552041, 2543662, 7963691143, 7731932022, 0⟩, ⟨2, 222, 2, 2543663, 3339906, 2485725254, 2164105691, 0⟩, ⟨6, 238, 2, 3339907, 4192172, 3855151919, 3505165653, 0⟩, ⟨5, 222, 1, 4192173, 6000000, 0, 0, 0⟩]
private def mask_g11_4_12 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 15))))
private def pSt_g11_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (203205, 28021055, 7814790, 4688130155)
  | 5 => (365820, 56590820, 18312320, 10478138840)
  | 6 => (260100, 37603235, 11179795, 6558645475)
  | 15 => (144300, 17120545, 5056415, 2452264685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_12 : checkProfileCanon false 12 11 4 ivs_g11_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_12) (mask := mask_g11_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_6.symm | inr hi => subst hi; exact hpT_g11_4_15.symm)
    (by intro i hi; unfold mask_g11_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_12_6.symm | inr hi => subst hi; exact hst_g11_4_12_15.symm)
    (by decide +kernel)

private theorem hst_g11_4_13_4 : statsWU 246 63 32 = (227568, 31482176, 9334160, 5255954704) := groupStats_246_63_32
private theorem hst_g11_4_13_5 : statsWU 271 77 39 = (364260, 56166500, 18232500, 10362723800) := groupStats_271_77_39
private theorem hst_g11_4_13_6 : statsWU 256 66 34 = (258944, 37306143, 11129118, 6482292831) := groupStats_256_66_34
private theorem hst_g11_4_13_15 : statsWU 210 54 25 = (143520, 16955965, 5028530, 2417538305) := groupStats_210_54_25
private def ivs_g11_4_13 : List AQInterval := [⟨15, 190, 2, 1683112, 2650616, 2019299790, 1815939598, 0⟩, ⟨4, 222, 2, 2650617, 3415581, 14955854485, 14553668030, 0⟩, ⟨6, 239, 2, 3415582, 4245889, 2959957665, 2611280262, 0⟩, ⟨5, 227, 1, 4245890, 6000000, 220821463971, 220543869157, 0⟩]
private def mask_g11_4_13 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 6) || ((i == 15))))
private def pSt_g11_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (227568, 31482176, 9334160, 5255954704)
  | 5 => (364260, 56166500, 18232500, 10362723800)
  | 6 => (258944, 37306143, 11129118, 6482292831)
  | 15 => (143520, 16955965, 5028530, 2417538305)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_13 : checkProfileCanon false 13 11 4 ivs_g11_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_13) (mask := mask_g11_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_6.symm | inr hi => subst hi; exact hpT_g11_4_15.symm)
    (by intro i hi; unfold mask_g11_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_13_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_13_6.symm | inr hi => subst hi; exact hst_g11_4_13_15.symm)
    (by decide +kernel)

private theorem hst_g11_4_14_4 : statsWU 245 63 32 = (226512, 31222400, 9289984, 5192049808) := groupStats_245_63_32
private theorem hst_g11_4_14_5 : statsWU 270 77 39 = (362700, 55743740, 18152680, 10248155840) := groupStats_270_77_39
private theorem hst_g11_4_14_6 : statsWU 255 66 34 = (257788, 37010207, 11078441, 6406533215) := groupStats_255_66_34
private theorem hst_g11_4_14_15 : statsWU 209 54 25 = (142740, 16792165, 5000645, 2383140305) := groupStats_209_54_25
private theorem hst_g11_4_14_36 : statsWU 291 89 43 = (511830, 85502494, 29554778, 16984202752) := groupStats_291_89_43
private def ivs_g11_4_14 : List AQInterval := [⟨15, 192, 2, 1814183, 2739757, 0, 0, 0⟩, ⟨4, 223, 2, 2739758, 3499116, 10456638164, 10107952378, 0⟩, ⟨6, 240, 2, 3499117, 4309880, 148697979, 0, 0⟩, ⟨36, 273, 2, 4309881, 5592241, 44001208303, 43298693947, 0⟩, ⟨5, 271, 2, 5592242, 6000000, 0, 0, 0⟩]
private def mask_g11_4_14 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 6) || ((i == 15) || ((i == 36)))))
private def pSt_g11_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (226512, 31222400, 9289984, 5192049808)
  | 5 => (362700, 55743740, 18152680, 10248155840)
  | 6 => (257788, 37010207, 11078441, 6406533215)
  | 15 => (142740, 16792165, 5000645, 2383140305)
  | 36 => (511830, 85502494, 29554778, 16984202752)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_14 : checkProfileCanon false 14 11 4 ivs_g11_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_14) (mask := mask_g11_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_15.symm | inr hi => subst hi; exact hpT_g11_4_36.symm)
    (by intro i hi; unfold mask_g11_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_14_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_14_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_14_15.symm | inr hi => subst hi; exact hst_g11_4_14_36.symm)
    (by decide +kernel)

private theorem hst_g11_4_15_4 : statsWU 244 63 32 = (225456, 30963680, 9245808, 5128663408) := groupStats_244_63_32
private theorem hst_g11_4_15_5 : statsWU 269 77 39 = (361140, 55322540, 18072860, 10134431840) := groupStats_269_77_39
private theorem hst_g11_4_15_14 : statsWU 259 68 32 = (275946, 40301140, 12195018, 7088545618) := groupStats_259_68_32
private theorem hst_g11_4_15_36 : statsWU 290 89 43 = (509762, 84900706, 29432480, 16809082444) := groupStats_290_89_43
private theorem hst_g11_4_15_51 : statsWU 285 82 39 = (431200, 70026440, 22957580, 13592423240) := groupStats_285_82_39
private def ivs_g11_4_15 : List AQInterval := [⟨51, 265, 3, 1945254, 2832676, 4234176305, 3396745704, 0⟩, ⟨4, 224, 2, 2832677, 3573530, 6349632130, 5993306611, 0⟩, ⟨14, 244, 2, 3573531, 4366802, 16675693327, 16242530063, 0⟩, ⟨36, 275, 2, 4366803, 5322875, 119116992077, 118417707818, 0⟩, ⟨5, 273, 2, 5322876, 6000000, 0, 0, 0⟩]
private def mask_g11_4_15 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 14) || ((i == 36) || ((i == 51)))))
private def pSt_g11_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (225456, 30963680, 9245808, 5128663408)
  | 5 => (361140, 55322540, 18072860, 10134431840)
  | 14 => (275946, 40301140, 12195018, 7088545618)
  | 36 => (509762, 84900706, 29432480, 16809082444)
  | 51 => (431200, 70026440, 22957580, 13592423240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_15 : checkProfileCanon false 15 11 4 ivs_g11_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_15) (mask := mask_g11_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_36.symm | inr hi => subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_15_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_15_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_15_36.symm | inr hi => subst hi; exact hst_g11_4_15_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_16_2 : statsWU 243 59 30 = (199485, 27107795, 7669090, 4463920175) := groupStats_243_59_30
private theorem hst_g11_4_16_4 : statsWU 243 63 32 = (224400, 30706016, 9201632, 5065793392) := groupStats_243_63_32
private theorem hst_g11_4_16_5 : statsWU 268 77 39 = (359580, 54902900, 17993040, 10021548680) := groupStats_268_77_39
private theorem hst_g11_4_16_19 : statsWU 251 73 34 = (301700, 43204700, 14272930, 7390051200) := groupStats_251_73_34
private theorem hst_g11_4_16_36 : statsWU 289 89 43 = (507694, 84300986, 29310182, 16635163644) := groupStats_289_89_43
private def ivs_g11_4_16 : List AQInterval := [⟨2, 219, 2, 2076325, 2973793, 20667964919, 20314820565, 0⟩, ⟨4, 226, 2, 2973794, 3708690, 3111484882, 2800717589, 0⟩, ⟨19, 240, 2, 3708691, 4498681, 29560445410, 28845848461, 0⟩, ⟨36, 276, 2, 4498682, 5412825, 102053109606, 101362923969, 0⟩, ⟨5, 219, 1, 5412826, 6000000, 0, 0, 0⟩]
private def mask_g11_4_16 (i : Nat) : Bool := (i == 2) || ((i == 4) || ((i == 5) || ((i == 19) || ((i == 36)))))
private def pSt_g11_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (199485, 27107795, 7669090, 4463920175)
  | 4 => (224400, 30706016, 9201632, 5065793392)
  | 5 => (359580, 54902900, 17993040, 10021548680)
  | 19 => (301700, 43204700, 14272930, 7390051200)
  | 36 => (507694, 84300986, 29310182, 16635163644)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_16 : checkProfileCanon false 16 11 4 ivs_g11_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_16) (mask := mask_g11_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_19.symm | inr hi => subst hi; exact hpT_g11_4_36.symm)
    (by intro i hi; unfold mask_g11_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_16_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_16_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_16_19.symm | inr hi => subst hi; exact hst_g11_4_16_36.symm)
    (by decide +kernel)

private theorem hst_g11_4_17_2 : statsWU 242 59 30 = (198555, 26881805, 7632665, 4409004605) := groupStats_242_59_30
private theorem hst_g11_4_17_5 : statsWU 267 77 39 = (358020, 54484820, 17913220, 9909503240) := groupStats_267_77_39
private theorem hst_g11_4_17_6 : statsWU 252 66 34 = (254320, 36129335, 10926410, 6182789415) := groupStats_252_66_34
private theorem hst_g11_4_17_19 : statsWU 250 73 34 = (300300, 42853300, 14205170, 7301849800) := groupStats_250_73_34
private theorem hst_g11_4_17_36 : statsWU 288 89 43 = (505626, 83703334, 29187884, 16462442216) := groupStats_288_89_43
private def ivs_g11_4_17 : List AQInterval := [⟨2, 221, 2, 2207396, 3094084, 16946479301, 16562529161, 0⟩, ⟨6, 234, 2, 3094085, 3787398, 19980178266, 19499466053, 0⟩, ⟨19, 241, 2, 3787399, 4583631, 24513184295, 23960587129, 0⟩, ⟨36, 277, 2, 4583632, 5423629, 105945572226, 105099674027, 0⟩, ⟨5, 222, 1, 5423630, 6000000, 0, 0, 0⟩]
private def mask_g11_4_17 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 19) || ((i == 36)))))
private def pSt_g11_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198555, 26881805, 7632665, 4409004605)
  | 5 => (358020, 54484820, 17913220, 9909503240)
  | 6 => (254320, 36129335, 10926410, 6182789415)
  | 19 => (300300, 42853300, 14205170, 7301849800)
  | 36 => (505626, 83703334, 29187884, 16462442216)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_17 : checkProfileCanon false 17 11 4 ivs_g11_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_17) (mask := mask_g11_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_19.symm | inr hi => subst hi; exact hpT_g11_4_36.symm)
    (by intro i hi; unfold mask_g11_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_17_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_17_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_17_19.symm | inr hi => subst hi; exact hst_g11_4_17_36.symm)
    (by decide +kernel)

private theorem hst_g11_4_18_2 : statsWU 241 59 30 = (197625, 26656745, 7596240, 4354540085) := groupStats_241_59_30
private theorem hst_g11_4_18_5 : statsWU 266 77 39 = (356460, 54068300, 17833400, 9798292400) := groupStats_266_77_39
private theorem hst_g11_4_18_6 : statsWU 251 66 34 = (253164, 35838023, 10875733, 6109378791) := groupStats_251_66_34
private theorem hst_g11_4_18_19 : statsWU 249 73 34 = (298900, 42503300, 14137410, 7214349800) := groupStats_249_73_34
private theorem hst_g11_4_18_36 : statsWU 287 89 43 = (503558, 83107750, 29065586, 16290914024) := groupStats_287_89_43
private def ivs_g11_4_18 : List AQInterval := [⟨2, 222, 2, 2338467, 3203742, 9628847518, 9263683995, 0⟩, ⟨6, 235, 2, 3203743, 3890979, 11191994949, 10788706220, 0⟩, ⟨19, 242, 2, 3890980, 4700619, 13083100668, 12615878391, 0⟩, ⟨36, 278, 2, 4700620, 5522409, 89898954524, 89093953925, 0⟩, ⟨5, 224, 1, 5522410, 6000000, 0, 0, 0⟩]
private def mask_g11_4_18 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 19) || ((i == 36)))))
private def pSt_g11_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (197625, 26656745, 7596240, 4354540085)
  | 5 => (356460, 54068300, 17833400, 9798292400)
  | 6 => (253164, 35838023, 10875733, 6109378791)
  | 19 => (298900, 42503300, 14137410, 7214349800)
  | 36 => (503558, 83107750, 29065586, 16290914024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_18 : checkProfileCanon false 18 11 4 ivs_g11_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_18) (mask := mask_g11_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_19.symm | inr hi => subst hi; exact hpT_g11_4_36.symm)
    (by intro i hi; unfold mask_g11_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_18_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_18_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_18_19.symm | inr hi => subst hi; exact hst_g11_4_18_36.symm)
    (by decide +kernel)

private theorem hst_g11_4_19_2 : statsWU 240 59 30 = (196695, 26432615, 7559815, 4300524755) := groupStats_240_59_30
private theorem hst_g11_4_19_5 : statsWU 265 77 39 = (354900, 53653340, 17753580, 9687913040) := groupStats_265_77_39
private theorem hst_g11_4_19_6 : statsWU 250 66 34 = (252008, 35547867, 10825056, 6036549635) := groupStats_250_66_34
private theorem hst_g11_4_19_19 : statsWU 248 73 34 = (297500, 42154700, 14069650, 7127548400) := groupStats_248_73_34
private theorem hst_g11_4_19_36 : statsWU 286 89 43 = (501490, 82514234, 28943288, 16120574932) := groupStats_286_89_43
private def ivs_g11_4_19 : List AQInterval := [⟨2, 224, 2, 2469538, 3295293, 7194801104, 6880864726, 0⟩, ⟨6, 236, 2, 3295294, 3973977, 6091679274, 5741789813, 0⟩, ⟨19, 243, 2, 3973978, 4779792, 8296899725, 7813916869, 0⟩, ⟨36, 279, 2, 4779793, 5563169, 89738968594, 88729103141, 0⟩, ⟨5, 227, 1, 5563170, 6000000, 0, 0, 0⟩]
private def mask_g11_4_19 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 19) || ((i == 36)))))
private def pSt_g11_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (196695, 26432615, 7559815, 4300524755)
  | 5 => (354900, 53653340, 17753580, 9687913040)
  | 6 => (252008, 35547867, 10825056, 6036549635)
  | 19 => (297500, 42154700, 14069650, 7127548400)
  | 36 => (501490, 82514234, 28943288, 16120574932)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_19 : checkProfileCanon false 19 11 4 ivs_g11_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_19) (mask := mask_g11_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_19.symm | inr hi => subst hi; exact hpT_g11_4_36.symm)
    (by intro i hi; unfold mask_g11_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_19_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_19_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_19_19.symm | inr hi => subst hi; exact hst_g11_4_19_36.symm)
    (by decide +kernel)

private theorem hst_g11_4_20_2 : statsWU 239 59 30 = (195765, 26209415, 7523390, 4246956755) := groupStats_239_59_30
private theorem hst_g11_4_20_5 : statsWU 264 77 39 = (353340, 53239940, 17673760, 9578362040) := groupStats_264_77_39
private theorem hst_g11_4_20_6 : statsWU 249 66 34 = (250852, 35258867, 10774379, 5964299635) := groupStats_249_66_34
private theorem hst_g11_4_20_19 : statsWU 247 73 34 = (296100, 41807500, 14001890, 7041442800) := groupStats_247_73_34
private theorem hst_g11_4_20_51 : statsWU 280 82 39 = (422400, 67536040, 22478480, 12887622440) := groupStats_280_82_39
private def ivs_g11_4_20 : List AQInterval := [⟨2, 225, 2, 2600609, 3384123, 978376354, 704684467, 0⟩, ⟨6, 237, 2, 3384124, 4039245, 2841108006, 2492133636, 0⟩, ⟨19, 244, 2, 4039246, 4835413, 8115484371, 7612267384, 0⟩, ⟨51, 276, 2, 4835414, 5592022, 27097990314, 26347377078, 0⟩, ⟨5, 231, 1, 5592023, 6000000, 0, 0, 0⟩]
private def mask_g11_4_20 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 19) || ((i == 51)))))
private def pSt_g11_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (195765, 26209415, 7523390, 4246956755)
  | 5 => (353340, 53239940, 17673760, 9578362040)
  | 6 => (250852, 35258867, 10774379, 5964299635)
  | 19 => (296100, 41807500, 14001890, 7041442800)
  | 51 => (422400, 67536040, 22478480, 12887622440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_20 : checkProfileCanon false 20 11 4 ivs_g11_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_20) (mask := mask_g11_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_19.symm | inr hi => subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_20_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_20_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_20_19.symm | inr hi => subst hi; exact hst_g11_4_20_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_21_4 : statsWU 238 63 32 = (219120, 29433536, 8980752, 4759115152) := groupStats_238_63_32
private theorem hst_g11_4_21_5 : statsWU 263 77 39 = (351780, 52828100, 17593940, 9469636280) := groupStats_263_77_39
private theorem hst_g11_4_21_6 : statsWU 248 66 34 = (249696, 34971023, 10723702, 5892626479) := groupStats_248_66_34
private theorem hst_g11_4_21_19 : statsWU 246 73 34 = (294700, 41461700, 13934130, 6956030200) := groupStats_246_73_34
private theorem hst_g11_4_21_51 : statsWU 279 82 39 = (420640, 67043240, 22382660, 12749638440) := groupStats_279_82_39
private def ivs_g11_4_21 : List AQInterval := [⟨4, 226, 2, 2731680, 3483423, 21214313305, 20788750634, 0⟩, ⟨6, 238, 2, 3483424, 4103101, 0, 0, 0⟩, ⟨19, 245, 2, 4103102, 4875422, 9767617543, 9232133286, 0⟩, ⟨51, 277, 2, 4875423, 5636428, 31999497972, 31221884743, 0⟩, ⟨5, 234, 1, 5636429, 6000000, 217263933313, 216999787048, 0⟩]
private def mask_g11_4_21 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 6) || ((i == 19) || ((i == 51)))))
private def pSt_g11_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (219120, 29433536, 8980752, 4759115152)
  | 5 => (351780, 52828100, 17593940, 9469636280)
  | 6 => (249696, 34971023, 10723702, 5892626479)
  | 19 => (294700, 41461700, 13934130, 6956030200)
  | 51 => (420640, 67043240, 22382660, 12749638440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_21 : checkProfileCanon false 21 11 4 ivs_g11_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_21) (mask := mask_g11_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_19.symm | inr hi => subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_21_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_21_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_21_19.symm | inr hi => subst hi; exact hst_g11_4_21_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_22_4 : statsWU 237 63 32 = (218064, 29182208, 8936576, 4699299088) := groupStats_237_63_32
private theorem hst_g11_4_22_5 : statsWU 262 77 39 = (350220, 52417820, 17514120, 9361732640) := groupStats_262_77_39
private theorem hst_g11_4_22_14 : statsWU 252 68 32 = (267399, 38113108, 11809556, 6528375238) := groupStats_252_68_32
private theorem hst_g11_4_22_19 : statsWU 245 73 34 = (293300, 41117300, 13866370, 6871307800) := groupStats_245_73_34
private theorem hst_g11_4_22_36 : statsWU 283 89 43 = (495286, 80746094, 28576394, 15616650896) := groupStats_283_89_43
private def ivs_g11_4_22 : List AQInterval := [⟨4, 227, 2, 2862751, 3610931, 11931324389, 11570598968, 0⟩, ⟨14, 243, 2, 3610932, 4223283, 15322827049, 14884315634, 0⟩, ⟨19, 246, 2, 4223284, 4977062, 0, 0, 0⟩, ⟨36, 281, 2, 4977063, 5764461, 63075485325, 62128113531, 0⟩, ⟨5, 236, 1, 5764462, 6000000, 203545878259, 203267460915, 0⟩]
private def mask_g11_4_22 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 14) || ((i == 19) || ((i == 36)))))
private def pSt_g11_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (218064, 29182208, 8936576, 4699299088)
  | 5 => (350220, 52417820, 17514120, 9361732640)
  | 14 => (267399, 38113108, 11809556, 6528375238)
  | 19 => (293300, 41117300, 13866370, 6871307800)
  | 36 => (495286, 80746094, 28576394, 15616650896)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_22 : checkProfileCanon false 22 11 4 ivs_g11_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_22) (mask := mask_g11_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_19.symm | inr hi => subst hi; exact hpT_g11_4_36.symm)
    (by intro i hi; unfold mask_g11_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_22_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_22_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_22_19.symm | inr hi => subst hi; exact hst_g11_4_22_36.symm)
    (by decide +kernel)

private theorem hst_g11_4_23_4 : statsWU 236 63 32 = (217008, 28931936, 8892400, 4639984624) := groupStats_236_63_32
private theorem hst_g11_4_23_14 : statsWU 251 68 32 = (266178, 37805416, 11754490, 6450836854) := groupStats_251_68_32
private theorem hst_g11_4_23_19 : statsWU 244 73 34 = (291900, 40774300, 13798610, 6787272800) := groupStats_244_73_34
private theorem hst_g11_4_23_36 : statsWU 282 89 43 = (493218, 80160850, 28454096, 15451026844) := groupStats_282_89_43
private def ivs_g11_4_23 : List AQInterval := [⟨4, 229, 2, 2993822, 3718022, 8168598026, 7787830580, 0⟩, ⟨14, 244, 2, 3718023, 4322178, 6801362945, 6398966718, 0⟩, ⟨19, 247, 2, 4322179, 5025206, 0, 0, 0⟩, ⟨36, 282, 2, 5025207, 5830840, 63930467631, 62938487574, 0⟩, ⟨36, 283, 2, 5830841, 6000000, 0, 0, 0⟩]
private def mask_g11_4_23 (i : Nat) : Bool := (i == 4) || ((i == 14) || ((i == 19) || ((i == 36))))
private def pSt_g11_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (217008, 28931936, 8892400, 4639984624)
  | 14 => (266178, 37805416, 11754490, 6450836854)
  | 19 => (291900, 40774300, 13798610, 6787272800)
  | 36 => (493218, 80160850, 28454096, 15451026844)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_23 : checkProfileCanon false 23 11 4 ivs_g11_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_23) (mask := mask_g11_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_19.symm | inr hi => subst hi; exact hpT_g11_4_36.symm)
    (by intro i hi; unfold mask_g11_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_23_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_23_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_23_19.symm | inr hi => subst hi; exact hst_g11_4_23_36.symm)
    (by decide +kernel)

private theorem hst_g11_4_24_19 : statsWU 243 73 34 = (290500, 40432700, 13730850, 6703922400) := groupStats_243_73_34
private theorem hst_g11_4_24_36 : statsWU 281 89 43 = (491150, 79577674, 28331798, 15286571212) := groupStats_281_89_43
private theorem hst_g11_4_24_40 : statsWU 231 63 30 = (211327, 27643785, 8646458, 4342611223) := groupStats_231_63_30
private theorem hst_g11_4_24_54 : statsWU 250 80 39 = (354480, 51164260, 18371620, 8749470940) := groupStats_250_80_39
private def ivs_g11_4_24 : List AQInterval := [⟨40, 227, 2, 3124893, 3818566, 2996172514, 2671316350, 0⟩, ⟨19, 240, 2, 3818567, 4414260, 26607682345, 25615284698, 0⟩, ⟨54, 253, 2, 4414261, 5141818, 23481039550, 22753877473, 0⟩, ⟨36, 284, 2, 5141819, 6000000, 55091882540, 53923762883, 0⟩]
private def mask_g11_4_24 (i : Nat) : Bool := (i == 19) || ((i == 36) || ((i == 40) || ((i == 54))))
private def pSt_g11_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (290500, 40432700, 13730850, 6703922400)
  | 36 => (491150, 79577674, 28331798, 15286571212)
  | 40 => (211327, 27643785, 8646458, 4342611223)
  | 54 => (354480, 51164260, 18371620, 8749470940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_24 : checkProfileCanon false 24 11 4 ivs_g11_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_24) (mask := mask_g11_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_40.symm | inr hi => subst hi; exact hpT_g11_4_54.symm)
    (by intro i hi; unfold mask_g11_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_24_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_24_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_24_40.symm | inr hi => subst hi; exact hst_g11_4_24_54.symm)
    (by decide +kernel)

private theorem hst_g11_4_25_19 : statsWU 242 73 34 = (289100, 40092500, 13663090, 6621253800) := groupStats_242_73_34
private theorem hst_g11_4_25_36 : statsWU 280 89 43 = (489082, 78996566, 28209500, 15123279864) := groupStats_280_89_43
private theorem hst_g11_4_25_40 : statsWU 230 63 30 = (210273, 27400311, 8602407, 4286368729) := groupStats_230_63_30
private theorem hst_g11_4_25_54 : statsWU 249 80 39 = (352800, 50744260, 18282320, 8644470940) := groupStats_249_80_39
private def ivs_g11_4_25 : List AQInterval := [⟨40, 229, 2, 3255964, 3893991, 302839286, 2012588, 0⟩, ⟨19, 241, 2, 3893992, 4484669, 23645621573, 23025268625, 0⟩, ⟨54, 254, 2, 4484670, 5226237, 18719418386, 18145968582, 0⟩, ⟨36, 283, 2, 5226238, 6000000, 16050643452, 15322127776, 0⟩]
private def mask_g11_4_25 (i : Nat) : Bool := (i == 19) || ((i == 36) || ((i == 40) || ((i == 54))))
private def pSt_g11_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (289100, 40092500, 13663090, 6621253800)
  | 36 => (489082, 78996566, 28209500, 15123279864)
  | 40 => (210273, 27400311, 8602407, 4286368729)
  | 54 => (352800, 50744260, 18282320, 8644470940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_25 : checkProfileCanon false 25 11 4 ivs_g11_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_25) (mask := mask_g11_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_40.symm | inr hi => subst hi; exact hpT_g11_4_54.symm)
    (by intro i hi; unfold mask_g11_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_25_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_25_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_25_40.symm | inr hi => subst hi; exact hst_g11_4_25_54.symm)
    (by decide +kernel)

private theorem hst_g11_4_26_6 : statsWU 243 66 34 = (243916, 33549143, 10470317, 5542832439) := groupStats_243_66_34
private theorem hst_g11_4_26_19 : statsWU 241 73 34 = (287700, 39753700, 13595330, 6539264200) := groupStats_241_73_34
private theorem hst_g11_4_26_36 : statsWU 279 89 43 = (487014, 78417526, 28087202, 14961148664) := groupStats_279_89_43
private theorem hst_g11_4_26_54 : statsWU 248 80 39 = (351120, 50325940, 18193020, 8540309260) := groupStats_248_80_39
private def ivs_g11_4_26 : List AQInterval := [⟨6, 239, 2, 3387035, 4019481, 9637569645, 9190442063, 0⟩, ⟨19, 242, 2, 4019482, 4629594, 6548600695, 6055203365, 0⟩, ⟨54, 256, 2, 4629595, 5401040, 7719494594, 7226435602, 0⟩, ⟨36, 283, 2, 5401041, 6000000, 0, 0, 0⟩]
private def mask_g11_4_26 (i : Nat) : Bool := (i == 6) || ((i == 19) || ((i == 36) || ((i == 54))))
private def pSt_g11_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (243916, 33549143, 10470317, 5542832439)
  | 19 => (287700, 39753700, 13595330, 6539264200)
  | 36 => (487014, 78417526, 28087202, 14961148664)
  | 54 => (351120, 50325940, 18193020, 8540309260)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_26 : checkProfileCanon false 26 11 4 ivs_g11_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_26) (mask := mask_g11_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_36.symm | inr hi => subst hi; exact hpT_g11_4_54.symm)
    (by intro i hi; unfold mask_g11_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_26_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_26_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_26_36.symm | inr hi => subst hi; exact hst_g11_4_26_54.symm)
    (by decide +kernel)

private theorem hst_g11_4_27_5 : statsWU 257 77 39 = (342420, 50389820, 17115020, 8834437040) := groupStats_257_77_39
private theorem hst_g11_4_27_6 : statsWU 242 66 34 = (242760, 33268235, 10419640, 5474571795) := groupStats_242_66_34
private theorem hst_g11_4_27_19 : statsWU 240 73 34 = (286300, 39416300, 13527570, 6457950800) := groupStats_240_73_34
private theorem hst_g11_4_27_36 : statsWU 278 89 43 = (484946, 77840554, 27964904, 14800173476) := groupStats_278_89_43
private def ivs_g11_4_27 : List AQInterval := [⟨6, 240, 2, 3518106, 4113591, 1573695281, 1228690770, 0⟩, ⟨19, 244, 2, 4113592, 4716700, 12675863380, 12132499303, 0⟩, ⟨5, 264, 2, 4716701, 5381131, 49751991, 0, 0⟩, ⟨36, 283, 2, 5381132, 6000000, 0, 0, 0⟩]
private def mask_g11_4_27 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 19) || ((i == 36))))
private def pSt_g11_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342420, 50389820, 17115020, 8834437040)
  | 6 => (242760, 33268235, 10419640, 5474571795)
  | 19 => (286300, 39416300, 13527570, 6457950800)
  | 36 => (484946, 77840554, 27964904, 14800173476)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_27 : checkProfileCanon false 27 11 4 ivs_g11_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_27) (mask := mask_g11_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_19.symm | inr hi => subst hi; exact hpT_g11_4_36.symm)
    (by intro i hi; unfold mask_g11_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_27_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_27_19.symm | inr hi => subst hi; exact hst_g11_4_27_36.symm)
    (by decide +kernel)

private theorem hst_g11_4_28_5 : statsWU 256 77 39 = (340860, 49988900, 17035200, 8731400600) := groupStats_256_77_39
private theorem hst_g11_4_28_6 : statsWU 241 66 34 = (241604, 32988483, 10368963, 5406871811) := groupStats_241_66_34
private theorem hst_g11_4_28_19 : statsWU 239 73 34 = (284900, 39080300, 13459810, 6377310800) := groupStats_239_73_34
private theorem hst_g11_4_28_36 : statsWU 277 89 43 = (482878, 77265650, 27842606, 14640350164) := groupStats_277_89_43
private def ivs_g11_4_28 : List AQInterval := [⟨6, 242, 2, 3649177, 4185180, 0, 0, 0⟩, ⟨19, 245, 2, 4185181, 4775634, 10686003318, 10055569874, 0⟩, ⟨5, 265, 2, 4775635, 5407790, 4467520975, 3977123654, 0⟩, ⟨36, 283, 2, 5407791, 6000000, 0, 0, 0⟩]
private def mask_g11_4_28 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 19) || ((i == 36))))
private def pSt_g11_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340860, 49988900, 17035200, 8731400600)
  | 6 => (241604, 32988483, 10368963, 5406871811)
  | 19 => (284900, 39080300, 13459810, 6377310800)
  | 36 => (482878, 77265650, 27842606, 14640350164)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_28 : checkProfileCanon false 28 11 4 ivs_g11_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_28) (mask := mask_g11_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_19.symm | inr hi => subst hi; exact hpT_g11_4_36.symm)
    (by intro i hi; unfold mask_g11_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_28_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_28_19.symm | inr hi => subst hi; exact hst_g11_4_28_36.symm)
    (by decide +kernel)

private theorem hst_g11_4_29_14 : statsWU 245 68 32 = (258852, 35984905, 11424094, 5998418503) := groupStats_245_68_32
private theorem hst_g11_4_29_19 : statsWU 238 73 34 = (283500, 38745700, 13392050, 6297341400) := groupStats_238_73_34
private theorem hst_g11_4_29_36 : statsWU 276 89 43 = (480810, 76692814, 27720308, 14481674592) := groupStats_276_89_43
private theorem hst_g11_4_29_51 : statsWU 271 82 39 = (406560, 63164200, 21616100, 11680889000) := groupStats_271_82_39
private def ivs_g11_4_29 : List AQInterval := [⟨14, 246, 2, 3780248, 4288711, 12595678595, 12093234630, 0⟩, ⟨19, 246, 2, 4288712, 4884162, 0, 0, 0⟩, ⟨51, 276, 2, 4884163, 5506173, 32248378784, 31467123232, 0⟩, ⟨36, 283, 2, 5506174, 6000000, 0, 0, 0⟩]
private def mask_g11_4_29 (i : Nat) : Bool := (i == 14) || ((i == 19) || ((i == 36) || ((i == 51))))
private def pSt_g11_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258852, 35984905, 11424094, 5998418503)
  | 19 => (283500, 38745700, 13392050, 6297341400)
  | 36 => (480810, 76692814, 27720308, 14481674592)
  | 51 => (406560, 63164200, 21616100, 11680889000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_29 : checkProfileCanon false 29 11 4 ivs_g11_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_29) (mask := mask_g11_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_36.symm | inr hi => subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_29_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_29_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_29_36.symm | inr hi => subst hi; exact hst_g11_4_29_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_30_19 : statsWU 237 73 34 = (282100, 38412500, 13324290, 6218039800) := groupStats_237_73_34
private theorem hst_g11_4_30_36 : statsWU 275 89 43 = (478742, 76122046, 27598010, 14324142624) := groupStats_275_89_43
private theorem hst_g11_4_30_54 : statsWU 244 80 39 = (344400, 48669460, 17835820, 8131978540) := groupStats_244_80_39
private def ivs_g11_4_30 : List AQInterval := [⟨19, 242, 2, 3911319, 4451054, 25141479340, 24501242512, 0⟩, ⟨54, 252, 2, 4451055, 5053192, 14264074659, 13707495606, 0⟩, ⟨36, 282, 2, 5053193, 5733189, 75313239699, 73553246371, 0⟩, ⟨36, 283, 2, 5733190, 6000000, 0, 0, 0⟩]
private def mask_g11_4_30 (i : Nat) : Bool := (i == 19) || ((i == 36) || ((i == 54)))
private def pSt_g11_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (282100, 38412500, 13324290, 6218039800)
  | 36 => (478742, 76122046, 27598010, 14324142624)
  | 54 => (344400, 48669460, 17835820, 8131978540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_30 : checkProfileCanon false 30 11 4 ivs_g11_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_30) (mask := mask_g11_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_36.symm | inr hi => subst hi; exact hpT_g11_4_54.symm)
    (by intro i hi; unfold mask_g11_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_30_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_30_36.symm | inr hi => subst hi; exact hst_g11_4_30_54.symm)
    (by decide +kernel)

private theorem hst_g11_4_31_19 : statsWU 236 73 34 = (280700, 38080700, 13256530, 6139403200) := groupStats_236_73_34
private theorem hst_g11_4_31_36 : statsWU 274 89 43 = (476674, 75553346, 27475712, 14167750124) := groupStats_274_89_43
private theorem hst_g11_4_31_54 : statsWU 243 80 39 = (342720, 48259540, 17746520, 8031958060) := groupStats_243_80_39
private def ivs_g11_4_31 : List AQInterval := [⟨19, 245, 2, 4042390, 4662375, 18513641240, 18007050474, 0⟩, ⟨54, 256, 2, 4662376, 5335396, 11703424188, 11037482392, 0⟩, ⟨36, 283, 2, 5335397, 6000000, 1034387617, 387785814, 0⟩]
private def mask_g11_4_31 (i : Nat) : Bool := (i == 19) || ((i == 36) || ((i == 54)))
private def pSt_g11_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (280700, 38080700, 13256530, 6139403200)
  | 36 => (476674, 75553346, 27475712, 14167750124)
  | 54 => (342720, 48259540, 17746520, 8031958060)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_31 : checkProfileCanon false 31 11 4 ivs_g11_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_31) (mask := mask_g11_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_36.symm | inr hi => subst hi; exact hpT_g11_4_54.symm)
    (by intro i hi; unfold mask_g11_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_31_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_31_36.symm | inr hi => subst hi; exact hst_g11_4_31_54.symm)
    (by decide +kernel)

private theorem hst_g11_4_32_5 : statsWU 252 77 39 = (334620, 48400820, 16715920, 8327226440) := groupStats_252_77_39
private theorem hst_g11_4_32_36 : statsWU 273 89 43 = (474606, 74986714, 27353414, 14012492956) := groupStats_273_89_43
private theorem hst_g11_4_32_51 : statsWU 268 82 39 = (401280, 61738600, 21328640, 11295973480) := groupStats_268_82_39
private def ivs_g11_4_32 : List AQInterval := [⟨5, 255, 2, 4173461, 4481963, 44340465275, 43185742432, 0⟩, ⟨5, 260, 2, 4481964, 5021248, 14003761513, 13350140304, 0⟩, ⟨51, 278, 2, 5021249, 5653044, 25722219685, 24761088009, 0⟩, ⟨36, 283, 2, 5653045, 6000000, 0, 0, 0⟩]
private def mask_g11_4_32 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334620, 48400820, 16715920, 8327226440)
  | 36 => (474606, 74986714, 27353414, 14012492956)
  | 51 => (401280, 61738600, 21328640, 11295973480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_32 : checkProfileCanon false 32 11 4 ivs_g11_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_32) (mask := mask_g11_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_36.symm | inr hi => subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_32_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_32_36.symm | inr hi => subst hi; exact hst_g11_4_32_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_33_5 : statsWU 251 77 39 = (333060, 48007700, 16636100, 8228160200) := groupStats_251_77_39
private theorem hst_g11_4_33_36 : statsWU 272 89 43 = (472538, 74422150, 27231116, 13858366984) := groupStats_272_89_43
private def ivs_g11_4_33 : List AQInterval := [⟨5, 259, 2, 4304532, 4818334, 35335157177, 34518505891, 0⟩, ⟨5, 265, 2, 4818335, 5368521, 2895518085, 2402729711, 0⟩, ⟨36, 283, 2, 5368522, 6000000, 0, 0, 0⟩]
private def mask_g11_4_33 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g11_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333060, 48007700, 16636100, 8228160200)
  | 36 => (472538, 74422150, 27231116, 13858366984)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_33 : checkProfileCanon false 33 11 4 ivs_g11_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_33) (mask := mask_g11_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => subst hi; exact hpT_g11_4_36.symm)
    (by intro i hi; unfold mask_g11_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_33_5.symm | inr hi => subst hi; exact hst_g11_4_33_36.symm)
    (by decide +kernel)

private theorem hst_g11_4_34_5 : statsWU 250 77 39 = (331500, 47616140, 16556280, 8129878640) := groupStats_250_77_39
private theorem hst_g11_4_34_36 : statsWU 271 89 43 = (470470, 73859654, 27108818, 13705368072) := groupStats_271_89_43
private theorem hst_g11_4_34_51 : statsWU 266 82 39 = (397760, 60797000, 21137000, 11044094600) := groupStats_266_82_39
private def ivs_g11_4_34 : List AQInterval := [⟨5, 262, 2, 4435603, 5026431, 28656383797, 27914061586, 0⟩, ⟨51, 278, 2, 5026432, 5606449, 31526275003, 30551456505, 0⟩, ⟨36, 284, 2, 5606450, 6000000, 0, 0, 0⟩]
private def mask_g11_4_34 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331500, 47616140, 16556280, 8129878640)
  | 36 => (470470, 73859654, 27108818, 13705368072)
  | 51 => (397760, 60797000, 21137000, 11044094600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_34 : checkProfileCanon false 34 11 4 ivs_g11_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_34) (mask := mask_g11_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_36.symm | inr hi => subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_34_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_34_36.symm | inr hi => subst hi; exact hst_g11_4_34_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_35_5 : statsWU 249 77 39 = (329940, 47226140, 16476460, 8032378640) := groupStats_249_77_39
private theorem hst_g11_4_35_36 : statsWU 270 89 43 = (468402, 73299226, 26986520, 13553492084) := groupStats_270_89_43
private def ivs_g11_4_35 : List AQInterval := [⟨5, 264, 2, 4566674, 5187871, 18601448049, 17542113060, 0⟩, ⟨36, 283, 2, 5187872, 5887030, 47070086408, 46198023397, 0⟩, ⟨36, 284, 2, 5887031, 6000000, 0, 0, 0⟩]
private def mask_g11_4_35 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g11_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329940, 47226140, 16476460, 8032378640)
  | 36 => (468402, 73299226, 26986520, 13553492084)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_35 : checkProfileCanon false 35 11 4 ivs_g11_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_35) (mask := mask_g11_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => subst hi; exact hpT_g11_4_36.symm)
    (by intro i hi; unfold mask_g11_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_35_5.symm | inr hi => subst hi; exact hst_g11_4_35_36.symm)
    (by decide +kernel)

private theorem hst_g11_4_36_5 : statsWU 248 77 39 = (328380, 46837700, 16396640, 7935657080) := groupStats_248_77_39
private theorem hst_g11_4_36_36 : statsWU 269 89 43 = (466334, 72740866, 26864222, 13402734884) := groupStats_269_89_43
private def ivs_g11_4_36 : List AQInterval := [⟨5, 265, 2, 4697745, 5334489, 2960191326, 2473196152, 0⟩, ⟨36, 284, 2, 5334490, 6000000, 15350103171, 14596142574, 0⟩]
private def mask_g11_4_36 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g11_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328380, 46837700, 16396640, 7935657080)
  | 36 => (466334, 72740866, 26864222, 13402734884)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_36 : checkProfileCanon false 36 11 4 ivs_g11_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_36) (mask := mask_g11_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => subst hi; exact hpT_g11_4_36.symm)
    (by intro i hi; unfold mask_g11_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_36_5.symm | inr hi => subst hi; exact hst_g11_4_36_36.symm)
    (by decide +kernel)

private theorem hst_g11_4_37_51 : statsWU 263 82 39 = (392480, 59397800, 20849540, 10673303080) := groupStats_263_82_39
private def ivs_g11_4_37 : List AQInterval := [⟨51, 274, 2, 4828816, 5205050, 47069964650, 45974034341, 0⟩, ⟨51, 280, 2, 5205051, 5808512, 10896029585, 10322672773, 0⟩, ⟨51, 283, 2, 5808513, 6000000, 0, 0, 0⟩]
private def mask_g11_4_37 (i : Nat) : Bool := (i == 51)
private def pSt_g11_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (392480, 59397800, 20849540, 10673303080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_37 : checkProfileCanon false 37 11 4 ivs_g11_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_37) (mask := mask_g11_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_37_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_38_51 : statsWU 262 82 39 = (390720, 58934920, 20753720, 10551565640) := groupStats_262_82_39
private def ivs_g11_4_38 : List AQInterval := [⟨51, 277, 2, 4959887, 5484659, 34492421893, 33636812278, 0⟩, ⟨51, 283, 2, 5484660, 6000000, 0, 0, 0⟩]
private def mask_g11_4_38 (i : Nat) : Bool := (i == 51)
private def pSt_g11_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (390720, 58934920, 20753720, 10551565640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_38 : checkProfileCanon false 38 11 4 ivs_g11_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_38) (mask := mask_g11_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_38_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_39_51 : statsWU 261 82 39 = (388960, 58473800, 20657900, 10430752200) := groupStats_261_82_39
private def ivs_g11_4_39 : List AQInterval := [⟨51, 280, 2, 5090958, 5716242, 26409964679, 25715773642, 0⟩, ⟨51, 283, 2, 5716243, 6000000, 0, 0, 0⟩]
private def mask_g11_4_39 (i : Nat) : Bool := (i == 51)
private def pSt_g11_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (388960, 58473800, 20657900, 10430752200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_39 : checkProfileCanon false 39 11 4 ivs_g11_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_39) (mask := mask_g11_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_39_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_40_51 : statsWU 260 82 39 = (387200, 58014440, 20562080, 10310859240) := groupStats_260_82_39
private def ivs_g11_4_40 : List AQInterval := [⟨51, 282, 2, 5222029, 5892487, 13929940898, 13353810962, 0⟩, ⟨51, 283, 2, 5892488, 6000000, 0, 0, 0⟩]
private def mask_g11_4_40 (i : Nat) : Bool := (i == 51)
private def pSt_g11_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (387200, 58014440, 20562080, 10310859240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_40 : checkProfileCanon false 40 11 4 ivs_g11_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_40) (mask := mask_g11_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_40_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_41_51 : statsWU 259 82 39 = (385440, 57556840, 20466260, 10191883240) := groupStats_259_82_39
private def ivs_g11_4_41 : List AQInterval := [⟨51, 283, 2, 5353100, 6000000, 0, 0, 0⟩]
private def mask_g11_4_41 (i : Nat) : Bool := (i == 51)
private def pSt_g11_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (385440, 57556840, 20466260, 10191883240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_41 : checkProfileCanon false 41 11 4 ivs_g11_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_41) (mask := mask_g11_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_41_51.symm)
    (by decide +kernel)

theorem groupLo_11_4_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 11 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g11_4_7, hpr_g11_4_7⟩
  | 8 => exact ⟨ivs_g11_4_8, hpr_g11_4_8⟩
  | 9 => exact ⟨ivs_g11_4_9, hpr_g11_4_9⟩
  | 10 => exact ⟨ivs_g11_4_10, hpr_g11_4_10⟩
  | 11 => exact ⟨ivs_g11_4_11, hpr_g11_4_11⟩
  | 12 => exact ⟨ivs_g11_4_12, hpr_g11_4_12⟩
  | 13 => exact ⟨ivs_g11_4_13, hpr_g11_4_13⟩
  | 14 => exact ⟨ivs_g11_4_14, hpr_g11_4_14⟩
  | 15 => exact ⟨ivs_g11_4_15, hpr_g11_4_15⟩
  | 16 => exact ⟨ivs_g11_4_16, hpr_g11_4_16⟩
  | 17 => exact ⟨ivs_g11_4_17, hpr_g11_4_17⟩
  | 18 => exact ⟨ivs_g11_4_18, hpr_g11_4_18⟩
  | 19 => exact ⟨ivs_g11_4_19, hpr_g11_4_19⟩
  | 20 => exact ⟨ivs_g11_4_20, hpr_g11_4_20⟩
  | 21 => exact ⟨ivs_g11_4_21, hpr_g11_4_21⟩
  | 22 => exact ⟨ivs_g11_4_22, hpr_g11_4_22⟩
  | 23 => exact ⟨ivs_g11_4_23, hpr_g11_4_23⟩
  | 24 => exact ⟨ivs_g11_4_24, hpr_g11_4_24⟩
  | 25 => exact ⟨ivs_g11_4_25, hpr_g11_4_25⟩
  | 26 => exact ⟨ivs_g11_4_26, hpr_g11_4_26⟩
  | 27 => exact ⟨ivs_g11_4_27, hpr_g11_4_27⟩
  | 28 => exact ⟨ivs_g11_4_28, hpr_g11_4_28⟩
  | 29 => exact ⟨ivs_g11_4_29, hpr_g11_4_29⟩
  | 30 => exact ⟨ivs_g11_4_30, hpr_g11_4_30⟩
  | 31 => exact ⟨ivs_g11_4_31, hpr_g11_4_31⟩
  | 32 => exact ⟨ivs_g11_4_32, hpr_g11_4_32⟩
  | 33 => exact ⟨ivs_g11_4_33, hpr_g11_4_33⟩
  | 34 => exact ⟨ivs_g11_4_34, hpr_g11_4_34⟩
  | 35 => exact ⟨ivs_g11_4_35, hpr_g11_4_35⟩
  | 36 => exact ⟨ivs_g11_4_36, hpr_g11_4_36⟩
  | 37 => exact ⟨ivs_g11_4_37, hpr_g11_4_37⟩
  | 38 => exact ⟨ivs_g11_4_38, hpr_g11_4_38⟩
  | 39 => exact ⟨ivs_g11_4_39, hpr_g11_4_39⟩
  | 40 => exact ⟨ivs_g11_4_40, hpr_g11_4_40⟩
  | 41 => exact ⟨ivs_g11_4_41, hpr_g11_4_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
