import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup6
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

private abbrev pB_g10_4_5 := baseRank_78_39
private abbrev pT_g10_4_5 := tailRank_78_39
private theorem hpT_g10_4_5 : buildWUTables 78 39 = (pB_g10_4_5, pT_g10_4_5) := rank_eq_78_39
private abbrev pB_g10_4_17 := baseRank_59_27
private abbrev pT_g10_4_17 := tailRank_59_27
private theorem hpT_g10_4_17 : buildWUTables 59 27 = (pB_g10_4_17, pT_g10_4_17) := rank_eq_59_27
private abbrev pB_g10_4_19 := baseRank_74_34
private abbrev pT_g10_4_19 := tailRank_74_34
private theorem hpT_g10_4_19 : buildWUTables 74 34 = (pB_g10_4_19, pT_g10_4_19) := rank_eq_74_34
private abbrev pB_g10_4_20 := baseRank_73_34
private abbrev pT_g10_4_20 := tailRank_73_34
private theorem hpT_g10_4_20 : buildWUTables 73 34 = (pB_g10_4_20, pT_g10_4_20) := rank_eq_73_34
private abbrev pB_g10_4_36 := baseRank_90_43
private abbrev pT_g10_4_36 := tailRank_90_43
private theorem hpT_g10_4_36 : buildWUTables 90 43 = (pB_g10_4_36, pT_g10_4_36) := rank_eq_90_43
private abbrev pB_g10_4_38 := baseRank_102_50
private abbrev pT_g10_4_38 := tailRank_102_50
private theorem hpT_g10_4_38 : buildWUTables 102 50 = (pB_g10_4_38, pT_g10_4_38) := rank_eq_102_50
private abbrev pB_g10_4_40 := baseRank_64_30
private abbrev pT_g10_4_40 := tailRank_64_30
private theorem hpT_g10_4_40 : buildWUTables 64 30 = (pB_g10_4_40, pT_g10_4_40) := rank_eq_64_30
private abbrev pB_g10_4_51 := baseRank_83_39
private abbrev pT_g10_4_51 := tailRank_83_39
private theorem hpT_g10_4_51 : buildWUTables 83 39 = (pB_g10_4_51, pT_g10_4_51) := rank_eq_83_39
private abbrev pB_g10_4_53 := baseRank_108_53
private abbrev pT_g10_4_53 := tailRank_108_53
private theorem hpT_g10_4_53 : buildWUTables 108 53 = (pB_g10_4_53, pT_g10_4_53) := rank_eq_108_53
private abbrev pB_g10_4_58 := baseRank_81_38
private abbrev pT_g10_4_58 := tailRank_81_38
private theorem hpT_g10_4_58 : buildWUTables 81 38 = (pB_g10_4_58, pT_g10_4_58) := rank_eq_81_38
private abbrev pB_g10_4_59 := baseRank_102_50
private abbrev pT_g10_4_59 := tailRank_102_50
private theorem hpT_g10_4_59 : buildWUTables 102 50 = (pB_g10_4_59, pT_g10_4_59) := rank_eq_102_50
private abbrev pB_g10_4_61 := baseRank_112_51
private abbrev pT_g10_4_61 := tailRank_112_51
private theorem hpT_g10_4_61 : buildWUTables 112 51 = (pB_g10_4_61, pT_g10_4_61) := rank_eq_112_51
private def pTbl_g10_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g10_4_5, pT_g10_4_5)
  | 17 => (pB_g10_4_17, pT_g10_4_17)
  | 19 => (pB_g10_4_19, pT_g10_4_19)
  | 20 => (pB_g10_4_20, pT_g10_4_20)
  | 36 => (pB_g10_4_36, pT_g10_4_36)
  | 38 => (pB_g10_4_38, pT_g10_4_38)
  | 40 => (pB_g10_4_40, pT_g10_4_40)
  | 51 => (pB_g10_4_51, pT_g10_4_51)
  | 53 => (pB_g10_4_53, pT_g10_4_53)
  | 58 => (pB_g10_4_58, pT_g10_4_58)
  | 59 => (pB_g10_4_59, pT_g10_4_59)
  | 61 => (pB_g10_4_61, pT_g10_4_61)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_4_6_5 : statsWU 278 78 39 = (384000, 60650800, 19479200, 11473695600) := groupStats_278_78_39
private theorem hst_g10_4_6_51 : statsWU 294 83 39 = (456300, 76272600, 24588540, 15261563100) := groupStats_294_83_39
private def ivs_g10_4_6 : List AQInterval := [⟨51, 254, 4, 768216, 1526578, 0, 0, 0⟩, ⟨5, 236, 3, 1526579, 1958858, 52212695125, 51032969195, 0⟩, ⟨5, 245, 3, 1958859, 2523511, 8320016678, 7596022588, 0⟩, ⟨51, 267, 3, 2523512, 3119825, 16449477685, 15287040572, 0⟩, ⟨5, 252, 2, 3119826, 6000000, 0, 0, 0⟩]
private def mask_g10_4_6 (i : Nat) : Bool := (i == 5) || ((i == 51))
private def pSt_g10_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (384000, 60650800, 19479200, 11473695600)
  | 51 => (456300, 76272600, 24588540, 15261563100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_6 : checkProfileCanon false 6 10 4 ivs_g10_4_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_6) (mask := mask_g10_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_6_5.symm | inr hi => subst hi; exact hst_g10_4_6_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_7_5 : statsWU 277 78 39 = (382400, 60206000, 19396260, 11350041200) := groupStats_277_78_39
private theorem hst_g10_4_7_36 : statsWU 298 90 43 = (536448, 91627888, 31323644, 18629029232) := groupStats_298_90_43
private theorem hst_g10_4_7_51 : statsWU 293 83 39 = (454500, 75743400, 24489400, 15105978300) := groupStats_293_83_39
private def ivs_g10_4_7 : List AQInterval := [⟨36, 257, 4, 899287, 1553426, 51491343216, 49958910827, 0⟩, ⟨5, 237, 3, 1553427, 1998233, 57473896761, 56236773778, 0⟩, ⟨5, 246, 3, 1998234, 2561637, 11017047957, 10290417605, 0⟩, ⟨51, 267, 3, 2561638, 3143502, 300833074, 0, 0⟩, ⟨5, 215, 1, 3143503, 6000000, 0, 0, 0⟩]
private def mask_g10_4_7 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (382400, 60206000, 19396260, 11350041200)
  | 36 => (536448, 91627888, 31323644, 18629029232)
  | 51 => (454500, 75743400, 24489400, 15105978300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_7 : checkProfileCanon false 7 10 4 ivs_g10_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_7) (mask := mask_g10_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_36.symm | inr hi => subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_7_36.symm | inr hi => subst hi; exact hst_g10_4_7_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_8_5 : statsWU 276 78 39 = (380800, 59762800, 19313320, 11227274800) := groupStats_276_78_39
private theorem hst_g10_4_8_36 : statsWU 297 90 43 = (534336, 90998512, 31197386, 18441475184) := groupStats_297_90_43
private theorem hst_g10_4_8_51 : statsWU 292 83 39 = (452700, 75216000, 24390260, 14951450100) := groupStats_292_83_39
private def ivs_g10_4_8 : List AQInterval := [⟨36, 261, 4, 1030358, 1705728, 30272818181, 28643066765, 0⟩, ⟨5, 240, 3, 1705729, 2196707, 38373165441, 37337886548, 0⟩, ⟨5, 250, 3, 2196708, 2748997, 4639539853, 3593658098, 0⟩, ⟨51, 271, 3, 2748998, 3319786, 0, 0, 0⟩, ⟨5, 216, 1, 3319787, 6000000, 0, 0, 0⟩]
private def mask_g10_4_8 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (380800, 59762800, 19313320, 11227274800)
  | 36 => (534336, 90998512, 31197386, 18441475184)
  | 51 => (452700, 75216000, 24390260, 14951450100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_8 : checkProfileCanon false 8 10 4 ivs_g10_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_8) (mask := mask_g10_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_36.symm | inr hi => subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_8_36.symm | inr hi => subst hi; exact hst_g10_4_8_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_9_5 : statsWU 275 78 39 = (379200, 59321200, 19230380, 11105393200) := groupStats_275_78_39
private theorem hst_g10_4_9_36 : statsWU 296 90 43 = (532224, 90371248, 31071128, 18255177776) := groupStats_296_90_43
private theorem hst_g10_4_9_51 : statsWU 291 83 39 = (450900, 74690400, 24291120, 14797974900) := groupStats_291_83_39
private def ivs_g10_4_9 : List AQInterval := [⟨36, 264, 4, 1161429, 1836470, 5980749176, 4405793293, 0⟩, ⟨5, 243, 3, 1836471, 2364267, 30254269268, 29394878137, 0⟩, ⟨51, 263, 3, 2364268, 2898514, 22320802705, 21319442487, 0⟩, ⟨36, 276, 3, 2898515, 3425214, 33736339801, 31949560879, 0⟩, ⟨5, 220, 1, 3425215, 6000000, 0, 0, 0⟩]
private def mask_g10_4_9 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (379200, 59321200, 19230380, 11105393200)
  | 36 => (532224, 90371248, 31071128, 18255177776)
  | 51 => (450900, 74690400, 24291120, 14797974900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_9 : checkProfileCanon false 9 10 4 ivs_g10_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_9) (mask := mask_g10_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_36.symm | inr hi => subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_9_36.symm | inr hi => subst hi; exact hst_g10_4_9_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_10_5 : statsWU 274 78 39 = (377600, 58881200, 19147440, 10984393200) := groupStats_274_78_39
private theorem hst_g10_4_10_36 : statsWU 295 90 43 = (530112, 89746096, 30944870, 18070132784) := groupStats_295_90_43
private theorem hst_g10_4_10_51 : statsWU 290 83 39 = (449100, 74166600, 24191980, 14645549100) := groupStats_290_83_39
private def ivs_g10_4_10 : List AQInterval := [⟨36, 266, 4, 1292500, 1867901, 0, 0, 0⟩, ⟨5, 244, 3, 1867902, 2398987, 32291473080, 30899260445, 0⟩, ⟨51, 264, 3, 2398988, 2934373, 27094901289, 26070971673, 0⟩, ⟨36, 276, 3, 2934374, 3448850, 15795551502, 14607872151, 0⟩, ⟨51, 259, 2, 3448851, 4706229, 117844793667, 117225736194, 0⟩, ⟨5, 258, 2, 4706230, 6000000, 0, 0, 0⟩]
private def mask_g10_4_10 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (377600, 58881200, 19147440, 10984393200)
  | 36 => (530112, 89746096, 30944870, 18070132784)
  | 51 => (449100, 74166600, 24191980, 14645549100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_10 : checkProfileCanon false 10 10 4 ivs_g10_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_10) (mask := mask_g10_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_36.symm | inr hi => subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_10_36.symm | inr hi => subst hi; exact hst_g10_4_10_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_11_5 : statsWU 273 78 39 = (376000, 58442800, 19064500, 10864271600) := groupStats_273_78_39
private theorem hst_g10_4_11_36 : statsWU 294 90 43 = (528000, 89123056, 30818612, 17886335984) := groupStats_294_90_43
private theorem hst_g10_4_11_51 : statsWU 289 83 39 = (447300, 73644600, 24092840, 14494169100) := groupStats_289_83_39
private def ivs_g10_4_11 : List AQInterval := [⟨5, 238, 3, 1423571, 1949533, 76010902115, 74418727577, 0⟩, ⟨5, 245, 3, 1949534, 2485018, 14787026797, 13908403682, 0⟩, ⟨51, 265, 3, 2485019, 3013006, 7721660832, 6872571221, 0⟩, ⟨36, 278, 3, 3013007, 3538598, 18938934519, 17663666928, 0⟩, ⟨5, 250, 2, 3538599, 4405576, 115920292444, 115405330457, 0⟩, ⟨5, 259, 2, 4405577, 6000000, 0, 0, 0⟩]
private def mask_g10_4_11 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (376000, 58442800, 19064500, 10864271600)
  | 36 => (528000, 89123056, 30818612, 17886335984)
  | 51 => (447300, 73644600, 24092840, 14494169100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_11 : checkProfileCanon false 11 10 4 ivs_g10_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_11) (mask := mask_g10_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_36.symm | inr hi => subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_11_36.symm | inr hi => subst hi; exact hst_g10_4_11_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_12_5 : statsWU 272 78 39 = (374400, 58006000, 18981560, 10745025200) := groupStats_272_78_39
private theorem hst_g10_4_12_36 : statsWU 293 90 43 = (525888, 88502128, 30692354, 17703783152) := groupStats_293_90_43
private theorem hst_g10_4_12_51 : statsWU 288 83 39 = (445500, 73124400, 23993700, 14343831300) := groupStats_288_83_39
private def ivs_g10_4_12 : List AQInterval := [⟨5, 243, 3, 1554642, 2207111, 64608974474, 63361135476, 0⟩, ⟨5, 250, 3, 2207112, 2737777, 172269738, 0, 0⟩, ⟨51, 270, 3, 2737778, 3256366, 0, 0, 0⟩, ⟨36, 283, 3, 3256367, 3783763, 6503259809, 5477651651, 0⟩, ⟨36, 267, 2, 3783764, 4963474, 178578907328, 177845227078, 0⟩, ⟨5, 260, 2, 4963475, 6000000, 0, 0, 0⟩]
private def mask_g10_4_12 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (374400, 58006000, 18981560, 10745025200)
  | 36 => (525888, 88502128, 30692354, 17703783152)
  | 51 => (445500, 73124400, 23993700, 14343831300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_12 : checkProfileCanon false 12 10 4 ivs_g10_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_12) (mask := mask_g10_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_36.symm | inr hi => subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_12_36.symm | inr hi => subst hi; exact hst_g10_4_12_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_13_5 : statsWU 271 78 39 = (372800, 57570800, 18898620, 10626650800) := groupStats_271_78_39
private theorem hst_g10_4_13_36 : statsWU 292 90 43 = (523776, 87883312, 30566096, 17522470064) := groupStats_292_90_43
private theorem hst_g10_4_13_51 : statsWU 287 83 39 = (443700, 72606000, 23894560, 14194532100) := groupStats_287_83_39
private def ivs_g10_4_13 : List AQInterval := [⟨5, 246, 3, 1685713, 2396764, 47527660220, 46512203520, 0⟩, ⟨51, 264, 3, 2396765, 2894174, 37083969912, 35334863286, 0⟩, ⟨51, 273, 3, 2894175, 3368599, 0, 0, 0⟩, ⟨36, 285, 3, 3368600, 3874468, 0, 0, 0⟩, ⟨36, 267, 2, 3874469, 4712569, 205856696744, 205141351583, 0⟩, ⟨5, 262, 2, 4712570, 6000000, 0, 0, 0⟩]
private def mask_g10_4_13 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (372800, 57570800, 18898620, 10626650800)
  | 36 => (523776, 87883312, 30566096, 17522470064)
  | 51 => (443700, 72606000, 23894560, 14194532100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_13 : checkProfileCanon false 13 10 4 ivs_g10_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_13) (mask := mask_g10_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_36.symm | inr hi => subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_13_36.symm | inr hi => subst hi; exact hst_g10_4_13_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_14_5 : statsWU 270 78 39 = (371200, 57137200, 18815680, 10509145200) := groupStats_270_78_39
private theorem hst_g10_4_14_36 : statsWU 291 90 43 = (521664, 87266608, 30439838, 17342392496) := groupStats_291_90_43
private theorem hst_g10_4_14_51 : statsWU 286 83 39 = (441900, 72089400, 23795420, 14046267900) := groupStats_286_83_39
private def ivs_g10_4_14 : List AQInterval := [⟨5, 249, 3, 1816784, 2560038, 33795277896, 32856970015, 0⟩, ⟨51, 267, 3, 2560039, 3075827, 17275301564, 16018969931, 0⟩, ⟨36, 279, 3, 3075828, 3577830, 15103966389, 13699524095, 0⟩, ⟨36, 288, 3, 3577831, 3975235, 0, 0, 0⟩, ⟨5, 254, 2, 3975236, 4711596, 81681981988, 80977134310, 0⟩, ⟨5, 263, 2, 4711597, 6000000, 0, 0, 0⟩]
private def mask_g10_4_14 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371200, 57137200, 18815680, 10509145200)
  | 36 => (521664, 87266608, 30439838, 17342392496)
  | 51 => (441900, 72089400, 23795420, 14046267900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_14 : checkProfileCanon false 14 10 4 ivs_g10_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_14) (mask := mask_g10_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_36.symm | inr hi => subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_14_36.symm | inr hi => subst hi; exact hst_g10_4_14_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_15_5 : statsWU 269 78 39 = (369600, 56705200, 18732740, 10392505200) := groupStats_269_78_39
private theorem hst_g10_4_15_36 : statsWU 290 90 43 = (519552, 86652016, 30313580, 17163546224) := groupStats_290_90_43
private theorem hst_g10_4_15_51 : statsWU 285 83 39 = (440100, 71574600, 23696280, 13899035100) := groupStats_285_83_39
private def ivs_g10_4_15 : List AQInterval := [⟨5, 251, 3, 1947855, 2697610, 16724673396, 15893984036, 0⟩, ⟨51, 269, 3, 2697611, 3195435, 0, 0, 0⟩, ⟨36, 281, 3, 3195436, 3691469, 0, 0, 0⟩, ⟨36, 290, 3, 3691470, 4019044, 0, 0, 0⟩, ⟨5, 253, 2, 4019045, 4516979, 85632478075, 84567206793, 0⟩, ⟨5, 264, 2, 4516980, 6000000, 0, 0, 0⟩]
private def mask_g10_4_15 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369600, 56705200, 18732740, 10392505200)
  | 36 => (519552, 86652016, 30313580, 17163546224)
  | 51 => (440100, 71574600, 23696280, 13899035100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_15 : checkProfileCanon false 15 10 4 ivs_g10_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_15) (mask := mask_g10_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_36.symm | inr hi => subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_15_36.symm | inr hi => subst hi; exact hst_g10_4_15_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_16_5 : statsWU 268 78 39 = (368000, 56274800, 18649800, 10276727600) := groupStats_268_78_39
private theorem hst_g10_4_16_17 : statsWU 223 59 27 = (179718, 22617364, 6873104, 3426908254) := groupStats_223_59_27
private theorem hst_g10_4_16_19 : statsWU 251 74 34 = (308525, 44253965, 14777980, 7573337345) := groupStats_251_74_34
private theorem hst_g10_4_16_40 : statsWU 239 64 30 = (225680, 30480905, 9377810, 4950953735) := groupStats_239_64_30
private def ivs_g10_4_16 : List AQInterval := [⟨5, 253, 3, 2078926, 2818547, 1646281811, 925679882, 0⟩, ⟨17, 208, 2, 2818548, 3382469, 9470876861, 9101130272, 0⟩, ⟨40, 226, 2, 3382470, 4012092, 14025382958, 13674332602, 0⟩, ⟨19, 242, 2, 4012093, 4804815, 31043147237, 30468487487, 0⟩, ⟨5, 266, 2, 4804816, 6000000, 0, 0, 0⟩]
private def mask_g10_4_16 (i : Nat) : Bool := (i == 5) || ((i == 17) || ((i == 19) || ((i == 40))))
private def pSt_g10_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (368000, 56274800, 18649800, 10276727600)
  | 17 => (179718, 22617364, 6873104, 3426908254)
  | 19 => (308525, 44253965, 14777980, 7573337345)
  | 40 => (225680, 30480905, 9377810, 4950953735)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_16 : checkProfileCanon false 16 10 4 ivs_g10_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_16) (mask := mask_g10_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_19.symm | inr hi => subst hi; exact hpT_g10_4_40.symm)
    (by intro i hi; unfold mask_g10_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_16_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_16_19.symm | inr hi => subst hi; exact hst_g10_4_16_40.symm)
    (by decide +kernel)

private theorem hst_g10_4_17_5 : statsWU 267 78 39 = (366400, 55846000, 18566860, 10161809200) := groupStats_267_78_39
private theorem hst_g10_4_17_17 : statsWU 222 59 27 = (178794, 22411312, 6837026, 3380958658) := groupStats_222_59_27
private theorem hst_g10_4_17_19 : statsWU 250 74 34 = (307090, 43893780, 14707630, 7482930910) := groupStats_250_74_34
private theorem hst_g10_4_17_40 : statsWU 238 64 30 = (224595, 30221590, 9331775, 4888977450) := groupStats_238_64_30
private def ivs_g10_4_17 : List AQInterval := [⟨5, 256, 3, 2209997, 2885647, 0, 0, 0⟩, ⟨17, 209, 2, 2885648, 3437125, 9291571376, 9002755800, 0⟩, ⟨40, 227, 2, 3437126, 4058674, 15569286902, 15209748619, 0⟩, ⟨19, 243, 2, 4058675, 4840018, 35360083264, 34656802692, 0⟩, ⟨5, 267, 2, 4840019, 6000000, 0, 0, 0⟩]
private def mask_g10_4_17 (i : Nat) : Bool := (i == 5) || ((i == 17) || ((i == 19) || ((i == 40))))
private def pSt_g10_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (366400, 55846000, 18566860, 10161809200)
  | 17 => (178794, 22411312, 6837026, 3380958658)
  | 19 => (307090, 43893780, 14707630, 7482930910)
  | 40 => (224595, 30221590, 9331775, 4888977450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_17 : checkProfileCanon false 17 10 4 ivs_g10_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_17) (mask := mask_g10_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_19.symm | inr hi => subst hi; exact hpT_g10_4_40.symm)
    (by intro i hi; unfold mask_g10_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_17_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_17_19.symm | inr hi => subst hi; exact hst_g10_4_17_40.symm)
    (by decide +kernel)

private theorem hst_g10_4_18_5 : statsWU 266 78 39 = (364800, 55418800, 18483920, 10047746800) := groupStats_266_78_39
private theorem hst_g10_4_18_17 : statsWU 221 59 27 = (177870, 22206184, 6800948, 3335420242) := groupStats_221_59_27
private theorem hst_g10_4_18_19 : statsWU 249 74 34 = (305655, 43535030, 14637280, 7393243410) := groupStats_249_74_34
private theorem hst_g10_4_18_40 : statsWU 237 64 30 = (223510, 29963360, 9285740, 4827518710) := groupStats_237_64_30
private theorem hst_g10_4_18_51 : statsWU 282 83 39 = (434700, 70041000, 23398860, 13463489100) := groupStats_282_83_39
private def ivs_g10_4_18 : List AQInterval := [⟨51, 268, 3, 2341068, 3030829, 36809008605, 35814053590, 0⟩, ⟨17, 211, 2, 3030830, 3557525, 7277185379, 6959812722, 0⟩, ⟨40, 228, 2, 3557526, 4170726, 5682443991, 5378451242, 0⟩, ⟨19, 244, 2, 4170727, 4980209, 19963925827, 19508279417, 0⟩, ⟨5, 268, 2, 4980210, 6000000, 0, 0, 0⟩]
private def mask_g10_4_18 (i : Nat) : Bool := (i == 5) || ((i == 17) || ((i == 19) || ((i == 40) || ((i == 51)))))
private def pSt_g10_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (364800, 55418800, 18483920, 10047746800)
  | 17 => (177870, 22206184, 6800948, 3335420242)
  | 19 => (305655, 43535030, 14637280, 7393243410)
  | 40 => (223510, 29963360, 9285740, 4827518710)
  | 51 => (434700, 70041000, 23398860, 13463489100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_18 : checkProfileCanon false 18 10 4 ivs_g10_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_18) (mask := mask_g10_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_40.symm | inr hi => subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_18_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_18_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_18_40.symm | inr hi => subst hi; exact hst_g10_4_18_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_19_5 : statsWU 265 78 39 = (363200, 54993200, 18400980, 9934537200) := groupStats_265_78_39
private theorem hst_g10_4_19_17 : statsWU 220 59 27 = (176946, 22001980, 6764870, 3290291158) := groupStats_220_59_27
private theorem hst_g10_4_19_19 : statsWU 248 74 34 = (304220, 43177715, 14566930, 7304271975) := groupStats_248_74_34
private theorem hst_g10_4_19_40 : statsWU 236 64 30 = (222425, 29706215, 9239705, 4766575345) := groupStats_236_64_30
private theorem hst_g10_4_19_51 : statsWU 281 83 39 = (432900, 69533400, 23299720, 13320345900) := groupStats_281_83_39
private def ivs_g10_4_19 : List AQInterval := [⟨51, 271, 3, 2472139, 3173075, 24518285736, 23448533649, 0⟩, ⟨17, 212, 2, 3173076, 3655523, 0, 0, 0⟩, ⟨40, 230, 2, 3655524, 4255901, 10540813676, 9911165926, 0⟩, ⟨19, 246, 2, 4255902, 5076159, 26592151300, 25965646892, 0⟩, ⟨5, 233, 1, 5076160, 6000000, 254299375680, 254000615641, 0⟩]
private def mask_g10_4_19 (i : Nat) : Bool := (i == 5) || ((i == 17) || ((i == 19) || ((i == 40) || ((i == 51)))))
private def pSt_g10_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (363200, 54993200, 18400980, 9934537200)
  | 17 => (176946, 22001980, 6764870, 3290291158)
  | 19 => (304220, 43177715, 14566930, 7304271975)
  | 40 => (222425, 29706215, 9239705, 4766575345)
  | 51 => (432900, 69533400, 23299720, 13320345900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_19 : checkProfileCanon false 19 10 4 ivs_g10_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_19) (mask := mask_g10_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_40.symm | inr hi => subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_19_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_19_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_19_40.symm | inr hi => subst hi; exact hst_g10_4_19_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_20_17 : statsWU 219 59 27 = (176022, 21798700, 6728792, 3245569558) := groupStats_219_59_27
private theorem hst_g10_4_20_19 : statsWU 247 74 34 = (302785, 42821835, 14496580, 7216013735) := groupStats_247_74_34
private theorem hst_g10_4_20_36 : statsWU 285 90 43 = (508992, 83610736, 29682290, 16287636464) := groupStats_285_90_43
private theorem hst_g10_4_20_40 : statsWU 235 64 30 = (221340, 29450155, 9193670, 4706145185) := groupStats_235_64_30
private theorem hst_g10_4_20_51 : statsWU 280 83 39 = (431100, 69027600, 23200580, 13178216100) := groupStats_280_83_39
private def ivs_g10_4_20 : List AQInterval := [⟨51, 273, 3, 2603210, 3300540, 6620844244, 5591437605, 0⟩, ⟨17, 214, 2, 3300541, 3748026, 0, 0, 0⟩, ⟨40, 231, 2, 3748027, 4319654, 7311558433, 6918471798, 0⟩, ⟨19, 246, 2, 4319655, 5142031, 11636346689, 11156892092, 0⟩, ⟨36, 279, 2, 5142032, 6000000, 0, 0, 0⟩]
private def mask_g10_4_20 (i : Nat) : Bool := (i == 17) || ((i == 19) || ((i == 36) || ((i == 40) || ((i == 51)))))
private def pSt_g10_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (176022, 21798700, 6728792, 3245569558)
  | 19 => (302785, 42821835, 14496580, 7216013735)
  | 36 => (508992, 83610736, 29682290, 16287636464)
  | 40 => (221340, 29450155, 9193670, 4706145185)
  | 51 => (431100, 69027600, 23200580, 13178216100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_20 : checkProfileCanon false 20 10 4 ivs_g10_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_20) (mask := mask_g10_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_40.symm | inr hi => subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_20_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_20_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_20_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_20_40.symm | inr hi => subst hi; exact hst_g10_4_20_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_21_19 : statsWU 246 74 34 = (301350, 42467390, 14426230, 7128465820) := groupStats_246_74_34
private theorem hst_g10_4_21_36 : statsWU 284 90 43 = (506880, 83008816, 29556032, 16116089264) := groupStats_284_90_43
private theorem hst_g10_4_21_40 : statsWU 234 64 30 = (220255, 29195180, 9147635, 4646226060) := groupStats_234_64_30
private theorem hst_g10_4_21_51 : statsWU 279 83 39 = (429300, 68523600, 23101440, 13037096100) := groupStats_279_83_39
private def ivs_g10_4_21 : List AQInterval := [⟨51, 276, 3, 2734281, 3391906, 0, 0, 0⟩, ⟨40, 225, 2, 3391907, 3815804, 19794872019, 19309544875, 0⟩, ⟨40, 231, 2, 3815805, 4355536, 0, 0, 0⟩, ⟨19, 247, 2, 4355537, 5165144, 18536532848, 18045421427, 0⟩, ⟨36, 281, 2, 5165145, 6000000, 48777159785, 48110817370, 0⟩]
private def mask_g10_4_21 (i : Nat) : Bool := (i == 19) || ((i == 36) || ((i == 40) || ((i == 51))))
private def pSt_g10_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (301350, 42467390, 14426230, 7128465820)
  | 36 => (506880, 83008816, 29556032, 16116089264)
  | 40 => (220255, 29195180, 9147635, 4646226060)
  | 51 => (429300, 68523600, 23101440, 13037096100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_21 : checkProfileCanon false 21 10 4 ivs_g10_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_21) (mask := mask_g10_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_40.symm | inr hi => subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_21_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_21_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_21_40.symm | inr hi => subst hi; exact hst_g10_4_21_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_22_5 : statsWU 262 78 39 = (358400, 53726000, 18152160, 9599993200) := groupStats_262_78_39
private theorem hst_g10_4_22_19 : statsWU 245 74 34 = (299915, 42114380, 14355880, 7041625360) := groupStats_245_74_34
private theorem hst_g10_4_22_36 : statsWU 283 90 43 = (504768, 82409008, 29429774, 15945743792) := groupStats_283_90_43
private theorem hst_g10_4_22_40 : statsWU 233 64 30 = (219170, 28941290, 9101600, 4586815800) := groupStats_233_64_30
private def ivs_g10_4_22 : List AQInterval := [⟨36, 279, 3, 2865352, 3404366, 51807597669, 50167882030, 0⟩, ⟨36, 285, 3, 3404367, 3811905, 0, 0, 0⟩, ⟨40, 231, 2, 3811906, 4338852, 0, 0, 0⟩, ⟨19, 246, 2, 4338853, 5115335, 12424822786, 11940833817, 0⟩, ⟨36, 282, 2, 5115336, 5922018, 93405220399, 92428941582, 0⟩, ⟨5, 270, 2, 5922019, 6000000, 0, 0, 0⟩]
private def mask_g10_4_22 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 36) || ((i == 40))))
private def pSt_g10_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (358400, 53726000, 18152160, 9599993200)
  | 19 => (299915, 42114380, 14355880, 7041625360)
  | 36 => (504768, 82409008, 29429774, 15945743792)
  | 40 => (219170, 28941290, 9101600, 4586815800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_22 : checkProfileCanon false 22 10 4 ivs_g10_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_22) (mask := mask_g10_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_36.symm | inr hi => subst hi; exact hpT_g10_4_40.symm)
    (by intro i hi; unfold mask_g10_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_22_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_22_36.symm | inr hi => subst hi; exact hst_g10_4_22_40.symm)
    (by decide +kernel)

private theorem hst_g10_4_23_5 : statsWU 261 78 39 = (356800, 53306800, 18069220, 9490162800) := groupStats_261_78_39
private theorem hst_g10_4_23_19 : statsWU 244 74 34 = (298480, 41762805, 14285530, 6955489485) := groupStats_244_74_34
private theorem hst_g10_4_23_20 : statsWU 200 73 34 = (230300, 27068300, 10817170, 3727754800) := groupStats_200_73_34
private theorem hst_g10_4_23_36 : statsWU 282 90 43 = (502656, 81811312, 29303516, 15776595824) := groupStats_282_90_43
private theorem hst_g10_4_23_40 : statsWU 232 64 30 = (218085, 28688485, 9055565, 4527912235) := groupStats_232_64_30
private def ivs_g10_4_23 : List AQInterval := [⟨36, 282, 3, 2996423, 3593185, 29623509476, 28370980348, 0⟩, ⟨40, 228, 2, 3593186, 4021341, 15607543760, 15200696817, 0⟩, ⟨20, 211, 2, 4021342, 4569840, 3461068137, 3179503247, 0⟩, ⟨19, 250, 2, 4569841, 5382200, 10076571351, 9575303079, 0⟩, ⟨5, 270, 2, 5382201, 6000000, 0, 0, 0⟩]
private def mask_g10_4_23 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 20) || ((i == 36) || ((i == 40)))))
private def pSt_g10_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (356800, 53306800, 18069220, 9490162800)
  | 19 => (298480, 41762805, 14285530, 6955489485)
  | 20 => (230300, 27068300, 10817170, 3727754800)
  | 36 => (502656, 81811312, 29303516, 15776595824)
  | 40 => (218085, 28688485, 9055565, 4527912235)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_23 : checkProfileCanon false 23 10 4 ivs_g10_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_23) (mask := mask_g10_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_36.symm | inr hi => subst hi; exact hpT_g10_4_40.symm)
    (by intro i hi; unfold mask_g10_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_23_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_23_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_23_36.symm | inr hi => subst hi; exact hst_g10_4_23_40.symm)
    (by decide +kernel)

private theorem hst_g10_4_24_5 : statsWU 260 78 39 = (355200, 52889200, 17986280, 9381169200) := groupStats_260_78_39
private theorem hst_g10_4_24_19 : statsWU 243 74 34 = (297045, 41412665, 14215180, 6870055325) := groupStats_243_74_34
private theorem hst_g10_4_24_36 : statsWU 281 90 43 = (500544, 81215728, 29177258, 15608641136) := groupStats_281_90_43
private theorem hst_g10_4_24_40 : statsWU 231 64 30 = (217000, 28436765, 9009530, 4469513195) := groupStats_231_64_30
private def ivs_g10_4_24 : List AQInterval := [⟨36, 285, 3, 3127494, 3750657, 12173680939, 11176703691, 0⟩, ⟨40, 230, 2, 3750658, 4183557, 8509925620, 8115610083, 0⟩, ⟨19, 243, 2, 4183558, 4796760, 25842838799, 25276430664, 0⟩, ⟨5, 264, 2, 4796761, 5456169, 33514556300, 32768396650, 0⟩, ⟨5, 271, 2, 5456170, 6000000, 0, 0, 0⟩]
private def mask_g10_4_24 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 36) || ((i == 40))))
private def pSt_g10_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (355200, 52889200, 17986280, 9381169200)
  | 19 => (297045, 41412665, 14215180, 6870055325)
  | 36 => (500544, 81215728, 29177258, 15608641136)
  | 40 => (217000, 28436765, 9009530, 4469513195)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_24 : checkProfileCanon false 24 10 4 ivs_g10_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_24) (mask := mask_g10_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_36.symm | inr hi => subst hi; exact hpT_g10_4_40.symm)
    (by intro i hi; unfold mask_g10_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_24_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_24_36.symm | inr hi => subst hi; exact hst_g10_4_24_40.symm)
    (by decide +kernel)

private theorem hst_g10_4_25_5 : statsWU 259 78 39 = (353600, 52473200, 17903340, 9273009200) := groupStats_259_78_39
private theorem hst_g10_4_25_19 : statsWU 242 74 34 = (295610, 41063960, 14144830, 6785320010) := groupStats_242_74_34
private theorem hst_g10_4_25_36 : statsWU 280 90 43 = (498432, 80622256, 29051000, 15441875504) := groupStats_280_90_43
private theorem hst_g10_4_25_40 : statsWU 230 64 30 = (215915, 28186130, 8963495, 4411616510) := groupStats_230_64_30
private def ivs_g10_4_25 : List AQInterval := [⟨36, 288, 3, 3258565, 3863049, 0, 0, 0⟩, ⟨40, 231, 2, 3863050, 4281675, 563402663, 261626692, 0⟩, ⟨19, 245, 2, 4281676, 4938060, 25745662696, 25092644022, 0⟩, ⟨5, 266, 2, 4938061, 5634181, 23106269511, 22506228214, 0⟩, ⟨5, 271, 2, 5634182, 6000000, 0, 0, 0⟩]
private def mask_g10_4_25 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 36) || ((i == 40))))
private def pSt_g10_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (353600, 52473200, 17903340, 9273009200)
  | 19 => (295610, 41063960, 14144830, 6785320010)
  | 36 => (498432, 80622256, 29051000, 15441875504)
  | 40 => (215915, 28186130, 8963495, 4411616510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_25 : checkProfileCanon false 25 10 4 ivs_g10_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_25) (mask := mask_g10_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_36.symm | inr hi => subst hi; exact hpT_g10_4_40.symm)
    (by intro i hi; unfold mask_g10_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_25_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_25_36.symm | inr hi => subst hi; exact hst_g10_4_25_40.symm)
    (by decide +kernel)

private theorem hst_g10_4_26_5 : statsWU 258 78 39 = (352000, 52058800, 17820400, 9165679600) := groupStats_258_78_39
private theorem hst_g10_4_26_19 : statsWU 241 74 34 = (294175, 40716690, 14074480, 6701280670) := groupStats_241_74_34
private theorem hst_g10_4_26_36 : statsWU 279 90 43 = (496320, 80030896, 28924742, 15276294704) := groupStats_279_90_43
private theorem hst_g10_4_26_40 : statsWU 229 64 30 = (214830, 27936580, 8917460, 4354220010) := groupStats_229_64_30
private theorem hst_g10_4_26_58 : statsWU 248 81 38 = (357786, 51363598, 18734222, 8721187904) := groupStats_248_81_38
private def ivs_g10_4_26 : List AQInterval := [⟨36, 288, 3, 3389636, 3840457, 0, 0, 0⟩, ⟨40, 230, 2, 3840458, 4196451, 0, 0, 0⟩, ⟨19, 243, 2, 4196452, 4747525, 29997211715, 29422735827, 0⟩, ⟨58, 256, 2, 4747526, 5384501, 33701554441, 32999278912, 0⟩, ⟨5, 271, 2, 5384502, 6000000, 0, 0, 0⟩]
private def mask_g10_4_26 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 36) || ((i == 40) || ((i == 58)))))
private def pSt_g10_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (352000, 52058800, 17820400, 9165679600)
  | 19 => (294175, 40716690, 14074480, 6701280670)
  | 36 => (496320, 80030896, 28924742, 15276294704)
  | 40 => (214830, 27936580, 8917460, 4354220010)
  | 58 => (357786, 51363598, 18734222, 8721187904)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_26 : checkProfileCanon false 26 10 4 ivs_g10_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_26) (mask := mask_g10_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_40.symm | inr hi => subst hi; exact hpT_g10_4_58.symm)
    (by intro i hi; unfold mask_g10_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_26_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_26_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_26_40.symm | inr hi => subst hi; exact hst_g10_4_26_58.symm)
    (by decide +kernel)

private theorem hst_g10_4_27_5 : statsWU 257 78 39 = (350400, 51646000, 17737460, 9059177200) := groupStats_257_78_39
private theorem hst_g10_4_27_19 : statsWU 240 74 34 = (292740, 40370855, 14004130, 6617934435) := groupStats_240_74_34
private theorem hst_g10_4_27_20 : statsWU 196 73 34 = (224700, 25956700, 10546130, 3507095200) := groupStats_196_73_34
private theorem hst_g10_4_27_36 : statsWU 278 90 43 = (494208, 79441648, 28798484, 15111894512) := groupStats_278_90_43
private theorem hst_g10_4_27_40 : statsWU 228 64 30 = (213745, 27688115, 8871425, 4297321525) := groupStats_228_64_30
private def ivs_g10_4_27 : List AQInterval := [⟨36, 288, 3, 3520707, 3808750, 0, 0, 0⟩, ⟨40, 229, 2, 3808751, 4084340, 1503667180, 1207186608, 0⟩, ⟨20, 210, 2, 4084341, 4424592, 0, 0, 0⟩, ⟨19, 247, 2, 4424593, 5083071, 20030141288, 19514053583, 0⟩, ⟨5, 267, 2, 5083072, 5788754, 0, 0, 0⟩, ⟨5, 271, 2, 5788755, 6000000, 0, 0, 0⟩]
private def mask_g10_4_27 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 20) || ((i == 36) || ((i == 40)))))
private def pSt_g10_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350400, 51646000, 17737460, 9059177200)
  | 19 => (292740, 40370855, 14004130, 6617934435)
  | 20 => (224700, 25956700, 10546130, 3507095200)
  | 36 => (494208, 79441648, 28798484, 15111894512)
  | 40 => (213745, 27688115, 8871425, 4297321525)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_27 : checkProfileCanon false 27 10 4 ivs_g10_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_27) (mask := mask_g10_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_36.symm | inr hi => subst hi; exact hpT_g10_4_40.symm)
    (by intro i hi; unfold mask_g10_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_27_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_27_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_27_36.symm | inr hi => subst hi; exact hst_g10_4_27_40.symm)
    (by decide +kernel)

private theorem hst_g10_4_28_5 : statsWU 256 78 39 = (348800, 51234800, 17654520, 8953498800) := groupStats_256_78_39
private theorem hst_g10_4_28_19 : statsWU 239 74 34 = (291305, 40026455, 13933780, 6535278435) := groupStats_239_74_34
private theorem hst_g10_4_28_36 : statsWU 277 90 43 = (492096, 78854512, 28672226, 14948670704) := groupStats_277_90_43
private theorem hst_g10_4_28_40 : statsWU 227 64 30 = (212660, 27440735, 8825390, 4240918885) := groupStats_227_64_30
private def ivs_g10_4_28 : List AQInterval := [⟨36, 289, 3, 3651778, 3790434, 0, 0, 0⟩, ⟨40, 228, 2, 3790435, 3934155, 7854383949, 7969783608, 0⟩, ⟨40, 231, 2, 3934156, 4199402, 1431714791, 1131977932, 0⟩, ⟨19, 242, 2, 4199403, 4628670, 29674608077, 29102401890, 0⟩, ⟨19, 250, 2, 4628671, 5321642, 10247937068, 9719619293, 0⟩, ⟨5, 271, 2, 5321643, 6000000, 0, 0, 0⟩]
private def mask_g10_4_28 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 36) || ((i == 40))))
private def pSt_g10_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348800, 51234800, 17654520, 8953498800)
  | 19 => (291305, 40026455, 13933780, 6535278435)
  | 36 => (492096, 78854512, 28672226, 14948670704)
  | 40 => (212660, 27440735, 8825390, 4240918885)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_28 : checkProfileCanon false 28 10 4 ivs_g10_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_28) (mask := mask_g10_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_36.symm | inr hi => subst hi; exact hpT_g10_4_40.symm)
    (by intro i hi; unfold mask_g10_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_28_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_28_36.symm | inr hi => subst hi; exact hst_g10_4_28_40.symm)
    (by decide +kernel)

private theorem hst_g10_4_29_5 : statsWU 255 78 39 = (347200, 50825200, 17571580, 8848641200) := groupStats_255_78_39
private theorem hst_g10_4_29_38 : statsWU 295 102 50 = (662235, 113957579, 43697208, 23071014109) := groupStats_295_102_50
private theorem hst_g10_4_29_61 : statsWU 307 112 51 = (812448, 146579966, 58552468, 30965664834) := groupStats_307_112_51
private def ivs_g10_4_29 : List AQInterval := [⟨38, 309, 3, 3782849, 4495812, 26691744975, 25373357392, 0⟩, ⟨61, 327, 3, 4495813, 5243299, 286017605, 0, 0⟩, ⟨5, 270, 2, 5243300, 5922055, 8098527061, 7385092486, 0⟩, ⟨5, 271, 2, 5922056, 6000000, 0, 0, 0⟩]
private def mask_g10_4_29 (i : Nat) : Bool := (i == 5) || ((i == 38) || ((i == 61)))
private def pSt_g10_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (347200, 50825200, 17571580, 8848641200)
  | 38 => (662235, 113957579, 43697208, 23071014109)
  | 61 => (812448, 146579966, 58552468, 30965664834)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_29 : checkProfileCanon false 29 10 4 ivs_g10_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_29) (mask := mask_g10_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_38.symm | inr hi => subst hi; exact hpT_g10_4_61.symm)
    (by intro i hi; unfold mask_g10_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_29_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_29_38.symm | inr hi => subst hi; exact hst_g10_4_29_61.symm)
    (by decide +kernel)

private theorem hst_g10_4_30_5 : statsWU 254 78 39 = (345600, 50417200, 17488640, 8744601200) := groupStats_254_78_39
private theorem hst_g10_4_30_19 : statsWU 237 74 34 = (288435, 39341960, 13793080, 6372025660) := groupStats_237_74_34
private theorem hst_g10_4_30_59 : statsWU 304 102 50 = (686562, 121255679, 45347160, 25260606289) := groupStats_304_102_50
private def ivs_g10_4_30 : List AQInterval := [⟨59, 319, 3, 3913920, 4676035, 21109193794, 19345356992, 0⟩, ⟨19, 250, 2, 4676036, 5342135, 2330221070, 1920199181, 0⟩, ⟨5, 271, 2, 5342136, 6000000, 0, 0, 0⟩]
private def mask_g10_4_30 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 59)))
private def pSt_g10_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (345600, 50417200, 17488640, 8744601200)
  | 19 => (288435, 39341960, 13793080, 6372025660)
  | 59 => (686562, 121255679, 45347160, 25260606289)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_30 : checkProfileCanon false 30 10 4 ivs_g10_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_30) (mask := mask_g10_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_19.symm | inr hi => subst hi; exact hpT_g10_4_59.symm)
    (by intro i hi; unfold mask_g10_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_30_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_30_19.symm | inr hi => subst hi; exact hst_g10_4_30_59.symm)
    (by decide +kernel)

private theorem hst_g10_4_31_5 : statsWU 253 78 39 = (344000, 50010800, 17405700, 8641375600) := groupStats_253_78_39
private theorem hst_g10_4_31_58 : statsWU 243 81 38 = (349206, 49252918, 18273112, 8201943464) := groupStats_243_81_38
private theorem hst_g10_4_31_59 : statsWU 303 102 50 = (683859, 120433967, 45163832, 25010805841) := groupStats_303_102_50
private def ivs_g10_4_31 : List AQInterval := [⟨59, 322, 3, 4044991, 4830406, 102568035, 0, 0⟩, ⟨58, 257, 2, 4830407, 5462460, 27884412266, 27082453296, 0⟩, ⟨5, 271, 2, 5462461, 6000000, 0, 0, 0⟩]
private def mask_g10_4_31 (i : Nat) : Bool := (i == 5) || ((i == 58) || ((i == 59)))
private def pSt_g10_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (344000, 50010800, 17405700, 8641375600)
  | 58 => (349206, 49252918, 18273112, 8201943464)
  | 59 => (683859, 120433967, 45163832, 25010805841)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_31 : checkProfileCanon false 31 10 4 ivs_g10_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_31) (mask := mask_g10_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_58.symm | inr hi => subst hi; exact hpT_g10_4_59.symm)
    (by intro i hi; unfold mask_g10_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_31_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_31_58.symm | inr hi => subst hi; exact hst_g10_4_31_59.symm)
    (by decide +kernel)

private theorem hst_g10_4_32_5 : statsWU 252 78 39 = (342400, 49606000, 17322760, 8538961200) := groupStats_252_78_39
private theorem hst_g10_4_32_53 : statsWU 302 108 53 = (752976, 133267428, 52557453, 27666101484) := groupStats_302_108_53
private def ivs_g10_4_32 : List AQInterval := [⟨53, 325, 3, 4176062, 5012359, 29388605605, 27615133946, 0⟩, ⟨5, 266, 2, 5012360, 5604713, 17129421968, 16481582216, 0⟩, ⟨5, 272, 2, 5604714, 6000000, 0, 0, 0⟩]
private def mask_g10_4_32 (i : Nat) : Bool := (i == 5) || ((i == 53))
private def pSt_g10_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342400, 49606000, 17322760, 8538961200)
  | 53 => (752976, 133267428, 52557453, 27666101484)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_32 : checkProfileCanon false 32 10 4 ivs_g10_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_32) (mask := mask_g10_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => subst hi; exact hpT_g10_4_53.symm)
    (by intro i hi; unfold mask_g10_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_32_5.symm | inr hi => subst hi; exact hst_g10_4_32_53.symm)
    (by decide +kernel)

private theorem hst_g10_4_33_5 : statsWU 251 78 39 = (340800, 49202800, 17239820, 8437354800) := groupStats_251_78_39
private theorem hst_g10_4_33_61 : statsWU 303 112 51 = (799552, 142640238, 57595148, 29762061810) := groupStats_303_112_51
private def ivs_g10_4_33 : List AQInterval := [⟨61, 328, 3, 4307133, 5182493, 34406732882, 32836049066, 0⟩, ⟨5, 268, 2, 5182494, 5805676, 0, 0, 0⟩, ⟨5, 272, 2, 5805677, 6000000, 0, 0, 0⟩]
private def mask_g10_4_33 (i : Nat) : Bool := (i == 5) || ((i == 61))
private def pSt_g10_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340800, 49202800, 17239820, 8437354800)
  | 61 => (799552, 142640238, 57595148, 29762061810)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_33 : checkProfileCanon false 33 10 4 ivs_g10_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_33) (mask := mask_g10_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => subst hi; exact hpT_g10_4_61.symm)
    (by intro i hi; unfold mask_g10_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_33_5.symm | inr hi => subst hi; exact hst_g10_4_33_61.symm)
    (by decide +kernel)

private theorem hst_g10_4_34_5 : statsWU 250 78 39 = (339200, 48801200, 17156880, 8336553200) := groupStats_250_78_39
private theorem hst_g10_4_34_19 : statsWU 233 74 34 = (282695, 37990190, 13511680, 6053676650) := groupStats_233_74_34
private theorem hst_g10_4_34_58 : statsWU 240 81 38 = (344058, 48007102, 17996446, 7900452560) := groupStats_240_81_38
private def ivs_g10_4_34 : List AQInterval := [⟨19, 246, 2, 4438204, 4858876, 24907942167, 23220742233, 0⟩, ⟨58, 257, 2, 4858877, 5466027, 23425553121, 22851064289, 0⟩, ⟨5, 272, 2, 5466028, 6000000, 0, 0, 0⟩]
private def mask_g10_4_34 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 58)))
private def pSt_g10_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (339200, 48801200, 17156880, 8336553200)
  | 19 => (282695, 37990190, 13511680, 6053676650)
  | 58 => (344058, 48007102, 17996446, 7900452560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_34 : checkProfileCanon false 34 10 4 ivs_g10_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_34) (mask := mask_g10_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_19.symm | inr hi => subst hi; exact hpT_g10_4_58.symm)
    (by intro i hi; unfold mask_g10_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_34_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_34_19.symm | inr hi => subst hi; exact hst_g10_4_34_58.symm)
    (by decide +kernel)

private theorem hst_g10_4_35_5 : statsWU 249 78 39 = (337600, 48401200, 17073940, 8236553200) := groupStats_249_78_39
private theorem hst_g10_4_35_19 : statsWU 232 74 34 = (281260, 37655835, 13441330, 5975771935) := groupStats_232_74_34
private def ivs_g10_4_35 : List AQInterval := [⟨19, 249, 2, 4569275, 5115566, 15361954495, 14394935428, 0⟩, ⟨5, 267, 2, 5115567, 5679167, 9618118711, 9127824257, 0⟩, ⟨5, 272, 2, 5679168, 6000000, 0, 0, 0⟩]
private def mask_g10_4_35 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g10_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (337600, 48401200, 17073940, 8236553200)
  | 19 => (281260, 37655835, 13441330, 5975771935)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_35 : checkProfileCanon false 35 10 4 ivs_g10_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_35) (mask := mask_g10_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => subst hi; exact hpT_g10_4_19.symm)
    (by intro i hi; unfold mask_g10_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_35_5.symm | inr hi => subst hi; exact hst_g10_4_35_19.symm)
    (by decide +kernel)

private theorem hst_g10_4_36_5 : statsWU 248 78 39 = (336000, 48002800, 16991000, 8137351600) := groupStats_248_78_39
private theorem hst_g10_4_36_19 : statsWU 231 74 34 = (279825, 37322915, 13370980, 5898534495) := groupStats_231_74_34
private def ivs_g10_4_36 : List AQInterval := [⟨19, 251, 2, 4700346, 5286786, 5660331496, 5067665366, 0⟩, ⟨5, 269, 2, 5286787, 5840872, 0, 0, 0⟩, ⟨5, 272, 2, 5840873, 6000000, 0, 0, 0⟩]
private def mask_g10_4_36 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g10_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (336000, 48002800, 16991000, 8137351600)
  | 19 => (279825, 37322915, 13370980, 5898534495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_36 : checkProfileCanon false 36 10 4 ivs_g10_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_36) (mask := mask_g10_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => subst hi; exact hpT_g10_4_19.symm)
    (by intro i hi; unfold mask_g10_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_36_5.symm | inr hi => subst hi; exact hst_g10_4_36_19.symm)
    (by decide +kernel)

private theorem hst_g10_4_37_5 : statsWU 247 78 39 = (334400, 47606000, 16908060, 8038945200) := groupStats_247_78_39
private def ivs_g10_4_37 : List AQInterval := [⟨5, 261, 2, 4831417, 5078289, 31442140973, 30658615205, 0⟩, ⟨5, 266, 2, 5078290, 5585750, 10671080979, 10183444208, 0⟩, ⟨5, 273, 2, 5585751, 6000000, 0, 0, 0⟩]
private def mask_g10_4_37 (i : Nat) : Bool := (i == 5)
private def pSt_g10_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334400, 47606000, 16908060, 8038945200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_37 : checkProfileCanon false 37 10 4 ivs_g10_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_37) (mask := mask_g10_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_5.symm)
    (by intro i hi; unfold mask_g10_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_37_5.symm)
    (by decide +kernel)

private theorem hst_g10_4_38_5 : statsWU 246 78 39 = (332800, 47210800, 16825120, 7941330800) := groupStats_246_78_39
private def ivs_g10_4_38 : List AQInterval := [⟨5, 265, 2, 4962488, 5433934, 24583933447, 23972429189, 0⟩, ⟨5, 271, 2, 5433935, 5934691, 0, 0, 0⟩, ⟨5, 273, 2, 5934692, 6000000, 0, 0, 0⟩]
private def mask_g10_4_38 (i : Nat) : Bool := (i == 5)
private def pSt_g10_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332800, 47210800, 16825120, 7941330800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_38 : checkProfileCanon false 38 10 4 ivs_g10_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_38) (mask := mask_g10_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_5.symm)
    (by intro i hi; unfold mask_g10_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_38_5.symm)
    (by decide +kernel)

private theorem hst_g10_4_39_5 : statsWU 245 78 39 = (331200, 46817200, 16742180, 7844505200) := groupStats_245_78_39
private def ivs_g10_4_39 : List AQInterval := [⟨5, 267, 2, 5093559, 5625801, 11764959313, 11275120122, 0⟩, ⟨5, 273, 2, 5625802, 6000000, 0, 0, 0⟩]
private def mask_g10_4_39 (i : Nat) : Bool := (i == 5)
private def pSt_g10_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331200, 46817200, 16742180, 7844505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_39 : checkProfileCanon false 39 10 4 ivs_g10_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_39) (mask := mask_g10_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_5.symm)
    (by intro i hi; unfold mask_g10_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_39_5.symm)
    (by decide +kernel)

private theorem hst_g10_4_40_5 : statsWU 244 78 39 = (329600, 46425200, 16659240, 7748465200) := groupStats_244_78_39
private def ivs_g10_4_40 : List AQInterval := [⟨5, 269, 2, 5224630, 5793074, 1760876609, 1274647157, 0⟩, ⟨5, 273, 2, 5793075, 6000000, 0, 0, 0⟩]
private def mask_g10_4_40 (i : Nat) : Bool := (i == 5)
private def pSt_g10_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329600, 46425200, 16659240, 7748465200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_40 : checkProfileCanon false 40 10 4 ivs_g10_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_40) (mask := mask_g10_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_5.symm)
    (by intro i hi; unfold mask_g10_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_40_5.symm)
    (by decide +kernel)

private theorem hst_g10_4_41_51 : statsWU 259 83 39 = (393300, 58821600, 21118640, 10421210100) := groupStats_259_83_39
private def ivs_g10_4_41 : List AQInterval := [⟨51, 279, 2, 5355701, 5701634, 42699582186, 41794889309, 0⟩, ⟨51, 282, 2, 5701635, 6000000, 0, 0, 0⟩]
private def mask_g10_4_41 (i : Nat) : Bool := (i == 51)
private def pSt_g10_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (393300, 58821600, 21118640, 10421210100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_41 : checkProfileCanon false 41 10 4 ivs_g10_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_41) (mask := mask_g10_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_41_51.symm)
    (by decide +kernel)

theorem groupLo_10_4_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 10 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g10_4_6, hpr_g10_4_6⟩
  | 7 => exact ⟨ivs_g10_4_7, hpr_g10_4_7⟩
  | 8 => exact ⟨ivs_g10_4_8, hpr_g10_4_8⟩
  | 9 => exact ⟨ivs_g10_4_9, hpr_g10_4_9⟩
  | 10 => exact ⟨ivs_g10_4_10, hpr_g10_4_10⟩
  | 11 => exact ⟨ivs_g10_4_11, hpr_g10_4_11⟩
  | 12 => exact ⟨ivs_g10_4_12, hpr_g10_4_12⟩
  | 13 => exact ⟨ivs_g10_4_13, hpr_g10_4_13⟩
  | 14 => exact ⟨ivs_g10_4_14, hpr_g10_4_14⟩
  | 15 => exact ⟨ivs_g10_4_15, hpr_g10_4_15⟩
  | 16 => exact ⟨ivs_g10_4_16, hpr_g10_4_16⟩
  | 17 => exact ⟨ivs_g10_4_17, hpr_g10_4_17⟩
  | 18 => exact ⟨ivs_g10_4_18, hpr_g10_4_18⟩
  | 19 => exact ⟨ivs_g10_4_19, hpr_g10_4_19⟩
  | 20 => exact ⟨ivs_g10_4_20, hpr_g10_4_20⟩
  | 21 => exact ⟨ivs_g10_4_21, hpr_g10_4_21⟩
  | 22 => exact ⟨ivs_g10_4_22, hpr_g10_4_22⟩
  | 23 => exact ⟨ivs_g10_4_23, hpr_g10_4_23⟩
  | 24 => exact ⟨ivs_g10_4_24, hpr_g10_4_24⟩
  | 25 => exact ⟨ivs_g10_4_25, hpr_g10_4_25⟩
  | 26 => exact ⟨ivs_g10_4_26, hpr_g10_4_26⟩
  | 27 => exact ⟨ivs_g10_4_27, hpr_g10_4_27⟩
  | 28 => exact ⟨ivs_g10_4_28, hpr_g10_4_28⟩
  | 29 => exact ⟨ivs_g10_4_29, hpr_g10_4_29⟩
  | 30 => exact ⟨ivs_g10_4_30, hpr_g10_4_30⟩
  | 31 => exact ⟨ivs_g10_4_31, hpr_g10_4_31⟩
  | 32 => exact ⟨ivs_g10_4_32, hpr_g10_4_32⟩
  | 33 => exact ⟨ivs_g10_4_33, hpr_g10_4_33⟩
  | 34 => exact ⟨ivs_g10_4_34, hpr_g10_4_34⟩
  | 35 => exact ⟨ivs_g10_4_35, hpr_g10_4_35⟩
  | 36 => exact ⟨ivs_g10_4_36, hpr_g10_4_36⟩
  | 37 => exact ⟨ivs_g10_4_37, hpr_g10_4_37⟩
  | 38 => exact ⟨ivs_g10_4_38, hpr_g10_4_38⟩
  | 39 => exact ⟨ivs_g10_4_39, hpr_g10_4_39⟩
  | 40 => exact ⟨ivs_g10_4_40, hpr_g10_4_40⟩
  | 41 => exact ⟨ivs_g10_4_41, hpr_g10_4_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
