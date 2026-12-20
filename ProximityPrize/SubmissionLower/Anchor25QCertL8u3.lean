import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup38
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

private abbrev pB_g8_3_0 := baseRank_63_29
private abbrev pT_g8_3_0 := tailRank_63_29
private theorem hpT_g8_3_0 : buildWUTables 63 29 = (pB_g8_3_0, pT_g8_3_0) := rank_eq_63_29
private abbrev pB_g8_3_2 := baseRank_62_31
private abbrev pT_g8_3_2 := tailRank_62_31
private theorem hpT_g8_3_2 : buildWUTables 62 31 = (pB_g8_3_2, pT_g8_3_2) := rank_eq_62_31
private abbrev pB_g8_3_4 := baseRank_66_33
private abbrev pT_g8_3_4 := tailRank_66_33
private theorem hpT_g8_3_4 : buildWUTables 66 33 = (pB_g8_3_4, pT_g8_3_4) := rank_eq_66_33
private abbrev pB_g8_3_5 := baseRank_80_40
private abbrev pT_g8_3_5 := tailRank_80_40
private theorem hpT_g8_3_5 : buildWUTables 80 40 = (pB_g8_3_5, pT_g8_3_5) := rank_eq_80_40
private abbrev pB_g8_3_6 := baseRank_69_35
private abbrev pT_g8_3_6 := tailRank_69_35
private theorem hpT_g8_3_6 : buildWUTables 69 35 = (pB_g8_3_6, pT_g8_3_6) := rank_eq_69_35
private abbrev pB_g8_3_13 := baseRank_72_33
private abbrev pT_g8_3_13 := tailRank_72_33
private theorem hpT_g8_3_13 : buildWUTables 72 33 = (pB_g8_3_13, pT_g8_3_13) := rank_eq_72_33
private abbrev pB_g8_3_14 := baseRank_71_33
private abbrev pT_g8_3_14 := tailRank_71_33
private theorem hpT_g8_3_14 : buildWUTables 71 33 = (pB_g8_3_14, pT_g8_3_14) := rank_eq_71_33
private abbrev pB_g8_3_18 := baseRank_58_27
private abbrev pT_g8_3_18 := tailRank_58_27
private theorem hpT_g8_3_18 : buildWUTables 58 27 = (pB_g8_3_18, pT_g8_3_18) := rank_eq_58_27
private abbrev pB_g8_3_19 := baseRank_76_35
private abbrev pT_g8_3_19 := tailRank_76_35
private theorem hpT_g8_3_19 : buildWUTables 76 35 = (pB_g8_3_19, pT_g8_3_19) := rank_eq_76_35
private abbrev pB_g8_3_20 := baseRank_75_35
private abbrev pT_g8_3_20 := tailRank_75_35
private theorem hpT_g8_3_20 : buildWUTables 75 35 = (pB_g8_3_20, pT_g8_3_20) := rank_eq_75_35
private abbrev pB_g8_3_36 := baseRank_92_44
private abbrev pT_g8_3_36 := tailRank_92_44
private theorem hpT_g8_3_36 : buildWUTables 92 44 = (pB_g8_3_36, pT_g8_3_36) := rank_eq_92_44
private abbrev pB_g8_3_51 := baseRank_85_40
private abbrev pT_g8_3_51 := tailRank_85_40
private theorem hpT_g8_3_51 : buildWUTables 85 40 = (pB_g8_3_51, pT_g8_3_51) := rank_eq_85_40
private abbrev pB_g8_3_54 := baseRank_83_40
private abbrev pT_g8_3_54 := tailRank_83_40
private theorem hpT_g8_3_54 : buildWUTables 83 40 = (pB_g8_3_54, pT_g8_3_54) := rank_eq_83_40
private abbrev pB_g8_3_58 := baseRank_83_39
private abbrev pT_g8_3_58 := tailRank_83_39
private theorem hpT_g8_3_58 : buildWUTables 83 39 = (pB_g8_3_58, pT_g8_3_58) := rank_eq_83_39
private def pTbl_g8_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g8_3_0, pT_g8_3_0)
  | 2 => (pB_g8_3_2, pT_g8_3_2)
  | 4 => (pB_g8_3_4, pT_g8_3_4)
  | 5 => (pB_g8_3_5, pT_g8_3_5)
  | 6 => (pB_g8_3_6, pT_g8_3_6)
  | 13 => (pB_g8_3_13, pT_g8_3_13)
  | 14 => (pB_g8_3_14, pT_g8_3_14)
  | 18 => (pB_g8_3_18, pT_g8_3_18)
  | 19 => (pB_g8_3_19, pT_g8_3_19)
  | 20 => (pB_g8_3_20, pT_g8_3_20)
  | 36 => (pB_g8_3_36, pT_g8_3_36)
  | 51 => (pB_g8_3_51, pT_g8_3_51)
  | 54 => (pB_g8_3_54, pT_g8_3_54)
  | 58 => (pB_g8_3_58, pT_g8_3_58)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_3_5_5 : statsWU 279 80 40 = (403440, 64113340, 20980520, 12181500980) := groupStats_279_80_40
private theorem hst_g8_3_5_51 : statsWU 295 85 40 = (478101, 80381320, 26374685, 16149902870) := groupStats_295_85_40
private def ivs_g8_3_5 : List AQInterval := [⟨51, 254, 5, 642347, 1301310, 10511078721, 8814450789, 0⟩, ⟨5, 240, 4, 1301311, 1641789, 29379534174, 28248175216, 0⟩, ⟨5, 249, 4, 1641790, 2022799, 0, 0, 0⟩, ⟨51, 269, 4, 2022800, 2416855, 0, 0, 0⟩, ⟨5, 240, 2, 2416856, 6000000, 0, 0, 0⟩]
private def mask_g8_3_5 (i : Nat) : Bool := (i == 5) || ((i == 51))
private def pSt_g8_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (403440, 64113340, 20980520, 12181500980)
  | 51 => (478101, 80381320, 26374685, 16149902870)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_5 : checkProfileCanon false 5 8 3 ivs_g8_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_5) (mask := mask_g8_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => subst hi; exact hpT_g8_3_51.symm)
    (by intro i hi; unfold mask_g8_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_5_5.symm | inr hi => subst hi; exact hst_g8_3_5_51.symm)
    (by decide +kernel)

private theorem hst_g8_3_6_5 : statsWU 278 80 40 = (401759, 63644341, 20891140, 12050650259) := groupStats_278_80_40
private theorem hst_g8_3_6_51 : statsWU 294 85 40 = (476215, 79824950, 26268290, 15985773720) := groupStats_294_85_40
private def ivs_g8_3_6 : List AQInterval := [⟨51, 259, 5, 773418, 1385356, 0, 0, 0⟩, ⟨5, 243, 4, 1385357, 1729419, 42571307167, 39263146079, 0⟩, ⟨5, 251, 4, 1729420, 2085431, 0, 0, 0⟩, ⟨51, 271, 4, 2085432, 2473522, 6608469694, 5050766794, 0⟩, ⟨5, 219, 1, 2473523, 6000000, 305203339574, 304846492551, 0⟩]
private def mask_g8_3_6 (i : Nat) : Bool := (i == 5) || ((i == 51))
private def pSt_g8_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (401759, 63644341, 20891140, 12050650259)
  | 51 => (476215, 79824950, 26268290, 15985773720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_6 : checkProfileCanon false 6 8 3 ivs_g8_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_6) (mask := mask_g8_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => subst hi; exact hpT_g8_3_51.symm)
    (by intro i hi; unfold mask_g8_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_6_5.symm | inr hi => subst hi; exact hst_g8_3_6_51.symm)
    (by decide +kernel)

private theorem hst_g8_3_7_5 : statsWU 277 80 40 = (400078, 63177023, 20801760, 11920735855) := groupStats_277_80_40
private theorem hst_g8_3_7_51 : statsWU 293 85 40 = (474329, 79270466, 26161895, 15822755424) := groupStats_293_85_40
private def ivs_g8_3_7 : List AQInterval := [⟨51, 258, 5, 904489, 1372848, 0, 0, 0⟩, ⟨5, 242, 4, 1372849, 1715328, 25246614702, 24055228805, 0⟩, ⟨51, 261, 4, 1715329, 2052738, 38231347719, 36848880497, 0⟩, ⟨51, 270, 4, 2052739, 2433993, 6853517666, 5691037016, 0⟩, ⟨5, 250, 3, 2433994, 2852785, 81118622250, 80379045011, 0⟩, ⟨5, 243, 2, 2852786, 6000000, 0, 0, 0⟩]
private def mask_g8_3_7 (i : Nat) : Bool := (i == 5) || ((i == 51))
private def pSt_g8_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (400078, 63177023, 20801760, 11920735855)
  | 51 => (474329, 79270466, 26161895, 15822755424)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_7 : checkProfileCanon false 7 8 3 ivs_g8_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_7) (mask := mask_g8_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => subst hi; exact hpT_g8_3_51.symm)
    (by intro i hi; unfold mask_g8_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_7_5.symm | inr hi => subst hi; exact hst_g8_3_7_51.symm)
    (by decide +kernel)

private theorem hst_g8_3_8_5 : statsWU 276 80 40 = (398397, 62711386, 20712380, 11791754406) := groupStats_276_80_40
private theorem hst_g8_3_8_36 : statsWU 297 92 44 = (555660, 94889235, 33146610, 19246729845) := groupStats_297_92_44
private theorem hst_g8_3_8_51 : statsWU 292 85 40 = (472443, 78717868, 26055500, 15660844210) := groupStats_292_85_40
private def ivs_g8_3_8 : List AQInterval := [⟨36, 264, 5, 1035560, 1476300, 30429585736, 28352147951, 0⟩, ⟨5, 245, 4, 1476301, 1840287, 16012688061, 14634255594, 0⟩, ⟨51, 264, 4, 1840288, 2193338, 16784393138, 15654992337, 0⟩, ⟨51, 273, 4, 2193339, 2538149, 0, 0, 0⟩, ⟨5, 252, 3, 2538150, 2902553, 87121937154, 86096674627, 0⟩, ⟨5, 244, 2, 2902554, 6000000, 0, 0, 0⟩]
private def mask_g8_3_8 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g8_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (398397, 62711386, 20712380, 11791754406)
  | 36 => (555660, 94889235, 33146610, 19246729845)
  | 51 => (472443, 78717868, 26055500, 15660844210)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_8 : checkProfileCanon false 8 8 3 ivs_g8_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_8) (mask := mask_g8_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_36.symm | inr hi => subst hi; exact hpT_g8_3_51.symm)
    (by intro i hi; unfold mask_g8_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_8_36.symm | inr hi => subst hi; exact hst_g8_3_8_51.symm)
    (by decide +kernel)

private theorem hst_g8_3_9_5 : statsWU 275 80 40 = (396716, 62247430, 20623000, 11663702550) := groupStats_275_80_40
private theorem hst_g8_3_9_36 : statsWU 296 92 44 = (553455, 94234350, 33011850, 19052229000) := groupStats_296_92_44
private theorem hst_g8_3_9_51 : statsWU 291 85 40 = (470557, 78167156, 25949105, 15500036306) := groupStats_291_85_40
private def ivs_g8_3_9 : List AQInterval := [⟨5, 242, 4, 1166631, 1650805, 53891477161, 52513502189, 0⟩, ⟨5, 250, 4, 1650806, 2009655, 14627897178, 13652021404, 0⟩, ⟨51, 268, 4, 2009656, 2359732, 0, 0, 0⟩, ⟨36, 280, 4, 2359733, 2701579, 26077923282, 24722119230, 0⟩, ⟨5, 255, 3, 2701580, 3091660, 66793239219, 65800149597, 0⟩, ⟨5, 246, 2, 3091661, 6000000, 0, 0, 0⟩]
private def mask_g8_3_9 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g8_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (396716, 62247430, 20623000, 11663702550)
  | 36 => (553455, 94234350, 33011850, 19052229000)
  | 51 => (470557, 78167156, 25949105, 15500036306)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_9 : checkProfileCanon false 9 8 3 ivs_g8_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_9) (mask := mask_g8_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_36.symm | inr hi => subst hi; exact hpT_g8_3_51.symm)
    (by intro i hi; unfold mask_g8_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_9_36.symm | inr hi => subst hi; exact hst_g8_3_9_51.symm)
    (by decide +kernel)

private theorem hst_g8_3_10_5 : statsWU 274 80 40 = (395035, 61785155, 20533620, 11536576925) := groupStats_274_80_40
private theorem hst_g8_3_10_36 : statsWU 295 92 44 = (551250, 93581670, 32877090, 18859035720) := groupStats_295_92_44
private theorem hst_g8_3_10_51 : statsWU 290 85 40 = (468671, 77618330, 25842710, 15340327940) := groupStats_290_85_40
private def ivs_g8_3_10 : List AQInterval := [⟨5, 247, 4, 1297702, 1838000, 40416055531, 38655513275, 0⟩, ⟨51, 264, 4, 1838001, 2172153, 25290583320, 23652843283, 0⟩, ⟨51, 272, 4, 2172154, 2497475, 0, 0, 0⟩, ⟨36, 283, 4, 2497476, 2839758, 0, 0, 0⟩, ⟨5, 257, 3, 2839759, 3230364, 43269697845, 42337685479, 0⟩, ⟨5, 247, 2, 3230365, 6000000, 0, 0, 0⟩]
private def mask_g8_3_10 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g8_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (395035, 61785155, 20533620, 11536576925)
  | 36 => (551250, 93581670, 32877090, 18859035720)
  | 51 => (468671, 77618330, 25842710, 15340327940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_10 : checkProfileCanon false 10 8 3 ivs_g8_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_10) (mask := mask_g8_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_36.symm | inr hi => subst hi; exact hpT_g8_3_51.symm)
    (by intro i hi; unfold mask_g8_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_10_36.symm | inr hi => subst hi; exact hst_g8_3_10_51.symm)
    (by decide +kernel)

private theorem hst_g8_3_11_5 : statsWU 273 80 40 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_40
private theorem hst_g8_3_11_36 : statsWU 294 92 44 = (549045, 92931195, 32742330, 18667145595) := groupStats_294_92_44
private theorem hst_g8_3_11_51 : statsWU 289 85 40 = (466785, 77071390, 25736315, 15181715340) := groupStats_289_85_40
private def ivs_g8_3_11 : List AQInterval := [⟨5, 250, 4, 1428773, 1987145, 17889758864, 16635252157, 0⟩, ⟨51, 268, 4, 1987146, 2333460, 12820611950, 11670836984, 0⟩, ⟨36, 279, 4, 2333461, 2652027, 28164058006, 26817708729, 0⟩, ⟨36, 287, 4, 2652028, 2960463, 1204276062, 0, 0⟩, ⟨5, 260, 3, 2960464, 3377076, 43427143054, 41697302259, 0⟩, ⟨5, 223, 1, 3377077, 6000000, 244897137248, 244572370425, 0⟩]
private def mask_g8_3_11 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g8_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (393354, 61324561, 20444240, 11410374169)
  | 36 => (549045, 92931195, 32742330, 18667145595)
  | 51 => (466785, 77071390, 25736315, 15181715340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_11 : checkProfileCanon false 11 8 3 ivs_g8_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_11) (mask := mask_g8_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_36.symm | inr hi => subst hi; exact hpT_g8_3_51.symm)
    (by intro i hi; unfold mask_g8_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_11_36.symm | inr hi => subst hi; exact hst_g8_3_11_51.symm)
    (by decide +kernel)

private theorem hst_g8_3_12_2 : statsWU 247 62 31 = (222208, 30799616, 8974128, 5159899904) := groupStats_247_62_31
private theorem hst_g8_3_12_4 : statsWU 247 66 33 = (248540, 34684335, 10673025, 5821527855) := groupStats_247_66_33
private theorem hst_g8_3_12_5 : statsWU 272 80 40 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_40
private theorem hst_g8_3_12_14 : statsWU 262 71 33 = (301665, 44724875, 13902005, 7965526205) := groupStats_262_71_33
private theorem hst_g8_3_12_18 : statsWU 179 58 27 = (135296, 14003360, 5063478, 1716580768) := groupStats_179_58_27
private def ivs_g8_3_12 : List AQInterval := [⟨2, 222, 3, 1559844, 2137508, 20589893424, 19970659975, 0⟩, ⟨4, 228, 3, 2137509, 2563970, 7868569153, 7264763632, 0⟩, ⟨14, 246, 3, 2563971, 3021020, 16173774390, 15356155396, 0⟩, ⟨18, 175, 2, 3021021, 3586917, 9953096337, 9732315180, 0⟩, ⟨5, 250, 2, 3586918, 6000000, 0, 0, 0⟩]
private def mask_g8_3_12 (i : Nat) : Bool := (i == 2) || ((i == 4) || ((i == 5) || ((i == 14) || ((i == 18)))))
private def pSt_g8_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (222208, 30799616, 8974128, 5159899904)
  | 4 => (248540, 34684335, 10673025, 5821527855)
  | 5 => (391673, 60865648, 20354860, 11285090920)
  | 14 => (301665, 44724875, 13902005, 7965526205)
  | 18 => (135296, 14003360, 5063478, 1716580768)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_12 : checkProfileCanon false 12 8 3 ivs_g8_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_12) (mask := mask_g8_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_14.symm | inr hi => subst hi; exact hpT_g8_3_18.symm)
    (by intro i hi; unfold mask_g8_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_12_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_12_14.symm | inr hi => subst hi; exact hst_g8_3_12_18.symm)
    (by decide +kernel)

private theorem hst_g8_3_13_2 : statsWU 246 62 31 = (221184, 30546688, 8931968, 5097426688) := groupStats_246_62_31
private theorem hst_g8_3_13_4 : statsWU 246 66 33 = (247384, 34398803, 10622348, 5751001451) := groupStats_246_66_33
private theorem hst_g8_3_13_5 : statsWU 271 80 40 = (389992, 60408416, 20265480, 11160723816) := groupStats_271_80_40
private theorem hst_g8_3_13_14 : statsWU 261 71 33 = (300339, 44377463, 13839598, 7874504261) := groupStats_261_71_33
private theorem hst_g8_3_13_18 : statsWU 178 58 27 = (134400, 13842976, 5029052, 1687872032) := groupStats_178_58_27
private def ivs_g8_3_13 : List AQInterval := [⟨2, 225, 3, 1690915, 2261610, 15497795742, 14998789646, 0⟩, ⟨4, 230, 3, 2261611, 2668044, 0, 0, 0⟩, ⟨14, 248, 3, 2668045, 3105554, 14356180959, 13635450165, 0⟩, ⟨18, 176, 2, 3105555, 3688684, 5109961238, 4937675369, 0⟩, ⟨5, 226, 1, 3688685, 6000000, 379000625873, 378657948869, 0⟩]
private def mask_g8_3_13 (i : Nat) : Bool := (i == 2) || ((i == 4) || ((i == 5) || ((i == 14) || ((i == 18)))))
private def pSt_g8_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (221184, 30546688, 8931968, 5097426688)
  | 4 => (247384, 34398803, 10622348, 5751001451)
  | 5 => (389992, 60408416, 20265480, 11160723816)
  | 14 => (300339, 44377463, 13839598, 7874504261)
  | 18 => (134400, 13842976, 5029052, 1687872032)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_13 : checkProfileCanon false 13 8 3 ivs_g8_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_13) (mask := mask_g8_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_14.symm | inr hi => subst hi; exact hpT_g8_3_18.symm)
    (by intro i hi; unfold mask_g8_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_13_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_13_14.symm | inr hi => subst hi; exact hst_g8_3_13_18.symm)
    (by decide +kernel)

private theorem hst_g8_3_14_0 : statsWU 177 63 29 = (153825, 15943375, 6231670, 1941127475) := groupStats_177_63_29
private theorem hst_g8_3_14_2 : statsWU 245 62 31 = (220160, 30294784, 8889808, 5035458304) := groupStats_245_62_31
private theorem hst_g8_3_14_5 : statsWU 270 80 40 = (388311, 59952865, 20176100, 11037269495) := groupStats_270_80_40
private theorem hst_g8_3_14_6 : statsWU 255 69 35 = (279090, 40266030, 12527130, 6979699860) := groupStats_255_69_35
private theorem hst_g8_3_14_14 : statsWU 260 71 33 = (299013, 44031377, 13777191, 7784175815) := groupStats_260_71_33
private theorem hst_g8_3_14_18 : statsWU 177 58 27 = (133504, 13683488, 4994626, 1659483168) := groupStats_177_58_27
private def ivs_g8_3_14 : List AQInterval := [⟨2, 227, 3, 1821986, 2358195, 7772696181, 7223223077, 0⟩, ⟨6, 238, 3, 2358196, 2743113, 7539058395, 7015737397, 0⟩, ⟨14, 249, 3, 2743114, 3170049, 4829994166, 4014474047, 0⟩, ⟨18, 177, 2, 3170050, 3757301, 4146998290, 3932661694, 0⟩, ⟨0, 161, 1, 3757302, 5903941, 94793154889, 94694221880, 0⟩, ⟨5, 253, 2, 5903942, 6000000, 0, 0, 0⟩]
private def mask_g8_3_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 5) || ((i == 6) || ((i == 14) || ((i == 18))))))
private def pSt_g8_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (153825, 15943375, 6231670, 1941127475)
  | 2 => (220160, 30294784, 8889808, 5035458304)
  | 5 => (388311, 59952865, 20176100, 11037269495)
  | 6 => (279090, 40266030, 12527130, 6979699860)
  | 14 => (299013, 44031377, 13777191, 7784175815)
  | 18 => (133504, 13683488, 4994626, 1659483168)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_14 : checkProfileCanon false 14 8 3 ivs_g8_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_14) (mask := mask_g8_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_14.symm | inr hi => subst hi; exact hpT_g8_3_18.symm)
    (by intro i hi; unfold mask_g8_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_14_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_14_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_14_14.symm | inr hi => subst hi; exact hst_g8_3_14_18.symm)
    (by decide +kernel)

private theorem hst_g8_3_15_5 : statsWU 269 80 40 = (386630, 59498995, 20086720, 10914724595) := groupStats_269_80_40
private theorem hst_g8_3_15_6 : statsWU 254 69 35 = (277830, 39944730, 12469380, 6897768360) := groupStats_254_69_35
private theorem hst_g8_3_15_18 : statsWU 176 58 27 = (132608, 13524896, 4960200, 1631412384) := groupStats_176_58_27
private theorem hst_g8_3_15_19 : statsWU 252 76 35 = (325080, 46943946, 15986082, 8072566110) := groupStats_252_76_35
private theorem hst_g8_3_15_20 : statsWU 208 75 35 = (253134, 30889236, 12223890, 4420988754) := groupStats_208_75_35
private theorem hst_g8_3_15_51 : statsWU 285 85 40 = (459241, 74902490, 25310735, 14558147160) := groupStats_285_85_40
private def ivs_g8_3_15 : List AQInterval := [⟨51, 273, 4, 1953057, 2471160, 10667048788, 9211218539, 0⟩, ⟨6, 240, 3, 2471161, 2839510, 1986794411, 1464977269, 0⟩, ⟨19, 245, 3, 2839511, 3272205, 10966655613, 10183637566, 0⟩, ⟨18, 179, 2, 3272206, 3849955, 7242149557, 6995024374, 0⟩, ⟨20, 209, 2, 3849956, 4903045, 29180146251, 28871640331, 0⟩, ⟨5, 254, 2, 4903046, 6000000, 0, 0, 0⟩]
private def mask_g8_3_15 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 18) || ((i == 19) || ((i == 20) || ((i == 51))))))
private def pSt_g8_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (386630, 59498995, 20086720, 10914724595)
  | 6 => (277830, 39944730, 12469380, 6897768360)
  | 18 => (132608, 13524896, 4960200, 1631412384)
  | 19 => (325080, 46943946, 15986082, 8072566110)
  | 20 => (253134, 30889236, 12223890, 4420988754)
  | 51 => (459241, 74902490, 25310735, 14558147160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_15 : checkProfileCanon false 15 8 3 ivs_g8_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_15) (mask := mask_g8_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_18.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_20.symm | inr hi => subst hi; exact hpT_g8_3_51.symm)
    (by intro i hi; unfold mask_g8_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_15_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_15_18.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_15_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_15_20.symm | inr hi => subst hi; exact hst_g8_3_15_51.symm)
    (by decide +kernel)

private theorem hst_g8_3_16_0 : statsWU 175 63 29 = (151725, 15572725, 6144060, 1875707225) := groupStats_175_63_29
private theorem hst_g8_3_16_5 : statsWU 268 80 40 = (384949, 59046806, 19997340, 10793085754) := groupStats_268_80_40
private theorem hst_g8_3_16_6 : statsWU 253 69 35 = (276570, 39624690, 12411630, 6816478200) := groupStats_253_69_35
private theorem hst_g8_3_16_19 : statsWU 251 76 35 = (323568, 46562922, 15909936, 7976548062) := groupStats_251_76_35
private theorem hst_g8_3_16_20 : statsWU 207 75 35 = (251658, 30582228, 12150480, 4357131090) := groupStats_207_75_35
private theorem hst_g8_3_16_51 : statsWU 284 85 40 = (457355, 74364980, 25204340, 14404956810) := groupStats_284_85_40
private def ivs_g8_3_16 : List AQInterval := [⟨51, 277, 4, 2084128, 2570216, 345594917, 0, 0⟩, ⟨6, 242, 3, 2570217, 2925395, 272702667, 0, 0⟩, ⟨19, 247, 3, 2925396, 3353595, 13446045574, 12529017089, 0⟩, ⟨0, 179, 2, 3353596, 3945866, 8558452375, 8323422473, 0⟩, ⟨20, 211, 2, 3945867, 4957073, 39750251935, 39435334524, 0⟩, ⟨5, 256, 2, 4957074, 6000000, 0, 0, 0⟩]
private def mask_g8_3_16 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 6) || ((i == 19) || ((i == 20) || ((i == 51))))))
private def pSt_g8_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (151725, 15572725, 6144060, 1875707225)
  | 5 => (384949, 59046806, 19997340, 10793085754)
  | 6 => (276570, 39624690, 12411630, 6816478200)
  | 19 => (323568, 46562922, 15909936, 7976548062)
  | 20 => (251658, 30582228, 12150480, 4357131090)
  | 51 => (457355, 74364980, 25204340, 14404956810)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_16 : checkProfileCanon false 16 8 3 ivs_g8_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_16) (mask := mask_g8_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_20.symm | inr hi => subst hi; exact hpT_g8_3_51.symm)
    (by intro i hi; unfold mask_g8_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_16_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_16_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_16_20.symm | inr hi => subst hi; exact hst_g8_3_16_51.symm)
    (by decide +kernel)

private theorem hst_g8_3_17_0 : statsWU 174 63 29 = (150675, 15388975, 6100255, 1843550975) := groupStats_174_63_29
private theorem hst_g8_3_17_4 : statsWU 242 66 33 = (242760, 33268235, 10419640, 5474571795) := groupStats_242_66_33
private theorem hst_g8_3_17_5 : statsWU 267 80 40 = (383268, 58596298, 19907960, 10672349610) := groupStats_267_80_40
private theorem hst_g8_3_17_13 : statsWU 200 72 33 = (224400, 26323140, 10388955, 3622554140) := groupStats_200_72_33
private theorem hst_g8_3_17_14 : statsWU 257 71 33 = (295035, 43001075, 13589970, 7517324945) := groupStats_257_71_33
private theorem hst_g8_3_17_19 : statsWU 250 76 35 = (322056, 46183410, 15833790, 7881290550) := groupStats_250_76_35
private def ivs_g8_3_17 : List AQInterval := [⟨4, 232, 3, 2215199, 2674286, 4111238435, 3645315164, 0⟩, ⟨14, 247, 3, 2674287, 3010392, 14042435549, 13318080042, 0⟩, ⟨19, 248, 3, 3010393, 3425817, 0, 0, 0⟩, ⟨0, 180, 2, 3425818, 4044654, 4190299723, 4001111568, 0⟩, ⟨13, 208, 2, 4044655, 5035560, 17126336891, 16843098350, 0⟩, ⟨5, 257, 2, 5035561, 6000000, 0, 0, 0⟩]
private def mask_g8_3_17 (i : Nat) : Bool := (i == 0) || ((i == 4) || ((i == 5) || ((i == 13) || ((i == 14) || ((i == 19))))))
private def pSt_g8_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (150675, 15388975, 6100255, 1843550975)
  | 4 => (242760, 33268235, 10419640, 5474571795)
  | 5 => (383268, 58596298, 19907960, 10672349610)
  | 13 => (224400, 26323140, 10388955, 3622554140)
  | 14 => (295035, 43001075, 13589970, 7517324945)
  | 19 => (322056, 46183410, 15833790, 7881290550)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_17 : checkProfileCanon false 17 8 3 ivs_g8_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_17) (mask := mask_g8_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_14.symm | inr hi => subst hi; exact hpT_g8_3_19.symm)
    (by intro i hi; unfold mask_g8_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_17_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_17_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_17_14.symm | inr hi => subst hi; exact hst_g8_3_17_19.symm)
    (by decide +kernel)

private theorem hst_g8_3_18_0 : statsWU 173 63 29 = (149625, 15206275, 6056450, 1811761175) := groupStats_173_63_29
private theorem hst_g8_3_18_5 : statsWU 266 80 40 = (381587, 58147471, 19818580, 10552512801) := groupStats_266_80_40
private theorem hst_g8_3_18_13 : statsWU 199 72 33 = (223040, 26051140, 10324100, 3568154140) := groupStats_199_72_33
private theorem hst_g8_3_18_14 : statsWU 256 71 33 = (293709, 42660293, 13527563, 7429743971) := groupStats_256_71_33
private theorem hst_g8_3_18_19 : statsWU 249 76 35 = (320544, 45805410, 15757644, 7786790550) := groupStats_249_76_35
private theorem hst_g8_3_18_36 : statsWU 287 92 44 = (533610, 88439610, 31799010, 17360032620) := groupStats_287_92_44
private def ivs_g8_3_18 : List AQInterval := [⟨36, 284, 4, 2346270, 2773472, 19448150449, 17645526179, 0⟩, ⟨14, 248, 3, 2773473, 3080132, 0, 0, 0⟩, ⟨19, 249, 3, 3080133, 3462117, 0, 0, 0⟩, ⟨0, 180, 2, 3462118, 4049179, 682012490, 495231816, 0⟩, ⟨13, 207, 2, 4049180, 5003120, 7126141186, 6810127285, 0⟩, ⟨5, 259, 2, 5003121, 6000000, 0, 0, 0⟩]
private def mask_g8_3_18 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 14) || ((i == 19) || ((i == 36))))))
private def pSt_g8_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (149625, 15206275, 6056450, 1811761175)
  | 5 => (381587, 58147471, 19818580, 10552512801)
  | 13 => (223040, 26051140, 10324100, 3568154140)
  | 14 => (293709, 42660293, 13527563, 7429743971)
  | 19 => (320544, 45805410, 15757644, 7786790550)
  | 36 => (533610, 88439610, 31799010, 17360032620)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_18 : checkProfileCanon false 18 8 3 ivs_g8_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_18) (mask := mask_g8_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_19.symm | inr hi => subst hi; exact hpT_g8_3_36.symm)
    (by intro i hi; unfold mask_g8_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_18_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_18_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_18_19.symm | inr hi => subst hi; exact hst_g8_3_18_36.symm)
    (by decide +kernel)

private theorem hst_g8_3_19_0 : statsWU 172 63 29 = (148575, 15024625, 6012645, 1780335725) := groupStats_172_63_29
private theorem hst_g8_3_19_5 : statsWU 265 80 40 = (379906, 57700325, 19729200, 10433571965) := groupStats_265_80_40
private theorem hst_g8_3_19_13 : statsWU 198 72 33 = (221680, 25780500, 10259245, 3514296780) := groupStats_198_72_33
private theorem hst_g8_3_19_19 : statsWU 248 76 35 = (319032, 45428922, 15681498, 7693045038) := groupStats_248_76_35
private theorem hst_g8_3_19_36 : statsWU 286 92 44 = (531405, 87806775, 31664250, 17178408975) := groupStats_286_92_44
private theorem hst_g8_3_19_54 : statsWU 255 83 40 = (386958, 57094796, 20792002, 9965942734) := groupStats_255_83_40
private def ivs_g8_3_19 : List AQInterval := [⟨36, 288, 4, 2477341, 2907441, 523988512, 0, 0⟩, ⟨19, 246, 3, 2907442, 3242842, 20991633441, 20115928891, 0⟩, ⟨54, 257, 3, 3242843, 3647245, 13778001678, 12776336107, 0⟩, ⟨0, 184, 2, 3647246, 4269731, 6822072642, 6645638796, 0⟩, ⟨13, 211, 2, 4269732, 5306234, 2030841080, 1750325584, 0⟩, ⟨5, 260, 2, 5306235, 6000000, 0, 0, 0⟩]
private def mask_g8_3_19 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 19) || ((i == 36) || ((i == 54))))))
private def pSt_g8_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (148575, 15024625, 6012645, 1780335725)
  | 5 => (379906, 57700325, 19729200, 10433571965)
  | 13 => (221680, 25780500, 10259245, 3514296780)
  | 19 => (319032, 45428922, 15681498, 7693045038)
  | 36 => (531405, 87806775, 31664250, 17178408975)
  | 54 => (386958, 57094796, 20792002, 9965942734)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_19 : checkProfileCanon false 19 8 3 ivs_g8_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_19) (mask := mask_g8_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_36.symm | inr hi => subst hi; exact hpT_g8_3_54.symm)
    (by intro i hi; unfold mask_g8_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_19_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_19_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_19_36.symm | inr hi => subst hi; exact hst_g8_3_19_54.symm)
    (by decide +kernel)

private theorem hst_g8_3_20_0 : statsWU 171 63 29 = (147525, 14844025, 5968840, 1749272525) := groupStats_171_63_29
private theorem hst_g8_3_20_5 : statsWU 264 80 40 = (378225, 57254860, 19639820, 10315523740) := groupStats_264_80_40
private theorem hst_g8_3_20_6 : statsWU 249 69 35 = (271530, 38357130, 12180630, 6497680560) := groupStats_249_69_35
private theorem hst_g8_3_20_13 : statsWU 197 72 33 = (220320, 25511220, 10194390, 3460979340) := groupStats_197_72_33
private theorem hst_g8_3_20_19 : statsWU 247 76 35 = (317520, 45053946, 15605352, 7600050990) := groupStats_247_76_35
private theorem hst_g8_3_20_54 : statsWU 254 83 40 = (385154, 56634776, 20692536, 9848637634) := groupStats_254_83_40
private def ivs_g8_3_20 : List AQInterval := [⟨6, 244, 3, 2608412, 2937017, 0, 0, 0⟩, ⟨19, 246, 3, 2937018, 3253514, 12153780642, 11206485213, 0⟩, ⟨54, 257, 3, 3253515, 3640677, 12696807614, 11675651183, 0⟩, ⟨0, 183, 2, 3640678, 4249984, 0, 0, 0⟩, ⟨13, 211, 2, 4249985, 5246511, 10728023759, 10377568490, 0⟩, ⟨5, 261, 2, 5246512, 6000000, 0, 0, 0⟩]
private def mask_g8_3_20 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 6) || ((i == 13) || ((i == 19) || ((i == 54))))))
private def pSt_g8_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (147525, 14844025, 5968840, 1749272525)
  | 5 => (378225, 57254860, 19639820, 10315523740)
  | 6 => (271530, 38357130, 12180630, 6497680560)
  | 13 => (220320, 25511220, 10194390, 3460979340)
  | 19 => (317520, 45053946, 15605352, 7600050990)
  | 54 => (385154, 56634776, 20692536, 9848637634)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_20 : checkProfileCanon false 20 8 3 ivs_g8_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_20) (mask := mask_g8_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_19.symm | inr hi => subst hi; exact hpT_g8_3_54.symm)
    (by intro i hi; unfold mask_g8_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_20_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_20_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_20_19.symm | inr hi => subst hi; exact hst_g8_3_20_54.symm)
    (by decide +kernel)

private theorem hst_g8_3_21_0 : statsWU 170 63 29 = (146475, 14664475, 5925035, 1718569475) := groupStats_170_63_29
private theorem hst_g8_3_21_5 : statsWU 263 80 40 = (376544, 56811076, 19550440, 10198364764) := groupStats_263_80_40
private theorem hst_g8_3_21_13 : statsWU 196 72 33 = (218960, 25243300, 10129535, 3408199100) := groupStats_196_72_33
private theorem hst_g8_3_21_14 : statsWU 253 71 33 = (289731, 41645903, 13340342, 7171071869) := groupStats_253_71_33
private theorem hst_g8_3_21_19 : statsWU 246 76 35 = (316008, 44680482, 15529206, 7507805382) := groupStats_246_76_35
private theorem hst_g8_3_21_54 : statsWU 253 83 40 = (383350, 56176560, 20593070, 9732250770) := groupStats_253_83_40
private def ivs_g8_3_21 : List AQInterval := [⟨14, 249, 3, 2739483, 3012863, 13883512841, 13073492337, 0⟩, ⟨19, 247, 3, 3012864, 3318253, 807900184, 195577382, 0⟩, ⟨54, 258, 3, 3318254, 3702771, 3156307195, 2424760417, 0⟩, ⟨0, 184, 2, 3702772, 4303519, 0, 0, 0⟩, ⟨13, 211, 2, 4303520, 5297955, 0, 0, 0⟩, ⟨5, 263, 2, 5297956, 6000000, 0, 0, 0⟩]
private def mask_g8_3_21 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 14) || ((i == 19) || ((i == 54))))))
private def pSt_g8_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (146475, 14664475, 5925035, 1718569475)
  | 5 => (376544, 56811076, 19550440, 10198364764)
  | 13 => (218960, 25243300, 10129535, 3408199100)
  | 14 => (289731, 41645903, 13340342, 7171071869)
  | 19 => (316008, 44680482, 15529206, 7507805382)
  | 54 => (383350, 56176560, 20593070, 9732250770)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_21 : checkProfileCanon false 21 8 3 ivs_g8_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_21) (mask := mask_g8_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_19.symm | inr hi => subst hi; exact hpT_g8_3_54.symm)
    (by intro i hi; unfold mask_g8_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_21_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_21_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_21_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_21_19.symm | inr hi => subst hi; exact hst_g8_3_21_54.symm)
    (by decide +kernel)

private theorem hst_g8_3_22_5 : statsWU 262 80 40 = (374863, 56368973, 19461060, 10082091675) := groupStats_262_80_40
private theorem hst_g8_3_22_13 : statsWU 195 72 33 = (217600, 24976740, 10064680, 3355953340) := groupStats_195_72_33
private theorem hst_g8_3_22_19 : statsWU 245 76 35 = (314496, 44308530, 15453060, 7416305190) := groupStats_245_76_35
private theorem hst_g8_3_22_54 : statsWU 252 83 40 = (381546, 55720148, 20493604, 9616778534) := groupStats_252_83_40
private def ivs_g8_3_22 : List AQInterval := [⟨19, 246, 3, 2870554, 3184244, 22042864189, 21223285330, 0⟩, ⟨19, 251, 3, 3184245, 3492863, 0, 0, 0⟩, ⟨54, 262, 3, 3492864, 3904797, 0, 0, 0⟩, ⟨13, 204, 2, 3904798, 4641778, 23286040445, 22863887376, 0⟩, ⟨13, 217, 2, 4641779, 5644213, 2649876393, 2376377487, 0⟩, ⟨5, 264, 2, 5644214, 6000000, 0, 0, 0⟩]
private def mask_g8_3_22 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 19) || ((i == 54))))
private def pSt_g8_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (374863, 56368973, 19461060, 10082091675)
  | 13 => (217600, 24976740, 10064680, 3355953340)
  | 19 => (314496, 44308530, 15453060, 7416305190)
  | 54 => (381546, 55720148, 20493604, 9616778534)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_22 : checkProfileCanon false 22 8 3 ivs_g8_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_22) (mask := mask_g8_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_19.symm | inr hi => subst hi; exact hpT_g8_3_54.symm)
    (by intro i hi; unfold mask_g8_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_22_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_22_19.symm | inr hi => subst hi; exact hst_g8_3_22_54.symm)
    (by decide +kernel)

private theorem hst_g8_3_23_0 : statsWU 168 63 29 = (144375, 14308525, 5837425, 1658235425) := groupStats_168_63_29
private theorem hst_g8_3_23_13 : statsWU 194 72 33 = (216240, 24711540, 9999825, 3304239340) := groupStats_194_72_33
private theorem hst_g8_3_23_19 : statsWU 244 76 35 = (312984, 43938090, 15376914, 7325547390) := groupStats_244_76_35
private theorem hst_g8_3_23_36 : statsWU 282 92 44 = (522585, 85297485, 31125210, 16464504945) := groupStats_282_92_44
private theorem hst_g8_3_23_54 : statsWU 251 83 40 = (379742, 55265540, 20394138, 9502217318) := groupStats_251_83_40
private def ivs_g8_3_23 : List AQInterval := [⟨19, 249, 3, 3001625, 3365089, 7255539549, 6638087086, 0⟩, ⟨54, 259, 3, 3365090, 3734747, 4715435881, 3978182861, 0⟩, ⟨0, 184, 2, 3734748, 4266596, 0, 0, 0⟩, ⟨13, 210, 2, 4266597, 5208872, 0, 0, 0⟩, ⟨36, 280, 2, 5208873, 6000000, 134763327949, 134083901170, 0⟩]
private def mask_g8_3_23 (i : Nat) : Bool := (i == 0) || ((i == 13) || ((i == 19) || ((i == 36) || ((i == 54)))))
private def pSt_g8_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (144375, 14308525, 5837425, 1658235425)
  | 13 => (216240, 24711540, 9999825, 3304239340)
  | 19 => (312984, 43938090, 15376914, 7325547390)
  | 36 => (522585, 85297485, 31125210, 16464504945)
  | 54 => (379742, 55265540, 20394138, 9502217318)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_23 : checkProfileCanon false 23 8 3 ivs_g8_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_23) (mask := mask_g8_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_36.symm | inr hi => subst hi; exact hpT_g8_3_54.symm)
    (by intro i hi; unfold mask_g8_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_23_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_23_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_23_36.symm | inr hi => subst hi; exact hst_g8_3_23_54.symm)
    (by decide +kernel)

private theorem hst_g8_3_24_5 : statsWU 260 80 40 = (371501, 55489810, 19282300, 9852189710) := groupStats_260_80_40
private theorem hst_g8_3_24_13 : statsWU 193 72 33 = (214880, 24447700, 9934970, 3253054380) := groupStats_193_72_33
private theorem hst_g8_3_24_19 : statsWU 243 76 35 = (311472, 43569162, 15300768, 7235528958) := groupStats_243_76_35
private theorem hst_g8_3_24_54 : statsWU 250 83 40 = (377938, 54812736, 20294672, 9388563514) := groupStats_250_83_40
private def ivs_g8_3_24 : List AQInterval := [⟨19, 252, 3, 3132696, 3487849, 0, 0, 0⟩, ⟨54, 262, 3, 3487850, 3885549, 0, 0, 0⟩, ⟨13, 203, 2, 3885550, 4500589, 27743253408, 27335484213, 0⟩, ⟨13, 214, 2, 4500590, 5466980, 0, 0, 0⟩, ⟨5, 266, 2, 5466981, 6000000, 6852752787, 6381151574, 0⟩]
private def mask_g8_3_24 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 19) || ((i == 54))))
private def pSt_g8_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371501, 55489810, 19282300, 9852189710)
  | 13 => (214880, 24447700, 9934970, 3253054380)
  | 19 => (311472, 43569162, 15300768, 7235528958)
  | 54 => (377938, 54812736, 20294672, 9388563514)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_24 : checkProfileCanon false 24 8 3 ivs_g8_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_24) (mask := mask_g8_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_19.symm | inr hi => subst hi; exact hpT_g8_3_54.symm)
    (by intro i hi; unfold mask_g8_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_24_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_24_19.symm | inr hi => subst hi; exact hst_g8_3_24_54.symm)
    (by decide +kernel)

private theorem hst_g8_3_25_5 : statsWU 259 80 40 = (369820, 55052750, 19192920, 9738554110) := groupStats_259_80_40
private theorem hst_g8_3_25_13 : statsWU 192 72 33 = (213520, 24185220, 9870115, 3202395740) := groupStats_192_72_33
private theorem hst_g8_3_25_54 : statsWU 249 83 40 = (376134, 54361736, 20195206, 9275813514) := groupStats_249_83_40
private def ivs_g8_3_25 : List AQInterval := [⟨54, 260, 3, 3263767, 3671634, 31633432397, 30578382720, 0⟩, ⟨54, 266, 3, 3671635, 4045122, 0, 0, 0⟩, ⟨13, 206, 2, 4045123, 4799328, 16758661738, 16419632247, 0⟩, ⟨13, 218, 2, 4799329, 5686020, 0, 0, 0⟩, ⟨5, 267, 2, 5686021, 6000000, 0, 0, 0⟩]
private def mask_g8_3_25 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 54)))
private def pSt_g8_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369820, 55052750, 19192920, 9738554110)
  | 13 => (213520, 24185220, 9870115, 3202395740)
  | 54 => (376134, 54361736, 20195206, 9275813514)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_25 : checkProfileCanon false 25 8 3 ivs_g8_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_25) (mask := mask_g8_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_13.symm | inr hi => subst hi; exact hpT_g8_3_54.symm)
    (by intro i hi; unfold mask_g8_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_25_13.symm | inr hi => subst hi; exact hst_g8_3_25_54.symm)
    (by decide +kernel)

private theorem hst_g8_3_26_0 : statsWU 165 63 29 = (141225, 13782475, 5706010, 1570382975) := groupStats_165_63_29
private theorem hst_g8_3_26_13 : statsWU 191 72 33 = (212160, 23924100, 9805260, 3152260700) := groupStats_191_72_33
private theorem hst_g8_3_26_54 : statsWU 248 83 40 = (374330, 53912540, 20095740, 9163963710) := groupStats_248_83_40
private def ivs_g8_3_26 : List AQInterval := [⟨54, 264, 3, 3394838, 3876407, 18307579179, 17562658053, 0⟩, ⟨13, 202, 2, 3876408, 4327299, 34673994800, 33690942016, 0⟩, ⟨13, 211, 2, 4327300, 5216308, 5518417907, 5238906736, 0⟩, ⟨0, 165, 1, 5216309, 6000000, 56847155799, 56646140314, 0⟩]
private def mask_g8_3_26 (i : Nat) : Bool := (i == 0) || ((i == 13) || ((i == 54)))
private def pSt_g8_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (141225, 13782475, 5706010, 1570382975)
  | 13 => (212160, 23924100, 9805260, 3152260700)
  | 54 => (374330, 53912540, 20095740, 9163963710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_26 : checkProfileCanon false 26 8 3 ivs_g8_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_26) (mask := mask_g8_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_13.symm | inr hi => subst hi; exact hpT_g8_3_54.symm)
    (by intro i hi; unfold mask_g8_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_26_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_26_13.symm | inr hi => subst hi; exact hst_g8_3_26_54.symm)
    (by decide +kernel)

private theorem hst_g8_3_27_5 : statsWU 257 80 40 = (366458, 54183673, 19014160, 9513896865) := groupStats_257_80_40
private theorem hst_g8_3_27_13 : statsWU 190 72 33 = (210800, 23664340, 9740405, 3102646540) := groupStats_190_72_33
private theorem hst_g8_3_27_54 : statsWU 247 83 40 = (372526, 53465148, 19996274, 9053010494) := groupStats_247_83_40
private def ivs_g8_3_27 : List AQInterval := [⟨54, 266, 3, 3525909, 4016912, 0, 0, 0⟩, ⟨13, 205, 2, 4016913, 4661444, 21859710929, 21527684564, 0⟩, ⟨13, 216, 2, 4661445, 5551226, 0, 0, 0⟩, ⟨5, 268, 2, 5551227, 6000000, 18514365225, 17995870939, 0⟩]
private def mask_g8_3_27 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 54)))
private def pSt_g8_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (366458, 54183673, 19014160, 9513896865)
  | 13 => (210800, 23664340, 9740405, 3102646540)
  | 54 => (372526, 53465148, 19996274, 9053010494)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_27 : checkProfileCanon false 27 8 3 ivs_g8_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_27) (mask := mask_g8_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_13.symm | inr hi => subst hi; exact hpT_g8_3_54.symm)
    (by intro i hi; unfold mask_g8_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_27_13.symm | inr hi => subst hi; exact hst_g8_3_27_54.symm)
    (by decide +kernel)

private theorem hst_g8_3_28_5 : statsWU 256 80 40 = (364777, 53751656, 18924780, 9402868496) := groupStats_256_80_40
private theorem hst_g8_3_28_13 : statsWU 189 72 33 = (209440, 23405940, 9675550, 3053550540) := groupStats_189_72_33
private theorem hst_g8_3_28_54 : statsWU 246 83 40 = (370722, 53019560, 19896808, 8942950258) := groupStats_246_83_40
private def ivs_g8_3_28 : List AQInterval := [⟨54, 268, 3, 3656980, 4042912, 0, 0, 0⟩, ⟨13, 205, 2, 4042913, 4659006, 19239592305, 18904251816, 0⟩, ⟨13, 216, 2, 4659007, 5538888, 0, 0, 0⟩, ⟨5, 268, 2, 5538889, 6000000, 22804762214, 22188068550, 0⟩]
private def mask_g8_3_28 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 54)))
private def pSt_g8_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (364777, 53751656, 18924780, 9402868496)
  | 13 => (209440, 23405940, 9675550, 3053550540)
  | 54 => (370722, 53019560, 19896808, 8942950258)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_28 : checkProfileCanon false 28 8 3 ivs_g8_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_28) (mask := mask_g8_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_13.symm | inr hi => subst hi; exact hpT_g8_3_54.symm)
    (by intro i hi; unfold mask_g8_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_28_13.symm | inr hi => subst hi; exact hst_g8_3_28_54.symm)
    (by decide +kernel)

private theorem hst_g8_3_29_5 : statsWU 255 80 40 = (363096, 53321320, 18835400, 9292702480) := groupStats_255_80_40
private theorem hst_g8_3_29_13 : statsWU 188 72 33 = (208080, 23148900, 9610695, 3004969980) := groupStats_188_72_33
private theorem hst_g8_3_29_36 : statsWU 276 92 44 = (509355, 81599700, 30316650, 15430935450) := groupStats_276_92_44
private def ivs_g8_3_29 : List AQInterval := [⟨36, 290, 3, 3788051, 4211109, 64003435063, 62244221134, 0⟩, ⟨13, 208, 2, 4211110, 4954640, 6997832395, 6663095158, 0⟩, ⟨13, 220, 2, 4954641, 5732983, 0, 0, 0⟩, ⟨5, 268, 2, 5732984, 6000000, 155637868, 0, 0⟩]
private def mask_g8_3_29 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 36)))
private def pSt_g8_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (363096, 53321320, 18835400, 9292702480)
  | 13 => (208080, 23148900, 9610695, 3004969980)
  | 36 => (509355, 81599700, 30316650, 15430935450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_29 : checkProfileCanon false 29 8 3 ivs_g8_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_29) (mask := mask_g8_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_13.symm | inr hi => subst hi; exact hpT_g8_3_36.symm)
    (by intro i hi; unfold mask_g8_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_29_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_29_13.symm | inr hi => subst hi; exact hst_g8_3_29_36.symm)
    (by decide +kernel)

private theorem hst_g8_3_30_13 : statsWU 187 72 33 = (206720, 22893220, 9545840, 2956902140) := groupStats_187_72_33
private theorem hst_g8_3_30_36 : statsWU 275 92 44 = (507150, 80991120, 30181890, 15262967370) := groupStats_275_92_44
private theorem hst_g8_3_30_58 : statsWU 244 83 39 = (366300, 52017600, 19631540, 8706098100) := groupStats_244_83_39
private def ivs_g8_3_30 : List AQInterval := [⟨36, 294, 3, 3919122, 4456183, 42631438628, 41333093810, 0⟩, ⟨13, 213, 2, 4456184, 5294066, 5390903200, 5115584283, 0⟩, ⟨58, 261, 2, 5294067, 6000000, 48029315779, 47222814491, 0⟩]
private def mask_g8_3_30 (i : Nat) : Bool := (i == 13) || ((i == 36) || ((i == 58)))
private def pSt_g8_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (206720, 22893220, 9545840, 2956902140)
  | 36 => (507150, 80991120, 30181890, 15262967370)
  | 58 => (366300, 52017600, 19631540, 8706098100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_30 : checkProfileCanon false 30 8 3 ivs_g8_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_30) (mask := mask_g8_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_36.symm | inr hi => subst hi; exact hpT_g8_3_58.symm)
    (by intro i hi; unfold mask_g8_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_30_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_30_36.symm | inr hi => subst hi; exact hst_g8_3_30_58.symm)
    (by decide +kernel)

private theorem hst_g8_3_31_5 : statsWU 253 80 40 = (359734, 52465691, 18656640, 9074944059) := groupStats_253_80_40
private theorem hst_g8_3_31_13 : statsWU 186 72 33 = (205360, 22638900, 9480985, 2909344300) := groupStats_186_72_33
private theorem hst_g8_3_31_36 : statsWU 274 92 44 = (504945, 80384745, 30047130, 15096214245) := groupStats_274_92_44
private def ivs_g8_3_31 : List AQInterval := [⟨36, 298, 3, 4050193, 4660163, 29680399773, 28446368461, 0⟩, ⟨13, 216, 2, 4660164, 5496861, 0, 0, 0⟩, ⟨5, 269, 2, 5496862, 6000000, 44192052547, 43360155866, 0⟩]
private def mask_g8_3_31 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 36)))
private def pSt_g8_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (359734, 52465691, 18656640, 9074944059)
  | 13 => (205360, 22638900, 9480985, 2909344300)
  | 36 => (504945, 80384745, 30047130, 15096214245)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_31 : checkProfileCanon false 31 8 3 ivs_g8_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_31) (mask := mask_g8_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_13.symm | inr hi => subst hi; exact hpT_g8_3_36.symm)
    (by intro i hi; unfold mask_g8_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_31_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_31_13.symm | inr hi => subst hi; exact hst_g8_3_31_36.symm)
    (by decide +kernel)

private theorem hst_g8_3_32_5 : statsWU 252 80 40 = (358053, 52040398, 18567260, 8967344930) := groupStats_252_80_40
private theorem hst_g8_3_32_13 : statsWU 185 72 33 = (204000, 22385940, 9416130, 2862293740) := groupStats_185_72_33
private def ivs_g8_3_32 : List AQInterval := [⟨13, 209, 2, 4181264, 4933116, 14156064832, 13821669176, 0⟩, ⟨13, 219, 2, 4933117, 5629937, 0, 0, 0⟩, ⟨5, 268, 2, 5629938, 6000000, 16350398536, 15825879242, 0⟩]
private def mask_g8_3_32 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g8_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (358053, 52040398, 18567260, 8967344930)
  | 13 => (204000, 22385940, 9416130, 2862293740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_32 : checkProfileCanon false 32 8 3 ivs_g8_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_32) (mask := mask_g8_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => subst hi; exact hpT_g8_3_13.symm)
    (by intro i hi; unfold mask_g8_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_32_5.symm | inr hi => subst hi; exact hst_g8_3_32_13.symm)
    (by decide +kernel)

private theorem hst_g8_3_33_5 : statsWU 251 80 40 = (356372, 51616786, 18477880, 8860594706) := groupStats_251_80_40
private theorem hst_g8_3_33_13 : statsWU 184 72 33 = (202640, 22134340, 9351275, 2815747740) := groupStats_184_72_33
private theorem hst_g8_3_33_58 : statsWU 241 83 39 = (360900, 50705400, 19334120, 8387229900) := groupStats_241_83_39
private def ivs_g8_3_33 : List AQInterval := [⟨13, 212, 2, 4312335, 5177599, 5980261849, 5698908370, 0⟩, ⟨58, 259, 2, 5177600, 5756938, 71547369405, 70494476192, 0⟩, ⟨5, 269, 2, 5756939, 6000000, 2118872258, 1656525954, 0⟩]
private def mask_g8_3_33 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 58)))
private def pSt_g8_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (356372, 51616786, 18477880, 8860594706)
  | 13 => (202640, 22134340, 9351275, 2815747740)
  | 58 => (360900, 50705400, 19334120, 8387229900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_33 : checkProfileCanon false 33 8 3 ivs_g8_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_33) (mask := mask_g8_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_13.symm | inr hi => subst hi; exact hpT_g8_3_58.symm)
    (by intro i hi; unfold mask_g8_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_33_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_33_13.symm | inr hi => subst hi; exact hst_g8_3_33_58.symm)
    (by decide +kernel)

private theorem hst_g8_3_34_13 : statsWU 183 72 33 = (201280, 21884100, 9286420, 2769703580) := groupStats_183_72_33
private theorem hst_g8_3_34_58 : statsWU 240 83 39 = (359100, 50271600, 19234980, 8282684100) := groupStats_240_83_39
private def ivs_g8_3_34 : List AQInterval := [⟨13, 215, 2, 4443406, 5376106, 1268512018, 993780118, 0⟩, ⟨58, 260, 2, 5376107, 6000000, 24628312259, 24101532737, 0⟩]
private def mask_g8_3_34 (i : Nat) : Bool := (i == 13) || ((i == 58))
private def pSt_g8_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (201280, 21884100, 9286420, 2769703580)
  | 58 => (359100, 50271600, 19234980, 8282684100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_34 : checkProfileCanon false 34 8 3 ivs_g8_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_34) (mask := mask_g8_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_13.symm | inr hi => subst hi; exact hpT_g8_3_58.symm)
    (by intro i hi; unfold mask_g8_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_34_13.symm | inr hi => subst hi; exact hst_g8_3_34_58.symm)
    (by decide +kernel)

private theorem hst_g8_3_35_5 : statsWU 249 80 40 = (353010, 50774605, 18299120, 8649627525) := groupStats_249_80_40
private theorem hst_g8_3_35_13 : statsWU 182 72 33 = (199920, 21635220, 9221565, 2724158540) := groupStats_182_72_33
private def ivs_g8_3_35 : List AQInterval := [⟨13, 218, 2, 4574477, 5515590, 0, 0, 0⟩, ⟨5, 269, 2, 5515591, 5979886, 51913864045, 51049945171, 0⟩, ⟨5, 269, 2, 5979887, 6000000, 0, 0, 0⟩]
private def mask_g8_3_35 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g8_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (353010, 50774605, 18299120, 8649627525)
  | 13 => (199920, 21635220, 9221565, 2724158540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_35 : checkProfileCanon false 35 8 3 ivs_g8_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_35) (mask := mask_g8_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => subst hi; exact hpT_g8_3_13.symm)
    (by intro i hi; unfold mask_g8_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_35_5.symm | inr hi => subst hi; exact hst_g8_3_35_13.symm)
    (by decide +kernel)

private theorem hst_g8_3_36_5 : statsWU 248 80 40 = (351329, 50356036, 18209740, 8545403844) := groupStats_248_80_40
private theorem hst_g8_3_36_13 : statsWU 181 72 33 = (198560, 21387700, 9156710, 2679109900) := groupStats_181_72_33
private def ivs_g8_3_36 : List AQInterval := [⟨13, 220, 2, 4705548, 5554341, 0, 0, 0⟩, ⟨5, 269, 2, 5554342, 6000000, 43317410334, 42371536600, 0⟩]
private def mask_g8_3_36 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g8_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (351329, 50356036, 18209740, 8545403844)
  | 13 => (198560, 21387700, 9156710, 2679109900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_36 : checkProfileCanon false 36 8 3 ivs_g8_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_36) (mask := mask_g8_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => subst hi; exact hpT_g8_3_13.symm)
    (by intro i hi; unfold mask_g8_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_36_5.symm | inr hi => subst hi; exact hst_g8_3_36_13.symm)
    (by decide +kernel)

private theorem hst_g8_3_37_5 : statsWU 247 80 40 = (349648, 49939148, 18120360, 8442015620) := groupStats_247_80_40
private theorem hst_g8_3_37_13 : statsWU 180 72 33 = (197200, 21141540, 9091855, 2634554940) := groupStats_180_72_33
private def ivs_g8_3_37 : List AQInterval := [⟨13, 221, 2, 4836619, 5510157, 0, 0, 0⟩, ⟨5, 268, 2, 5510158, 5823588, 57559892886, 54346040664, 0⟩, ⟨5, 269, 2, 5823589, 6000000, 3174241725, 2713966446, 0⟩]
private def mask_g8_3_37 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g8_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (349648, 49939148, 18120360, 8442015620)
  | 13 => (197200, 21141540, 9091855, 2634554940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_37 : checkProfileCanon false 37 8 3 ivs_g8_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_37) (mask := mask_g8_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => subst hi; exact hpT_g8_3_13.symm)
    (by intro i hi; unfold mask_g8_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_37_5.symm | inr hi => subst hi; exact hst_g8_3_37_13.symm)
    (by decide +kernel)

private theorem hst_g8_3_38_5 : statsWU 246 80 40 = (347967, 49523941, 18030980, 8339459491) := groupStats_246_80_40
private theorem hst_g8_3_38_20 : statsWU 185 75 35 = (219186, 24201480, 10535460, 3102007110) := groupStats_185_75_35
private def ivs_g8_3_38 : List AQInterval := [⟨20, 229, 2, 4967690, 5910573, 0, 0, 0⟩, ⟨5, 269, 2, 5910574, 6000000, 3231313040, 2782619920, 0⟩]
private def mask_g8_3_38 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g8_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (347967, 49523941, 18030980, 8339459491)
  | 20 => (219186, 24201480, 10535460, 3102007110)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_38 : checkProfileCanon false 38 8 3 ivs_g8_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_38) (mask := mask_g8_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => subst hi; exact hpT_g8_3_20.symm)
    (by intro i hi; unfold mask_g8_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_38_5.symm | inr hi => subst hi; exact hst_g8_3_38_20.symm)
    (by decide +kernel)

private theorem hst_g8_3_39_5 : statsWU 245 80 40 = (346286, 49110415, 17941600, 8237732095) := groupStats_245_80_40
private theorem hst_g8_3_39_20 : statsWU 184 75 35 = (217710, 23928420, 10462050, 3051491010) := groupStats_184_75_35
private def ivs_g8_3_39 : List AQInterval := [⟨20, 229, 2, 5098761, 5847975, 0, 0, 0⟩, ⟨5, 269, 2, 5847976, 6000000, 9178819794, 8442388915, 0⟩]
private def mask_g8_3_39 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g8_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (346286, 49110415, 17941600, 8237732095)
  | 20 => (217710, 23928420, 10462050, 3051491010)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_39 : checkProfileCanon false 39 8 3 ivs_g8_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_39) (mask := mask_g8_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => subst hi; exact hpT_g8_3_20.symm)
    (by intro i hi; unfold mask_g8_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_39_5.symm | inr hi => subst hi; exact hst_g8_3_39_20.symm)
    (by decide +kernel)

private theorem hst_g8_3_40_5 : statsWU 244 80 40 = (344605, 48698570, 17852220, 8136830070) := groupStats_244_80_40
private theorem hst_g8_3_40_58 : statsWU 234 83 39 = (348300, 47706600, 18640140, 7673465100) := groupStats_234_83_39
private def ivs_g8_3_40 : List AQInterval := [⟨58, 259, 2, 5229832, 5724458, 68600916346, 67342163350, 0⟩, ⟨5, 269, 2, 5724459, 6000000, 19924344084, 19381699947, 0⟩]
private def mask_g8_3_40 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g8_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (344605, 48698570, 17852220, 8136830070)
  | 58 => (348300, 47706600, 18640140, 7673465100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_40 : checkProfileCanon false 40 8 3 ivs_g8_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_40) (mask := mask_g8_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => subst hi; exact hpT_g8_3_58.symm)
    (by intro i hi; unfold mask_g8_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_40_5.symm | inr hi => subst hi; exact hst_g8_3_40_58.symm)
    (by decide +kernel)

private theorem hst_g8_3_41_58 : statsWU 233 83 39 = (346500, 47285400, 18541000, 7574904300) := groupStats_233_83_39
private def ivs_g8_3_41 : List AQInterval := [⟨58, 261, 2, 5360903, 6000000, 42547374461, 41913028515, 0⟩]
private def mask_g8_3_41 (i : Nat) : Bool := (i == 58)
private def pSt_g8_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 58 => (346500, 47285400, 18541000, 7574904300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_41 : checkProfileCanon false 41 8 3 ivs_g8_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_41) (mask := mask_g8_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_58.symm)
    (by intro i hi; unfold mask_g8_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_41_58.symm)
    (by decide +kernel)

theorem groupLo_8_3_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 8 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g8_3_5, hpr_g8_3_5⟩
  | 6 => exact ⟨ivs_g8_3_6, hpr_g8_3_6⟩
  | 7 => exact ⟨ivs_g8_3_7, hpr_g8_3_7⟩
  | 8 => exact ⟨ivs_g8_3_8, hpr_g8_3_8⟩
  | 9 => exact ⟨ivs_g8_3_9, hpr_g8_3_9⟩
  | 10 => exact ⟨ivs_g8_3_10, hpr_g8_3_10⟩
  | 11 => exact ⟨ivs_g8_3_11, hpr_g8_3_11⟩
  | 12 => exact ⟨ivs_g8_3_12, hpr_g8_3_12⟩
  | 13 => exact ⟨ivs_g8_3_13, hpr_g8_3_13⟩
  | 14 => exact ⟨ivs_g8_3_14, hpr_g8_3_14⟩
  | 15 => exact ⟨ivs_g8_3_15, hpr_g8_3_15⟩
  | 16 => exact ⟨ivs_g8_3_16, hpr_g8_3_16⟩
  | 17 => exact ⟨ivs_g8_3_17, hpr_g8_3_17⟩
  | 18 => exact ⟨ivs_g8_3_18, hpr_g8_3_18⟩
  | 19 => exact ⟨ivs_g8_3_19, hpr_g8_3_19⟩
  | 20 => exact ⟨ivs_g8_3_20, hpr_g8_3_20⟩
  | 21 => exact ⟨ivs_g8_3_21, hpr_g8_3_21⟩
  | 22 => exact ⟨ivs_g8_3_22, hpr_g8_3_22⟩
  | 23 => exact ⟨ivs_g8_3_23, hpr_g8_3_23⟩
  | 24 => exact ⟨ivs_g8_3_24, hpr_g8_3_24⟩
  | 25 => exact ⟨ivs_g8_3_25, hpr_g8_3_25⟩
  | 26 => exact ⟨ivs_g8_3_26, hpr_g8_3_26⟩
  | 27 => exact ⟨ivs_g8_3_27, hpr_g8_3_27⟩
  | 28 => exact ⟨ivs_g8_3_28, hpr_g8_3_28⟩
  | 29 => exact ⟨ivs_g8_3_29, hpr_g8_3_29⟩
  | 30 => exact ⟨ivs_g8_3_30, hpr_g8_3_30⟩
  | 31 => exact ⟨ivs_g8_3_31, hpr_g8_3_31⟩
  | 32 => exact ⟨ivs_g8_3_32, hpr_g8_3_32⟩
  | 33 => exact ⟨ivs_g8_3_33, hpr_g8_3_33⟩
  | 34 => exact ⟨ivs_g8_3_34, hpr_g8_3_34⟩
  | 35 => exact ⟨ivs_g8_3_35, hpr_g8_3_35⟩
  | 36 => exact ⟨ivs_g8_3_36, hpr_g8_3_36⟩
  | 37 => exact ⟨ivs_g8_3_37, hpr_g8_3_37⟩
  | 38 => exact ⟨ivs_g8_3_38, hpr_g8_3_38⟩
  | 39 => exact ⟨ivs_g8_3_39, hpr_g8_3_39⟩
  | 40 => exact ⟨ivs_g8_3_40, hpr_g8_3_40⟩
  | 41 => exact ⟨ivs_g8_3_41, hpr_g8_3_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
