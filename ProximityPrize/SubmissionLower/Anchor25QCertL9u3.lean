import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup27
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

private abbrev pB_g9_3_0 := baseRank_91_44
private abbrev pT_g9_3_0 := tailRank_91_44
private theorem hpT_g9_3_0 : buildWUTables 91 44 = (pB_g9_3_0, pT_g9_3_0) := rank_eq_91_44
private abbrev pB_g9_3_2 := baseRank_84_40
private abbrev pT_g9_3_2 := tailRank_84_40
private theorem hpT_g9_3_2 : buildWUTables 84 40 = (pB_g9_3_2, pT_g9_3_2) := rank_eq_84_40
private abbrev pB_g9_3_7 := baseRank_74_35
private abbrev pT_g9_3_7 := tailRank_74_35
private theorem hpT_g9_3_7 : buildWUTables 74 35 = (pB_g9_3_7, pT_g9_3_7) := rank_eq_74_35
private abbrev pB_g9_3_8 := baseRank_71_33
private abbrev pT_g9_3_8 := tailRank_71_33
private theorem hpT_g9_3_8 : buildWUTables 71 33 = (pB_g9_3_8, pT_g9_3_8) := rank_eq_71_33
private abbrev pB_g9_3_11 := baseRank_79_40
private abbrev pT_g9_3_11 := tailRank_79_40
private theorem hpT_g9_3_11 : buildWUTables 79 40 = (pB_g9_3_11, pT_g9_3_11) := rank_eq_79_40
private abbrev pB_g9_3_14 := baseRank_70_33
private abbrev pT_g9_3_14 := tailRank_70_33
private theorem hpT_g9_3_14 : buildWUTables 70 33 = (pB_g9_3_14, pT_g9_3_14) := rank_eq_70_33
private abbrev pB_g9_3_16 := baseRank_75_35
private abbrev pT_g9_3_16 := tailRank_75_35
private theorem hpT_g9_3_16 : buildWUTables 75 35 = (pB_g9_3_16, pT_g9_3_16) := rank_eq_75_35
private abbrev pB_g9_3_21 := baseRank_82_39
private abbrev pT_g9_3_21 := tailRank_82_39
private theorem hpT_g9_3_21 : buildWUTables 82 39 = (pB_g9_3_21, pT_g9_3_21) := rank_eq_82_39
private def pTbl_g9_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g9_3_0, pT_g9_3_0)
  | 2 => (pB_g9_3_2, pT_g9_3_2)
  | 7 => (pB_g9_3_7, pT_g9_3_7)
  | 8 => (pB_g9_3_8, pT_g9_3_8)
  | 11 => (pB_g9_3_11, pT_g9_3_11)
  | 14 => (pB_g9_3_14, pT_g9_3_14)
  | 16 => (pB_g9_3_16, pT_g9_3_16)
  | 21 => (pB_g9_3_21, pT_g9_3_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_3_6_2 : statsWU 294 84 40 = (466785, 78135135, 25466740, 15640737195) := groupStats_294_84_40
private def ivs_g9_3_6 : List AQInterval := [⟨2, 248, 4, 770817, 1482040, 118471986238, 117816624593, 0⟩, ⟨2, 249, 4, 1482041, 1655611, 0, 0, 0⟩, ⟨2, 260, 4, 1655612, 2082998, 0, 0, 0⟩, ⟨2, 255, 3, 2082999, 2514181, 198322025826, 197831274276, 0⟩, ⟨2, 255, 3, 2514182, 2655989, 107131685889, 106676092659, 0⟩, ⟨2, 228, 1, 2655990, 6000000, 0, 0, 0⟩]
private def mask_g9_3_6 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (466785, 78135135, 25466740, 15640737195)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_6 : checkProfileCanon false 6 9 3 ivs_g9_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_6) (mask := mask_g9_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_6_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_7_2 : statsWU 293 84 40 = (464940, 77592705, 25363830, 15481262775) := groupStats_293_84_40
private def ivs_g9_3_7 : List AQInterval := [⟨2, 252, 4, 901888, 1664114, 88951986238, 88300286918, 0⟩, ⟨2, 253, 4, 1664115, 1817794, 0, 0, 0⟩, ⟨2, 264, 4, 1817795, 2194373, 0, 0, 0⟩, ⟨2, 257, 3, 2194374, 2653596, 172296432453, 171811540623, 0⟩, ⟨2, 257, 3, 2653597, 2752488, 111435672474, 110974219524, 0⟩, ⟨2, 257, 3, 2752489, 2765350, 81394092606, 80944359096, 0⟩, ⟨2, 230, 1, 2765351, 5998013, 649919621925, 649688895450, 0⟩, ⟨2, 230, 1, 5998014, 6000000, 0, 0, 0⟩]
private def mask_g9_3_7 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (464940, 77592705, 25363830, 15481262775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_7 : checkProfileCanon false 7 9 3 ivs_g9_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_7) (mask := mask_g9_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_7_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_8_0 : statsWU 297 91 44 = (545400, 93010320, 32202690, 18857334600) := groupStats_297_91_44
private theorem hst_g9_3_8_2 : statsWU 292 84 40 = (463095, 77052120, 25260920, 15322871370) := groupStats_292_84_40
private theorem hst_g9_3_8_11 : statsWU 276 79 40 = (389500, 61219560, 20000620, 11506075180) := groupStats_276_79_40
private def ivs_g9_3_8 : List AQInterval := [⟨2, 256, 4, 1032959, 1837547, 59431986238, 58783949243, 0⟩, ⟨2, 257, 4, 1837548, 1960629, 0, 0, 0⟩, ⟨0, 269, 4, 1960630, 2337948, 0, 0, 0⟩, ⟨11, 250, 3, 2337949, 3014146, 28459010550, 28060549590, 0⟩, ⟨11, 251, 3, 3014147, 3128319, 0, 0, 0⟩, ⟨11, 247, 2, 3128320, 6000000, 0, 0, 0⟩]
private def mask_g9_3_8 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (545400, 93010320, 32202690, 18857334600)
  | 2 => (463095, 77052120, 25260920, 15322871370)
  | 11 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_8 : checkProfileCanon false 8 9 3 ivs_g9_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_8) (mask := mask_g9_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_8_2.symm | inr hi => subst hi; exact hst_g9_3_8_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_9_2 : statsWU 291 84 40 = (461250, 76513380, 25158010, 15165559290) := groupStats_291_84_40
private theorem hst_g9_3_9_11 : statsWU 275 79 40 = (387860, 60766920, 19914520, 11381146540) := groupStats_275_79_40
private def ivs_g9_3_9 : List AQInterval := [⟨2, 259, 4, 1164030, 1976825, 28615994947, 27975238535, 0⟩, ⟨2, 260, 4, 1976826, 2052735, 0, 0, 0⟩, ⟨11, 244, 3, 2052736, 2534487, 71274992608, 70860909698, 0⟩, ⟨11, 243, 3, 2534488, 2596311, 21095052788, 20714822068, 0⟩, ⟨11, 254, 3, 2596312, 3279609, 0, 0, 0⟩, ⟨11, 248, 2, 3279610, 6000000, 0, 0, 0⟩]
private def mask_g9_3_9 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g9_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (461250, 76513380, 25158010, 15165559290)
  | 11 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_9 : checkProfileCanon false 9 9 3 ivs_g9_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_9) (mask := mask_g9_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_9_2.symm | inr hi => subst hi; exact hst_g9_3_9_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_10_2 : statsWU 290 84 40 = (459405, 75976485, 25055100, 15009322845) := groupStats_290_84_40
private theorem hst_g9_3_10_11 : statsWU 274 79 40 = (386220, 60315920, 19828420, 11257121540) := groupStats_274_79_40
private def ivs_g9_3_10 : List AQInterval := [⟨2, 262, 4, 1295101, 2103421, 0, 0, 0⟩, ⟨2, 263, 4, 2103422, 2131972, 0, 0, 0⟩, ⟨11, 245, 3, 2131973, 2686424, 39385022573, 38989165933, 0⟩, ⟨11, 246, 3, 2686425, 2791305, 7975052788, 7597426388, 0⟩, ⟨11, 258, 3, 2791306, 3459366, 0, 0, 0⟩, ⟨11, 250, 2, 3459367, 6000000, 0, 0, 0⟩]
private def mask_g9_3_10 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g9_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (459405, 75976485, 25055100, 15009322845)
  | 11 => (386220, 60315920, 19828420, 11257121540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_10 : checkProfileCanon false 10 9 3 ivs_g9_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_10) (mask := mask_g9_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_10_2.symm | inr hi => subst hi; exact hst_g9_3_10_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_11_2 : statsWU 289 84 40 = (457560, 75441435, 24952190, 14854158345) := groupStats_289_84_40
private theorem hst_g9_3_11_11 : statsWU 273 79 40 = (384580, 59866560, 19742320, 11133996900) := groupStats_273_79_40
private def ivs_g9_3_11 : List AQInterval := [⟨2, 267, 4, 1426172, 2203525, 0, 0, 0⟩, ⟨11, 247, 3, 2203526, 2778812, 41579010550, 41177945270, 0⟩, ⟨11, 247, 3, 2778813, 2841666, 8981046731, 8600816011, 0⟩, ⟨2, 270, 3, 2841667, 3525981, 49528445748, 49064062938, 0⟩, ⟨2, 270, 3, 3525982, 3576653, 0, 0, 0⟩, ⟨2, 259, 2, 3576654, 6000000, 0, 0, 0⟩]
private def mask_g9_3_11 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g9_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (457560, 75441435, 24952190, 14854158345)
  | 11 => (384580, 59866560, 19742320, 11133996900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_11 : checkProfileCanon false 11 9 3 ivs_g9_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_11) (mask := mask_g9_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_11_2.symm | inr hi => subst hi; exact hst_g9_3_11_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_12_0 : statsWU 293 91 44 = (536760, 90457200, 31680210, 18102876840) := groupStats_293_91_44
private theorem hst_g9_3_12_11 : statsWU 272 79 40 = (382940, 59418840, 19656220, 11011769340) := groupStats_272_79_40
private def ivs_g9_3_12 : List AQInterval := [⟨0, 267, 4, 1557243, 1852628, 121348503182, 120580411402, 0⟩, ⟨0, 270, 4, 1852629, 2268173, 45454152584, 44715089047, 0⟩, ⟨0, 270, 4, 2268174, 2328806, 0, 0, 0⟩, ⟨11, 247, 3, 2328807, 2805945, 25199028600, 24808380600, 0⟩, ⟨11, 247, 3, 2805946, 2826420, 8981046731, 8600816011, 0⟩, ⟨11, 259, 3, 2826421, 3480837, 0, 0, 0⟩, ⟨11, 249, 2, 3480838, 4606516, 143595326418, 143299410558, 0⟩, ⟨11, 248, 2, 4606517, 5606498, 0, 0, 0⟩, ⟨11, 252, 2, 5606499, 6000000, 0, 0, 0⟩]
private def mask_g9_3_12 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (536760, 90457200, 31680210, 18102876840)
  | 11 => (382940, 59418840, 19656220, 11011769340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_12 : checkProfileCanon false 12 9 3 ivs_g9_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_12) (mask := mask_g9_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_12_0.symm | inr hi => subst hi; exact hst_g9_3_12_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_13_0 : statsWU 292 91 44 = (534600, 89824320, 31549590, 17917443000) := groupStats_292_91_44
private theorem hst_g9_3_13_2 : statsWU 287 84 40 = (453870, 74376870, 24746370, 14547030420) := groupStats_287_84_40
private theorem hst_g9_3_13_11 : statsWU 271 79 40 = (381300, 58972760, 19570120, 10890435580) := groupStats_271_79_40
private def ivs_g9_3_13 : List AQInterval := [⟨0, 271, 4, 1688314, 2091303, 86788503182, 86024699002, 0⟩, ⟨0, 274, 4, 2091304, 2449569, 0, 0, 0⟩, ⟨11, 250, 3, 2449570, 2991036, 12079028600, 11690984920, 0⟩, ⟨11, 250, 3, 2991037, 3004472, 0, 0, 0⟩, ⟨2, 273, 3, 3004473, 3694076, 25912445748, 25450992798, 0⟩, ⟨2, 273, 3, 3694077, 3724641, 0, 0, 0⟩, ⟨0, 268, 2, 3724642, 5057141, 408767081276, 408351635068, 0⟩, ⟨0, 266, 2, 5057142, 6000000, 0, 0, 0⟩]
private def mask_g9_3_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (534600, 89824320, 31549590, 17917443000)
  | 2 => (453870, 74376870, 24746370, 14547030420)
  | 11 => (381300, 58972760, 19570120, 10890435580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_13 : checkProfileCanon false 13 9 3 ivs_g9_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_13) (mask := mask_g9_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_13_2.symm | inr hi => subst hi; exact hst_g9_3_13_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_14_0 : statsWU 291 91 44 = (532440, 89193600, 31418970, 17733272760) := groupStats_291_91_44
private theorem hst_g9_3_14_2 : statsWU 286 84 40 = (452025, 73847355, 24643460, 14395059615) := groupStats_286_84_40
private theorem hst_g9_3_14_11 : statsWU 270 79 40 = (379660, 58528320, 19484020, 10769992340) := groupStats_270_79_40
private def ivs_g9_3_14 : List AQInterval := [⟨0, 277, 4, 1819385, 2478643, 15498922834, 14751764864, 0⟩, ⟨0, 277, 4, 2478644, 2513884, 0, 0, 0⟩, ⟨11, 253, 3, 2513885, 3130631, 15337010550, 14941154307, 0⟩, ⟨11, 253, 3, 3130632, 3165314, 0, 0, 0⟩, ⟨2, 276, 3, 3165315, 3869484, 0, 0, 0⟩, ⟨0, 270, 2, 3869485, 5218209, 388031081276, 387618207628, 0⟩, ⟨0, 268, 2, 5218210, 6000000, 0, 0, 0⟩]
private def mask_g9_3_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532440, 89193600, 31418970, 17733272760)
  | 2 => (452025, 73847355, 24643460, 14395059615)
  | 11 => (379660, 58528320, 19484020, 10769992340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_14 : checkProfileCanon false 14 9 3 ivs_g9_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_14) (mask := mask_g9_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_14_2.symm | inr hi => subst hi; exact hst_g9_3_14_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_15_0 : statsWU 290 91 44 = (530280, 88565040, 31288350, 17550361800) := groupStats_290_91_44
private theorem hst_g9_3_15_2 : statsWU 285 84 40 = (450180, 73319685, 24540550, 14244145995) := groupStats_285_84_40
private theorem hst_g9_3_15_11 : statsWU 269 79 40 = (378020, 58085520, 19397920, 10650436340) := groupStats_269_79_40
private def ivs_g9_3_15 : List AQInterval := [⟨0, 279, 4, 1950456, 2510728, 0, 0, 0⟩, ⟨11, 252, 3, 2510729, 3067712, 14229016556, 13835764633, 0⟩, ⟨11, 254, 3, 3067713, 3206419, 0, 0, 0⟩, ⟨2, 276, 3, 3206420, 3859034, 0, 0, 0⟩, ⟨11, 251, 2, 3859035, 4899064, 93137350389, 92860966929, 0⟩, ⟨11, 252, 2, 4899065, 5612816, 0, 0, 0⟩, ⟨11, 256, 2, 5612817, 6000000, 0, 0, 0⟩]
private def mask_g9_3_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530280, 88565040, 31288350, 17550361800)
  | 2 => (450180, 73319685, 24540550, 14244145995)
  | 11 => (378020, 58085520, 19397920, 10650436340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_15 : checkProfileCanon false 15 9 3 ivs_g9_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_15) (mask := mask_g9_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_15_2.symm | inr hi => subst hi; exact hst_g9_3_15_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_16_0 : statsWU 289 91 44 = (528120, 87938640, 31157730, 17368705800) := groupStats_289_91_44
private theorem hst_g9_3_16_2 : statsWU 284 84 40 = (448335, 72793860, 24437640, 14094285870) := groupStats_284_84_40
private theorem hst_g9_3_16_11 : statsWU 268 79 40 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_40
private def ivs_g9_3_16 : List AQInterval := [⟨0, 277, 4, 2081527, 2458638, 0, 0, 0⟩, ⟨11, 253, 3, 2458639, 2958328, 48120974801, 47704418581, 0⟩, ⟨11, 253, 3, 2958329, 3136802, 0, 0, 0⟩, ⟨2, 275, 3, 3136803, 3798152, 0, 0, 0⟩, ⟨0, 292, 3, 3798153, 4563542, 0, 0, 0⟩, ⟨0, 267, 2, 4563543, 6000000, 0, 0, 0⟩]
private def mask_g9_3_16 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (528120, 87938640, 31157730, 17368705800)
  | 2 => (448335, 72793860, 24437640, 14094285870)
  | 11 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_16 : checkProfileCanon false 16 9 3 ivs_g9_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_16) (mask := mask_g9_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_16_2.symm | inr hi => subst hi; exact hst_g9_3_16_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_17_0 : statsWU 288 91 44 = (525960, 87314400, 31027110, 17188300440) := groupStats_288_91_44
private theorem hst_g9_3_17_11 : statsWU 267 79 40 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_40
private def ivs_g9_3_17 : List AQInterval := [⟨11, 250, 3, 2212598, 2721503, 60822974801, 60403897234, 0⟩, ⟨11, 250, 3, 2721504, 2937176, 0, 0, 0⟩, ⟨11, 259, 3, 2937177, 3416320, 0, 0, 0⟩, ⟨0, 284, 3, 3416321, 4120313, 39390655892, 38852157946, 0⟩, ⟨0, 284, 3, 4120314, 4168139, 0, 0, 0⟩, ⟨11, 256, 2, 4168140, 5228375, 88771338366, 88491048426, 0⟩, ⟨11, 256, 2, 5228376, 5784091, 0, 0, 0⟩, ⟨11, 259, 2, 5784092, 6000000, 0, 0, 0⟩]
private def mask_g9_3_17 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (525960, 87314400, 31027110, 17188300440)
  | 11 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_17 : checkProfileCanon false 17 9 3 ivs_g9_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_17) (mask := mask_g9_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_17_0.symm | inr hi => subst hi; exact hst_g9_3_17_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_18_0 : statsWU 287 91 44 = (523800, 86692320, 30896490, 17009141400) := groupStats_287_91_44
private theorem hst_g9_3_18_2 : statsWU 282 84 40 = (444645, 71747745, 24231820, 13797711345) := groupStats_282_84_40
private theorem hst_g9_3_18_11 : statsWU 266 79 40 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_40
private def ivs_g9_3_18 : List AQInterval := [⟨11, 255, 3, 2343669, 2969966, 49814963018, 49393392688, 0⟩, ⟨11, 254, 3, 2969967, 3161754, 17022573, 0, 0⟩, ⟨2, 273, 3, 3161755, 3665543, 0, 0, 0⟩, ⟨0, 289, 3, 3665544, 4406896, 0, 0, 0⟩, ⟨0, 274, 2, 4406897, 5705790, 256943111535, 256558513815, 0⟩, ⟨0, 274, 2, 5705791, 6000000, 0, 0, 0⟩]
private def mask_g9_3_18 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (523800, 86692320, 30896490, 17009141400)
  | 2 => (444645, 71747745, 24231820, 13797711345)
  | 11 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_18 : checkProfileCanon false 18 9 3 ivs_g9_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_18) (mask := mask_g9_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_18_2.symm | inr hi => subst hi; exact hst_g9_3_18_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_19_0 : statsWU 286 91 44 = (521640, 86072400, 30765870, 16831224360) := groupStats_286_91_44
private theorem hst_g9_3_19_2 : statsWU 281 84 40 = (442800, 71227455, 24128910, 13650989565) := groupStats_281_84_40
private theorem hst_g9_3_19_11 : statsWU 265 79 40 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_40
private def ivs_g9_3_19 : List AQInterval := [⟨11, 255, 3, 2474740, 3145859, 17352998575, 16951988081, 0⟩, ⟨11, 257, 3, 3145860, 3296003, 0, 0, 0⟩, ⟨2, 277, 3, 3296004, 3861111, 0, 0, 0⟩, ⟨0, 293, 3, 3861112, 4577220, 0, 0, 0⟩, ⟨0, 276, 2, 4577221, 5875809, 236207111535, 235825086375, 0⟩, ⟨0, 277, 2, 5875810, 6000000, 0, 0, 0⟩]
private def mask_g9_3_19 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (521640, 86072400, 30765870, 16831224360)
  | 2 => (442800, 71227455, 24128910, 13650989565)
  | 11 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_19 : checkProfileCanon false 19 9 3 ivs_g9_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_19) (mask := mask_g9_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_19_2.symm | inr hi => subst hi; exact hst_g9_3_19_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_20_0 : statsWU 285 91 44 = (519480, 85454640, 30635250, 16654545000) := groupStats_285_91_44
private theorem hst_g9_3_20_11 : statsWU 264 79 40 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_40
private def ivs_g9_3_20 : List AQInterval := [⟨11, 257, 3, 2605811, 3273190, 3161004556, 2765185631, 0⟩, ⟨11, 260, 3, 3273191, 3411881, 0, 0, 0⟩, ⟨0, 282, 3, 3411882, 4021037, 0, 0, 0⟩, ⟨0, 296, 3, 4021038, 4688211, 0, 0, 0⟩, ⟨0, 278, 2, 4688212, 5950928, 245218301395, 244831132703, 0⟩, ⟨0, 277, 2, 5950929, 6000000, 0, 0, 0⟩]
private def mask_g9_3_20 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (519480, 85454640, 30635250, 16654545000)
  | 11 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_20 : checkProfileCanon false 20 9 3 ivs_g9_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_20) (mask := mask_g9_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_20_0.symm | inr hi => subst hi; exact hst_g9_3_20_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_21_0 : statsWU 284 91 44 = (517320, 84839040, 30504630, 16479099000) := groupStats_284_91_44
private theorem hst_g9_3_21_11 : statsWU 263 79 40 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_40
private def ivs_g9_3_21 : List AQInterval := [⟨11, 263, 3, 2736882, 3450274, 9398968900, 8987756300, 0⟩, ⟨11, 263, 3, 3450275, 3504586, 0, 0, 0⟩, ⟨0, 284, 3, 3504587, 4123448, 0, 0, 0⟩, ⟨0, 285, 3, 4123449, 4176264, 0, 0, 0⟩, ⟨0, 299, 3, 4176265, 4780039, 0, 0, 0⟩, ⟨0, 278, 2, 4780040, 5984018, 215471111535, 215091658935, 0⟩, ⟨0, 277, 2, 5984019, 6000000, 0, 0, 0⟩]
private def mask_g9_3_21 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (517320, 84839040, 30504630, 16479099000)
  | 11 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_21 : checkProfileCanon false 21 9 3 ivs_g9_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_21) (mask := mask_g9_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_21_0.symm | inr hi => subst hi; exact hst_g9_3_21_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_22_0 : statsWU 283 91 44 = (515160, 84225600, 30374010, 16304882040) := groupStats_283_91_44
private theorem hst_g9_3_22_11 : statsWU 262 79 40 = (366540, 55031840, 18795220, 9838111540) := groupStats_262_79_40
private def ivs_g9_3_22 : List AQInterval := [⟨11, 265, 3, 2867953, 3534773, 0, 0, 0⟩, ⟨0, 285, 3, 3534774, 4164560, 0, 0, 0⟩, ⟨0, 287, 3, 4164561, 4266512, 0, 0, 0⟩, ⟨0, 300, 3, 4266513, 4797230, 0, 0, 0⟩, ⟨11, 264, 2, 4797231, 5888732, 49411338366, 49138861386, 0⟩, ⟨11, 263, 2, 5888733, 6000000, 0, 0, 0⟩]
private def mask_g9_3_22 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (515160, 84225600, 30374010, 16304882040)
  | 11 => (366540, 55031840, 18795220, 9838111540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_22 : checkProfileCanon false 22 9 3 ivs_g9_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_22) (mask := mask_g9_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_22_0.symm | inr hi => subst hi; exact hst_g9_3_22_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_23_0 : statsWU 282 91 44 = (513000, 83614320, 30243390, 16131889800) := groupStats_282_91_44
private theorem hst_g9_3_23_2 : statsWU 277 84 40 = (435420, 69164745, 23717270, 13074452895) := groupStats_277_84_40
private theorem hst_g9_3_23_11 : statsWU 261 79 40 = (364900, 54602160, 18709120, 9725535380) := groupStats_261_79_40
private def ivs_g9_3_23 : List AQInterval := [⟨2, 276, 3, 2999024, 3488226, 91307586414, 90814464774, 0⟩, ⟨2, 277, 3, 3488227, 3807745, 0, 0, 0⟩, ⟨0, 291, 3, 3807746, 4444038, 0, 0, 0⟩, ⟨0, 302, 3, 4444039, 4832552, 0, 0, 0⟩, ⟨11, 264, 2, 4832553, 5869060, 49411338366, 49138861386, 0⟩, ⟨11, 264, 2, 5869061, 6000000, 0, 0, 0⟩]
private def mask_g9_3_23 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (513000, 83614320, 30243390, 16131889800)
  | 2 => (435420, 69164745, 23717270, 13074452895)
  | 11 => (364900, 54602160, 18709120, 9725535380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_23 : checkProfileCanon false 23 9 3 ivs_g9_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_23) (mask := mask_g9_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_23_2.symm | inr hi => subst hi; exact hst_g9_3_23_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_24_0 : statsWU 281 91 44 = (510840, 83005200, 30112770, 15960117960) := groupStats_281_91_44
private theorem hst_g9_3_24_2 : statsWU 276 84 40 = (433575, 68653680, 23614360, 12932887890) := groupStats_276_84_40
private theorem hst_g9_3_24_11 : statsWU 260 79 40 = (363260, 54174120, 18623020, 9613816940) := groupStats_260_79_40
private def ivs_g9_3_24 : List AQInterval := [⟨2, 280, 3, 3130095, 3668799, 69733179913, 69240153950, 0⟩, ⟨2, 280, 3, 3668800, 3929129, 0, 0, 0⟩, ⟨0, 293, 3, 3929130, 4519250, 0, 0, 0⟩, ⟨11, 257, 2, 4519251, 5214761, 63617350389, 63346826649, 0⟩, ⟨11, 258, 2, 5214762, 5482262, 11865378633, 11616340533, 0⟩, ⟨11, 264, 2, 5482263, 6000000, 22459354410, 22198596870, 0⟩]
private def mask_g9_3_24 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (510840, 83005200, 30112770, 15960117960)
  | 2 => (433575, 68653680, 23614360, 12932887890)
  | 11 => (363260, 54174120, 18623020, 9613816940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_24 : checkProfileCanon false 24 9 3 ivs_g9_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_24) (mask := mask_g9_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_24_2.symm | inr hi => subst hi; exact hst_g9_3_24_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_25_0 : statsWU 280 91 44 = (508680, 82398240, 29982150, 15789562200) := groupStats_280_91_44
private theorem hst_g9_3_25_2 : statsWU 275 84 40 = (431730, 68144460, 23511450, 12792343170) := groupStats_275_84_40
private theorem hst_g9_3_25_11 : statsWU 259 79 40 = (361620, 53747720, 18536920, 9502952940) := groupStats_259_79_40
private def ivs_g9_3_25 : List AQInterval := [⟨2, 282, 3, 3261166, 3957756, 14747606039, 14271773749, 0⟩, ⟨2, 283, 3, 3957757, 4031464, 0, 0, 0⟩, ⟨0, 296, 3, 4031465, 4625398, 0, 0, 0⟩, ⟨11, 259, 2, 4625399, 5428709, 53777350389, 53508779889, 0⟩, ⟨11, 259, 2, 5428710, 5574047, 279382680, 34251060, 0⟩, ⟨11, 264, 2, 5574048, 6000000, 9057362469, 8802464649, 0⟩]
private def mask_g9_3_25 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (508680, 82398240, 29982150, 15789562200)
  | 2 => (431730, 68144460, 23511450, 12792343170)
  | 11 => (361620, 53747720, 18536920, 9502952940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_25 : checkProfileCanon false 25 9 3 ivs_g9_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_25) (mask := mask_g9_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_25_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_25_2.symm | inr hi => subst hi; exact hst_g9_3_25_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_26_0 : statsWU 279 91 44 = (506520, 81793440, 29851530, 15620218200) := groupStats_279_91_44
private theorem hst_g9_3_26_11 : statsWU 258 79 40 = (359980, 53322960, 18450820, 9392940100) := groupStats_258_79_40
private def ivs_g9_3_26 : List AQInterval := [⟨0, 285, 3, 3392237, 4056232, 39758648306, 39217093063, 0⟩, ⟨0, 287, 3, 4056233, 4215926, 0, 0, 0⟩, ⟨0, 299, 3, 4215927, 4702281, 0, 0, 0⟩, ⟨11, 260, 2, 4702282, 5483246, 55587346374, 55316822634, 0⟩, ⟨11, 260, 2, 5483247, 5664212, 0, 0, 0⟩, ⟨11, 264, 2, 5664213, 6000000, 9057362469, 8802464649, 0⟩]
private def mask_g9_3_26 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (506520, 81793440, 29851530, 15620218200)
  | 11 => (359980, 53322960, 18450820, 9392940100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_26 : checkProfileCanon false 26 9 3 ivs_g9_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_26) (mask := mask_g9_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_26_0.symm | inr hi => subst hi; exact hst_g9_3_26_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_27_0 : statsWU 278 91 44 = (504360, 81190800, 29720910, 15452081640) := groupStats_278_91_44
private theorem hst_g9_3_27_11 : statsWU 257 79 40 = (358340, 52899840, 18364720, 9283775140) := groupStats_257_79_40
private def ivs_g9_3_27 : List AQInterval := [⟨0, 288, 3, 3523308, 4235279, 12110648306, 11572523143, 0⟩, ⟨0, 291, 3, 4235280, 4391080, 0, 0, 0⟩, ⟨0, 300, 3, 4391081, 4705250, 0, 0, 0⟩, ⟨11, 260, 2, 4705251, 5465493, 55587346374, 55316822634, 0⟩, ⟨11, 261, 2, 5465494, 5750387, 0, 0, 0⟩, ⟨11, 264, 2, 5750388, 6000000, 0, 0, 0⟩]
private def mask_g9_3_27 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (504360, 81190800, 29720910, 15452081640)
  | 11 => (358340, 52899840, 18364720, 9283775140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_27 : checkProfileCanon false 27 9 3 ivs_g9_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_27) (mask := mask_g9_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_27_0.symm | inr hi => subst hi; exact hst_g9_3_27_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_28_0 : statsWU 277 91 44 = (502200, 80590320, 29590290, 15285148200) := groupStats_277_91_44
private theorem hst_g9_3_28_11 : statsWU 256 79 40 = (356700, 52478360, 18278620, 9175454780) := groupStats_256_79_40
private def ivs_g9_3_28 : List AQInterval := [⟨0, 292, 3, 3654379, 4418723, 0, 0, 0⟩, ⟨0, 294, 3, 4418724, 4500779, 0, 0, 0⟩, ⟨0, 301, 3, 4500780, 4689970, 0, 0, 0⟩, ⟨11, 259, 2, 4689971, 5370802, 53777350389, 53508779889, 0⟩, ⟨11, 260, 2, 5370803, 5621703, 2025378633, 1778293773, 0⟩, ⟨11, 264, 2, 5621704, 6000000, 0, 0, 0⟩]
private def mask_g9_3_28 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (502200, 80590320, 29590290, 15285148200)
  | 11 => (356700, 52478360, 18278620, 9175454780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_28 : checkProfileCanon false 28 9 3 ivs_g9_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_28) (mask := mask_g9_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_28_0.symm | inr hi => subst hi; exact hst_g9_3_28_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_29_0 : statsWU 276 91 44 = (500040, 79992000, 29459670, 15119413560) := groupStats_276_91_44
private theorem hst_g9_3_29_11 : statsWU 255 79 40 = (355060, 52058520, 18192520, 9067975740) := groupStats_255_79_40
private def ivs_g9_3_29 : List AQInterval := [⟨0, 296, 3, 3785450, 4555460, 0, 0, 0⟩, ⟨0, 300, 3, 4555461, 4647766, 0, 0, 0⟩, ⟨11, 258, 2, 4647767, 5066292, 78819338366, 78541023898, 0⟩, ⟨11, 257, 2, 5066293, 5211620, 23455374588, 23202430008, 0⟩, ⟨11, 265, 2, 5211621, 6000000, 0, 0, 0⟩]
private def mask_g9_3_29 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500040, 79992000, 29459670, 15119413560)
  | 11 => (355060, 52058520, 18192520, 9067975740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_29 : checkProfileCanon false 29 9 3 ivs_g9_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_29) (mask := mask_g9_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_29_0.symm | inr hi => subst hi; exact hst_g9_3_29_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_30_0 : statsWU 275 91 44 = (497880, 79395840, 29329050, 14954873400) := groupStats_275_91_44
private theorem hst_g9_3_30_14 : statsWU 244 70 33 = (271320, 37709281, 12318812, 6267383149) := groupStats_244_70_33
private def ivs_g9_3_30 : List AQInterval := [⟨0, 300, 3, 3916521, 4605053, 0, 0, 0⟩, ⟨14, 250, 2, 4605054, 5316534, 24229892064, 24025235388, 0⟩, ⟨14, 251, 2, 5316535, 5476568, 0, 0, 0⟩, ⟨14, 258, 2, 5476569, 6000000, 0, 0, 0⟩]
private def mask_g9_3_30 (i : Nat) : Bool := (i == 0) || ((i == 14))
private def pSt_g9_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497880, 79395840, 29329050, 14954873400)
  | 14 => (271320, 37709281, 12318812, 6267383149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_30 : checkProfileCanon false 30 9 3 ivs_g9_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_30) (mask := mask_g9_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_14.symm)
    (by intro i hi; unfold mask_g9_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_30_0.symm | inr hi => subst hi; exact hst_g9_3_30_14.symm)
    (by decide +kernel)

private theorem hst_g9_3_31_8 : statsWU 186 71 33 = (200889, 22100663, 9159073, 2837892161) := groupStats_186_71_33
private theorem hst_g9_3_31_11 : statsWU 253 79 40 = (351780, 51223760, 18020320, 8855528500) := groupStats_253_79_40
private def ivs_g9_3_31 : List AQInterval := [⟨8, 209, 2, 4047592, 4781999, 25545187980, 25378446789, 0⟩, ⟨8, 209, 2, 4782000, 5034590, 0, 0, 0⟩, ⟨11, 265, 2, 5034591, 5894200, 37711342366, 37442775836, 0⟩, ⟨11, 264, 2, 5894201, 5968823, 0, 0, 0⟩, ⟨11, 265, 2, 5968824, 6000000, 0, 0, 0⟩]
private def mask_g9_3_31 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g9_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (200889, 22100663, 9159073, 2837892161)
  | 11 => (351780, 51223760, 18020320, 8855528500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_31 : checkProfileCanon false 31 9 3 ivs_g9_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_31) (mask := mask_g9_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_8.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_31_8.symm | inr hi => subst hi; exact hst_g9_3_31_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_32_8 : statsWU 185 71 33 = (199563, 21854027, 9096666, 2792017865) := groupStats_185_71_33
private theorem hst_g9_3_32_11 : statsWU 252 79 40 = (350140, 50808840, 17934220, 8750553740) := groupStats_252_79_40
private def ivs_g9_3_32 : List AQInterval := [⟨8, 211, 2, 4178663, 5112351, 0, 0, 0⟩, ⟨8, 212, 2, 5112352, 5168918, 0, 0, 0⟩, ⟨11, 266, 2, 5168919, 6000000, 26059346374, 25794683942, 0⟩]
private def mask_g9_3_32 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g9_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (199563, 21854027, 9096666, 2792017865)
  | 11 => (350140, 50808840, 17934220, 8750553740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_32 : checkProfileCanon false 32 9 3 ivs_g9_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_32) (mask := mask_g9_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_8.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_32_8.symm | inr hi => subst hi; exact hst_g9_3_32_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_33_8 : statsWU 184 71 33 = (198237, 21608717, 9034259, 2746635515) := groupStats_184_71_33
private theorem hst_g9_3_33_11 : statsWU 251 79 40 = (348500, 50395560, 17848120, 8646407180) := groupStats_251_79_40
private def ivs_g9_3_33 : List AQInterval := [⟨8, 214, 2, 4309734, 5196026, 0, 0, 0⟩, ⟨11, 266, 2, 5196027, 6000000, 26047346374, 25782686324, 0⟩]
private def mask_g9_3_33 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g9_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (198237, 21608717, 9034259, 2746635515)
  | 11 => (348500, 50395560, 17848120, 8646407180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_33 : checkProfileCanon false 33 9 3 ivs_g9_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_33) (mask := mask_g9_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_8.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_33_8.symm | inr hi => subst hi; exact hst_g9_3_33_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_34_7 : statsWU 189 74 35 = (220320, 24722520, 10471350, 3230361240) := groupStats_189_74_35
private theorem hst_g9_3_34_11 : statsWU 250 79 40 = (346860, 49983920, 17762020, 8543085540) := groupStats_250_79_40
private def ivs_g9_3_34 : List AQInterval := [⟨7, 220, 2, 4440805, 5499436, 0, 0, 0⟩, ⟨11, 265, 2, 5499437, 6000000, 0, 0, 0⟩]
private def mask_g9_3_34 (i : Nat) : Bool := (i == 7) || ((i == 11))
private def pSt_g9_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (220320, 24722520, 10471350, 3230361240)
  | 11 => (346860, 49983920, 17762020, 8543085540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_34 : checkProfileCanon false 34 9 3 ivs_g9_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_34) (mask := mask_g9_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_7.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_34_7.symm | inr hi => subst hi; exact hst_g9_3_34_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_35_7 : statsWU 188 74 35 = (218880, 24450360, 10400640, 3178923000) := groupStats_188_74_35
private theorem hst_g9_3_35_11 : statsWU 249 79 40 = (345220, 49573920, 17675920, 8440585540) := groupStats_249_79_40
private def ivs_g9_3_35 : List AQInterval := [⟨7, 223, 2, 4571876, 5558222, 0, 0, 0⟩, ⟨11, 266, 2, 5558223, 6000000, 12611354410, 12352551698, 0⟩]
private def mask_g9_3_35 (i : Nat) : Bool := (i == 7) || ((i == 11))
private def pSt_g9_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (218880, 24450360, 10400640, 3178923000)
  | 11 => (345220, 49573920, 17675920, 8440585540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_35 : checkProfileCanon false 35 9 3 ivs_g9_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_35) (mask := mask_g9_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_7.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_35_7.symm | inr hi => subst hi; exact hst_g9_3_35_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_36_16 : statsWU 231 75 35 = (287082, 38357796, 13912320, 6065565666) := groupStats_231_75_35
private def ivs_g9_3_36 : List AQInterval := [⟨16, 247, 2, 4702947, 5310020, 59644241149, 59414977619, 0⟩, ⟨16, 248, 2, 5310021, 5646206, 0, 0, 0⟩, ⟨16, 253, 2, 5646207, 6000000, 0, 0, 0⟩]
private def mask_g9_3_36 (i : Nat) : Bool := (i == 16)
private def pSt_g9_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (287082, 38357796, 13912320, 6065565666)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_36 : checkProfileCanon false 36 9 3 ivs_g9_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_36) (mask := mask_g9_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_16.symm)
    (by intro i hi; unfold mask_g9_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_36_16.symm)
    (by decide +kernel)

private theorem hst_g9_3_37_16 : statsWU 230 75 35 = (285606, 38016840, 13838910, 5986804830) := groupStats_230_75_35
private def ivs_g9_3_37 : List AQInterval := [⟨16, 251, 2, 4834018, 5482394, 68361026766, 68124971757, 0⟩, ⟨16, 251, 2, 5482395, 5871490, 0, 0, 0⟩, ⟨16, 253, 2, 5871491, 6000000, 0, 0, 0⟩]
private def mask_g9_3_37 (i : Nat) : Bool := (i == 16)
private def pSt_g9_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (285606, 38016840, 13838910, 5986804830)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_37 : checkProfileCanon false 37 9 3 ivs_g9_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_37) (mask := mask_g9_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_16.symm)
    (by intro i hi; unfold mask_g9_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_37_16.symm)
    (by decide +kernel)

private theorem hst_g9_3_38_21 : statsWU 236 82 39 = (344960, 47517800, 18262400, 7700420200) := groupStats_236_82_39
private def ivs_g9_3_38 : List AQInterval := [⟨21, 258, 2, 4965089, 5559701, 64949321699, 64667143627, 0⟩, ⟨21, 259, 2, 5559702, 5985429, 0, 0, 0⟩, ⟨21, 260, 2, 5985430, 6000000, 0, 0, 0⟩]
private def mask_g9_3_38 (i : Nat) : Bool := (i == 21)
private def pSt_g9_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (344960, 47517800, 18262400, 7700420200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_38 : checkProfileCanon false 38 9 3 ivs_g9_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_38) (mask := mask_g9_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_21.symm)
    (by intro i hi; unfold mask_g9_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_38_21.symm)
    (by decide +kernel)

private theorem hst_g9_3_39_11 : statsWU 245 79 40 = (338660, 47950320, 17331520, 8038736340) := groupStats_245_79_40
private def ivs_g9_3_39 : List AQInterval := [⟨11, 263, 2, 5096160, 5486790, 46843342366, 46572963134, 0⟩, ⟨11, 264, 2, 5486791, 5787573, 0, 0, 0⟩, ⟨11, 267, 2, 5787574, 6000000, 953358437, 698468557, 0⟩]
private def mask_g9_3_39 (i : Nat) : Bool := (i == 11)
private def pSt_g9_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (338660, 47950320, 17331520, 8038736340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_39 : checkProfileCanon false 39 9 3 ivs_g9_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_39) (mask := mask_g9_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_39_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_40_11 : statsWU 244 79 40 = (337020, 47548520, 17245420, 7940295340) := groupStats_244_79_40
private def ivs_g9_3_40 : List AQInterval := [⟨11, 267, 2, 5227231, 5838946, 40307334374, 40035079714, 0⟩, ⟨11, 267, 2, 5838947, 6000000, 923358437, 668474512, 0⟩]
private def mask_g9_3_40 (i : Nat) : Bool := (i == 11)
private def pSt_g9_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337020, 47548520, 17245420, 7940295340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_40 : checkProfileCanon false 40 9 3 ivs_g9_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_40) (mask := mask_g9_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_40_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_41_11 : statsWU 243 79 40 = (335380, 47148360, 17159320, 7842656300) := groupStats_243_79_40
private def ivs_g9_3_41 : List AQInterval := [⟨11, 268, 2, 5358302, 6000000, 15787346374, 15524722934, 0⟩]
private def mask_g9_3_41 (i : Nat) : Bool := (i == 11)
private def pSt_g9_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335380, 47148360, 17159320, 7842656300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_41 : checkProfileCanon false 41 9 3 ivs_g9_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_41) (mask := mask_g9_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_41_11.symm)
    (by decide +kernel)

theorem groupLo_9_3_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 9 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g9_3_6, hpr_g9_3_6⟩
  | 7 => exact ⟨ivs_g9_3_7, hpr_g9_3_7⟩
  | 8 => exact ⟨ivs_g9_3_8, hpr_g9_3_8⟩
  | 9 => exact ⟨ivs_g9_3_9, hpr_g9_3_9⟩
  | 10 => exact ⟨ivs_g9_3_10, hpr_g9_3_10⟩
  | 11 => exact ⟨ivs_g9_3_11, hpr_g9_3_11⟩
  | 12 => exact ⟨ivs_g9_3_12, hpr_g9_3_12⟩
  | 13 => exact ⟨ivs_g9_3_13, hpr_g9_3_13⟩
  | 14 => exact ⟨ivs_g9_3_14, hpr_g9_3_14⟩
  | 15 => exact ⟨ivs_g9_3_15, hpr_g9_3_15⟩
  | 16 => exact ⟨ivs_g9_3_16, hpr_g9_3_16⟩
  | 17 => exact ⟨ivs_g9_3_17, hpr_g9_3_17⟩
  | 18 => exact ⟨ivs_g9_3_18, hpr_g9_3_18⟩
  | 19 => exact ⟨ivs_g9_3_19, hpr_g9_3_19⟩
  | 20 => exact ⟨ivs_g9_3_20, hpr_g9_3_20⟩
  | 21 => exact ⟨ivs_g9_3_21, hpr_g9_3_21⟩
  | 22 => exact ⟨ivs_g9_3_22, hpr_g9_3_22⟩
  | 23 => exact ⟨ivs_g9_3_23, hpr_g9_3_23⟩
  | 24 => exact ⟨ivs_g9_3_24, hpr_g9_3_24⟩
  | 25 => exact ⟨ivs_g9_3_25, hpr_g9_3_25⟩
  | 26 => exact ⟨ivs_g9_3_26, hpr_g9_3_26⟩
  | 27 => exact ⟨ivs_g9_3_27, hpr_g9_3_27⟩
  | 28 => exact ⟨ivs_g9_3_28, hpr_g9_3_28⟩
  | 29 => exact ⟨ivs_g9_3_29, hpr_g9_3_29⟩
  | 30 => exact ⟨ivs_g9_3_30, hpr_g9_3_30⟩
  | 31 => exact ⟨ivs_g9_3_31, hpr_g9_3_31⟩
  | 32 => exact ⟨ivs_g9_3_32, hpr_g9_3_32⟩
  | 33 => exact ⟨ivs_g9_3_33, hpr_g9_3_33⟩
  | 34 => exact ⟨ivs_g9_3_34, hpr_g9_3_34⟩
  | 35 => exact ⟨ivs_g9_3_35, hpr_g9_3_35⟩
  | 36 => exact ⟨ivs_g9_3_36, hpr_g9_3_36⟩
  | 37 => exact ⟨ivs_g9_3_37, hpr_g9_3_37⟩
  | 38 => exact ⟨ivs_g9_3_38, hpr_g9_3_38⟩
  | 39 => exact ⟨ivs_g9_3_39, hpr_g9_3_39⟩
  | 40 => exact ⟨ivs_g9_3_40, hpr_g9_3_40⟩
  | 41 => exact ⟨ivs_g9_3_41, hpr_g9_3_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
