import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup46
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

private abbrev pB_g7_3_0 := baseRank_64_29
private abbrev pT_g7_3_0 := tailRank_64_29
private theorem hpT_g7_3_0 : buildWUTables 64 29 = (pB_g7_3_0, pT_g7_3_0) := rank_eq_64_29
private abbrev pB_g7_3_5 := baseRank_81_40
private abbrev pT_g7_3_5 := tailRank_81_40
private theorem hpT_g7_3_5 : buildWUTables 81 40 = (pB_g7_3_5, pT_g7_3_5) := rank_eq_81_40
private abbrev pB_g7_3_14 := baseRank_72_33
private abbrev pT_g7_3_14 := tailRank_72_33
private theorem hpT_g7_3_14 : buildWUTables 72 33 = (pB_g7_3_14, pT_g7_3_14) := rank_eq_72_33
private abbrev pB_g7_3_17 := baseRank_62_28
private abbrev pT_g7_3_17 := tailRank_62_28
private theorem hpT_g7_3_17 : buildWUTables 62 28 = (pB_g7_3_17, pT_g7_3_17) := rank_eq_62_28
private abbrev pB_g7_3_19 := baseRank_77_35
private abbrev pT_g7_3_19 := tailRank_77_35
private theorem hpT_g7_3_19 : buildWUTables 77 35 = (pB_g7_3_19, pT_g7_3_19) := rank_eq_77_35
private abbrev pB_g7_3_25 := baseRank_81_37
private abbrev pT_g7_3_25 := tailRank_81_37
private theorem hpT_g7_3_25 : buildWUTables 81 37 = (pB_g7_3_25, pT_g7_3_25) := rank_eq_81_37
private abbrev pB_g7_3_36 := baseRank_93_44
private abbrev pT_g7_3_36 := tailRank_93_44
private theorem hpT_g7_3_36 : buildWUTables 93 44 = (pB_g7_3_36, pT_g7_3_36) := rank_eq_93_44
private abbrev pB_g7_3_49 := baseRank_111_51
private abbrev pT_g7_3_49 := tailRank_111_51
private theorem hpT_g7_3_49 : buildWUTables 111 51 = (pB_g7_3_49, pT_g7_3_49) := rank_eq_111_51
private abbrev pB_g7_3_51 := baseRank_86_40
private abbrev pT_g7_3_51 := tailRank_86_40
private theorem hpT_g7_3_51 : buildWUTables 86 40 = (pB_g7_3_51, pT_g7_3_51) := rank_eq_86_40
private abbrev pB_g7_3_55 := baseRank_64_28
private abbrev pT_g7_3_55 := tailRank_64_28
private theorem hpT_g7_3_55 : buildWUTables 64 28 = (pB_g7_3_55, pT_g7_3_55) := rank_eq_64_28
private abbrev pB_g7_3_56 := baseRank_51_22
private abbrev pT_g7_3_56 := tailRank_51_22
private theorem hpT_g7_3_56 : buildWUTables 51 22 = (pB_g7_3_56, pT_g7_3_56) := rank_eq_51_22
private abbrev pB_g7_3_58 := baseRank_84_39
private abbrev pT_g7_3_58 := tailRank_84_39
private theorem hpT_g7_3_58 : buildWUTables 84 39 = (pB_g7_3_58, pT_g7_3_58) := rank_eq_84_39
private abbrev pB_g7_3_79 := baseRank_84_38
private abbrev pT_g7_3_79 := tailRank_84_38
private theorem hpT_g7_3_79 : buildWUTables 84 38 = (pB_g7_3_79, pT_g7_3_79) := rank_eq_84_38
private def pTbl_g7_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g7_3_0, pT_g7_3_0)
  | 5 => (pB_g7_3_5, pT_g7_3_5)
  | 14 => (pB_g7_3_14, pT_g7_3_14)
  | 17 => (pB_g7_3_17, pT_g7_3_17)
  | 19 => (pB_g7_3_19, pT_g7_3_19)
  | 25 => (pB_g7_3_25, pT_g7_3_25)
  | 36 => (pB_g7_3_36, pT_g7_3_36)
  | 49 => (pB_g7_3_49, pT_g7_3_49)
  | 51 => (pB_g7_3_51, pT_g7_3_51)
  | 55 => (pB_g7_3_55, pT_g7_3_55)
  | 56 => (pB_g7_3_56, pT_g7_3_56)
  | 58 => (pB_g7_3_58, pT_g7_3_58)
  | 79 => (pB_g7_3_79, pT_g7_3_79)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g7_3_4_14 : statsWU 270 72 33 = (319600, 48742740, 14928805, 8941235340) := groupStats_270_72_33
private def ivs_g7_3_4 : List AQInterval := [⟨14, 231, 5, 510561, 1952884, 0, 0, 0⟩, ⟨14, 207, 2, 1952885, 6950000, 0, 0, 0⟩]
private def mask_g7_3_4 (i : Nat) : Bool := (i == 14)
private def pSt_g7_3_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (319600, 48742740, 14928805, 8941235340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_4 : checkProfileCanon true 4 7 3 ivs_g7_3_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_4) (mask := mask_g7_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_14.symm)
    (by intro i hi; unfold mask_g7_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_4_14.symm)
    (by decide +kernel)

private theorem hst_g7_3_5_14 : statsWU 269 72 33 = (318240, 48375540, 14863950, 8842091340) := groupStats_269_72_33
private def ivs_g7_3_5 : List AQInterval := [⟨14, 223, 5, 641632, 1374476, 0, 0, 0⟩, ⟨14, 233, 4, 1374477, 3226718, 12758603577, 11840091563, 0⟩, ⟨14, 268, 3, 3226719, 6950000, 0, 0, 0⟩]
private def mask_g7_3_5 (i : Nat) : Bool := (i == 14)
private def pSt_g7_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (318240, 48375540, 14863950, 8842091340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_5 : checkProfileCanon true 5 7 3 ivs_g7_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_5) (mask := mask_g7_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_14.symm)
    (by intro i hi; unfold mask_g7_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_5_14.symm)
    (by decide +kernel)

private theorem hst_g7_3_6_14 : statsWU 268 72 33 = (316880, 48009700, 14799095, 8743680380) := groupStats_268_72_33
private def ivs_g7_3_6 : List AQInterval := [⟨14, 226, 5, 772703, 1093928, 0, 0, 0⟩, ⟨14, 225, 4, 1093929, 2656171, 59099207069, 57591260816, 0⟩, ⟨14, 209, 2, 2656172, 6950000, 0, 0, 0⟩]
private def mask_g7_3_6 (i : Nat) : Bool := (i == 14)
private def pSt_g7_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (316880, 48009700, 14799095, 8743680380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_6 : checkProfileCanon true 6 7 3 ivs_g7_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_6) (mask := mask_g7_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_14.symm)
    (by intro i hi; unfold mask_g7_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_6_14.symm)
    (by decide +kernel)

private theorem hst_g7_3_7_5 : statsWU 277 81 40 = (408975, 64677746, 21522417, 12209407630) := groupStats_277_81_40
private def ivs_g7_3_7 : List AQInterval := [⟨5, 243, 5, 903774, 1917449, 18732762818, 17132813405, 0⟩, ⟨5, 234, 3, 1917450, 3503406, 150729244571, 149702179110, 0⟩, ⟨5, 286, 3, 3503407, 6950000, 0, 0, 0⟩]
private def mask_g7_3_7 (i : Nat) : Bool := (i == 5)
private def pSt_g7_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (408975, 64677746, 21522417, 12209407630)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_7 : checkProfileCanon true 7 7 3 ivs_g7_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_7) (mask := mask_g7_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_5.symm)
    (by intro i hi; unfold mask_g7_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_7_5.symm)
    (by decide +kernel)

private theorem hst_g7_3_8_51 : statsWU 292 86 40 = (481750, 80380951, 26855902, 15998638085) := groupStats_292_86_40
private def ivs_g7_3_8 : List AQInterval := [⟨51, 255, 5, 1034845, 1907139, 61632819891, 59843161640, 0⟩, ⟨51, 261, 4, 1907140, 3122668, 54775443267, 53161118063, 0⟩, ⟨51, 237, 2, 3122669, 6950000, 0, 0, 0⟩]
private def mask_g7_3_8 (i : Nat) : Bool := (i == 51)
private def pSt_g7_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (481750, 80380951, 26855902, 15998638085)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_8 : checkProfileCanon true 8 7 3 ivs_g7_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_8) (mask := mask_g7_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_51.symm)
    (by intro i hi; unfold mask_g7_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_8_51.symm)
    (by decide +kernel)

private theorem hst_g7_3_9_14 : statsWU 265 72 33 = (312800, 46920340, 14604530, 8452818540) := groupStats_265_72_33
private def ivs_g7_3_9 : List AQInterval := [⟨14, 230, 4, 1165916, 2554933, 62680975275, 60507003926, 0⟩, ⟨14, 213, 2, 2554934, 6950000, 0, 0, 0⟩]
private def mask_g7_3_9 (i : Nat) : Bool := (i == 14)
private def pSt_g7_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (312800, 46920340, 14604530, 8452818540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_9 : checkProfileCanon true 9 7 3 ivs_g7_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_9) (mask := mask_g7_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_14.symm)
    (by intro i hi; unfold mask_g7_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_9_14.symm)
    (by decide +kernel)

private theorem hst_g7_3_10_14 : statsWU 264 72 33 = (311440, 46559940, 14539675, 8357312540) := groupStats_264_72_33
private def ivs_g7_3_10 : List AQInterval := [⟨14, 234, 4, 1296987, 2826319, 37397342477, 36029129480, 0⟩, ⟨14, 214, 2, 2826320, 6950000, 0, 0, 0⟩]
private def mask_g7_3_10 (i : Nat) : Bool := (i == 14)
private def pSt_g7_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (311440, 46559940, 14539675, 8357312540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_10 : checkProfileCanon true 10 7 3 ivs_g7_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_10) (mask := mask_g7_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_14.symm)
    (by intro i hi; unfold mask_g7_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_10_14.symm)
    (by decide +kernel)

private theorem hst_g7_3_11_14 : statsWU 263 72 33 = (310080, 46200900, 14474820, 8262525980) := groupStats_263_72_33
private def ivs_g7_3_11 : List AQInterval := [⟨14, 238, 4, 1428058, 2990447, 22396439747, 21418315474, 0⟩, ⟨14, 215, 2, 2990448, 6950000, 0, 0, 0⟩]
private def mask_g7_3_11 (i : Nat) : Bool := (i == 14)
private def pSt_g7_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (310080, 46200900, 14474820, 8262525980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_11 : checkProfileCanon true 11 7 3 ivs_g7_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_11) (mask := mask_g7_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_14.symm)
    (by intro i hi; unfold mask_g7_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_11_14.symm)
    (by decide +kernel)

private theorem hst_g7_3_12_14 : statsWU 262 72 33 = (308720, 45843220, 14409965, 8168456140) := groupStats_262_72_33
private def ivs_g7_3_12 : List AQInterval := [⟨14, 242, 4, 1559129, 3113957, 11230912350, 10486023117, 0⟩, ⟨14, 216, 2, 3113958, 6950000, 0, 0, 0⟩]
private def mask_g7_3_12 (i : Nat) : Bool := (i == 14)
private def pSt_g7_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (308720, 45843220, 14409965, 8168456140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_12 : checkProfileCanon true 12 7 3 ivs_g7_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_12) (mask := mask_g7_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_14.symm)
    (by intro i hi; unfold mask_g7_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_12_14.symm)
    (by decide +kernel)

private theorem hst_g7_3_13_14 : statsWU 261 72 33 = (307360, 45486900, 14345110, 8075100300) := groupStats_261_72_33
private def ivs_g7_3_13 : List AQInterval := [⟨14, 245, 4, 1690200, 3183300, 0, 0, 0⟩, ⟨14, 217, 2, 3183301, 6950000, 0, 0, 0⟩]
private def mask_g7_3_13 (i : Nat) : Bool := (i == 14)
private def pSt_g7_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (307360, 45486900, 14345110, 8075100300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_13 : checkProfileCanon true 13 7 3 ivs_g7_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_13) (mask := mask_g7_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_14.symm)
    (by intro i hi; unfold mask_g7_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_13_14.symm)
    (by decide +kernel)

private theorem hst_g7_3_14_5 : statsWU 270 81 40 = (396921, 61374950, 20873510, 11304393310) := groupStats_270_81_40
private theorem hst_g7_3_14_14 : statsWU 260 72 33 = (306000, 45131940, 14280255, 7982455740) := groupStats_260_72_33
private theorem hst_g7_3_14_17 : statsWU 225 62 28 = (197925, 25247110, 7940345, 3864636860) := groupStats_225_62_28
private def ivs_g7_3_14 : List AQInterval := [⟨14, 243, 4, 1821271, 2187465, 0, 0, 0⟩, ⟨17, 209, 3, 2187466, 4106645, 4585244828, 4161788205, 0⟩, ⟨5, 235, 2, 4106646, 6950000, 0, 0, 0⟩]
private def mask_g7_3_14 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 17)))
private def pSt_g7_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (396921, 61374950, 20873510, 11304393310)
  | 14 => (306000, 45131940, 14280255, 7982455740)
  | 17 => (197925, 25247110, 7940345, 3864636860)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_14 : checkProfileCanon true 14 7 3 ivs_g7_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_14) (mask := mask_g7_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_14.symm | inr hi => subst hi; exact hpT_g7_3_17.symm)
    (by intro i hi; unfold mask_g7_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_14_14.symm | inr hi => subst hi; exact hst_g7_3_14_17.symm)
    (by decide +kernel)

private theorem hst_g7_3_15_5 : statsWU 269 81 40 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_40
private theorem hst_g7_3_15_19 : statsWU 252 77 35 = (332046, 48026958, 16522464, 8263053204) := groupStats_252_77_35
private theorem hst_g7_3_15_56 : statsWU 165 51 22 = (96945, 9192985, 3172068, 1036956725) := groupStats_165_51_22
private def ivs_g7_3_15 : List AQInterval := [⟨19, 242, 4, 1952342, 3257029, 2986131649, 2167635881, 0⟩, ⟨56, 145, 1, 3257030, 6032412, 59013893914, 58927286323, 0⟩, ⟨5, 301, 3, 6032413, 6950000, 0, 0, 0⟩]
private def mask_g7_3_15 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 56)))
private def pSt_g7_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (395199, 60910010, 20780809, 11178859510)
  | 19 => (332046, 48026958, 16522464, 8263053204)
  | 56 => (96945, 9192985, 3172068, 1036956725)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_15 : checkProfileCanon true 15 7 3 ivs_g7_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_15) (mask := mask_g7_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_19.symm | inr hi => subst hi; exact hpT_g7_3_56.symm)
    (by intro i hi; unfold mask_g7_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_15_19.symm | inr hi => subst hi; exact hst_g7_3_15_56.symm)
    (by decide +kernel)

private theorem hst_g7_3_16_5 : statsWU 268 81 40 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_40
private def ivs_g7_3_16 : List AQInterval := [⟨5, 256, 4, 2083413, 2838368, 37182571641, 35347664045, 0⟩, ⟨5, 251, 3, 2838369, 4342018, 73825096882, 72395368038, 0⟩, ⟨5, 238, 2, 4342019, 6950000, 0, 0, 0⟩]
private def mask_g7_3_16 (i : Nat) : Bool := (i == 5)
private def pSt_g7_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_16 : checkProfileCanon true 16 7 3 ivs_g7_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_16) (mask := mask_g7_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_5.symm)
    (by intro i hi; unfold mask_g7_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_16_5.symm)
    (by decide +kernel)

private theorem hst_g7_3_17_5 : statsWU 267 81 40 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_40
private def ivs_g7_3_17 : List AQInterval := [⟨5, 261, 4, 2214484, 3117840, 12020464287, 11037732005, 0⟩, ⟨5, 258, 3, 3117841, 4819612, 36587273050, 35804423549, 0⟩, ⟨5, 239, 2, 4819613, 6950000, 0, 0, 0⟩]
private def mask_g7_3_17 (i : Nat) : Bool := (i == 5)
private def pSt_g7_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_17 : checkProfileCanon true 17 7 3 ivs_g7_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_17) (mask := mask_g7_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_5.symm)
    (by intro i hi; unfold mask_g7_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_17_5.symm)
    (by decide +kernel)

private theorem hst_g7_3_18_5 : statsWU 266 81 40 = (390033, 59525522, 20502706, 10807813282) := groupStats_266_81_40
private theorem hst_g7_3_18_36 : statsWU 287 93 44 = (543375, 90183750, 32707155, 17710695750) := groupStats_287_93_44
private def ivs_g7_3_18 : List AQInterval := [⟨5, 263, 4, 2345555, 2708796, 0, 0, 0⟩, ⟨36, 284, 4, 2708797, 3746550, 29355891168, 27566612791, 0⟩, ⟨5, 209, 1, 3746551, 6950000, 322257372568, 322051433699, 0⟩]
private def mask_g7_3_18 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g7_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (390033, 59525522, 20502706, 10807813282)
  | 36 => (543375, 90183750, 32707155, 17710695750)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_18 : checkProfileCanon true 18 7 3 ivs_g7_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_18) (mask := mask_g7_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => subst hi; exact hpT_g7_3_36.symm)
    (by intro i hi; unfold mask_g7_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_18_5.symm | inr hi => subst hi; exact hst_g7_3_18_36.symm)
    (by decide +kernel)

private theorem hst_g7_3_19_5 : statsWU 265 81 40 = (388311, 59067470, 20410005, 10685971450) := groupStats_265_81_40
private theorem hst_g7_3_19_51 : statsWU 281 86 40 = (460553, 74297412, 25646771, 14252450422) := groupStats_281_86_40
private def ivs_g7_3_19 : List AQInterval := [⟨5, 266, 4, 2476626, 2515027, 0, 0, 0⟩, ⟨51, 276, 4, 2515028, 3348157, 17351149213, 16214571496, 0⟩, ⟨5, 263, 3, 3348158, 5063714, 20989711331, 20190010883, 0⟩, ⟨5, 242, 2, 5063715, 6950000, 0, 0, 0⟩]
private def mask_g7_3_19 (i : Nat) : Bool := (i == 5) || ((i == 51))
private def pSt_g7_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (388311, 59067470, 20410005, 10685971450)
  | 51 => (460553, 74297412, 25646771, 14252450422)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_19 : checkProfileCanon true 19 7 3 ivs_g7_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_19) (mask := mask_g7_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => subst hi; exact hpT_g7_3_51.symm)
    (by intro i hi; unfold mask_g7_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_19_5.symm | inr hi => subst hi; exact hst_g7_3_19_51.symm)
    (by decide +kernel)

private theorem hst_g7_3_20_51 : statsWU 280 86 40 = (458626, 73755925, 25536850, 14100292575) := groupStats_280_86_40
private def ivs_g7_3_20 : List AQInterval := [⟨51, 281, 4, 2607697, 3452302, 12785414404, 11605782040, 0⟩, ⟨51, 275, 3, 3452303, 5038978, 59793089447, 58523806476, 0⟩, ⟨51, 253, 2, 5038979, 6950000, 0, 0, 0⟩]
private def mask_g7_3_20 (i : Nat) : Bool := (i == 51)
private def pSt_g7_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (458626, 73755925, 25536850, 14100292575)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_20 : checkProfileCanon true 20 7 3 ivs_g7_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_20) (mask := mask_g7_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_51.symm)
    (by intro i hi; unfold mask_g7_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_20_51.symm)
    (by decide +kernel)

private theorem hst_g7_3_21_51 : statsWU 279 86 40 = (456699, 73216365, 25426929, 13949215775) := groupStats_279_86_40
private def ivs_g7_3_21 : List AQInterval := [⟨51, 283, 4, 2738768, 3184222, 0, 0, 0⟩, ⟨51, 262, 3, 3184223, 4110291, 94007975429, 92689156410, 0⟩, ⟨51, 258, 2, 4110292, 6660216, 178808583590, 178148415568, 0⟩, ⟨51, 314, 3, 6660217, 6950000, 0, 0, 0⟩]
private def mask_g7_3_21 (i : Nat) : Bool := (i == 51)
private def pSt_g7_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (456699, 73216365, 25426929, 13949215775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_21 : checkProfileCanon true 21 7 3 ivs_g7_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_21) (mask := mask_g7_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_51.symm)
    (by intro i hi; unfold mask_g7_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_21_51.symm)
    (by decide +kernel)

private theorem hst_g7_3_22_36 : statsWU 283 93 44 = (534375, 87614250, 32151375, 16977092250) := groupStats_283_93_44
private def ivs_g7_3_22 : List AQInterval := [⟨36, 292, 4, 2869839, 3844070, 20482910336, 19136544955, 0⟩, ⟨36, 287, 3, 3844071, 5624497, 45661887399, 44579845269, 0⟩, ⟨36, 313, 3, 5624498, 6950000, 0, 0, 0⟩]
private def mask_g7_3_22 (i : Nat) : Bool := (i == 36)
private def pSt_g7_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (534375, 87614250, 32151375, 16977092250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_22 : checkProfileCanon true 22 7 3 ivs_g7_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_22) (mask := mask_g7_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_36.symm)
    (by intro i hi; unfold mask_g7_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_22_36.symm)
    (by decide +kernel)

private theorem hst_g7_3_23_36 : statsWU 282 93 44 = (532125, 86977500, 32012430, 16796892000) := groupStats_282_93_44
private def ivs_g7_3_23 : List AQInterval := [⟨36, 296, 4, 3000910, 3977518, 0, 0, 0⟩, ⟨36, 290, 3, 3977519, 5785654, 31777685881, 30707607299, 0⟩, ⟨36, 314, 3, 5785655, 6950000, 0, 0, 0⟩]
private def mask_g7_3_23 (i : Nat) : Bool := (i == 36)
private def pSt_g7_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (532125, 86977500, 32012430, 16796892000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_23 : checkProfileCanon true 23 7 3 ivs_g7_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_23) (mask := mask_g7_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_36.symm)
    (by intro i hi; unfold mask_g7_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_23_36.symm)
    (by decide +kernel)

private theorem hst_g7_3_24_5 : statsWU 260 81 40 = (379701, 56803040, 19946500, 10090409140) := groupStats_260_81_40
private theorem hst_g7_3_24_36 : statsWU 281 93 44 = (529875, 86343000, 31873485, 16617963000) := groupStats_281_93_44
private def ivs_g7_3_24 : List AQInterval := [⟨36, 296, 4, 3131981, 3429099, 0, 0, 0⟩, ⟨5, 262, 3, 3429100, 4686315, 45265678614, 44044653899, 0⟩, ⟨5, 245, 2, 4686316, 6950000, 0, 0, 0⟩]
private def mask_g7_3_24 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g7_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (379701, 56803040, 19946500, 10090409140)
  | 36 => (529875, 86343000, 31873485, 16617963000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_24 : checkProfileCanon true 24 7 3 ivs_g7_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_24) (mask := mask_g7_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => subst hi; exact hpT_g7_3_36.symm)
    (by intro i hi; unfold mask_g7_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_24_5.symm | inr hi => subst hi; exact hst_g7_3_24_36.symm)
    (by decide +kernel)

private theorem hst_g7_3_25_5 : statsWU 259 81 40 = (377979, 56355320, 19853799, 9974001940) := groupStats_259_81_40
private theorem hst_g7_3_25_49 : statsWU 295 111 51 = (762866, 132843360, 54460380, 27013156430) := groupStats_295_111_51
private def ivs_g7_3_25 : List AQInterval := [⟨49, 312, 4, 3263052, 4941228, 86144638013, 83551152176, 0⟩, ⟨5, 246, 2, 4941229, 6950000, 0, 0, 0⟩]
private def mask_g7_3_25 (i : Nat) : Bool := (i == 5) || ((i == 49))
private def pSt_g7_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (377979, 56355320, 19853799, 9974001940)
  | 49 => (762866, 132843360, 54460380, 27013156430)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_25 : checkProfileCanon true 25 7 3 ivs_g7_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_25) (mask := mask_g7_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => subst hi; exact hpT_g7_3_49.symm)
    (by intro i hi; unfold mask_g7_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_25_5.symm | inr hi => subst hi; exact hst_g7_3_25_49.symm)
    (by decide +kernel)

private theorem hst_g7_3_26_5 : statsWU 258 81 40 = (376257, 55909322, 19761098, 9858488458) := groupStats_258_81_40
private theorem hst_g7_3_26_25 : statsWU 213 81 37 = (296685, 37357800, 15424751, 5490865290) := groupStats_213_81_37
private def ivs_g7_3_26 : List AQInterval := [⟨25, 237, 3, 3394123, 5275767, 0, 0, 0⟩, ⟨5, 246, 2, 5275768, 6950000, 0, 0, 0⟩]
private def mask_g7_3_26 (i : Nat) : Bool := (i == 5) || ((i == 25))
private def pSt_g7_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (376257, 55909322, 19761098, 9858488458)
  | 25 => (296685, 37357800, 15424751, 5490865290)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_26 : checkProfileCanon true 26 7 3 ivs_g7_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_26) (mask := mask_g7_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => subst hi; exact hpT_g7_3_25.symm)
    (by intro i hi; unfold mask_g7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_26_5.symm | inr hi => subst hi; exact hst_g7_3_26_25.symm)
    (by decide +kernel)

private theorem hst_g7_3_27_5 : statsWU 257 81 40 = (374535, 55465046, 19668397, 9743865250) := groupStats_257_81_40
private theorem hst_g7_3_27_79 : statsWU 228 84 38 = (342771, 45989359, 18492019, 7222203911) := groupStats_228_84_38
private def ivs_g7_3_27 : List AQInterval := [⟨79, 250, 3, 3525194, 5593716, 7166022072, 6507844995, 0⟩, ⟨5, 248, 2, 5593717, 6950000, 0, 0, 0⟩]
private def mask_g7_3_27 (i : Nat) : Bool := (i == 5) || ((i == 79))
private def pSt_g7_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (374535, 55465046, 19668397, 9743865250)
  | 79 => (342771, 45989359, 18492019, 7222203911)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_27 : checkProfileCanon true 27 7 3 ivs_g7_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_27) (mask := mask_g7_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => subst hi; exact hpT_g7_3_79.symm)
    (by intro i hi; unfold mask_g7_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_27_5.symm | inr hi => subst hi; exact hst_g7_3_27_79.symm)
    (by decide +kernel)

private theorem hst_g7_3_28_5 : statsWU 256 81 40 = (372813, 55022492, 19575696, 9630128872) := groupStats_256_81_40
private theorem hst_g7_3_28_19 : statsWU 239 77 35 = (311922, 43076454, 15496530, 7044947484) := groupStats_239_77_35
private def ivs_g7_3_28 : List AQInterval := [⟨19, 256, 3, 3656265, 5233435, 1162342950, 545534550, 0⟩, ⟨5, 247, 2, 5233436, 6950000, 0, 0, 0⟩]
private def mask_g7_3_28 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g7_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (372813, 55022492, 19575696, 9630128872)
  | 19 => (311922, 43076454, 15496530, 7044947484)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_28 : checkProfileCanon true 28 7 3 ivs_g7_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_28) (mask := mask_g7_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => subst hi; exact hpT_g7_3_19.symm)
    (by intro i hi; unfold mask_g7_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_28_5.symm | inr hi => subst hi; exact hst_g7_3_28_19.symm)
    (by decide +kernel)

private theorem hst_g7_3_29_0 : statsWU 162 64 29 = (141480, 13624830, 5792515, 1527281730) := groupStats_162_64_29
private def ivs_g7_3_29 : List AQInterval := [⟨0, 183, 2, 3787336, 6420929, 5099857029, 4922985550, 0⟩, ⟨0, 190, 2, 6420930, 6950000, 0, 0, 0⟩]
private def mask_g7_3_29 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (141480, 13624830, 5792515, 1527281730)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_29 : checkProfileCanon true 29 7 3 ivs_g7_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_29) (mask := mask_g7_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_29_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_30_0 : statsWU 161 64 29 = (140400, 13449870, 5746790, 1498938210) := groupStats_161_64_29
private def ivs_g7_3_30 : List AQInterval := [⟨0, 187, 2, 3918407, 6666557, 207013938, 20950060, 0⟩, ⟨0, 192, 2, 6666558, 6950000, 0, 0, 0⟩]
private def mask_g7_3_30 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (140400, 13449870, 5746790, 1498938210)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_30 : checkProfileCanon true 30 7 3 ivs_g7_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_30) (mask := mask_g7_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_30_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_31_0 : statsWU 160 64 29 = (139320, 13275990, 5701065, 1470943530) := groupStats_160_64_29
private def ivs_g7_3_31 : List AQInterval := [⟨0, 190, 2, 4049478, 6708624, 0, 0, 0⟩, ⟨0, 195, 2, 6708625, 6950000, 0, 0, 0⟩]
private def mask_g7_3_31 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (139320, 13275990, 5701065, 1470943530)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_31 : checkProfileCanon true 31 7 3 ivs_g7_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_31) (mask := mask_g7_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_31_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_32_0 : statsWU 159 64 29 = (138240, 13103190, 5655340, 1443295530) := groupStats_159_64_29
private def ivs_g7_3_32 : List AQInterval := [⟨0, 193, 2, 4180549, 6665952, 0, 0, 0⟩, ⟨0, 155, 1, 6665953, 6950000, 0, 0, 0⟩]
private def mask_g7_3_32 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (138240, 13103190, 5655340, 1443295530)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_32 : checkProfileCanon true 32 7 3 ivs_g7_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_32) (mask := mask_g7_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_32_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_33_0 : statsWU 158 64 29 = (137160, 12931470, 5609615, 1415992050) := groupStats_158_64_29
private def ivs_g7_3_33 : List AQInterval := [⟨0, 189, 2, 4311620, 5071052, 0, 0, 0⟩, ⟨0, 146, 1, 5071053, 6950000, 0, 0, 0⟩]
private def mask_g7_3_33 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (137160, 12931470, 5609615, 1415992050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_33 : checkProfileCanon true 33 7 3 ivs_g7_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_33) (mask := mask_g7_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_33_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_34_51 : statsWU 266 86 40 = (431648, 66377442, 23997956, 12081839082) := groupStats_266_86_40
private def ivs_g7_3_34 : List AQInterval := [⟨51, 295, 3, 4442691, 5607185, 0, 0, 0⟩, ⟨51, 262, 2, 5607186, 6950000, 0, 0, 0⟩]
private def mask_g7_3_34 (i : Nat) : Bool := (i == 51)
private def pSt_g7_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (431648, 66377442, 23997956, 12081839082)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_34 : checkProfileCanon true 34 7 3 ivs_g7_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_34) (mask := mask_g7_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_51.symm)
    (by intro i hi; unfold mask_g7_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_34_51.symm)
    (by decide +kernel)

private theorem hst_g7_3_35_51 : statsWU 265 86 40 = (429721, 65864860, 23888035, 11945492270) := groupStats_265_86_40
private def ivs_g7_3_35 : List AQInterval := [⟨51, 298, 3, 4573762, 5637753, 0, 0, 0⟩, ⟨51, 262, 2, 5637754, 6950000, 0, 0, 0⟩]
private def mask_g7_3_35 (i : Nat) : Bool := (i == 51)
private def pSt_g7_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (429721, 65864860, 23888035, 11945492270)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_35 : checkProfileCanon true 35 7 3 ivs_g7_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_35) (mask := mask_g7_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_51.symm)
    (by intro i hi; unfold mask_g7_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_35_51.symm)
    (by decide +kernel)

private theorem hst_g7_3_36_55 : statsWU 174 64 28 = (153439, 15705501, 6280182, 1883075299) := groupStats_174_64_28
private def ivs_g7_3_36 : List AQInterval := [⟨55, 211, 2, 4704833, 5609686, 0, 0, 0⟩, ⟨55, 171, 1, 5609687, 6950000, 59345355329, 59004410183, 0⟩]
private def mask_g7_3_36 (i : Nat) : Bool := (i == 55)
private def pSt_g7_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (153439, 15705501, 6280182, 1883075299)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_36 : checkProfileCanon true 36 7 3 ivs_g7_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_36) (mask := mask_g7_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_55.symm)
    (by intro i hi; unfold mask_g7_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_36_55.symm)
    (by decide +kernel)

private theorem hst_g7_3_37_36 : statsWU 268 93 44 = (500625, 78299250, 30067200, 14405522250) := groupStats_268_93_44
private def ivs_g7_3_37 : List AQInterval := [⟨36, 313, 3, 4835904, 6330438, 2117067648, 1117964544, 0⟩, ⟨36, 271, 2, 6330439, 6950000, 0, 0, 0⟩]
private def mask_g7_3_37 (i : Nat) : Bool := (i == 36)
private def pSt_g7_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (500625, 78299250, 30067200, 14405522250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_37 : checkProfileCanon true 37 7 3 ivs_g7_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_37) (mask := mask_g7_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_36.symm)
    (by intro i hi; unfold mask_g7_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_37_36.symm)
    (by decide +kernel)

private theorem hst_g7_3_38_36 : statsWU 267 93 44 = (498375, 77696250, 29928255, 14243918250) := groupStats_267_93_44
private def ivs_g7_3_38 : List AQInterval := [⟨36, 315, 3, 4966975, 6283175, 0, 0, 0⟩, ⟨36, 271, 2, 6283176, 6950000, 0, 0, 0⟩]
private def mask_g7_3_38 (i : Nat) : Bool := (i == 36)
private def pSt_g7_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (498375, 77696250, 29928255, 14243918250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_38 : checkProfileCanon true 38 7 3 ivs_g7_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_38) (mask := mask_g7_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_36.symm)
    (by intro i hi; unfold mask_g7_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_38_36.symm)
    (by decide +kernel)

private theorem hst_g7_3_39_36 : statsWU 266 93 44 = (496125, 77095500, 29789310, 14083518000) := groupStats_266_93_44
private def ivs_g7_3_39 : List AQInterval := [⟨36, 311, 3, 5098046, 5990484, 0, 0, 0⟩, ⟨36, 267, 2, 5990485, 6950000, 0, 0, 0⟩]
private def mask_g7_3_39 (i : Nat) : Bool := (i == 36)
private def pSt_g7_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (496125, 77095500, 29789310, 14083518000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_39 : checkProfileCanon true 39 7 3 ivs_g7_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_39) (mask := mask_g7_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_36.symm)
    (by intro i hi; unfold mask_g7_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_39_36.symm)
    (by decide +kernel)

private theorem hst_g7_3_40_36 : statsWU 265 93 44 = (493875, 76497000, 29650365, 13924317000) := groupStats_265_93_44
private def ivs_g7_3_40 : List AQInterval := [⟨36, 312, 3, 5229117, 5517869, 0, 0, 0⟩, ⟨36, 269, 2, 5517870, 6950000, 91478062025, 90661445791, 0⟩]
private def mask_g7_3_40 (i : Nat) : Bool := (i == 36)
private def pSt_g7_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (493875, 76497000, 29650365, 13924317000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_40 : checkProfileCanon true 40 7 3 ivs_g7_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_40) (mask := mask_g7_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_36.symm)
    (by intro i hi; unfold mask_g7_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_40_36.symm)
    (by decide +kernel)

private theorem hst_g7_3_41_5 : statsWU 243 81 40 = (350427, 49425992, 18370583, 8230690468) := groupStats_243_81_40
private theorem hst_g7_3_41_58 : statsWU 233 84 39 = (353280, 48291260, 19110520, 7740813300) := groupStats_233_84_39
private def ivs_g7_3_41 : List AQInterval := [⟨58, 257, 2, 5360188, 6642068, 76312883342, 75291242655, 0⟩, ⟨5, 260, 2, 6642069, 6950000, 0, 0, 0⟩]
private def mask_g7_3_41 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g7_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350427, 49425992, 18370583, 8230690468)
  | 58 => (353280, 48291260, 19110520, 7740813300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_41 : checkProfileCanon true 41 7 3 ivs_g7_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_41) (mask := mask_g7_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => subst hi; exact hpT_g7_3_58.symm)
    (by intro i hi; unfold mask_g7_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_41_5.symm | inr hi => subst hi; exact hst_g7_3_41_58.symm)
    (by decide +kernel)

private theorem hst_g7_3_42_58 : statsWU 232 84 39 = (351440, 47862540, 19008020, 7640921540) := groupStats_232_84_39
private def ivs_g7_3_42 : List AQInterval := [⟨58, 260, 2, 5491259, 6950000, 56058901482, 55243190750, 0⟩]
private def mask_g7_3_42 (i : Nat) : Bool := (i == 58)
private def pSt_g7_3_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 58 => (351440, 47862540, 19008020, 7640921540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_42 : checkProfileCanon true 42 7 3 ivs_g7_3_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_42) (mask := mask_g7_3_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_58.symm)
    (by intro i hi; unfold mask_g7_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_42_58.symm)
    (by decide +kernel)

private theorem hst_g7_3_43_0 : statsWU 148 64 29 = (126360, 11273670, 5152365, 1161430650) := groupStats_148_64_29
private def ivs_g7_3_43 : List AQInterval := [⟨0, 160, 1, 5622330, 6950000, 39285224692, 39089879168, 0⟩]
private def mask_g7_3_43 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (126360, 11273670, 5152365, 1161430650)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_43 : checkProfileCanon true 43 7 3 ivs_g7_3_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_43) (mask := mask_g7_3_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_43_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_44_0 : statsWU 147 64 29 = (125280, 11113830, 5106640, 1137774330) := groupStats_147_64_29
private def ivs_g7_3_44 : List AQInterval := [⟨0, 157, 1, 5753401, 6950000, 25460302891, 25431400011, 0⟩]
private def mask_g7_3_44 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (125280, 11113830, 5106640, 1137774330)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_44 : checkProfileCanon true 44 7 3 ivs_g7_3_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_44) (mask := mask_g7_3_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_44_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_45_0 : statsWU 146 64 29 = (124200, 10955070, 5060915, 1114436610) := groupStats_146_64_29
private def ivs_g7_3_45 : List AQInterval := [⟨0, 156, 1, 5884472, 6950000, 16189086763, 16199684846, 0⟩]
private def mask_g7_3_45 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (124200, 10955070, 5060915, 1114436610)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_45 : checkProfileCanon true 45 7 3 ivs_g7_3_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_45) (mask := mask_g7_3_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_45_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_46_0 : statsWU 145 64 29 = (123120, 10797390, 5015190, 1091415330) := groupStats_145_64_29
private def ivs_g7_3_46 : List AQInterval := [⟨0, 155, 1, 6015543, 6950000, 11966787527, 12003479234, 0⟩]
private def mask_g7_3_46 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (123120, 10797390, 5015190, 1091415330)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_46 : checkProfileCanon true 46 7 3 ivs_g7_3_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_46) (mask := mask_g7_3_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_46_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_47_0 : statsWU 144 64 29 = (122040, 10640790, 4969465, 1068708330) := groupStats_144_64_29
private def ivs_g7_3_47 : List AQInterval := [⟨0, 155, 1, 6146614, 6950000, 3843271825, 3887022694, 0⟩]
private def mask_g7_3_47 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (122040, 10640790, 4969465, 1068708330)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_47 : checkProfileCanon true 47 7 3 ivs_g7_3_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_47) (mask := mask_g7_3_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_47_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_48_0 : statsWU 143 64 29 = (120960, 10485270, 4923740, 1046313450) := groupStats_143_64_29
private def ivs_g7_3_48 : List AQInterval := [⟨0, 155, 1, 6277685, 6950000, 0, 0, 0⟩]
private def mask_g7_3_48 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (120960, 10485270, 4923740, 1046313450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_48 : checkProfileCanon true 48 7 3 ivs_g7_3_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_48) (mask := mask_g7_3_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_48_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_49_0 : statsWU 142 64 29 = (119880, 10330830, 4878015, 1024228530) := groupStats_142_64_29
private def ivs_g7_3_49 : List AQInterval := [⟨0, 155, 1, 6408756, 6950000, 0, 0, 0⟩]
private def mask_g7_3_49 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (119880, 10330830, 4878015, 1024228530)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_49 : checkProfileCanon true 49 7 3 ivs_g7_3_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_49) (mask := mask_g7_3_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_49_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_50_0 : statsWU 141 64 29 = (118800, 10177470, 4832290, 1002451410) := groupStats_141_64_29
private def ivs_g7_3_50 : List AQInterval := [⟨0, 155, 1, 6539827, 6950000, 0, 0, 0⟩]
private def mask_g7_3_50 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (118800, 10177470, 4832290, 1002451410)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_50 : checkProfileCanon true 50 7 3 ivs_g7_3_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_50) (mask := mask_g7_3_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_50_0.symm)
    (by decide +kernel)

theorem groupHi_7_3_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 7 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g7_3_4, hpr_g7_3_4⟩
  | 5 => exact ⟨ivs_g7_3_5, hpr_g7_3_5⟩
  | 6 => exact ⟨ivs_g7_3_6, hpr_g7_3_6⟩
  | 7 => exact ⟨ivs_g7_3_7, hpr_g7_3_7⟩
  | 8 => exact ⟨ivs_g7_3_8, hpr_g7_3_8⟩
  | 9 => exact ⟨ivs_g7_3_9, hpr_g7_3_9⟩
  | 10 => exact ⟨ivs_g7_3_10, hpr_g7_3_10⟩
  | 11 => exact ⟨ivs_g7_3_11, hpr_g7_3_11⟩
  | 12 => exact ⟨ivs_g7_3_12, hpr_g7_3_12⟩
  | 13 => exact ⟨ivs_g7_3_13, hpr_g7_3_13⟩
  | 14 => exact ⟨ivs_g7_3_14, hpr_g7_3_14⟩
  | 15 => exact ⟨ivs_g7_3_15, hpr_g7_3_15⟩
  | 16 => exact ⟨ivs_g7_3_16, hpr_g7_3_16⟩
  | 17 => exact ⟨ivs_g7_3_17, hpr_g7_3_17⟩
  | 18 => exact ⟨ivs_g7_3_18, hpr_g7_3_18⟩
  | 19 => exact ⟨ivs_g7_3_19, hpr_g7_3_19⟩
  | 20 => exact ⟨ivs_g7_3_20, hpr_g7_3_20⟩
  | 21 => exact ⟨ivs_g7_3_21, hpr_g7_3_21⟩
  | 22 => exact ⟨ivs_g7_3_22, hpr_g7_3_22⟩
  | 23 => exact ⟨ivs_g7_3_23, hpr_g7_3_23⟩
  | 24 => exact ⟨ivs_g7_3_24, hpr_g7_3_24⟩
  | 25 => exact ⟨ivs_g7_3_25, hpr_g7_3_25⟩
  | 26 => exact ⟨ivs_g7_3_26, hpr_g7_3_26⟩
  | 27 => exact ⟨ivs_g7_3_27, hpr_g7_3_27⟩
  | 28 => exact ⟨ivs_g7_3_28, hpr_g7_3_28⟩
  | 29 => exact ⟨ivs_g7_3_29, hpr_g7_3_29⟩
  | 30 => exact ⟨ivs_g7_3_30, hpr_g7_3_30⟩
  | 31 => exact ⟨ivs_g7_3_31, hpr_g7_3_31⟩
  | 32 => exact ⟨ivs_g7_3_32, hpr_g7_3_32⟩
  | 33 => exact ⟨ivs_g7_3_33, hpr_g7_3_33⟩
  | 34 => exact ⟨ivs_g7_3_34, hpr_g7_3_34⟩
  | 35 => exact ⟨ivs_g7_3_35, hpr_g7_3_35⟩
  | 36 => exact ⟨ivs_g7_3_36, hpr_g7_3_36⟩
  | 37 => exact ⟨ivs_g7_3_37, hpr_g7_3_37⟩
  | 38 => exact ⟨ivs_g7_3_38, hpr_g7_3_38⟩
  | 39 => exact ⟨ivs_g7_3_39, hpr_g7_3_39⟩
  | 40 => exact ⟨ivs_g7_3_40, hpr_g7_3_40⟩
  | 41 => exact ⟨ivs_g7_3_41, hpr_g7_3_41⟩
  | 42 => exact ⟨ivs_g7_3_42, hpr_g7_3_42⟩
  | 43 => exact ⟨ivs_g7_3_43, hpr_g7_3_43⟩
  | 44 => exact ⟨ivs_g7_3_44, hpr_g7_3_44⟩
  | 45 => exact ⟨ivs_g7_3_45, hpr_g7_3_45⟩
  | 46 => exact ⟨ivs_g7_3_46, hpr_g7_3_46⟩
  | 47 => exact ⟨ivs_g7_3_47, hpr_g7_3_47⟩
  | 48 => exact ⟨ivs_g7_3_48, hpr_g7_3_48⟩
  | 49 => exact ⟨ivs_g7_3_49, hpr_g7_3_49⟩
  | 50 => exact ⟨ivs_g7_3_50, hpr_g7_3_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
