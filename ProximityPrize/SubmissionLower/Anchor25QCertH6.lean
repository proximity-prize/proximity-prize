import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private abbrev pB_g7_2_8 := baseRank_81_41
private abbrev pT_g7_2_8 := tailRank_81_41
private theorem hpT_g7_2_8 : buildWUTables 81 41 = (pB_g7_2_8, pT_g7_2_8) := rank_eq_81_41
private abbrev pB_g7_2_12 := baseRank_93_45
private abbrev pT_g7_2_12 := tailRank_93_45
private theorem hpT_g7_2_12 : buildWUTables 93 45 = (pB_g7_2_12, pT_g7_2_12) := rank_eq_93_45
private abbrev pB_g7_2_13 := baseRank_86_41
private abbrev pT_g7_2_13 := tailRank_86_41
private theorem hpT_g7_2_13 : buildWUTables 86 41 = (pB_g7_2_13, pT_g7_2_13) := rank_eq_86_41
private def pTbl_g7_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 8 => (pB_g7_2_8, pT_g7_2_8)
  | 12 => (pB_g7_2_12, pT_g7_2_12)
  | 13 => (pB_g7_2_13, pT_g7_2_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g7_2_5_8 : statsWU 279 81 41 = (412419, 65636900, 21707819, 12476532880) := groupStats_279_81_41
private def ivs_g7_2_5 : List AQInterval := [⟨8, 238, 5, 640444, 1757434, 54328245812, 52896111361, 0⟩, ⟨8, 199, 1, 1757435, 4490000, 353554785068, 353390477942, 0⟩]
private def mask_g7_2_5 (i : Nat) : Bool := (i == 8)
private def pSt_g7_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (412419, 65636900, 21707819, 12476532880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_5 : checkProfileCanon true 5 7 2 ivs_g7_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_5) (mask := mask_g7_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_8.symm)
    (by intro i hi; unfold mask_g7_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_5_8.symm)
    (by decide +kernel)

private theorem hst_g7_2_6_8 : statsWU 278 81 41 = (410697, 65156462, 21615118, 12342490678) := groupStats_278_81_41
private def ivs_g7_2_6 : List AQInterval := [⟨8, 243, 5, 771515, 1930016, 34037238491, 32858908291, 0⟩, ⟨8, 199, 1, 1930017, 4490000, 340977328927, 340825339564, 0⟩]
private def mask_g7_2_6 (i : Nat) : Bool := (i == 8)
private def pSt_g7_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (410697, 65156462, 21615118, 12342490678)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_6 : checkProfileCanon true 6 7 2 ivs_g7_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_6) (mask := mask_g7_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_8.symm)
    (by intro i hi; unfold mask_g7_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_6_8.symm)
    (by decide +kernel)

private theorem hst_g7_2_7_8 : statsWU 277 81 41 = (408975, 64677746, 21522417, 12209407630) := groupStats_277_81_41
private def ivs_g7_2_7 : List AQInterval := [⟨8, 247, 5, 902586, 2074825, 13006943296, 12016419043, 0⟩, ⟨8, 200, 1, 2074826, 4490000, 340887067096, 340741890057, 0⟩]
private def mask_g7_2_7 (i : Nat) : Bool := (i == 8)
private def pSt_g7_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (408975, 64677746, 21522417, 12209407630)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_7 : checkProfileCanon true 7 7 2 ivs_g7_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_7) (mask := mask_g7_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_8.symm)
    (by intro i hi; unfold mask_g7_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_7_8.symm)
    (by decide +kernel)

private theorem hst_g7_2_8_8 : statsWU 276 81 41 = (407253, 64200752, 21429716, 12077280292) := groupStats_276_81_41
private def ivs_g7_2_8 : List AQInterval := [⟨8, 251, 5, 1033657, 2157993, 0, 0, 0⟩, ⟨8, 218, 2, 2157994, 4490000, 187496067635, 187137098351, 0⟩]
private def mask_g7_2_8 (i : Nat) : Bool := (i == 8)
private def pSt_g7_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (407253, 64200752, 21429716, 12077280292)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_8 : checkProfileCanon true 8 7 2 ivs_g7_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_8) (mask := mask_g7_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_8.symm)
    (by intro i hi; unfold mask_g7_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_8_8.symm)
    (by decide +kernel)

private theorem hst_g7_2_9_8 : statsWU 275 81 41 = (405531, 63725480, 21337015, 11946105220) := groupStats_275_81_41
private def ivs_g7_2_9 : List AQInterval := [⟨8, 248, 5, 1164728, 1959786, 0, 0, 0⟩, ⟨8, 254, 4, 1959787, 3325406, 9514473166, 8726474896, 0⟩, ⟨8, 174, 0, 3325407, 4490000, 0, 0, 0⟩]
private def mask_g7_2_9 (i : Nat) : Bool := (i == 8)
private def pSt_g7_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (405531, 63725480, 21337015, 11946105220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_9 : checkProfileCanon true 9 7 2 ivs_g7_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_9) (mask := mask_g7_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_8.symm)
    (by intro i hi; unfold mask_g7_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_9_8.symm)
    (by decide +kernel)

private theorem hst_g7_2_10_8 : statsWU 274 81 41 = (403809, 63251930, 21244314, 11815878970) := groupStats_274_81_41
private def ivs_g7_2_10 : List AQInterval := [⟨8, 249, 5, 1295799, 1615193, 0, 0, 0⟩, ⟨8, 243, 4, 1615194, 2668796, 62021789683, 60733651687, 0⟩, ⟨8, 186, 0, 2668797, 4490000, 444045923250, 444073562391, 0⟩]
private def mask_g7_2_10 (i : Nat) : Bool := (i == 8)
private def pSt_g7_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (403809, 63251930, 21244314, 11815878970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_10 : checkProfileCanon true 10 7 2 ivs_g7_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_10) (mask := mask_g7_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_8.symm)
    (by intro i hi; unfold mask_g7_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_10_8.symm)
    (by decide +kernel)

private theorem hst_g7_2_11_13 : statsWU 289 86 41 = (477204, 78903685, 26629869, 15549403345) := groupStats_289_86_41
private def ivs_g7_2_11 : List AQInterval := [⟨13, 273, 5, 1426870, 2523928, 0, 0, 0⟩, ⟨13, 257, 3, 2523929, 4185043, 248019547379, 247115769889, 0⟩, ⟨13, 186, 0, 4185044, 4490000, 0, 0, 0⟩]
private def mask_g7_2_11 (i : Nat) : Bool := (i == 13)
private def pSt_g7_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (477204, 78903685, 26629869, 15549403345)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_11 : checkProfileCanon true 11 7 2 ivs_g7_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_11) (mask := mask_g7_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_13.symm)
    (by intro i hi; unfold mask_g7_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_11_13.symm)
    (by decide +kernel)

private theorem hst_g7_2_12_13 : statsWU 288 86 41 = (475272, 78345337, 26519528, 15388040773) := groupStats_288_86_41
private def ivs_g7_2_12 : List AQInterval := [⟨13, 274, 5, 1557941, 2430918, 0, 0, 0⟩, ⟨13, 276, 4, 2430919, 3774462, 0, 0, 0⟩, ⟨13, 186, 0, 3774463, 4490000, 0, 0, 0⟩]
private def mask_g7_2_12 (i : Nat) : Bool := (i == 13)
private def pSt_g7_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (475272, 78345337, 26519528, 15388040773)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_12 : checkProfileCanon true 12 7 2 ivs_g7_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_12) (mask := mask_g7_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_13.symm)
    (by intro i hi; unfold mask_g7_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_12_13.symm)
    (by decide +kernel)

private theorem hst_g7_2_13_8 : statsWU 271 81 41 = (398643, 61841612, 20966211, 11430858712) := groupStats_271_81_41
private def ivs_g7_2_13 : List AQInterval := [⟨8, 248, 4, 1689012, 2658906, 67563254218, 65457393794, 0⟩, ⟨8, 250, 3, 2658907, 4375670, 77193739476, 76364781316, 0⟩, ⟨8, 174, 0, 4375671, 4490000, 0, 0, 0⟩]
private def mask_g7_2_13 (i : Nat) : Bool := (i == 8)
private def pSt_g7_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (398643, 61841612, 20966211, 11430858712)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_13 : checkProfileCanon true 13 7 2 ivs_g7_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_13) (mask := mask_g7_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_8.symm)
    (by intro i hi; unfold mask_g7_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_13_8.symm)
    (by decide +kernel)

private theorem hst_g7_2_14_8 : statsWU 270 81 41 = (396921, 61374950, 20873510, 11304393310) := groupStats_270_81_41
private def ivs_g7_2_14 : List AQInterval := [⟨8, 255, 4, 1820083, 2975314, 47638589018, 46225430990, 0⟩, ⟨8, 221, 2, 2975315, 4490000, 135507742289, 135178198459, 0⟩]
private def mask_g7_2_14 (i : Nat) : Bool := (i == 8)
private def pSt_g7_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (396921, 61374950, 20873510, 11304393310)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_14 : checkProfileCanon true 14 7 2 ivs_g7_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_14) (mask := mask_g7_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_8.symm)
    (by intro i hi; unfold mask_g7_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_14_8.symm)
    (by decide +kernel)

private theorem hst_g7_2_15_8 : statsWU 269 81 41 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_41
private def ivs_g7_2_15 : List AQInterval := [⟨8, 259, 4, 1951154, 3173257, 27319842971, 26279661773, 0⟩, ⟨8, 221, 2, 3173258, 4490000, 115913140436, 115610813719, 0⟩]
private def mask_g7_2_15 (i : Nat) : Bool := (i == 8)
private def pSt_g7_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (395199, 60910010, 20780809, 11178859510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_15 : checkProfileCanon true 15 7 2 ivs_g7_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_15) (mask := mask_g7_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_8.symm)
    (by intro i hi; unfold mask_g7_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_15_8.symm)
    (by decide +kernel)

private theorem hst_g7_2_16_8 : statsWU 268 81 41 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_41
private def ivs_g7_2_16 : List AQInterval := [⟨8, 263, 4, 2082225, 3333630, 12011749518, 11204057976, 0⟩, ⟨8, 222, 2, 3333631, 4490000, 102633909764, 102341397602, 0⟩]
private def mask_g7_2_16 (i : Nat) : Bool := (i == 8)
private def pSt_g7_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_16 : checkProfileCanon true 16 7 2 ivs_g7_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_16) (mask := mask_g7_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_8.symm)
    (by intro i hi; unfold mask_g7_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_16_8.symm)
    (by decide +kernel)

private theorem hst_g7_2_17_8 : statsWU 267 81 41 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_41
private def ivs_g7_2_17 : List AQInterval := [⟨8, 267, 4, 2213296, 3458875, 158280357, 0, 0⟩, ⟨8, 223, 2, 3458876, 4490000, 97293183563, 97002326546, 0⟩]
private def mask_g7_2_17 (i : Nat) : Bool := (i == 8)
private def pSt_g7_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_17 : checkProfileCanon true 17 7 2 ivs_g7_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_17) (mask := mask_g7_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_8.symm)
    (by intro i hi; unfold mask_g7_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_17_8.symm)
    (by decide +kernel)

private theorem hst_g7_2_18_8 : statsWU 266 81 41 = (390033, 59525522, 20502706, 10807813282) := groupStats_266_81_41
private def ivs_g7_2_18 : List AQInterval := [⟨8, 269, 4, 2344367, 3373741, 0, 0, 0⟩, ⟨8, 225, 2, 3373742, 4490000, 143710375836, 143091127158, 0⟩]
private def mask_g7_2_18 (i : Nat) : Bool := (i == 8)
private def pSt_g7_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (390033, 59525522, 20502706, 10807813282)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_18 : checkProfileCanon true 18 7 2 ivs_g7_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_18) (mask := mask_g7_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_8.symm)
    (by intro i hi; unfold mask_g7_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_18_8.symm)
    (by decide +kernel)

private theorem hst_g7_2_19_8 : statsWU 265 81 41 = (388311, 59067470, 20410005, 10685971450) := groupStats_265_81_41
private def ivs_g7_2_19 : List AQInterval := [⟨8, 266, 4, 2475438, 2866117, 0, 0, 0⟩, ⟨8, 249, 3, 2866118, 4098020, 69295453564, 68053857517, 0⟩, ⟨8, 186, 0, 4098021, 4490000, 408998763972, 408995503939, 0⟩]
private def mask_g7_2_19 (i : Nat) : Bool := (i == 8)
private def pSt_g7_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (388311, 59067470, 20410005, 10685971450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_19 : checkProfileCanon true 19 7 2 ivs_g7_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_19) (mask := mask_g7_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_8.symm)
    (by intro i hi; unfold mask_g7_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_19_8.symm)
    (by decide +kernel)

private theorem hst_g7_2_20_13 : statsWU 280 86 41 = (459816, 73948105, 25636800, 14136947125) := groupStats_280_86_41
private def ivs_g7_2_20 : List AQInterval := [⟨13, 286, 4, 2606509, 3818219, 3977944351, 3029288395, 0⟩, ⟨13, 240, 2, 3818220, 4490000, 307948568633, 307405730507, 0⟩]
private def mask_g7_2_20 (i : Nat) : Bool := (i == 13)
private def pSt_g7_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (459816, 73948105, 25636800, 14136947125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_20 : checkProfileCanon true 20 7 2 ivs_g7_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_20) (mask := mask_g7_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_13.symm)
    (by intro i hi; unfold mask_g7_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_20_13.symm)
    (by decide +kernel)

private theorem hst_g7_2_21_13 : statsWU 279 86 41 = (457884, 73407145, 25526459, 13985478325) := groupStats_279_86_41
private def ivs_g7_2_21 : List AQInterval := [⟨13, 291, 4, 2737580, 3899891, 0, 0, 0⟩, ⟨13, 241, 2, 3899892, 4490000, 329120914223, 328430835045, 0⟩]
private def mask_g7_2_21 (i : Nat) : Bool := (i == 13)
private def pSt_g7_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (457884, 73407145, 25526459, 13985478325)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_21 : checkProfileCanon true 21 7 2 ivs_g7_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_21) (mask := mask_g7_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_13.symm)
    (by intro i hi; unfold mask_g7_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_21_13.symm)
    (by decide +kernel)

private theorem hst_g7_2_22_13 : statsWU 278 86 41 = (455952, 72868117, 25416118, 13835089513) := groupStats_278_86_41
private def ivs_g7_2_22 : List AQInterval := [⟨13, 288, 4, 2868651, 3680379, 0, 0, 0⟩, ⟨13, 265, 3, 3680380, 4490000, 0, 0, 0⟩]
private def mask_g7_2_22 (i : Nat) : Bool := (i == 13)
private def pSt_g7_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (455952, 72868117, 25416118, 13835089513)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_22 : checkProfileCanon true 22 7 2 ivs_g7_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_22) (mask := mask_g7_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_13.symm)
    (by intro i hi; unfold mask_g7_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_22_13.symm)
    (by decide +kernel)

private theorem hst_g7_2_23_12 : statsWU 282 93 45 = (533071, 87132878, 32098984, 16826822264) := groupStats_282_93_45
private def ivs_g7_2_23 : List AQInterval := [⟨12, 302, 4, 2999722, 4267151, 8240560311, 7136311923, 0⟩, ⟨12, 246, 2, 4267152, 4490000, 304618360345, 304098389662, 0⟩]
private def mask_g7_2_23 (i : Nat) : Bool := (i == 12)
private def pSt_g7_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (533071, 87132878, 32098984, 16826822264)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_23 : checkProfileCanon true 23 7 2 ivs_g7_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_23) (mask := mask_g7_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_12.symm)
    (by intro i hi; unfold mask_g7_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_23_12.symm)
    (by decide +kernel)

private theorem hst_g7_2_24_12 : statsWU 281 93 45 = (530817, 86497250, 31959673, 16647575168) := groupStats_281_93_45
private def ivs_g7_2_24 : List AQInterval := [⟨12, 305, 4, 3130793, 4239884, 0, 0, 0⟩, ⟨12, 248, 2, 4239885, 4490000, 343357910895, 342519883875, 0⟩]
private def mask_g7_2_24 (i : Nat) : Bool := (i == 12)
private def pSt_g7_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (530817, 86497250, 31959673, 16647575168)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_24 : checkProfileCanon true 24 7 2 ivs_g7_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_24) (mask := mask_g7_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_12.symm)
    (by intro i hi; unfold mask_g7_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_24_12.symm)
    (by decide +kernel)

private theorem hst_g7_2_25_12 : statsWU 280 93 45 = (528563, 85863876, 31820362, 16469597074) := groupStats_280_93_45
private def ivs_g7_2_25 : List AQInterval := [⟨12, 298, 4, 3261864, 3851320, 0, 0, 0⟩, ⟨12, 269, 3, 3851321, 4490000, 0, 0, 0⟩]
private def mask_g7_2_25 (i : Nat) : Bool := (i == 12)
private def pSt_g7_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (528563, 85863876, 31820362, 16469597074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_25 : checkProfileCanon true 25 7 2 ivs_g7_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_25) (mask := mask_g7_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_12.symm)
    (by intro i hi; unfold mask_g7_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_25_12.symm)
    (by decide +kernel)

private theorem hst_g7_2_26_8 : statsWU 258 81 41 = (376257, 55909322, 19761098, 9858488458) := groupStats_258_81_41
private def ivs_g7_2_26 : List AQInterval := [⟨8, 260, 3, 3392935, 4490000, 33566623121, 32768233870, 0⟩]
private def mask_g7_2_26 (i : Nat) : Bool := (i == 8)
private def pSt_g7_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376257, 55909322, 19761098, 9858488458)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_26 : checkProfileCanon true 26 7 2 ivs_g7_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_26) (mask := mask_g7_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_8.symm)
    (by intro i hi; unfold mask_g7_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_26_8.symm)
    (by decide +kernel)

private theorem hst_g7_2_27_8 : statsWU 257 81 41 = (374535, 55465046, 19668397, 9743865250) := groupStats_257_81_41
private def ivs_g7_2_27 : List AQInterval := [⟨8, 259, 3, 3524006, 4490000, 16457813305, 15904677750, 0⟩]
private def mask_g7_2_27 (i : Nat) : Bool := (i == 8)
private def pSt_g7_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374535, 55465046, 19668397, 9743865250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_27 : checkProfileCanon true 27 7 2 ivs_g7_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_27) (mask := mask_g7_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_8.symm)
    (by intro i hi; unfold mask_g7_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_27_8.symm)
    (by decide +kernel)

private theorem hst_g7_2_28_8 : statsWU 256 81 41 = (372813, 55022492, 19575696, 9630128872) := groupStats_256_81_41
private def ivs_g7_2_28 : List AQInterval := [⟨8, 260, 3, 3655077, 4490000, 1511853389, 903117205, 0⟩]
private def mask_g7_2_28 (i : Nat) : Bool := (i == 8)
private def pSt_g7_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (372813, 55022492, 19575696, 9630128872)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_28 : checkProfileCanon true 28 7 2 ivs_g7_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_28) (mask := mask_g7_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_8.symm)
    (by intro i hi; unfold mask_g7_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_28_8.symm)
    (by decide +kernel)

private theorem hst_g7_2_29_8 : statsWU 255 81 41 = (371091, 54581660, 19482995, 9517275880) := groupStats_255_81_41
private def ivs_g7_2_29 : List AQInterval := [⟨8, 261, 3, 3786148, 4490000, 0, 0, 0⟩]
private def mask_g7_2_29 (i : Nat) : Bool := (i == 8)
private def pSt_g7_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (371091, 54581660, 19482995, 9517275880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_29 : checkProfileCanon true 29 7 2 ivs_g7_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_29) (mask := mask_g7_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_8.symm)
    (by intro i hi; unfold mask_g7_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_29_8.symm)
    (by decide +kernel)

private theorem hst_g7_2_30_8 : statsWU 254 81 41 = (369369, 54142550, 19390294, 9405302830) := groupStats_254_81_41
private def ivs_g7_2_30 : List AQInterval := [⟨8, 262, 3, 3917219, 4490000, 0, 0, 0⟩]
private def mask_g7_2_30 (i : Nat) : Bool := (i == 8)
private def pSt_g7_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (369369, 54142550, 19390294, 9405302830)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_30 : checkProfileCanon true 30 7 2 ivs_g7_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_30) (mask := mask_g7_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_8.symm)
    (by intro i hi; unfold mask_g7_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_30_8.symm)
    (by decide +kernel)

private theorem hst_g7_2_31_8 : statsWU 253 81 41 = (367647, 53705162, 19297593, 9294206278) := groupStats_253_81_41
private def ivs_g7_2_31 : List AQInterval := [⟨8, 265, 3, 4048290, 4490000, 0, 0, 0⟩]
private def mask_g7_2_31 (i : Nat) : Bool := (i == 8)
private def pSt_g7_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (367647, 53705162, 19297593, 9294206278)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_31 : checkProfileCanon true 31 7 2 ivs_g7_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_31) (mask := mask_g7_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_8.symm)
    (by intro i hi; unfold mask_g7_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_31_8.symm)
    (by decide +kernel)

private theorem hst_g7_2_32_8 : statsWU 252 81 41 = (365925, 53269496, 19204892, 9183982780) := groupStats_252_81_41
private def ivs_g7_2_32 : List AQInterval := [⟨8, 268, 3, 4179361, 4490000, 0, 0, 0⟩]
private def mask_g7_2_32 (i : Nat) : Bool := (i == 8)
private def pSt_g7_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (365925, 53269496, 19204892, 9183982780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_32 : checkProfileCanon true 32 7 2 ivs_g7_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_32) (mask := mask_g7_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_8.symm)
    (by intro i hi; unfold mask_g7_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_32_8.symm)
    (by decide +kernel)

theorem groupHi_7_2_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 7 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g7_2_5, hpr_g7_2_5⟩
  | 6 => exact ⟨ivs_g7_2_6, hpr_g7_2_6⟩
  | 7 => exact ⟨ivs_g7_2_7, hpr_g7_2_7⟩
  | 8 => exact ⟨ivs_g7_2_8, hpr_g7_2_8⟩
  | 9 => exact ⟨ivs_g7_2_9, hpr_g7_2_9⟩
  | 10 => exact ⟨ivs_g7_2_10, hpr_g7_2_10⟩
  | 11 => exact ⟨ivs_g7_2_11, hpr_g7_2_11⟩
  | 12 => exact ⟨ivs_g7_2_12, hpr_g7_2_12⟩
  | 13 => exact ⟨ivs_g7_2_13, hpr_g7_2_13⟩
  | 14 => exact ⟨ivs_g7_2_14, hpr_g7_2_14⟩
  | 15 => exact ⟨ivs_g7_2_15, hpr_g7_2_15⟩
  | 16 => exact ⟨ivs_g7_2_16, hpr_g7_2_16⟩
  | 17 => exact ⟨ivs_g7_2_17, hpr_g7_2_17⟩
  | 18 => exact ⟨ivs_g7_2_18, hpr_g7_2_18⟩
  | 19 => exact ⟨ivs_g7_2_19, hpr_g7_2_19⟩
  | 20 => exact ⟨ivs_g7_2_20, hpr_g7_2_20⟩
  | 21 => exact ⟨ivs_g7_2_21, hpr_g7_2_21⟩
  | 22 => exact ⟨ivs_g7_2_22, hpr_g7_2_22⟩
  | 23 => exact ⟨ivs_g7_2_23, hpr_g7_2_23⟩
  | 24 => exact ⟨ivs_g7_2_24, hpr_g7_2_24⟩
  | 25 => exact ⟨ivs_g7_2_25, hpr_g7_2_25⟩
  | 26 => exact ⟨ivs_g7_2_26, hpr_g7_2_26⟩
  | 27 => exact ⟨ivs_g7_2_27, hpr_g7_2_27⟩
  | 28 => exact ⟨ivs_g7_2_28, hpr_g7_2_28⟩
  | 29 => exact ⟨ivs_g7_2_29, hpr_g7_2_29⟩
  | 30 => exact ⟨ivs_g7_2_30, hpr_g7_2_30⟩
  | 31 => exact ⟨ivs_g7_2_31, hpr_g7_2_31⟩
  | 32 => exact ⟨ivs_g7_2_32, hpr_g7_2_32⟩
  | _ + 33 => omega

private abbrev pB_g8_2_2 := baseRank_63_29
private abbrev pT_g8_2_2 := tailRank_63_29
private theorem hpT_g8_2_2 : buildWUTables 63 29 = (pB_g8_2_2, pT_g8_2_2) := rank_eq_63_29
private abbrev pB_g8_2_8 := baseRank_80_41
private abbrev pT_g8_2_8 := tailRank_80_41
private theorem hpT_g8_2_8 : buildWUTables 80 41 = (pB_g8_2_8, pT_g8_2_8) := rank_eq_80_41
private abbrev pB_g8_2_12 := baseRank_92_45
private abbrev pT_g8_2_12 := tailRank_92_45
private theorem hpT_g8_2_12 : buildWUTables 92 45 = (pB_g8_2_12, pT_g8_2_12) := rank_eq_92_45
private abbrev pB_g8_2_13 := baseRank_85_41
private abbrev pT_g8_2_13 := tailRank_85_41
private theorem hpT_g8_2_13 : buildWUTables 85 41 = (pB_g8_2_13, pT_g8_2_13) := rank_eq_85_41
private def pTbl_g8_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (pB_g8_2_2, pT_g8_2_2)
  | 8 => (pB_g8_2_8, pT_g8_2_8)
  | 12 => (pB_g8_2_12, pT_g8_2_12)
  | 13 => (pB_g8_2_13, pT_g8_2_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_2_6_8 : statsWU 278 80 41 = (401759, 63644341, 20891140, 12050650259) := groupStats_278_80_41
private def ivs_g8_2_6 : List AQInterval := [⟨8, 236, 5, 767788, 1056818, 0, 0, 0⟩, ⟨8, 235, 4, 1056819, 2250821, 58291736622, 56825301375, 0⟩, ⟨8, 184, 0, 2250822, 4490000, 407414988913, 407541635906, 0⟩]
private def mask_g8_2_6 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (401759, 63644341, 20891140, 12050650259)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_6 : checkProfileCanon true 6 8 2 ivs_g8_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_6) (mask := mask_g8_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_6_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_7_8 : statsWU 277 80 41 = (400078, 63177023, 20801760, 11920735855) := groupStats_277_80_41
private def ivs_g8_2_7 : List AQInterval := [⟨8, 233, 4, 898859, 2001745, 78965733393, 77174125664, 0⟩, ⟨8, 218, 2, 2001746, 4126493, 209376260483, 208887162170, 0⟩, ⟨8, 174, 0, 4126494, 4490000, 0, 0, 0⟩]
private def mask_g8_2_7 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (400078, 63177023, 20801760, 11920735855)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_7 : checkProfileCanon true 7 8 2 ivs_g8_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_7) (mask := mask_g8_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_7_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_8_8 : statsWU 276 80 41 = (398397, 62711386, 20712380, 11791754406) := groupStats_276_80_41
private def ivs_g8_2_8 : List AQInterval := [⟨8, 241, 4, 1029930, 2315716, 64790709558, 63392877329, 0⟩, ⟨8, 203, 1, 2315717, 4490000, 323972655046, 323773297575, 0⟩]
private def mask_g8_2_8 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (398397, 62711386, 20712380, 11791754406)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_8 : checkProfileCanon true 8 8 2 ivs_g8_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_8) (mask := mask_g8_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_8_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_9_8 : statsWU 275 80 41 = (396716, 62247430, 20623000, 11663702550) := groupStats_275_80_41
private def ivs_g8_2_9 : List AQInterval := [⟨8, 245, 4, 1161001, 2515954, 44874334831, 43744509956, 0⟩, ⟨8, 201, 1, 2515955, 4490000, 311179848554, 311068919032, 0⟩]
private def mask_g8_2_9 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (396716, 62247430, 20623000, 11663702550)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_9 : checkProfileCanon true 9 8 2 ivs_g8_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_9) (mask := mask_g8_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_9_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_10_8 : statsWU 274 80 41 = (395035, 61785155, 20533620, 11536576925) := groupStats_274_80_41
private def ivs_g8_2_10 : List AQInterval := [⟨8, 249, 4, 1292072, 2681478, 29095063603, 28156451138, 0⟩, ⟨8, 202, 1, 2681479, 4490000, 289311355420, 289167414068, 0⟩]
private def mask_g8_2_10 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (395035, 61785155, 20533620, 11536576925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_10 : checkProfileCanon true 10 8 2 ivs_g8_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_10) (mask := mask_g8_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_10_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_11_8 : statsWU 273 80 41 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_41
private def ivs_g8_2_11 : List AQInterval := [⟨8, 252, 4, 1423143, 2825178, 11138276067, 10342694237, 0⟩, ⟨8, 203, 1, 2825179, 4490000, 284937473231, 284784897096, 0⟩]
private def mask_g8_2_11 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_11 : checkProfileCanon true 11 8 2 ivs_g8_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_11) (mask := mask_g8_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_11_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_12_8 : statsWU 272 80 41 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_41
private def ivs_g8_2_12 : List AQInterval := [⟨8, 256, 4, 1554214, 2941251, 496434852, 0, 0⟩, ⟨8, 205, 1, 2941252, 4490000, 288525027968, 288344854904, 0⟩]
private def mask_g8_2_12 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_12 : checkProfileCanon true 12 8 2 ivs_g8_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_12) (mask := mask_g8_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_12_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_13_8 : statsWU 271 80 41 = (389992, 60408416, 20265480, 11160723816) := groupStats_271_80_41
private def ivs_g8_2_13 : List AQInterval := [⟨8, 258, 4, 1685285, 2863704, 0, 0, 0⟩, ⟨8, 222, 2, 2863705, 4490000, 116554233045, 116207315942, 0⟩]
private def mask_g8_2_13 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389992, 60408416, 20265480, 11160723816)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_13 : checkProfileCanon true 13 8 2 ivs_g8_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_13) (mask := mask_g8_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_13_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_14_8 : statsWU 270 80 41 = (388311, 59952865, 20176100, 11037269495) := groupStats_270_80_41
private def ivs_g8_2_14 : List AQInterval := [⟨8, 253, 4, 1816356, 2436263, 0, 0, 0⟩, ⟨8, 247, 3, 2436264, 3978698, 62705203426, 61726834020, 0⟩, ⟨8, 174, 0, 3978699, 4490000, 0, 0, 0⟩]
private def mask_g8_2_14 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (388311, 59952865, 20176100, 11037269495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_14 : checkProfileCanon true 14 8 2 ivs_g8_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_14) (mask := mask_g8_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_14_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_15_13 : statsWU 285 85 41 = (460215, 75061980, 25392059, 14589076320) := groupStats_285_85_41
private def ivs_g8_2_15 : List AQInterval := [⟨13, 275, 4, 1947427, 3288687, 19500403661, 18564880741, 0⟩, ⟨13, 235, 2, 3288688, 4490000, 286734770406, 286352906640, 0⟩]
private def mask_g8_2_15 (i : Nat) : Bool := (i == 13)
private def pSt_g8_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (460215, 75061980, 25392059, 14589076320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_15 : checkProfileCanon true 15 8 2 ivs_g8_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_15) (mask := mask_g8_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_13.symm)
    (by intro i hi; unfold mask_g8_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_15_13.symm)
    (by decide +kernel)

private theorem hst_g8_2_16_13 : statsWU 284 85 41 = (458325, 74523330, 25285330, 14435561070) := groupStats_284_85_41
private def ivs_g8_2_16 : List AQInterval := [⟨13, 279, 4, 2078498, 3387481, 229560328, 0, 0⟩, ⟨13, 236, 2, 3387482, 4490000, 290256174770, 289841383039, 0⟩]
private def mask_g8_2_16 (i : Nat) : Bool := (i == 13)
private def pSt_g8_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (458325, 74523330, 25285330, 14435561070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_16 : checkProfileCanon true 16 8 2 ivs_g8_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_16) (mask := mask_g8_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_13.symm)
    (by intro i hi; unfold mask_g8_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_16_13.symm)
    (by decide +kernel)

private theorem hst_g8_2_17_13 : statsWU 283 85 41 = (456435, 73986570, 25178601, 14283121230) := groupStats_283_85_41
private def ivs_g8_2_17 : List AQInterval := [⟨13, 280, 4, 2209569, 3289842, 0, 0, 0⟩, ⟨13, 264, 3, 3289843, 4490000, 0, 0, 0⟩]
private def mask_g8_2_17 (i : Nat) : Bool := (i == 13)
private def pSt_g8_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (456435, 73986570, 25178601, 14283121230)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_17 : checkProfileCanon true 17 8 2 ivs_g8_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_17) (mask := mask_g8_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_13.symm)
    (by intro i hi; unfold mask_g8_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_17_13.symm)
    (by decide +kernel)

private theorem hst_g8_2_18_13 : statsWU 282 85 41 = (454545, 73451700, 25071872, 14131753020) := groupStats_282_85_41
private def ivs_g8_2_18 : List AQInterval := [⟨13, 275, 4, 2340640, 2895199, 0, 0, 0⟩, ⟨13, 265, 3, 2895200, 4324177, 141470647135, 140446894824, 0⟩, ⟨13, 192, 0, 4324178, 4490000, 917898035505, 918046405399, 0⟩]
private def mask_g8_2_18 (i : Nat) : Bool := (i == 13)
private def pSt_g8_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (454545, 73451700, 25071872, 14131753020)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_18 : checkProfileCanon true 18 8 2 ivs_g8_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_18) (mask := mask_g8_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_13.symm)
    (by intro i hi; unfold mask_g8_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_18_13.symm)
    (by decide +kernel)

private theorem hst_g8_2_19_12 : statsWU 286 92 45 = (532128, 87926792, 31730041, 17201831192) := groupStats_286_92_45
private def ivs_g8_2_19 : List AQInterval := [⟨12, 291, 4, 2471711, 3733935, 0, 0, 0⟩, ⟨12, 243, 2, 3733936, 4490000, 364277543807, 363686152517, 0⟩]
private def mask_g8_2_19 (i : Nat) : Bool := (i == 12)
private def pSt_g8_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (532128, 87926792, 31730041, 17201831192)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_19 : checkProfileCanon true 19 8 2 ivs_g8_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_19) (mask := mask_g8_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_12.symm)
    (by intro i hi; unfold mask_g8_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_19_12.symm)
    (by decide +kernel)

private theorem hst_g8_2_20_12 : statsWU 285 92 45 = (529920, 87295304, 31595008, 17021225624) := groupStats_285_92_45
private def ivs_g8_2_20 : List AQInterval := [⟨12, 290, 4, 2602782, 3574399, 0, 0, 0⟩, ⟨12, 268, 3, 3574400, 4490000, 0, 0, 0⟩]
private def mask_g8_2_20 (i : Nat) : Bool := (i == 12)
private def pSt_g8_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (529920, 87295304, 31595008, 17021225624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_20 : checkProfileCanon true 20 8 2 ivs_g8_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_20) (mask := mask_g8_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_12.symm)
    (by intro i hi; unfold mask_g8_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_20_12.symm)
    (by decide +kernel)

private theorem hst_g8_2_21_8 : statsWU 263 80 41 = (376544, 56811076, 19550440, 10198364764) := groupStats_263_80_41
private def ivs_g8_2_21 : List AQInterval := [⟨8, 254, 3, 2733853, 3986497, 58357189526, 56991129219, 0⟩, ⟨8, 227, 2, 3986498, 4490000, 42743689809, 42431933712, 0⟩]
private def mask_g8_2_21 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376544, 56811076, 19550440, 10198364764)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_21 : checkProfileCanon true 21 8 2 ivs_g8_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_21) (mask := mask_g8_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_21_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_22_8 : statsWU 262 80 41 = (374863, 56368973, 19461060, 10082091675) := groupStats_262_80_41
private def ivs_g8_2_22 : List AQInterval := [⟨8, 260, 3, 2864924, 4329626, 43915419884, 42920308932, 0⟩, ⟨8, 228, 2, 4329627, 4490000, 15456299841, 15230139805, 0⟩]
private def mask_g8_2_22 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374863, 56368973, 19461060, 10082091675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_22 : checkProfileCanon true 22 8 2 ivs_g8_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_22) (mask := mask_g8_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_22_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_23_8 : statsWU 261 80 41 = (373182, 55928551, 19371680, 9966701111) := groupStats_261_80_41
private def ivs_g8_2_23 : List AQInterval := [⟨8, 261, 3, 2995995, 4490000, 17960390587, 17198589737, 0⟩]
private def mask_g8_2_23 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (373182, 55928551, 19371680, 9966701111)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_23 : checkProfileCanon true 23 8 2 ivs_g8_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_23) (mask := mask_g8_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_23_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_24_8 : statsWU 260 80 41 = (371501, 55489810, 19282300, 9852189710) := groupStats_260_80_41
private def ivs_g8_2_24 : List AQInterval := [⟨8, 260, 3, 3127066, 4490000, 0, 0, 0⟩]
private def mask_g8_2_24 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (371501, 55489810, 19282300, 9852189710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_24 : checkProfileCanon true 24 8 2 ivs_g8_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_24) (mask := mask_g8_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_24_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_25_8 : statsWU 259 80 41 = (369820, 55052750, 19192920, 9738554110) := groupStats_259_80_41
private def ivs_g8_2_25 : List AQInterval := [⟨8, 262, 3, 3258137, 4490000, 0, 0, 0⟩]
private def mask_g8_2_25 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (369820, 55052750, 19192920, 9738554110)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_25 : checkProfileCanon true 25 8 2 ivs_g8_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_25) (mask := mask_g8_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_25_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_26_8 : statsWU 258 80 41 = (368139, 54617371, 19103540, 9625790949) := groupStats_258_80_41
private def ivs_g8_2_26 : List AQInterval := [⟨8, 263, 3, 3389208, 4490000, 0, 0, 0⟩]
private def mask_g8_2_26 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (368139, 54617371, 19103540, 9625790949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_26 : checkProfileCanon true 26 8 2 ivs_g8_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_26) (mask := mask_g8_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_26_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_27_8 : statsWU 257 80 41 = (366458, 54183673, 19014160, 9513896865) := groupStats_257_80_41
private def ivs_g8_2_27 : List AQInterval := [⟨8, 265, 3, 3520279, 4490000, 0, 0, 0⟩]
private def mask_g8_2_27 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (366458, 54183673, 19014160, 9513896865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_27 : checkProfileCanon true 27 8 2 ivs_g8_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_27) (mask := mask_g8_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_27_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_28_8 : statsWU 256 80 41 = (364777, 53751656, 18924780, 9402868496) := groupStats_256_80_41
private def ivs_g8_2_28 : List AQInterval := [⟨8, 268, 3, 3651350, 4490000, 0, 0, 0⟩]
private def mask_g8_2_28 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (364777, 53751656, 18924780, 9402868496)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_28 : checkProfileCanon true 28 8 2 ivs_g8_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_28) (mask := mask_g8_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_28_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_29_2 : statsWU 181 63 29 = (158025, 16697275, 6406890, 2076457775) := groupStats_181_63_29
private def ivs_g8_2_29 : List AQInterval := [⟨2, 192, 2, 3782421, 4490000, 11906690771, 11674587930, 0⟩]
private def mask_g8_2_29 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (158025, 16697275, 6406890, 2076457775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_29 : checkProfileCanon true 29 8 2 ivs_g8_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_29) (mask := mask_g8_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_29_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_30_2 : statsWU 180 63 29 = (156975, 16507225, 6363085, 2042058725) := groupStats_180_63_29
private def ivs_g8_2_30 : List AQInterval := [⟨2, 192, 2, 3913492, 4490000, 0, 0, 0⟩]
private def mask_g8_2_30 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (156975, 16507225, 6363085, 2042058725)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_30 : checkProfileCanon true 30 8 2 ivs_g8_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_30) (mask := mask_g8_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_30_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_31_2 : statsWU 179 63 29 = (155925, 16318225, 6319280, 2008038725) := groupStats_179_63_29
private def ivs_g8_2_31 : List AQInterval := [⟨2, 192, 2, 4044563, 4490000, 0, 0, 0⟩]
private def mask_g8_2_31 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (155925, 16318225, 6319280, 2008038725)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_31 : checkProfileCanon true 31 8 2 ivs_g8_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_31) (mask := mask_g8_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_31_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_32_2 : statsWU 178 63 29 = (154875, 16130275, 6275475, 1974395675) := groupStats_178_63_29
private def ivs_g8_2_32 : List AQInterval := [⟨2, 194, 2, 4175634, 4490000, 0, 0, 0⟩]
private def mask_g8_2_32 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (154875, 16130275, 6275475, 1974395675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_32 : checkProfileCanon true 32 8 2 ivs_g8_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_32) (mask := mask_g8_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_32_2.symm)
    (by decide +kernel)

theorem groupHi_8_2_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 8 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g8_2_6, hpr_g8_2_6⟩
  | 7 => exact ⟨ivs_g8_2_7, hpr_g8_2_7⟩
  | 8 => exact ⟨ivs_g8_2_8, hpr_g8_2_8⟩
  | 9 => exact ⟨ivs_g8_2_9, hpr_g8_2_9⟩
  | 10 => exact ⟨ivs_g8_2_10, hpr_g8_2_10⟩
  | 11 => exact ⟨ivs_g8_2_11, hpr_g8_2_11⟩
  | 12 => exact ⟨ivs_g8_2_12, hpr_g8_2_12⟩
  | 13 => exact ⟨ivs_g8_2_13, hpr_g8_2_13⟩
  | 14 => exact ⟨ivs_g8_2_14, hpr_g8_2_14⟩
  | 15 => exact ⟨ivs_g8_2_15, hpr_g8_2_15⟩
  | 16 => exact ⟨ivs_g8_2_16, hpr_g8_2_16⟩
  | 17 => exact ⟨ivs_g8_2_17, hpr_g8_2_17⟩
  | 18 => exact ⟨ivs_g8_2_18, hpr_g8_2_18⟩
  | 19 => exact ⟨ivs_g8_2_19, hpr_g8_2_19⟩
  | 20 => exact ⟨ivs_g8_2_20, hpr_g8_2_20⟩
  | 21 => exact ⟨ivs_g8_2_21, hpr_g8_2_21⟩
  | 22 => exact ⟨ivs_g8_2_22, hpr_g8_2_22⟩
  | 23 => exact ⟨ivs_g8_2_23, hpr_g8_2_23⟩
  | 24 => exact ⟨ivs_g8_2_24, hpr_g8_2_24⟩
  | 25 => exact ⟨ivs_g8_2_25, hpr_g8_2_25⟩
  | 26 => exact ⟨ivs_g8_2_26, hpr_g8_2_26⟩
  | 27 => exact ⟨ivs_g8_2_27, hpr_g8_2_27⟩
  | 28 => exact ⟨ivs_g8_2_28, hpr_g8_2_28⟩
  | 29 => exact ⟨ivs_g8_2_29, hpr_g8_2_29⟩
  | 30 => exact ⟨ivs_g8_2_30, hpr_g8_2_30⟩
  | 31 => exact ⟨ivs_g8_2_31, hpr_g8_2_31⟩
  | 32 => exact ⟨ivs_g8_2_32, hpr_g8_2_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
