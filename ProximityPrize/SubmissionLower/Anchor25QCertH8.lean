import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup5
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

private abbrev pB_g7_3_0 := baseRank_51_22
private abbrev pT_g7_3_0 := tailRank_51_22
private theorem hpT_g7_3_0 : buildWUTables 51 22 = (pB_g7_3_0, pT_g7_3_0) := rank_eq_51_22
private abbrev pB_g7_3_8 := baseRank_81_40
private abbrev pT_g7_3_8 := tailRank_81_40
private theorem hpT_g7_3_8 : buildWUTables 81 40 = (pB_g7_3_8, pT_g7_3_8) := rank_eq_81_40
private abbrev pB_g7_3_12 := baseRank_93_44
private abbrev pT_g7_3_12 := tailRank_93_44
private theorem hpT_g7_3_12 : buildWUTables 93 44 = (pB_g7_3_12, pT_g7_3_12) := rank_eq_93_44
private abbrev pB_g7_3_13 := baseRank_86_40
private abbrev pT_g7_3_13 := tailRank_86_40
private theorem hpT_g7_3_13 : buildWUTables 86 40 = (pB_g7_3_13, pT_g7_3_13) := rank_eq_86_40
private def pTbl_g7_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g7_3_0, pT_g7_3_0)
  | 8 => (pB_g7_3_8, pT_g7_3_8)
  | 12 => (pB_g7_3_12, pT_g7_3_12)
  | 13 => (pB_g7_3_13, pT_g7_3_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g7_3_4_8 : statsWU 280 81 40 = (414141, 66119060, 21800520, 12611537680) := groupStats_280_81_40
private def ivs_g7_3_4 : List AQInterval := [⟨8, 231, 5, 509373, 1524630, 73658872662, 71867359457, 0⟩, ⟨8, 214, 2, 1524631, 3984080, 273567168773, 273099383110, 0⟩, ⟨8, 174, 0, 3984081, 4490000, 0, 0, 0⟩]
private def mask_g7_3_4 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (414141, 66119060, 21800520, 12611537680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_4 : checkProfileCanon true 4 7 3 ivs_g7_3_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_4) (mask := mask_g7_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_4_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_5_8 : statsWU 279 81 40 = (412419, 65636900, 21707819, 12476532880) := groupStats_279_81_40
private def ivs_g7_3_5 : List AQInterval := [⟨8, 238, 5, 640444, 1757434, 54328245812, 52896111361, 0⟩, ⟨8, 199, 1, 1757435, 4490000, 353554785068, 353390477942, 0⟩]
private def mask_g7_3_5 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (412419, 65636900, 21707819, 12476532880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_5 : checkProfileCanon true 5 7 3 ivs_g7_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_5) (mask := mask_g7_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_5_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_6_8 : statsWU 278 81 40 = (410697, 65156462, 21615118, 12342490678) := groupStats_278_81_40
private def ivs_g7_3_6 : List AQInterval := [⟨8, 243, 5, 771515, 1930016, 34037238491, 32858908291, 0⟩, ⟨8, 199, 1, 1930017, 4490000, 340977328927, 340825339564, 0⟩]
private def mask_g7_3_6 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (410697, 65156462, 21615118, 12342490678)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_6 : checkProfileCanon true 6 7 3 ivs_g7_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_6) (mask := mask_g7_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_6_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_7_8 : statsWU 277 81 40 = (408975, 64677746, 21522417, 12209407630) := groupStats_277_81_40
private def ivs_g7_3_7 : List AQInterval := [⟨8, 247, 5, 902586, 2074825, 13006943296, 12016419043, 0⟩, ⟨8, 200, 1, 2074826, 4490000, 340887067096, 340741890057, 0⟩]
private def mask_g7_3_7 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (408975, 64677746, 21522417, 12209407630)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_7 : checkProfileCanon true 7 7 3 ivs_g7_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_7) (mask := mask_g7_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_7_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_8_8 : statsWU 276 81 40 = (407253, 64200752, 21429716, 12077280292) := groupStats_276_81_40
private def ivs_g7_3_8 : List AQInterval := [⟨8, 251, 5, 1033657, 2157993, 0, 0, 0⟩, ⟨8, 218, 2, 2157994, 4490000, 187496067635, 187137098351, 0⟩]
private def mask_g7_3_8 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (407253, 64200752, 21429716, 12077280292)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_8 : checkProfileCanon true 8 7 3 ivs_g7_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_8) (mask := mask_g7_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_8_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_9_8 : statsWU 275 81 40 = (405531, 63725480, 21337015, 11946105220) := groupStats_275_81_40
private def ivs_g7_3_9 : List AQInterval := [⟨8, 248, 5, 1164728, 1959786, 0, 0, 0⟩, ⟨8, 254, 4, 1959787, 3325406, 9514473166, 8726474896, 0⟩, ⟨8, 174, 0, 3325407, 4490000, 0, 0, 0⟩]
private def mask_g7_3_9 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (405531, 63725480, 21337015, 11946105220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_9 : checkProfileCanon true 9 7 3 ivs_g7_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_9) (mask := mask_g7_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_9_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_10_8 : statsWU 274 81 40 = (403809, 63251930, 21244314, 11815878970) := groupStats_274_81_40
private def ivs_g7_3_10 : List AQInterval := [⟨8, 249, 5, 1295799, 1615193, 0, 0, 0⟩, ⟨8, 243, 4, 1615194, 2668796, 62021789683, 60733651687, 0⟩, ⟨8, 186, 0, 2668797, 4490000, 444045923250, 444073562391, 0⟩]
private def mask_g7_3_10 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (403809, 63251930, 21244314, 11815878970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_10 : checkProfileCanon true 10 7 3 ivs_g7_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_10) (mask := mask_g7_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_10_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_11_13 : statsWU 289 86 40 = (475969, 78698680, 26526139, 15509093370) := groupStats_289_86_40
private def ivs_g7_3_11 : List AQInterval := [⟨13, 274, 5, 1426870, 2432595, 0, 0, 0⟩, ⟨13, 254, 3, 2432596, 3955312, 258489064374, 257649272634, 0⟩, ⟨13, 186, 0, 3955313, 4490000, 0, 0, 0⟩]
private def mask_g7_3_11 (i : Nat) : Bool := (i == 13)
private def pSt_g7_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (475969, 78698680, 26526139, 15509093370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_11 : checkProfileCanon true 11 7 3 ivs_g7_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_11) (mask := mask_g7_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_13.symm)
    (by intro i hi; unfold mask_g7_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_11_13.symm)
    (by decide +kernel)

private theorem hst_g7_3_12_13 : statsWU 288 86 40 = (474042, 78141777, 26416218, 15348148403) := groupStats_288_86_40
private def ivs_g7_3_12 : List AQInterval := [⟨13, 267, 5, 1557941, 2085940, 0, 0, 0⟩, ⟨13, 267, 4, 2085941, 3272371, 88309603749, 86958288388, 0⟩, ⟨13, 191, 0, 3272372, 4490000, 878833441298, 879404188436, 0⟩]
private def mask_g7_3_12 (i : Nat) : Bool := (i == 13)
private def pSt_g7_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (474042, 78141777, 26416218, 15348148403)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_12 : checkProfileCanon true 12 7 3 ivs_g7_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_12) (mask := mask_g7_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_13.symm)
    (by intro i hi; unfold mask_g7_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_12_13.symm)
    (by decide +kernel)

private theorem hst_g7_3_13_8 : statsWU 271 81 40 = (398643, 61841612, 20966211, 11430858712) := groupStats_271_81_40
private def ivs_g7_3_13 : List AQInterval := [⟨8, 248, 4, 1689012, 2658906, 67563254218, 65457393794, 0⟩, ⟨8, 250, 3, 2658907, 4375670, 77193739476, 76364781316, 0⟩, ⟨8, 174, 0, 4375671, 4490000, 0, 0, 0⟩]
private def mask_g7_3_13 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (398643, 61841612, 20966211, 11430858712)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_13 : checkProfileCanon true 13 7 3 ivs_g7_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_13) (mask := mask_g7_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_13_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_14_8 : statsWU 270 81 40 = (396921, 61374950, 20873510, 11304393310) := groupStats_270_81_40
private def ivs_g7_3_14 : List AQInterval := [⟨8, 255, 4, 1820083, 2975314, 47638589018, 46225430990, 0⟩, ⟨8, 221, 2, 2975315, 4490000, 135507742289, 135178198459, 0⟩]
private def mask_g7_3_14 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (396921, 61374950, 20873510, 11304393310)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_14 : checkProfileCanon true 14 7 3 ivs_g7_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_14) (mask := mask_g7_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_14_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_15_8 : statsWU 269 81 40 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_40
private def ivs_g7_3_15 : List AQInterval := [⟨8, 259, 4, 1951154, 3173257, 27319842971, 26279661773, 0⟩, ⟨8, 221, 2, 3173258, 4490000, 115913140436, 115610813719, 0⟩]
private def mask_g7_3_15 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (395199, 60910010, 20780809, 11178859510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_15 : checkProfileCanon true 15 7 3 ivs_g7_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_15) (mask := mask_g7_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_15_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_16_8 : statsWU 268 81 40 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_40
private def ivs_g7_3_16 : List AQInterval := [⟨8, 263, 4, 2082225, 3333630, 12011749518, 11204057976, 0⟩, ⟨8, 222, 2, 3333631, 4490000, 102633909764, 102341397602, 0⟩]
private def mask_g7_3_16 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_16 : checkProfileCanon true 16 7 3 ivs_g7_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_16) (mask := mask_g7_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_16_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_17_8 : statsWU 267 81 40 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_40
private def ivs_g7_3_17 : List AQInterval := [⟨8, 267, 4, 2213296, 3458875, 158280357, 0, 0⟩, ⟨8, 223, 2, 3458876, 4490000, 97293183563, 97002326546, 0⟩]
private def mask_g7_3_17 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_17 : checkProfileCanon true 17 7 3 ivs_g7_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_17) (mask := mask_g7_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_17_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_18_8 : statsWU 266 81 40 = (390033, 59525522, 20502706, 10807813282) := groupStats_266_81_40
private def ivs_g7_3_18 : List AQInterval := [⟨8, 269, 4, 2344367, 3373741, 0, 0, 0⟩, ⟨8, 225, 2, 3373742, 4490000, 143710375836, 143091127158, 0⟩]
private def mask_g7_3_18 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (390033, 59525522, 20502706, 10807813282)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_18 : checkProfileCanon true 18 7 3 ivs_g7_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_18) (mask := mask_g7_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_18_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_19_8 : statsWU 265 81 40 = (388311, 59067470, 20410005, 10685971450) := groupStats_265_81_40
private def ivs_g7_3_19 : List AQInterval := [⟨8, 266, 4, 2475438, 2866117, 0, 0, 0⟩, ⟨8, 249, 3, 2866118, 4098020, 69295453564, 68053857517, 0⟩, ⟨8, 186, 0, 4098021, 4490000, 408998763972, 408995503939, 0⟩]
private def mask_g7_3_19 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (388311, 59067470, 20410005, 10685971450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_19 : checkProfileCanon true 19 7 3 ivs_g7_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_19) (mask := mask_g7_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_19_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_20_13 : statsWU 280 86 40 = (458626, 73755925, 25536850, 14100292575) := groupStats_280_86_40
private def ivs_g7_3_20 : List AQInterval := [⟨13, 288, 4, 2606509, 3812128, 4647085285, 3703636808, 0⟩, ⟨13, 240, 2, 3812129, 4490000, 298786244776, 298245477985, 0⟩]
private def mask_g7_3_20 (i : Nat) : Bool := (i == 13)
private def pSt_g7_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (458626, 73755925, 25536850, 14100292575)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_20 : checkProfileCanon true 20 7 3 ivs_g7_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_20) (mask := mask_g7_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_13.symm)
    (by intro i hi; unfold mask_g7_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_20_13.symm)
    (by decide +kernel)

private theorem hst_g7_3_21_13 : statsWU 279 86 40 = (456699, 73216365, 25426929, 13949215775) := groupStats_279_86_40
private def ivs_g7_3_21 : List AQInterval := [⟨13, 290, 4, 2737580, 3747762, 0, 0, 0⟩, ⟨13, 264, 3, 3747763, 4490000, 0, 0, 0⟩]
private def mask_g7_3_21 (i : Nat) : Bool := (i == 13)
private def pSt_g7_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (456699, 73216365, 25426929, 13949215775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_21 : checkProfileCanon true 21 7 3 ivs_g7_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_21) (mask := mask_g7_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_13.symm)
    (by intro i hi; unfold mask_g7_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_21_13.symm)
    (by decide +kernel)

private theorem hst_g7_3_22_13 : statsWU 278 86 40 = (454772, 72678732, 25317008, 13799216168) := groupStats_278_86_40
private def ivs_g7_3_22 : List AQInterval := [⟨13, 285, 4, 2868651, 3303307, 0, 0, 0⟩, ⟨13, 266, 3, 3303308, 4490000, 83998573951, 83209886711, 0⟩]
private def mask_g7_3_22 (i : Nat) : Bool := (i == 13)
private def pSt_g7_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (454772, 72678732, 25317008, 13799216168)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_22 : checkProfileCanon true 22 7 3 ivs_g7_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_22) (mask := mask_g7_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_13.symm)
    (by intro i hi; unfold mask_g7_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_22_13.symm)
    (by decide +kernel)

private theorem hst_g7_3_23_12 : statsWU 282 93 44 = (532125, 86977500, 32012430, 16796892000) := groupStats_282_93_44
private def ivs_g7_3_23 : List AQInterval := [⟨12, 302, 4, 2999722, 4232086, 0, 0, 0⟩, ⟨12, 246, 2, 4232087, 4490000, 316197073814, 315672898524, 0⟩]
private def mask_g7_3_23 (i : Nat) : Bool := (i == 12)
private def pSt_g7_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (532125, 86977500, 32012430, 16796892000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_23 : checkProfileCanon true 23 7 3 ivs_g7_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_23) (mask := mask_g7_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_12.symm)
    (by intro i hi; unfold mask_g7_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_23_12.symm)
    (by decide +kernel)

private theorem hst_g7_3_24_12 : statsWU 281 93 44 = (529875, 86343000, 31873485, 16617963000) := groupStats_281_93_44
private def ivs_g7_3_24 : List AQInterval := [⟨12, 301, 4, 3130793, 4075169, 0, 0, 0⟩, ⟨12, 269, 3, 4075170, 4490000, 0, 0, 0⟩]
private def mask_g7_3_24 (i : Nat) : Bool := (i == 12)
private def pSt_g7_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (529875, 86343000, 31873485, 16617963000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_24 : checkProfileCanon true 24 7 3 ivs_g7_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_24) (mask := mask_g7_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_12.symm)
    (by intro i hi; unfold mask_g7_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_24_12.symm)
    (by decide +kernel)

private theorem hst_g7_3_25_0 : statsWU 155 51 22 = (90045, 8085535, 2940458, 859154075) := groupStats_155_51_22
private def ivs_g7_3_25 : List AQInterval := [⟨0, 170, 2, 3261864, 4150990, 137174730, 29155199, 0⟩, ⟨0, 174, 2, 4150991, 4318729, 0, 0, 0⟩, ⟨0, 144, 1, 4318730, 4490000, 56045249745, 55969335360, 0⟩]
private def mask_g7_3_25 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (90045, 8085535, 2940458, 859154075)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_25 : checkProfileCanon true 25 7 3 ivs_g7_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_25) (mask := mask_g7_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_25_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_26_8 : statsWU 258 81 40 = (376257, 55909322, 19761098, 9858488458) := groupStats_258_81_40
private def ivs_g7_3_26 : List AQInterval := [⟨8, 260, 3, 3392935, 4490000, 33566623121, 32768233870, 0⟩]
private def mask_g7_3_26 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376257, 55909322, 19761098, 9858488458)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_26 : checkProfileCanon true 26 7 3 ivs_g7_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_26) (mask := mask_g7_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_26_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_27_8 : statsWU 257 81 40 = (374535, 55465046, 19668397, 9743865250) := groupStats_257_81_40
private def ivs_g7_3_27 : List AQInterval := [⟨8, 259, 3, 3524006, 4490000, 16457813305, 15904677750, 0⟩]
private def mask_g7_3_27 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374535, 55465046, 19668397, 9743865250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_27 : checkProfileCanon true 27 7 3 ivs_g7_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_27) (mask := mask_g7_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_27_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_28_8 : statsWU 256 81 40 = (372813, 55022492, 19575696, 9630128872) := groupStats_256_81_40
private def ivs_g7_3_28 : List AQInterval := [⟨8, 260, 3, 3655077, 4490000, 1511853389, 903117205, 0⟩]
private def mask_g7_3_28 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (372813, 55022492, 19575696, 9630128872)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_28 : checkProfileCanon true 28 7 3 ivs_g7_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_28) (mask := mask_g7_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_28_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_29_8 : statsWU 255 81 40 = (371091, 54581660, 19482995, 9517275880) := groupStats_255_81_40
private def ivs_g7_3_29 : List AQInterval := [⟨8, 261, 3, 3786148, 4490000, 0, 0, 0⟩]
private def mask_g7_3_29 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (371091, 54581660, 19482995, 9517275880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_29 : checkProfileCanon true 29 7 3 ivs_g7_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_29) (mask := mask_g7_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_29_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_30_8 : statsWU 254 81 40 = (369369, 54142550, 19390294, 9405302830) := groupStats_254_81_40
private def ivs_g7_3_30 : List AQInterval := [⟨8, 262, 3, 3917219, 4490000, 0, 0, 0⟩]
private def mask_g7_3_30 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (369369, 54142550, 19390294, 9405302830)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_30 : checkProfileCanon true 30 7 3 ivs_g7_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_30) (mask := mask_g7_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_30_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_31_8 : statsWU 253 81 40 = (367647, 53705162, 19297593, 9294206278) := groupStats_253_81_40
private def ivs_g7_3_31 : List AQInterval := [⟨8, 265, 3, 4048290, 4490000, 0, 0, 0⟩]
private def mask_g7_3_31 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (367647, 53705162, 19297593, 9294206278)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_31 : checkProfileCanon true 31 7 3 ivs_g7_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_31) (mask := mask_g7_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_31_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_32_8 : statsWU 252 81 40 = (365925, 53269496, 19204892, 9183982780) := groupStats_252_81_40
private def ivs_g7_3_32 : List AQInterval := [⟨8, 268, 3, 4179361, 4490000, 0, 0, 0⟩]
private def mask_g7_3_32 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (365925, 53269496, 19204892, 9183982780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_32 : checkProfileCanon true 32 7 3 ivs_g7_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_32) (mask := mask_g7_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_32_8.symm)
    (by decide +kernel)

theorem groupHi_7_3_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 32) :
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
  | _ + 33 => omega

private abbrev pB_g8_3_2 := baseRank_63_28
private abbrev pT_g8_3_2 := tailRank_63_28
private theorem hpT_g8_3_2 : buildWUTables 63 28 = (pB_g8_3_2, pT_g8_3_2) := rank_eq_63_28
private abbrev pB_g8_3_8 := baseRank_80_40
private abbrev pT_g8_3_8 := tailRank_80_40
private theorem hpT_g8_3_8 : buildWUTables 80 40 = (pB_g8_3_8, pT_g8_3_8) := rank_eq_80_40
private abbrev pB_g8_3_12 := baseRank_92_44
private abbrev pT_g8_3_12 := tailRank_92_44
private theorem hpT_g8_3_12 : buildWUTables 92 44 = (pB_g8_3_12, pT_g8_3_12) := rank_eq_92_44
private abbrev pB_g8_3_13 := baseRank_85_40
private abbrev pT_g8_3_13 := tailRank_85_40
private theorem hpT_g8_3_13 : buildWUTables 85 40 = (pB_g8_3_13, pT_g8_3_13) := rank_eq_85_40
private def pTbl_g8_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (pB_g8_3_2, pT_g8_3_2)
  | 8 => (pB_g8_3_8, pT_g8_3_8)
  | 12 => (pB_g8_3_12, pT_g8_3_12)
  | 13 => (pB_g8_3_13, pT_g8_3_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_3_5_8 : statsWU 279 80 40 = (403440, 64113340, 20980520, 12181500980) := groupStats_279_80_40
private def ivs_g8_3_5 : List AQInterval := [⟨8, 232, 5, 636717, 1144835, 0, 0, 0⟩, ⟨8, 237, 4, 1144836, 2425028, 45410057145, 43382564057, 0⟩, ⟨8, 174, 0, 2425029, 4490000, 0, 0, 0⟩]
private def mask_g8_3_5 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (403440, 64113340, 20980520, 12181500980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_5 : checkProfileCanon true 5 8 3 ivs_g8_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_5) (mask := mask_g8_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_5_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_6_8 : statsWU 278 80 40 = (401759, 63644341, 20891140, 12050650259) := groupStats_278_80_40
private def ivs_g8_3_6 : List AQInterval := [⟨8, 236, 5, 767788, 1056818, 0, 0, 0⟩, ⟨8, 235, 4, 1056819, 2250821, 58291736622, 56825301375, 0⟩, ⟨8, 184, 0, 2250822, 4490000, 407414988913, 407541635906, 0⟩]
private def mask_g8_3_6 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (401759, 63644341, 20891140, 12050650259)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_6 : checkProfileCanon true 6 8 3 ivs_g8_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_6) (mask := mask_g8_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_6_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_7_8 : statsWU 277 80 40 = (400078, 63177023, 20801760, 11920735855) := groupStats_277_80_40
private def ivs_g8_3_7 : List AQInterval := [⟨8, 233, 4, 898859, 2001745, 78965733393, 77174125664, 0⟩, ⟨8, 218, 2, 2001746, 4126493, 209376260483, 208887162170, 0⟩, ⟨8, 174, 0, 4126494, 4490000, 0, 0, 0⟩]
private def mask_g8_3_7 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (400078, 63177023, 20801760, 11920735855)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_7 : checkProfileCanon true 7 8 3 ivs_g8_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_7) (mask := mask_g8_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_7_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_8_8 : statsWU 276 80 40 = (398397, 62711386, 20712380, 11791754406) := groupStats_276_80_40
private def ivs_g8_3_8 : List AQInterval := [⟨8, 241, 4, 1029930, 2315716, 64790709558, 63392877329, 0⟩, ⟨8, 203, 1, 2315717, 4490000, 323972655046, 323773297575, 0⟩]
private def mask_g8_3_8 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (398397, 62711386, 20712380, 11791754406)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_8 : checkProfileCanon true 8 8 3 ivs_g8_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_8) (mask := mask_g8_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_8_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_9_8 : statsWU 275 80 40 = (396716, 62247430, 20623000, 11663702550) := groupStats_275_80_40
private def ivs_g8_3_9 : List AQInterval := [⟨8, 245, 4, 1161001, 2515954, 44874334831, 43744509956, 0⟩, ⟨8, 201, 1, 2515955, 4490000, 311179848554, 311068919032, 0⟩]
private def mask_g8_3_9 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (396716, 62247430, 20623000, 11663702550)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_9 : checkProfileCanon true 9 8 3 ivs_g8_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_9) (mask := mask_g8_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_9_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_10_8 : statsWU 274 80 40 = (395035, 61785155, 20533620, 11536576925) := groupStats_274_80_40
private def ivs_g8_3_10 : List AQInterval := [⟨8, 249, 4, 1292072, 2681478, 29095063603, 28156451138, 0⟩, ⟨8, 202, 1, 2681479, 4490000, 289311355420, 289167414068, 0⟩]
private def mask_g8_3_10 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (395035, 61785155, 20533620, 11536576925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_10 : checkProfileCanon true 10 8 3 ivs_g8_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_10) (mask := mask_g8_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_10_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_11_8 : statsWU 273 80 40 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_40
private def ivs_g8_3_11 : List AQInterval := [⟨8, 252, 4, 1423143, 2825178, 11138276067, 10342694237, 0⟩, ⟨8, 203, 1, 2825179, 4490000, 284937473231, 284784897096, 0⟩]
private def mask_g8_3_11 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_11 : checkProfileCanon true 11 8 3 ivs_g8_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_11) (mask := mask_g8_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_11_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_12_8 : statsWU 272 80 40 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_40
private def ivs_g8_3_12 : List AQInterval := [⟨8, 256, 4, 1554214, 2941251, 496434852, 0, 0⟩, ⟨8, 205, 1, 2941252, 4490000, 288525027968, 288344854904, 0⟩]
private def mask_g8_3_12 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_12 : checkProfileCanon true 12 8 3 ivs_g8_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_12) (mask := mask_g8_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_12_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_13_8 : statsWU 271 80 40 = (389992, 60408416, 20265480, 11160723816) := groupStats_271_80_40
private def ivs_g8_3_13 : List AQInterval := [⟨8, 258, 4, 1685285, 2863704, 0, 0, 0⟩, ⟨8, 222, 2, 2863705, 4490000, 116554233045, 116207315942, 0⟩]
private def mask_g8_3_13 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389992, 60408416, 20265480, 11160723816)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_13 : checkProfileCanon true 13 8 3 ivs_g8_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_13) (mask := mask_g8_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_13_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_14_8 : statsWU 270 80 40 = (388311, 59952865, 20176100, 11037269495) := groupStats_270_80_40
private def ivs_g8_3_14 : List AQInterval := [⟨8, 253, 4, 1816356, 2436263, 0, 0, 0⟩, ⟨8, 247, 3, 2436264, 3978698, 62705203426, 61726834020, 0⟩, ⟨8, 174, 0, 3978699, 4490000, 0, 0, 0⟩]
private def mask_g8_3_14 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (388311, 59952865, 20176100, 11037269495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_14 : checkProfileCanon true 14 8 3 ivs_g8_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_14) (mask := mask_g8_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_14_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_15_13 : statsWU 285 85 40 = (459241, 74902490, 25310735, 14558147160) := groupStats_285_85_40
private def ivs_g8_3_15 : List AQInterval := [⟨13, 276, 4, 1947427, 3291181, 10090139750, 9157646586, 0⟩, ⟨13, 235, 2, 3291182, 4490000, 277418766001, 277038210766, 0⟩]
private def mask_g8_3_15 (i : Nat) : Bool := (i == 13)
private def pSt_g8_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (459241, 74902490, 25310735, 14558147160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_15 : checkProfileCanon true 15 8 3 ivs_g8_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_15) (mask := mask_g8_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_13.symm)
    (by intro i hi; unfold mask_g8_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_15_13.symm)
    (by decide +kernel)

private theorem hst_g8_3_16_13 : statsWU 284 85 40 = (457355, 74364980, 25204340, 14404956810) := groupStats_284_85_40
private def ivs_g8_3_16 : List AQInterval := [⟨13, 280, 4, 2078498, 3324078, 0, 0, 0⟩, ⟨13, 237, 2, 3324079, 4490000, 300424219665, 299933368523, 0⟩]
private def mask_g8_3_16 (i : Nat) : Bool := (i == 13)
private def pSt_g8_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (457355, 74364980, 25204340, 14404956810)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_16 : checkProfileCanon true 16 8 3 ivs_g8_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_16) (mask := mask_g8_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_13.symm)
    (by intro i hi; unfold mask_g8_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_16_13.symm)
    (by decide +kernel)

private theorem hst_g8_3_17_13 : statsWU 283 85 40 = (455469, 73829356, 25097945, 14252839594) := groupStats_283_85_40
private def ivs_g8_3_17 : List AQInterval := [⟨13, 275, 4, 2209569, 3084450, 0, 0, 0⟩, ⟨13, 264, 3, 3084451, 4490000, 0, 0, 0⟩]
private def mask_g8_3_17 (i : Nat) : Bool := (i == 13)
private def pSt_g8_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (455469, 73829356, 25097945, 14252839594)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_17 : checkProfileCanon true 17 8 3 ivs_g8_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_17) (mask := mask_g8_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_13.symm)
    (by intro i hi; unfold mask_g8_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_17_13.symm)
    (by decide +kernel)

private theorem hst_g8_3_18_13 : statsWU 282 85 40 = (453583, 73295618, 24991550, 14101791740) := groupStats_282_85_40
private def ivs_g8_3_18 : List AQInterval := [⟨13, 275, 4, 2340640, 2734718, 0, 0, 0⟩, ⟨13, 258, 3, 2734719, 3798150, 181258018786, 179499104720, 0⟩, ⟨13, 238, 2, 3798151, 4490000, 188864109547, 188519816873, 0⟩]
private def mask_g8_3_18 (i : Nat) : Bool := (i == 13)
private def pSt_g8_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (453583, 73295618, 24991550, 14101791740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_18 : checkProfileCanon true 18 8 3 ivs_g8_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_18) (mask := mask_g8_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_13.symm)
    (by intro i hi; unfold mask_g8_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_18_13.symm)
    (by decide +kernel)

private theorem hst_g8_3_19_12 : statsWU 286 92 44 = (531405, 87806775, 31664250, 17178408975) := groupStats_286_92_44
private def ivs_g8_3_19 : List AQInterval := [⟨12, 292, 4, 2471711, 3697028, 0, 0, 0⟩, ⟨12, 243, 2, 3697029, 4490000, 399749094466, 397994976381, 0⟩]
private def mask_g8_3_19 (i : Nat) : Bool := (i == 12)
private def pSt_g8_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (531405, 87806775, 31664250, 17178408975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_19 : checkProfileCanon true 19 8 3 ivs_g8_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_19) (mask := mask_g8_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_12.symm)
    (by intro i hi; unfold mask_g8_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_19_12.symm)
    (by decide +kernel)

private theorem hst_g8_3_20_12 : statsWU 285 92 44 = (529200, 87176145, 31529490, 16998048795) := groupStats_285_92_44
private def ivs_g8_3_20 : List AQInterval := [⟨12, 286, 4, 2602782, 3403116, 0, 0, 0⟩, ⟨12, 268, 3, 3403117, 4490000, 0, 0, 0⟩]
private def mask_g8_3_20 (i : Nat) : Bool := (i == 12)
private def pSt_g8_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (529200, 87176145, 31529490, 16998048795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_20 : checkProfileCanon true 20 8 3 ivs_g8_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_20) (mask := mask_g8_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_12.symm)
    (by intro i hi; unfold mask_g8_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_20_12.symm)
    (by decide +kernel)

private theorem hst_g8_3_21_8 : statsWU 263 80 40 = (376544, 56811076, 19550440, 10198364764) := groupStats_263_80_40
private def ivs_g8_3_21 : List AQInterval := [⟨8, 254, 3, 2733853, 3986497, 58357189526, 56991129219, 0⟩, ⟨8, 227, 2, 3986498, 4490000, 42743689809, 42431933712, 0⟩]
private def mask_g8_3_21 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376544, 56811076, 19550440, 10198364764)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_21 : checkProfileCanon true 21 8 3 ivs_g8_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_21) (mask := mask_g8_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_21_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_22_8 : statsWU 262 80 40 = (374863, 56368973, 19461060, 10082091675) := groupStats_262_80_40
private def ivs_g8_3_22 : List AQInterval := [⟨8, 260, 3, 2864924, 4329626, 43915419884, 42920308932, 0⟩, ⟨8, 228, 2, 4329627, 4490000, 15456299841, 15230139805, 0⟩]
private def mask_g8_3_22 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374863, 56368973, 19461060, 10082091675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_22 : checkProfileCanon true 22 8 3 ivs_g8_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_22) (mask := mask_g8_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_22_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_23_8 : statsWU 261 80 40 = (373182, 55928551, 19371680, 9966701111) := groupStats_261_80_40
private def ivs_g8_3_23 : List AQInterval := [⟨8, 261, 3, 2995995, 4490000, 17960390587, 17198589737, 0⟩]
private def mask_g8_3_23 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (373182, 55928551, 19371680, 9966701111)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_23 : checkProfileCanon true 23 8 3 ivs_g8_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_23) (mask := mask_g8_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_23_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_24_8 : statsWU 260 80 40 = (371501, 55489810, 19282300, 9852189710) := groupStats_260_80_40
private def ivs_g8_3_24 : List AQInterval := [⟨8, 260, 3, 3127066, 4490000, 0, 0, 0⟩]
private def mask_g8_3_24 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (371501, 55489810, 19282300, 9852189710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_24 : checkProfileCanon true 24 8 3 ivs_g8_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_24) (mask := mask_g8_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_24_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_25_8 : statsWU 259 80 40 = (369820, 55052750, 19192920, 9738554110) := groupStats_259_80_40
private def ivs_g8_3_25 : List AQInterval := [⟨8, 262, 3, 3258137, 4490000, 0, 0, 0⟩]
private def mask_g8_3_25 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (369820, 55052750, 19192920, 9738554110)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_25 : checkProfileCanon true 25 8 3 ivs_g8_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_25) (mask := mask_g8_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_25_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_26_8 : statsWU 258 80 40 = (368139, 54617371, 19103540, 9625790949) := groupStats_258_80_40
private def ivs_g8_3_26 : List AQInterval := [⟨8, 263, 3, 3389208, 4490000, 0, 0, 0⟩]
private def mask_g8_3_26 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (368139, 54617371, 19103540, 9625790949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_26 : checkProfileCanon true 26 8 3 ivs_g8_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_26) (mask := mask_g8_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_26_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_27_8 : statsWU 257 80 40 = (366458, 54183673, 19014160, 9513896865) := groupStats_257_80_40
private def ivs_g8_3_27 : List AQInterval := [⟨8, 265, 3, 3520279, 4490000, 0, 0, 0⟩]
private def mask_g8_3_27 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (366458, 54183673, 19014160, 9513896865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_27 : checkProfileCanon true 27 8 3 ivs_g8_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_27) (mask := mask_g8_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_27_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_28_8 : statsWU 256 80 40 = (364777, 53751656, 18924780, 9402868496) := groupStats_256_80_40
private def ivs_g8_3_28 : List AQInterval := [⟨8, 268, 3, 3651350, 4490000, 0, 0, 0⟩]
private def mask_g8_3_28 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (364777, 53751656, 18924780, 9402868496)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_28 : checkProfileCanon true 28 8 3 ivs_g8_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_28) (mask := mask_g8_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_28_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_29_2 : statsWU 181 63 28 = (157122, 16601340, 6352276, 2064559938) := groupStats_181_63_28
private def ivs_g8_3_29 : List AQInterval := [⟨2, 192, 2, 3782421, 4490000, 0, 0, 0⟩]
private def mask_g8_3_29 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (157122, 16601340, 6352276, 2064559938)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_29 : checkProfileCanon true 29 8 3 ivs_g8_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_29) (mask := mask_g8_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_29_2.symm)
    (by decide +kernel)

private theorem hst_g8_3_30_2 : statsWU 180 63 28 = (156078, 16412376, 6308834, 2030357454) := groupStats_180_63_28
private def ivs_g8_3_30 : List AQInterval := [⟨2, 192, 2, 3913492, 4490000, 0, 0, 0⟩]
private def mask_g8_3_30 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (156078, 16412376, 6308834, 2030357454)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_30 : checkProfileCanon true 30 8 3 ivs_g8_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_30) (mask := mask_g8_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_30_2.symm)
    (by decide +kernel)

private theorem hst_g8_3_31_2 : statsWU 179 63 28 = (155034, 16224456, 6265392, 1996531854) := groupStats_179_63_28
private def ivs_g8_3_31 : List AQInterval := [⟨2, 193, 2, 4044563, 4490000, 0, 0, 0⟩]
private def mask_g8_3_31 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (155034, 16224456, 6265392, 1996531854)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_31 : checkProfileCanon true 31 8 3 ivs_g8_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_31) (mask := mask_g8_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_31_2.symm)
    (by decide +kernel)

private theorem hst_g8_3_32_2 : statsWU 178 63 28 = (153990, 16037580, 6221950, 1963081050) := groupStats_178_63_28
private def ivs_g8_3_32 : List AQInterval := [⟨2, 194, 2, 4175634, 4490000, 0, 0, 0⟩]
private def mask_g8_3_32 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (153990, 16037580, 6221950, 1963081050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_32 : checkProfileCanon true 32 8 3 ivs_g8_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_32) (mask := mask_g8_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_32_2.symm)
    (by decide +kernel)

theorem groupHi_8_3_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 8 3 ivs = true := by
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
  | _ + 33 => omega

end Koala7000.Anchor25QCert
