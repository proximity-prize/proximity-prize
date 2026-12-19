import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup25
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

private abbrev pB_g7_1_8 := baseRank_81_42
private abbrev pT_g7_1_8 := tailRank_81_42
private theorem hpT_g7_1_8 : buildWUTables 81 42 = (pB_g7_1_8, pT_g7_1_8) := rank_eq_81_42
private abbrev pB_g7_1_12 := baseRank_93_46
private abbrev pT_g7_1_12 := tailRank_93_46
private theorem hpT_g7_1_12 : buildWUTables 93 46 = (pB_g7_1_12, pT_g7_1_12) := rank_eq_93_46
private abbrev pB_g7_1_13 := baseRank_86_42
private abbrev pT_g7_1_13 := tailRank_86_42
private theorem hpT_g7_1_13 : buildWUTables 86 42 = (pB_g7_1_13, pT_g7_1_13) := rank_eq_86_42
private def pTbl_g7_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 8 => (pB_g7_1_8, pT_g7_1_8)
  | 12 => (pB_g7_1_12, pT_g7_1_12)
  | 13 => (pB_g7_1_13, pT_g7_1_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g7_1_6_8 : statsWU 278 81 42 = (410697, 65156462, 21615118, 12342490678) := groupStats_278_81_42
private def ivs_g7_1_6 : List AQInterval := [⟨8, 243, 5, 771515, 1930016, 34037238491, 32858908291, 0⟩, ⟨8, 199, 1, 1930017, 4490000, 340977328927, 340825339564, 0⟩]
private def mask_g7_1_6 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (410697, 65156462, 21615118, 12342490678)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_6 : checkProfileCanon true 6 7 1 ivs_g7_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_6) (mask := mask_g7_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_6_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_7_8 : statsWU 277 81 42 = (408975, 64677746, 21522417, 12209407630) := groupStats_277_81_42
private def ivs_g7_1_7 : List AQInterval := [⟨8, 247, 5, 902586, 2074825, 13006943296, 12016419043, 0⟩, ⟨8, 200, 1, 2074826, 4490000, 340887067096, 340741890057, 0⟩]
private def mask_g7_1_7 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (408975, 64677746, 21522417, 12209407630)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_7 : checkProfileCanon true 7 7 1 ivs_g7_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_7) (mask := mask_g7_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_7_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_8_8 : statsWU 276 81 42 = (407253, 64200752, 21429716, 12077280292) := groupStats_276_81_42
private def ivs_g7_1_8 : List AQInterval := [⟨8, 251, 5, 1033657, 2157993, 0, 0, 0⟩, ⟨8, 218, 2, 2157994, 4490000, 187496067635, 187137098351, 0⟩]
private def mask_g7_1_8 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (407253, 64200752, 21429716, 12077280292)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_8 : checkProfileCanon true 8 7 1 ivs_g7_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_8) (mask := mask_g7_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_8_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_9_8 : statsWU 275 81 42 = (405531, 63725480, 21337015, 11946105220) := groupStats_275_81_42
private def ivs_g7_1_9 : List AQInterval := [⟨8, 248, 5, 1164728, 1959786, 0, 0, 0⟩, ⟨8, 254, 4, 1959787, 3325406, 9514473166, 8726474896, 0⟩, ⟨8, 174, 0, 3325407, 4490000, 0, 0, 0⟩]
private def mask_g7_1_9 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (405531, 63725480, 21337015, 11946105220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_9 : checkProfileCanon true 9 7 1 ivs_g7_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_9) (mask := mask_g7_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_9_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_10_8 : statsWU 274 81 42 = (403809, 63251930, 21244314, 11815878970) := groupStats_274_81_42
private def ivs_g7_1_10 : List AQInterval := [⟨8, 249, 5, 1295799, 1615193, 0, 0, 0⟩, ⟨8, 243, 4, 1615194, 2668796, 62021789683, 60733651687, 0⟩, ⟨8, 186, 0, 2668797, 4490000, 444045923250, 444073562391, 0⟩]
private def mask_g7_1_10 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (403809, 63251930, 21244314, 11815878970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_10 : checkProfileCanon true 10 7 1 ivs_g7_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_10) (mask := mask_g7_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_10_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_11_13 : statsWU 289 86 42 = (477945, 79026690, 26692852, 15573589500) := groupStats_289_86_42
private def ivs_g7_1_11 : List AQInterval := [⟨13, 272, 5, 1426870, 2536686, 2379861335, 1216497652, 0⟩, ⟨13, 234, 2, 2536687, 4486277, 566398643046, 565555359966, 0⟩, ⟨13, 186, 0, 4486278, 4490000, 0, 0, 0⟩]
private def mask_g7_1_11 (i : Nat) : Bool := (i == 13)
private def pSt_g7_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (477945, 79026690, 26692852, 15573589500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_11 : checkProfileCanon true 11 7 1 ivs_g7_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_11) (mask := mask_g7_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_13.symm)
    (by intro i hi; unfold mask_g7_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_11_13.symm)
    (by decide +kernel)

private theorem hst_g7_1_12_13 : statsWU 288 86 42 = (476010, 78467475, 26582256, 15411976365) := groupStats_288_86_42
private def ivs_g7_1_12 : List AQInterval := [⟨13, 278, 5, 1557941, 2557733, 0, 0, 0⟩, ⟨13, 256, 3, 2557734, 4060611, 263783410651, 262755393539, 0⟩, ⟨13, 186, 0, 4060612, 4490000, 0, 0, 0⟩]
private def mask_g7_1_12 (i : Nat) : Bool := (i == 13)
private def pSt_g7_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (476010, 78467475, 26582256, 15411976365)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_12 : checkProfileCanon true 12 7 1 ivs_g7_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_12) (mask := mask_g7_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_13.symm)
    (by intro i hi; unfold mask_g7_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_12_13.symm)
    (by decide +kernel)

private theorem hst_g7_1_13_8 : statsWU 271 81 42 = (398643, 61841612, 20966211, 11430858712) := groupStats_271_81_42
private def ivs_g7_1_13 : List AQInterval := [⟨8, 248, 4, 1689012, 2658906, 67563254218, 65457393794, 0⟩, ⟨8, 250, 3, 2658907, 4375670, 77193739476, 76364781316, 0⟩, ⟨8, 174, 0, 4375671, 4490000, 0, 0, 0⟩]
private def mask_g7_1_13 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (398643, 61841612, 20966211, 11430858712)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_13 : checkProfileCanon true 13 7 1 ivs_g7_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_13) (mask := mask_g7_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_13_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_14_8 : statsWU 270 81 42 = (396921, 61374950, 20873510, 11304393310) := groupStats_270_81_42
private def ivs_g7_1_14 : List AQInterval := [⟨8, 255, 4, 1820083, 2975314, 47638589018, 46225430990, 0⟩, ⟨8, 221, 2, 2975315, 4490000, 135507742289, 135178198459, 0⟩]
private def mask_g7_1_14 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (396921, 61374950, 20873510, 11304393310)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_14 : checkProfileCanon true 14 7 1 ivs_g7_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_14) (mask := mask_g7_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_14_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_15_8 : statsWU 269 81 42 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_42
private def ivs_g7_1_15 : List AQInterval := [⟨8, 259, 4, 1951154, 3173257, 27319842971, 26279661773, 0⟩, ⟨8, 221, 2, 3173258, 4490000, 115913140436, 115610813719, 0⟩]
private def mask_g7_1_15 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (395199, 60910010, 20780809, 11178859510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_15 : checkProfileCanon true 15 7 1 ivs_g7_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_15) (mask := mask_g7_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_15_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_16_8 : statsWU 268 81 42 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_42
private def ivs_g7_1_16 : List AQInterval := [⟨8, 263, 4, 2082225, 3333630, 12011749518, 11204057976, 0⟩, ⟨8, 222, 2, 3333631, 4490000, 102633909764, 102341397602, 0⟩]
private def mask_g7_1_16 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_16 : checkProfileCanon true 16 7 1 ivs_g7_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_16) (mask := mask_g7_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_16_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_17_8 : statsWU 267 81 42 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_42
private def ivs_g7_1_17 : List AQInterval := [⟨8, 267, 4, 2213296, 3458875, 158280357, 0, 0⟩, ⟨8, 223, 2, 3458876, 4490000, 97293183563, 97002326546, 0⟩]
private def mask_g7_1_17 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_17 : checkProfileCanon true 17 7 1 ivs_g7_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_17) (mask := mask_g7_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_17_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_18_8 : statsWU 266 81 42 = (390033, 59525522, 20502706, 10807813282) := groupStats_266_81_42
private def ivs_g7_1_18 : List AQInterval := [⟨8, 269, 4, 2344367, 3373741, 0, 0, 0⟩, ⟨8, 225, 2, 3373742, 4490000, 143710375836, 143091127158, 0⟩]
private def mask_g7_1_18 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (390033, 59525522, 20502706, 10807813282)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_18 : checkProfileCanon true 18 7 1 ivs_g7_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_18) (mask := mask_g7_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_18_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_19_8 : statsWU 265 81 42 = (388311, 59067470, 20410005, 10685971450) := groupStats_265_81_42
private def ivs_g7_1_19 : List AQInterval := [⟨8, 266, 4, 2475438, 2866117, 0, 0, 0⟩, ⟨8, 249, 3, 2866118, 4098020, 69295453564, 68053857517, 0⟩, ⟨8, 186, 0, 4098021, 4490000, 408998763972, 408995503939, 0⟩]
private def mask_g7_1_19 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (388311, 59067470, 20410005, 10685971450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_19 : checkProfileCanon true 19 7 1 ivs_g7_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_19) (mask := mask_g7_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_19_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_20_13 : statsWU 280 86 42 = (460530, 74063415, 25697488, 14158940025) := groupStats_280_86_42
private def ivs_g7_1_20 : List AQInterval := [⟨13, 286, 4, 2606509, 3816825, 18599783407, 17649675860, 0⟩, ⟨13, 240, 2, 3816826, 4490000, 317492579230, 316949063464, 0⟩]
private def mask_g7_1_20 (i : Nat) : Bool := (i == 13)
private def pSt_g7_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (460530, 74063415, 25697488, 14158940025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_20 : checkProfileCanon true 20 7 1 ivs_g7_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_20) (mask := mask_g7_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_13.symm)
    (by intro i hi; unfold mask_g7_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_20_13.symm)
    (by decide +kernel)

private theorem hst_g7_1_21_13 : statsWU 279 86 42 = (458595, 73521615, 25586892, 14007236025) := groupStats_279_86_42
private def ivs_g7_1_21 : List AQInterval := [⟨13, 291, 4, 2737580, 3927692, 8224861118, 7273555334, 0⟩, ⟨13, 241, 2, 3927693, 4490000, 310896597904, 310382665193, 0⟩]
private def mask_g7_1_21 (i : Nat) : Bool := (i == 13)
private def pSt_g7_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (458595, 73521615, 25586892, 14007236025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_21 : checkProfileCanon true 21 7 1 ivs_g7_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_21) (mask := mask_g7_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_13.symm)
    (by intro i hi; unfold mask_g7_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_21_13.symm)
    (by decide +kernel)

private theorem hst_g7_1_22_13 : statsWU 278 86 42 = (456660, 72981750, 25476296, 13856613690) := groupStats_278_86_42
private def ivs_g7_1_22 : List AQInterval := [⟨13, 293, 4, 2868651, 3872957, 0, 0, 0⟩, ⟨13, 264, 3, 3872958, 4490000, 0, 0, 0⟩]
private def mask_g7_1_22 (i : Nat) : Bool := (i == 13)
private def pSt_g7_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (456660, 72981750, 25476296, 13856613690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_22 : checkProfileCanon true 22 7 1 ivs_g7_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_22) (mask := mask_g7_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_13.symm)
    (by intro i hi; unfold mask_g7_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_22_13.symm)
    (by decide +kernel)

private theorem hst_g7_1_23_13 : statsWU 277 86 42 = (454725, 72443820, 25365700, 13707069150) := groupStats_277_86_42
private def ivs_g7_1_23 : List AQInterval := [⟨13, 289, 4, 2999722, 3394557, 0, 0, 0⟩, ⟨13, 266, 3, 3394558, 4490000, 83118016710, 82304560948, 0⟩]
private def mask_g7_1_23 (i : Nat) : Bool := (i == 13)
private def pSt_g7_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (454725, 72443820, 25365700, 13707069150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_23 : checkProfileCanon true 23 7 1 ivs_g7_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_23) (mask := mask_g7_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_13.symm)
    (by intro i hi; unfold mask_g7_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_23_13.symm)
    (by decide +kernel)

private theorem hst_g7_1_24_12 : statsWU 281 93 46 = (531288, 86574376, 32003240, 16662381344) := groupStats_281_93_46
private def ivs_g7_1_24 : List AQInterval := [⟨12, 306, 4, 3130793, 4314197, 0, 0, 0⟩, ⟨12, 247, 2, 4314198, 4490000, 336720746429, 335808741990, 0⟩]
private def mask_g7_1_24 (i : Nat) : Bool := (i == 12)
private def pSt_g7_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (531288, 86574376, 32003240, 16662381344)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_24 : checkProfileCanon true 24 7 1 ivs_g7_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_24) (mask := mask_g7_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_12.symm)
    (by intro i hi; unfold mask_g7_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_24_12.symm)
    (by decide +kernel)

private theorem hst_g7_1_25_12 : statsWU 280 93 46 = (529032, 85940440, 31863744, 16484245328) := groupStats_280_93_46
private def ivs_g7_1_25 : List AQInterval := [⟨12, 299, 4, 3261864, 3996327, 0, 0, 0⟩, ⟨12, 269, 3, 3996328, 4490000, 0, 0, 0⟩]
private def mask_g7_1_25 (i : Nat) : Bool := (i == 12)
private def pSt_g7_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (529032, 85940440, 31863744, 16484245328)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_25 : checkProfileCanon true 25 7 1 ivs_g7_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_25) (mask := mask_g7_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_12.symm)
    (by intro i hi; unfold mask_g7_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_25_12.symm)
    (by decide +kernel)

private theorem hst_g7_1_26_8 : statsWU 258 81 42 = (376257, 55909322, 19761098, 9858488458) := groupStats_258_81_42
private def ivs_g7_1_26 : List AQInterval := [⟨8, 260, 3, 3392935, 4490000, 33566623121, 32768233870, 0⟩]
private def mask_g7_1_26 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376257, 55909322, 19761098, 9858488458)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_26 : checkProfileCanon true 26 7 1 ivs_g7_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_26) (mask := mask_g7_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_26_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_27_8 : statsWU 257 81 42 = (374535, 55465046, 19668397, 9743865250) := groupStats_257_81_42
private def ivs_g7_1_27 : List AQInterval := [⟨8, 259, 3, 3524006, 4490000, 16457813305, 15904677750, 0⟩]
private def mask_g7_1_27 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374535, 55465046, 19668397, 9743865250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_27 : checkProfileCanon true 27 7 1 ivs_g7_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_27) (mask := mask_g7_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_27_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_28_8 : statsWU 256 81 42 = (372813, 55022492, 19575696, 9630128872) := groupStats_256_81_42
private def ivs_g7_1_28 : List AQInterval := [⟨8, 260, 3, 3655077, 4490000, 1511853389, 903117205, 0⟩]
private def mask_g7_1_28 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (372813, 55022492, 19575696, 9630128872)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_28 : checkProfileCanon true 28 7 1 ivs_g7_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_28) (mask := mask_g7_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_28_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_29_8 : statsWU 255 81 42 = (371091, 54581660, 19482995, 9517275880) := groupStats_255_81_42
private def ivs_g7_1_29 : List AQInterval := [⟨8, 261, 3, 3786148, 4490000, 0, 0, 0⟩]
private def mask_g7_1_29 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (371091, 54581660, 19482995, 9517275880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_29 : checkProfileCanon true 29 7 1 ivs_g7_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_29) (mask := mask_g7_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_29_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_30_8 : statsWU 254 81 42 = (369369, 54142550, 19390294, 9405302830) := groupStats_254_81_42
private def ivs_g7_1_30 : List AQInterval := [⟨8, 262, 3, 3917219, 4490000, 0, 0, 0⟩]
private def mask_g7_1_30 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (369369, 54142550, 19390294, 9405302830)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_30 : checkProfileCanon true 30 7 1 ivs_g7_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_30) (mask := mask_g7_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_30_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_31_8 : statsWU 253 81 42 = (367647, 53705162, 19297593, 9294206278) := groupStats_253_81_42
private def ivs_g7_1_31 : List AQInterval := [⟨8, 265, 3, 4048290, 4490000, 0, 0, 0⟩]
private def mask_g7_1_31 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (367647, 53705162, 19297593, 9294206278)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_31 : checkProfileCanon true 31 7 1 ivs_g7_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_31) (mask := mask_g7_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_31_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_32_8 : statsWU 252 81 42 = (365925, 53269496, 19204892, 9183982780) := groupStats_252_81_42
private def ivs_g7_1_32 : List AQInterval := [⟨8, 268, 3, 4179361, 4490000, 0, 0, 0⟩]
private def mask_g7_1_32 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (365925, 53269496, 19204892, 9183982780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_32 : checkProfileCanon true 32 7 1 ivs_g7_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_32) (mask := mask_g7_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_32_8.symm)
    (by decide +kernel)

theorem groupHi_7_1_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 7 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g7_1_6, hpr_g7_1_6⟩
  | 7 => exact ⟨ivs_g7_1_7, hpr_g7_1_7⟩
  | 8 => exact ⟨ivs_g7_1_8, hpr_g7_1_8⟩
  | 9 => exact ⟨ivs_g7_1_9, hpr_g7_1_9⟩
  | 10 => exact ⟨ivs_g7_1_10, hpr_g7_1_10⟩
  | 11 => exact ⟨ivs_g7_1_11, hpr_g7_1_11⟩
  | 12 => exact ⟨ivs_g7_1_12, hpr_g7_1_12⟩
  | 13 => exact ⟨ivs_g7_1_13, hpr_g7_1_13⟩
  | 14 => exact ⟨ivs_g7_1_14, hpr_g7_1_14⟩
  | 15 => exact ⟨ivs_g7_1_15, hpr_g7_1_15⟩
  | 16 => exact ⟨ivs_g7_1_16, hpr_g7_1_16⟩
  | 17 => exact ⟨ivs_g7_1_17, hpr_g7_1_17⟩
  | 18 => exact ⟨ivs_g7_1_18, hpr_g7_1_18⟩
  | 19 => exact ⟨ivs_g7_1_19, hpr_g7_1_19⟩
  | 20 => exact ⟨ivs_g7_1_20, hpr_g7_1_20⟩
  | 21 => exact ⟨ivs_g7_1_21, hpr_g7_1_21⟩
  | 22 => exact ⟨ivs_g7_1_22, hpr_g7_1_22⟩
  | 23 => exact ⟨ivs_g7_1_23, hpr_g7_1_23⟩
  | 24 => exact ⟨ivs_g7_1_24, hpr_g7_1_24⟩
  | 25 => exact ⟨ivs_g7_1_25, hpr_g7_1_25⟩
  | 26 => exact ⟨ivs_g7_1_26, hpr_g7_1_26⟩
  | 27 => exact ⟨ivs_g7_1_27, hpr_g7_1_27⟩
  | 28 => exact ⟨ivs_g7_1_28, hpr_g7_1_28⟩
  | 29 => exact ⟨ivs_g7_1_29, hpr_g7_1_29⟩
  | 30 => exact ⟨ivs_g7_1_30, hpr_g7_1_30⟩
  | 31 => exact ⟨ivs_g7_1_31, hpr_g7_1_31⟩
  | 32 => exact ⟨ivs_g7_1_32, hpr_g7_1_32⟩
  | _ + 33 => omega

private abbrev pB_g8_1_2 := baseRank_63_30
private abbrev pT_g8_1_2 := tailRank_63_30
private theorem hpT_g8_1_2 : buildWUTables 63 30 = (pB_g8_1_2, pT_g8_1_2) := rank_eq_63_30
private abbrev pB_g8_1_8 := baseRank_80_42
private abbrev pT_g8_1_8 := tailRank_80_42
private theorem hpT_g8_1_8 : buildWUTables 80 42 = (pB_g8_1_8, pT_g8_1_8) := rank_eq_80_42
private abbrev pB_g8_1_12 := baseRank_92_46
private abbrev pT_g8_1_12 := tailRank_92_46
private theorem hpT_g8_1_12 : buildWUTables 92 46 = (pB_g8_1_12, pT_g8_1_12) := rank_eq_92_46
private abbrev pB_g8_1_13 := baseRank_85_42
private abbrev pT_g8_1_13 := tailRank_85_42
private theorem hpT_g8_1_13 : buildWUTables 85 42 = (pB_g8_1_13, pT_g8_1_13) := rank_eq_85_42
private def pTbl_g8_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (pB_g8_1_2, pT_g8_1_2)
  | 8 => (pB_g8_1_8, pT_g8_1_8)
  | 12 => (pB_g8_1_12, pT_g8_1_12)
  | 13 => (pB_g8_1_13, pT_g8_1_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_1_7_8 : statsWU 277 80 42 = (400078, 63177023, 20801760, 11920735855) := groupStats_277_80_42
private def ivs_g8_1_7 : List AQInterval := [⟨8, 233, 4, 898859, 2001745, 78965733393, 77174125664, 0⟩, ⟨8, 218, 2, 2001746, 4126493, 209376260483, 208887162170, 0⟩, ⟨8, 174, 0, 4126494, 4490000, 0, 0, 0⟩]
private def mask_g8_1_7 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (400078, 63177023, 20801760, 11920735855)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_7 : checkProfileCanon true 7 8 1 ivs_g8_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_7) (mask := mask_g8_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_7_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_8_8 : statsWU 276 80 42 = (398397, 62711386, 20712380, 11791754406) := groupStats_276_80_42
private def ivs_g8_1_8 : List AQInterval := [⟨8, 241, 4, 1029930, 2315716, 64790709558, 63392877329, 0⟩, ⟨8, 203, 1, 2315717, 4490000, 323972655046, 323773297575, 0⟩]
private def mask_g8_1_8 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (398397, 62711386, 20712380, 11791754406)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_8 : checkProfileCanon true 8 8 1 ivs_g8_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_8) (mask := mask_g8_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_8_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_9_8 : statsWU 275 80 42 = (396716, 62247430, 20623000, 11663702550) := groupStats_275_80_42
private def ivs_g8_1_9 : List AQInterval := [⟨8, 245, 4, 1161001, 2515954, 44874334831, 43744509956, 0⟩, ⟨8, 201, 1, 2515955, 4490000, 311179848554, 311068919032, 0⟩]
private def mask_g8_1_9 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (396716, 62247430, 20623000, 11663702550)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_9 : checkProfileCanon true 9 8 1 ivs_g8_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_9) (mask := mask_g8_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_9_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_10_8 : statsWU 274 80 42 = (395035, 61785155, 20533620, 11536576925) := groupStats_274_80_42
private def ivs_g8_1_10 : List AQInterval := [⟨8, 249, 4, 1292072, 2681478, 29095063603, 28156451138, 0⟩, ⟨8, 202, 1, 2681479, 4490000, 289311355420, 289167414068, 0⟩]
private def mask_g8_1_10 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (395035, 61785155, 20533620, 11536576925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_10 : checkProfileCanon true 10 8 1 ivs_g8_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_10) (mask := mask_g8_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_10_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_11_8 : statsWU 273 80 42 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_42
private def ivs_g8_1_11 : List AQInterval := [⟨8, 252, 4, 1423143, 2825178, 11138276067, 10342694237, 0⟩, ⟨8, 203, 1, 2825179, 4490000, 284937473231, 284784897096, 0⟩]
private def mask_g8_1_11 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_11 : checkProfileCanon true 11 8 1 ivs_g8_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_11) (mask := mask_g8_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_11_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_12_8 : statsWU 272 80 42 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_42
private def ivs_g8_1_12 : List AQInterval := [⟨8, 256, 4, 1554214, 2941251, 496434852, 0, 0⟩, ⟨8, 205, 1, 2941252, 4490000, 288525027968, 288344854904, 0⟩]
private def mask_g8_1_12 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_12 : checkProfileCanon true 12 8 1 ivs_g8_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_12) (mask := mask_g8_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_12_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_13_8 : statsWU 271 80 42 = (389992, 60408416, 20265480, 11160723816) := groupStats_271_80_42
private def ivs_g8_1_13 : List AQInterval := [⟨8, 258, 4, 1685285, 2863704, 0, 0, 0⟩, ⟨8, 222, 2, 2863705, 4490000, 116554233045, 116207315942, 0⟩]
private def mask_g8_1_13 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389992, 60408416, 20265480, 11160723816)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_13 : checkProfileCanon true 13 8 1 ivs_g8_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_13) (mask := mask_g8_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_13_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_14_8 : statsWU 270 80 42 = (388311, 59952865, 20176100, 11037269495) := groupStats_270_80_42
private def ivs_g8_1_14 : List AQInterval := [⟨8, 253, 4, 1816356, 2436263, 0, 0, 0⟩, ⟨8, 247, 3, 2436264, 3978698, 62705203426, 61726834020, 0⟩, ⟨8, 174, 0, 3978699, 4490000, 0, 0, 0⟩]
private def mask_g8_1_14 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (388311, 59952865, 20176100, 11037269495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_14 : checkProfileCanon true 14 8 1 ivs_g8_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_14) (mask := mask_g8_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_14_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_15_13 : statsWU 285 85 42 = (460702, 75141726, 25433210, 14604540984) := groupStats_285_85_42
private def ivs_g8_1_15 : List AQInterval := [⟨13, 275, 4, 1947427, 3285636, 30031534179, 28832693796, 0⟩, ⟨13, 235, 2, 3285637, 4490000, 292109173867, 291726311151, 0⟩]
private def mask_g8_1_15 (i : Nat) : Bool := (i == 13)
private def pSt_g8_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (460702, 75141726, 25433210, 14604540984)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_15 : checkProfileCanon true 15 8 1 ivs_g8_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_15) (mask := mask_g8_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_13.symm)
    (by intro i hi; unfold mask_g8_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_15_13.symm)
    (by decide +kernel)

private theorem hst_g8_1_16_13 : statsWU 284 85 42 = (458810, 74602506, 25326312, 14450863284) := groupStats_284_85_42
private def ivs_g8_1_16 : List AQInterval := [⟨13, 278, 4, 2078498, 3391488, 0, 0, 0⟩, ⟨13, 236, 2, 3391489, 4490000, 292504555399, 292090031961, 0⟩]
private def mask_g8_1_16 (i : Nat) : Bool := (i == 13)
private def pSt_g8_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (458810, 74602506, 25326312, 14450863284)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_16 : checkProfileCanon true 16 8 1 ivs_g8_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_16) (mask := mask_g8_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_13.symm)
    (by intro i hi; unfold mask_g8_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_16_13.symm)
    (by decide +kernel)

private theorem hst_g8_1_17_13 : statsWU 283 85 42 = (456918, 74065178, 25219414, 14298262132) := groupStats_283_85_42
private def ivs_g8_1_17 : List AQInterval := [⟨13, 282, 4, 2209569, 3386219, 0, 0, 0⟩, ⟨13, 238, 2, 3386220, 4490000, 358226097877, 357413842710, 0⟩]
private def mask_g8_1_17 (i : Nat) : Bool := (i == 13)
private def pSt_g8_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (456918, 74065178, 25219414, 14298262132)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_17 : checkProfileCanon true 17 8 1 ivs_g8_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_17) (mask := mask_g8_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_13.symm)
    (by intro i hi; unfold mask_g8_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_17_13.symm)
    (by decide +kernel)

private theorem hst_g8_1_18_13 : statsWU 282 85 42 = (455026, 73529742, 25112516, 14146733744) := groupStats_282_85_42
private def ivs_g8_1_18 : List AQInterval := [⟨13, 275, 4, 2340640, 3038645, 0, 0, 0⟩, ⟨13, 265, 3, 3038646, 4490000, 37244202967, 36523521535, 0⟩]
private def mask_g8_1_18 (i : Nat) : Bool := (i == 13)
private def pSt_g8_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (455026, 73529742, 25112516, 14146733744)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_18 : checkProfileCanon true 18 8 1 ivs_g8_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_18) (mask := mask_g8_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_13.symm)
    (by intro i hi; unfold mask_g8_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_18_13.symm)
    (by decide +kernel)

private theorem hst_g8_1_19_12 : statsWU 286 92 46 = (532369, 87966798, 31752213, 17209638628) := groupStats_286_92_46
private def ivs_g8_1_19 : List AQInterval := [⟨12, 291, 4, 2471711, 3749614, 0, 0, 0⟩, ⟨12, 243, 2, 3749615, 4490000, 354570518662, 353978891467, 0⟩]
private def mask_g8_1_19 (i : Nat) : Bool := (i == 12)
private def pSt_g8_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (532369, 87966798, 31752213, 17209638628)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_19 : checkProfileCanon true 19 8 1 ivs_g8_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_19) (mask := mask_g8_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_12.symm)
    (by intro i hi; unfold mask_g8_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_19_12.symm)
    (by decide +kernel)

private theorem hst_g8_1_20_12 : statsWU 285 92 46 = (530160, 87335024, 31617088, 17028951264) := groupStats_285_92_46
private def ivs_g8_1_20 : List AQInterval := [⟨12, 292, 4, 2602782, 3626245, 0, 0, 0⟩, ⟨12, 268, 3, 3626246, 4490000, 0, 0, 0⟩]
private def mask_g8_1_20 (i : Nat) : Bool := (i == 12)
private def pSt_g8_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (530160, 87335024, 31617088, 17028951264)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_20 : checkProfileCanon true 20 8 1 ivs_g8_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_20) (mask := mask_g8_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_12.symm)
    (by intro i hi; unfold mask_g8_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_20_12.symm)
    (by decide +kernel)

private theorem hst_g8_1_21_8 : statsWU 263 80 42 = (376544, 56811076, 19550440, 10198364764) := groupStats_263_80_42
private def ivs_g8_1_21 : List AQInterval := [⟨8, 254, 3, 2733853, 3986497, 58357189526, 56991129219, 0⟩, ⟨8, 227, 2, 3986498, 4490000, 42743689809, 42431933712, 0⟩]
private def mask_g8_1_21 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376544, 56811076, 19550440, 10198364764)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_21 : checkProfileCanon true 21 8 1 ivs_g8_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_21) (mask := mask_g8_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_21_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_22_8 : statsWU 262 80 42 = (374863, 56368973, 19461060, 10082091675) := groupStats_262_80_42
private def ivs_g8_1_22 : List AQInterval := [⟨8, 260, 3, 2864924, 4329626, 43915419884, 42920308932, 0⟩, ⟨8, 228, 2, 4329627, 4490000, 15456299841, 15230139805, 0⟩]
private def mask_g8_1_22 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374863, 56368973, 19461060, 10082091675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_22 : checkProfileCanon true 22 8 1 ivs_g8_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_22) (mask := mask_g8_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_22_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_23_8 : statsWU 261 80 42 = (373182, 55928551, 19371680, 9966701111) := groupStats_261_80_42
private def ivs_g8_1_23 : List AQInterval := [⟨8, 261, 3, 2995995, 4490000, 17960390587, 17198589737, 0⟩]
private def mask_g8_1_23 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (373182, 55928551, 19371680, 9966701111)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_23 : checkProfileCanon true 23 8 1 ivs_g8_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_23) (mask := mask_g8_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_23_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_24_8 : statsWU 260 80 42 = (371501, 55489810, 19282300, 9852189710) := groupStats_260_80_42
private def ivs_g8_1_24 : List AQInterval := [⟨8, 260, 3, 3127066, 4490000, 0, 0, 0⟩]
private def mask_g8_1_24 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (371501, 55489810, 19282300, 9852189710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_24 : checkProfileCanon true 24 8 1 ivs_g8_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_24) (mask := mask_g8_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_24_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_25_8 : statsWU 259 80 42 = (369820, 55052750, 19192920, 9738554110) := groupStats_259_80_42
private def ivs_g8_1_25 : List AQInterval := [⟨8, 262, 3, 3258137, 4490000, 0, 0, 0⟩]
private def mask_g8_1_25 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (369820, 55052750, 19192920, 9738554110)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_25 : checkProfileCanon true 25 8 1 ivs_g8_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_25) (mask := mask_g8_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_25_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_26_8 : statsWU 258 80 42 = (368139, 54617371, 19103540, 9625790949) := groupStats_258_80_42
private def ivs_g8_1_26 : List AQInterval := [⟨8, 263, 3, 3389208, 4490000, 0, 0, 0⟩]
private def mask_g8_1_26 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (368139, 54617371, 19103540, 9625790949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_26 : checkProfileCanon true 26 8 1 ivs_g8_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_26) (mask := mask_g8_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_26_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_27_8 : statsWU 257 80 42 = (366458, 54183673, 19014160, 9513896865) := groupStats_257_80_42
private def ivs_g8_1_27 : List AQInterval := [⟨8, 265, 3, 3520279, 4490000, 0, 0, 0⟩]
private def mask_g8_1_27 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (366458, 54183673, 19014160, 9513896865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_27 : checkProfileCanon true 27 8 1 ivs_g8_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_27) (mask := mask_g8_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_27_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_28_8 : statsWU 256 80 42 = (364777, 53751656, 18924780, 9402868496) := groupStats_256_80_42
private def ivs_g8_1_28 : List AQInterval := [⟨8, 268, 3, 3651350, 4490000, 0, 0, 0⟩]
private def mask_g8_1_28 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (364777, 53751656, 18924780, 9402868496)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_28 : checkProfileCanon true 28 8 1 ivs_g8_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_28) (mask := mask_g8_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_28_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_29_2 : statsWU 181 63 30 = (158627, 16761235, 6443908, 2084389873) := groupStats_181_63_30
private def ivs_g8_1_29 : List AQInterval := [⟨2, 192, 2, 3782421, 4490000, 21230520199, 20997491780, 0⟩]
private def mask_g8_1_29 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (158627, 16761235, 6443908, 2084389873)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_29 : checkProfileCanon true 29 8 1 ivs_g8_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_29) (mask := mask_g8_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_29_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_30_2 : statsWU 180 63 30 = (157573, 16570461, 6399857, 2049859779) := groupStats_180_63_30
private def ivs_g8_1_30 : List AQInterval := [⟨2, 192, 2, 3913492, 4490000, 5085233791, 4922226162, 0⟩]
private def mask_g8_1_30 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (157573, 16570461, 6399857, 2049859779)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_30 : checkProfileCanon true 30 8 1 ivs_g8_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_30) (mask := mask_g8_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_30_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_31_2 : statsWU 179 63 30 = (156519, 16380741, 6355806, 2015710179) := groupStats_179_63_30
private def ivs_g8_1_31 : List AQInterval := [⟨2, 192, 2, 4044563, 4490000, 3098107343, 2970321044, 0⟩]
private def mask_g8_1_31 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (156519, 16380741, 6355806, 2015710179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_31 : checkProfileCanon true 31 8 1 ivs_g8_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_31) (mask := mask_g8_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_31_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_32_2 : statsWU 178 63 30 = (155465, 16192075, 6311755, 1981938965) := groupStats_178_63_30
private def ivs_g8_1_32 : List AQInterval := [⟨2, 193, 2, 4175634, 4490000, 0, 0, 0⟩]
private def mask_g8_1_32 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (155465, 16192075, 6311755, 1981938965)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_32 : checkProfileCanon true 32 8 1 ivs_g8_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_32) (mask := mask_g8_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_32_2.symm)
    (by decide +kernel)

theorem groupHi_8_1_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 8 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g8_1_7, hpr_g8_1_7⟩
  | 8 => exact ⟨ivs_g8_1_8, hpr_g8_1_8⟩
  | 9 => exact ⟨ivs_g8_1_9, hpr_g8_1_9⟩
  | 10 => exact ⟨ivs_g8_1_10, hpr_g8_1_10⟩
  | 11 => exact ⟨ivs_g8_1_11, hpr_g8_1_11⟩
  | 12 => exact ⟨ivs_g8_1_12, hpr_g8_1_12⟩
  | 13 => exact ⟨ivs_g8_1_13, hpr_g8_1_13⟩
  | 14 => exact ⟨ivs_g8_1_14, hpr_g8_1_14⟩
  | 15 => exact ⟨ivs_g8_1_15, hpr_g8_1_15⟩
  | 16 => exact ⟨ivs_g8_1_16, hpr_g8_1_16⟩
  | 17 => exact ⟨ivs_g8_1_17, hpr_g8_1_17⟩
  | 18 => exact ⟨ivs_g8_1_18, hpr_g8_1_18⟩
  | 19 => exact ⟨ivs_g8_1_19, hpr_g8_1_19⟩
  | 20 => exact ⟨ivs_g8_1_20, hpr_g8_1_20⟩
  | 21 => exact ⟨ivs_g8_1_21, hpr_g8_1_21⟩
  | 22 => exact ⟨ivs_g8_1_22, hpr_g8_1_22⟩
  | 23 => exact ⟨ivs_g8_1_23, hpr_g8_1_23⟩
  | 24 => exact ⟨ivs_g8_1_24, hpr_g8_1_24⟩
  | 25 => exact ⟨ivs_g8_1_25, hpr_g8_1_25⟩
  | 26 => exact ⟨ivs_g8_1_26, hpr_g8_1_26⟩
  | 27 => exact ⟨ivs_g8_1_27, hpr_g8_1_27⟩
  | 28 => exact ⟨ivs_g8_1_28, hpr_g8_1_28⟩
  | 29 => exact ⟨ivs_g8_1_29, hpr_g8_1_29⟩
  | 30 => exact ⟨ivs_g8_1_30, hpr_g8_1_30⟩
  | 31 => exact ⟨ivs_g8_1_31, hpr_g8_1_31⟩
  | 32 => exact ⟨ivs_g8_1_32, hpr_g8_1_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
