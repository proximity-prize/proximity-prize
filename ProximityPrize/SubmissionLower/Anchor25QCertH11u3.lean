import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup47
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

private abbrev pB_g11_3_0 := baseRank_60_29
private abbrev pT_g11_3_0 := tailRank_60_29
private theorem hpT_g11_3_0 : buildWUTables 60 29 = (pB_g11_3_0, pT_g11_3_0) := rank_eq_60_29
private abbrev pB_g11_3_5 := baseRank_77_40
private abbrev pT_g11_3_5 := tailRank_77_40
private theorem hpT_g11_3_5 : buildWUTables 77 40 = (pB_g11_3_5, pT_g11_3_5) := rank_eq_77_40
private abbrev pB_g11_3_6 := baseRank_66_35
private abbrev pT_g11_3_6 := tailRank_66_35
private theorem hpT_g11_3_6 : buildWUTables 66 35 = (pB_g11_3_6, pT_g11_3_6) := rank_eq_66_35
private abbrev pB_g11_3_14 := baseRank_68_33
private abbrev pT_g11_3_14 := tailRank_68_33
private theorem hpT_g11_3_14 : buildWUTables 68 33 = (pB_g11_3_14, pT_g11_3_14) := rank_eq_68_33
private abbrev pB_g11_3_19 := baseRank_73_35
private abbrev pT_g11_3_19 := tailRank_73_35
private theorem hpT_g11_3_19 : buildWUTables 73 35 = (pB_g11_3_19, pT_g11_3_19) := rank_eq_73_35
private abbrev pB_g11_3_36 := baseRank_89_44
private abbrev pT_g11_3_36 := tailRank_89_44
private theorem hpT_g11_3_36 : buildWUTables 89 44 = (pB_g11_3_36, pT_g11_3_36) := rank_eq_89_44
private abbrev pB_g11_3_40 := baseRank_63_31
private abbrev pT_g11_3_40 := tailRank_63_31
private theorem hpT_g11_3_40 : buildWUTables 63 31 = (pB_g11_3_40, pT_g11_3_40) := rank_eq_63_31
private abbrev pB_g11_3_51 := baseRank_82_40
private abbrev pT_g11_3_51 := tailRank_82_40
private theorem hpT_g11_3_51 : buildWUTables 82 40 = (pB_g11_3_51, pT_g11_3_51) := rank_eq_82_40
private def pTbl_g11_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g11_3_0, pT_g11_3_0)
  | 5 => (pB_g11_3_5, pT_g11_3_5)
  | 6 => (pB_g11_3_6, pT_g11_3_6)
  | 14 => (pB_g11_3_14, pT_g11_3_14)
  | 19 => (pB_g11_3_19, pT_g11_3_19)
  | 36 => (pB_g11_3_36, pT_g11_3_36)
  | 40 => (pB_g11_3_40, pT_g11_3_40)
  | 51 => (pB_g11_3_51, pT_g11_3_51)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g11_3_8_14 : statsWU 266 68 33 = (285192, 42653850, 12627311, 7698656958) := groupStats_266_68_33
private def ivs_g11_3_8 : List AQInterval := [⟨14, 222, 3, 1021125, 2194565, 0, 0, 0⟩, ⟨14, 221, 2, 2194566, 5632367, 60154976405, 59700380624, 0⟩, ⟨14, 240, 2, 5632368, 6950000, 0, 0, 0⟩]
private def mask_g11_3_8 (i : Nat) : Bool := (i == 14)
private def pSt_g11_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (285192, 42653850, 12627311, 7698656958)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_8 : checkProfileCanon true 8 11 3 ivs_g11_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_8) (mask := mask_g11_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_14.symm)
    (by intro i hi; unfold mask_g11_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_8_14.symm)
    (by decide +kernel)

private theorem hst_g11_3_9_5 : statsWU 275 77 40 = (370500, 57873140, 18551780, 10829497640) := groupStats_275_77_40
private def ivs_g11_3_9 : List AQInterval := [⟨5, 240, 3, 1152196, 2985962, 20373248642, 19563070070, 0⟩, ⟨5, 203, 1, 2985963, 6950000, 240556898211, 240400536225, 0⟩]
private def mask_g11_3_9 (i : Nat) : Bool := (i == 5)
private def pSt_g11_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (370500, 57873140, 18551780, 10829497640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_9 : checkProfileCanon true 9 11 3 ivs_g11_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_9) (mask := mask_g11_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_5.symm)
    (by intro i hi; unfold mask_g11_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_9_5.symm)
    (by decide +kernel)

private theorem hst_g11_3_10_51 : statsWU 290 82 40 = (440750, 72684964, 23497428, 14346796834) := groupStats_290_82_40
private def ivs_g11_3_10 : List AQInterval := [⟨51, 248, 3, 1283267, 2728955, 92510919885, 90070451687, 0⟩, ⟨51, 245, 2, 2728956, 5074884, 156634275525, 155889924519, 0⟩, ⟨51, 257, 2, 5074885, 6950000, 0, 0, 0⟩]
private def mask_g11_3_10 (i : Nat) : Bool := (i == 51)
private def pSt_g11_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (440750, 72684964, 23497428, 14346796834)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_10 : checkProfileCanon true 10 11 3 ivs_g11_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_10) (mask := mask_g11_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_10_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_11_51 : statsWU 289 82 40 = (438987, 72173694, 23401365, 14198528534) := groupStats_289_82_40
private def ivs_g11_3_11 : List AQInterval := [⟨51, 252, 3, 1414338, 3002778, 70219189499, 68468424172, 0⟩, ⟨51, 250, 2, 3002779, 5607640, 125486589864, 124815226248, 0⟩, ⟨51, 259, 2, 5607641, 6950000, 0, 0, 0⟩]
private def mask_g11_3_11 (i : Nat) : Bool := (i == 51)
private def pSt_g11_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (438987, 72173694, 23401365, 14198528534)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_11 : checkProfileCanon true 11 11 3 ivs_g11_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_11) (mask := mask_g11_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_11_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_12_51 : statsWU 288 82 40 = (437224, 71664187, 23305302, 14051281011) := groupStats_288_82_40
private def ivs_g11_3_12 : List AQInterval := [⟨51, 255, 3, 1545409, 3194776, 51369725281, 50287984600, 0⟩, ⟨51, 253, 2, 3194777, 5882818, 109167577024, 108562712346, 0⟩, ⟨51, 262, 2, 5882819, 6950000, 0, 0, 0⟩]
private def mask_g11_3_12 (i : Nat) : Bool := (i == 51)
private def pSt_g11_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (437224, 71664187, 23305302, 14051281011)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_12 : checkProfileCanon true 12 11 3 ivs_g11_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_12) (mask := mask_g11_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_12_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_13_51 : statsWU 287 82 40 = (435461, 71156443, 23209239, 13905050739) := groupStats_287_82_40
private def ivs_g11_3_13 : List AQInterval := [⟨51, 258, 3, 1676480, 3361376, 35537134289, 34581884180, 0⟩, ⟨51, 255, 2, 3361377, 6085407, 90917841709, 90317163490, 0⟩, ⟨51, 264, 2, 6085408, 6950000, 0, 0, 0⟩]
private def mask_g11_3_13 (i : Nat) : Bool := (i == 51)
private def pSt_g11_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (435461, 71156443, 23209239, 13905050739)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_13 : checkProfileCanon true 13 11 3 ivs_g11_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_13) (mask := mask_g11_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_13_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_14_51 : statsWU 286 82 40 = (433698, 70650462, 23113176, 13759834192) := groupStats_286_82_40
private def ivs_g11_3_14 : List AQInterval := [⟨51, 261, 3, 1807551, 3502476, 22563777678, 21575547045, 0⟩, ⟨51, 257, 2, 3502477, 6237721, 82327561549, 81729781246, 0⟩, ⟨51, 266, 2, 6237722, 6950000, 0, 0, 0⟩]
private def mask_g11_3_14 (i : Nat) : Bool := (i == 51)
private def pSt_g11_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (433698, 70650462, 23113176, 13759834192)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_14 : checkProfileCanon true 14 11 3 ivs_g11_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_14) (mask := mask_g11_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_14_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_15_51 : statsWU 285 82 40 = (431935, 70146244, 23017113, 13615627844) := groupStats_285_82_40
private def ivs_g11_3_15 : List AQInterval := [⟨51, 263, 3, 1938622, 3623884, 5941894556, 4972434080, 0⟩, ⟨51, 258, 2, 3623885, 6347928, 67014587414, 66425520117, 0⟩, ⟨51, 267, 2, 6347929, 6950000, 0, 0, 0⟩]
private def mask_g11_3_15 (i : Nat) : Bool := (i == 51)
private def pSt_g11_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (431935, 70146244, 23017113, 13615627844)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_15 : checkProfileCanon true 15 11 3 ivs_g11_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_15) (mask := mask_g11_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_15_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_16_51 : statsWU 284 82 40 = (430172, 69643789, 22921050, 13472428169) := groupStats_284_82_40
private def ivs_g11_3_16 : List AQInterval := [⟨51, 267, 3, 2069693, 3713546, 2513782740, 1672948489, 0⟩, ⟨51, 259, 2, 3713547, 6402869, 62707443854, 62074495215, 0⟩, ⟨51, 268, 2, 6402870, 6950000, 0, 0, 0⟩]
private def mask_g11_3_16 (i : Nat) : Bool := (i == 51)
private def pSt_g11_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (430172, 69643789, 22921050, 13472428169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_16 : checkProfileCanon true 16 11 3 ivs_g11_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_16) (mask := mask_g11_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_16_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_17_51 : statsWU 283 82 40 = (428409, 69143097, 22824987, 13330231641) := groupStats_283_82_40
private def ivs_g11_3_17 : List AQInterval := [⟨51, 269, 3, 2200764, 3649937, 0, 0, 0⟩, ⟨51, 257, 2, 3649938, 6145026, 73998327407, 73263437099, 0⟩, ⟨51, 265, 2, 6145027, 6950000, 0, 0, 0⟩]
private def mask_g11_3_17 (i : Nat) : Bool := (i == 51)
private def pSt_g11_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (428409, 69143097, 22824987, 13330231641)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_17 : checkProfileCanon true 17 11 3 ivs_g11_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_17) (mask := mask_g11_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_17_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_18_51 : statsWU 282 82 40 = (426646, 68644168, 22728924, 13189034734) := groupStats_282_82_40
private def ivs_g11_3_18 : List AQInterval := [⟨51, 264, 3, 2331835, 3356083, 0, 0, 0⟩, ⟨51, 249, 2, 3356084, 5161040, 122103597305, 120563859479, 0⟩, ⟨51, 264, 2, 5161041, 6950000, 0, 0, 0⟩]
private def mask_g11_3_18 (i : Nat) : Bool := (i == 51)
private def pSt_g11_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (426646, 68644168, 22728924, 13189034734)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_18 : checkProfileCanon true 18 11 3 ivs_g11_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_18) (mask := mask_g11_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_18_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_19_36 : statsWU 286 89 44 = (501975, 82594380, 28986210, 16136195790) := groupStats_286_89_44
private def ivs_g11_3_19 : List AQInterval := [⟨36, 273, 3, 2462906, 3909520, 21148962863, 19893935733, 0⟩, ⟨36, 263, 2, 3909521, 6368170, 107744839436, 106802834885, 0⟩, ⟨36, 272, 2, 6368171, 6950000, 0, 0, 0⟩]
private def mask_g11_3_19 (i : Nat) : Bool := (i == 36)
private def pSt_g11_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (501975, 82594380, 28986210, 16136195790)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_19 : checkProfileCanon true 19 11 3 ivs_g11_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_19) (mask := mask_g11_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_36.symm)
    (by intro i hi; unfold mask_g11_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_19_36.symm)
    (by decide +kernel)

private theorem hst_g11_3_20_36 : statsWU 285 89 44 = (499905, 82002360, 28863735, 15966878070) := groupStats_285_89_44
private def ivs_g11_3_20 : List AQInterval := [⟨36, 276, 3, 2593977, 4051795, 4813048821, 3817376967, 0⟩, ⟨36, 265, 2, 4051796, 6581307, 87679488219, 86758162053, 0⟩, ⟨36, 274, 2, 6581308, 6950000, 0, 0, 0⟩]
private def mask_g11_3_20 (i : Nat) : Bool := (i == 36)
private def pSt_g11_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (499905, 82002360, 28863735, 15966878070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_20 : checkProfileCanon true 20 11 3 ivs_g11_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_20) (mask := mask_g11_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_36.symm)
    (by intro i hi; unfold mask_g11_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_20_36.symm)
    (by decide +kernel)

private theorem hst_g11_3_21_36 : statsWU 284 89 44 = (497835, 81412410, 28741260, 15798742320) := groupStats_284_89_44
private def ivs_g11_3_21 : List AQInterval := [⟨36, 280, 3, 2725048, 4053119, 0, 0, 0⟩, ⟨36, 265, 2, 4053120, 6466738, 103708034356, 102782814970, 0⟩, ⟨36, 273, 2, 6466739, 6950000, 0, 0, 0⟩]
private def mask_g11_3_21 (i : Nat) : Bool := (i == 36)
private def pSt_g11_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (497835, 81412410, 28741260, 15798742320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_21 : checkProfileCanon true 21 11 3 ivs_g11_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_21) (mask := mask_g11_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_36.symm)
    (by intro i hi; unfold mask_g11_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_21_36.symm)
    (by decide +kernel)

private theorem hst_g11_3_22_5 : statsWU 262 77 40 = (350220, 52417820, 17514120, 9361732640) := groupStats_262_77_40
private theorem hst_g11_3_22_36 : statsWU 283 89 44 = (495765, 80824530, 28618785, 15631784400) := groupStats_283_89_44
private def ivs_g11_3_22 : List AQInterval := [⟨36, 276, 3, 2856119, 3421043, 0, 0, 0⟩, ⟨5, 238, 2, 3421044, 4959791, 75817282243, 74615723272, 0⟩, ⟨5, 258, 2, 4959792, 6950000, 0, 0, 0⟩]
private def mask_g11_3_22 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g11_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350220, 52417820, 17514120, 9361732640)
  | 36 => (495765, 80824530, 28618785, 15631784400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_22 : checkProfileCanon true 22 11 3 ivs_g11_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_22) (mask := mask_g11_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => subst hi; exact hpT_g11_3_36.symm)
    (by intro i hi; unfold mask_g11_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_22_5.symm | inr hi => subst hi; exact hst_g11_3_22_36.symm)
    (by decide +kernel)

private theorem hst_g11_3_23_5 : statsWU 261 77 40 = (348660, 52009100, 17434300, 9254648000) := groupStats_261_77_40
private theorem hst_g11_3_23_40 : statsWU 232 63 31 = (212784, 27941408, 8715696, 4407700528) := groupStats_232_63_31
private def ivs_g11_3_23 : List AQInterval := [⟨40, 223, 2, 2987190, 5627365, 8001265040, 7686654559, 0⟩, ⟨5, 258, 2, 5627366, 6950000, 0, 0, 0⟩]
private def mask_g11_3_23 (i : Nat) : Bool := (i == 5) || ((i == 40))
private def pSt_g11_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348660, 52009100, 17434300, 9254648000)
  | 40 => (212784, 27941408, 8715696, 4407700528)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_23 : checkProfileCanon true 23 11 3 ivs_g11_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_23) (mask := mask_g11_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => subst hi; exact hpT_g11_3_40.symm)
    (by intro i hi; unfold mask_g11_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_23_5.symm | inr hi => subst hi; exact hst_g11_3_23_40.symm)
    (by decide +kernel)

private theorem hst_g11_3_24_5 : statsWU 260 77 40 = (347100, 51601940, 17354480, 9148379240) := groupStats_260_77_40
private theorem hst_g11_3_24_40 : statsWU 231 63 31 = (211728, 27696416, 8671520, 4350862384) := groupStats_231_63_31
private def ivs_g11_3_24 : List AQInterval := [⟨40, 224, 2, 3118261, 5712480, 1070130370, 767353966, 0⟩, ⟨5, 259, 2, 5712481, 6950000, 0, 0, 0⟩]
private def mask_g11_3_24 (i : Nat) : Bool := (i == 5) || ((i == 40))
private def pSt_g11_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (347100, 51601940, 17354480, 9148379240)
  | 40 => (211728, 27696416, 8671520, 4350862384)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_24 : checkProfileCanon true 24 11 3 ivs_g11_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_24) (mask := mask_g11_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => subst hi; exact hpT_g11_3_40.symm)
    (by intro i hi; unfold mask_g11_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_24_5.symm | inr hi => subst hi; exact hst_g11_3_24_40.symm)
    (by decide +kernel)

private theorem hst_g11_3_25_5 : statsWU 259 77 40 = (345540, 51196340, 17274660, 9042923240) := groupStats_259_77_40
private theorem hst_g11_3_25_40 : statsWU 230 63 31 = (210672, 27452480, 8627344, 4294513168) := groupStats_230_63_31
private def ivs_g11_3_25 : List AQInterval := [⟨40, 227, 2, 3249332, 5751044, 0, 0, 0⟩, ⟨5, 260, 2, 5751045, 6950000, 0, 0, 0⟩]
private def mask_g11_3_25 (i : Nat) : Bool := (i == 5) || ((i == 40))
private def pSt_g11_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (345540, 51196340, 17274660, 9042923240)
  | 40 => (210672, 27452480, 8627344, 4294513168)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_25 : checkProfileCanon true 25 11 3 ivs_g11_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_25) (mask := mask_g11_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => subst hi; exact hpT_g11_3_40.symm)
    (by intro i hi; unfold mask_g11_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_25_5.symm | inr hi => subst hi; exact hst_g11_3_25_40.symm)
    (by decide +kernel)

private theorem hst_g11_3_26_5 : statsWU 258 77 40 = (343980, 50792300, 17194840, 8938276880) := groupStats_258_77_40
private theorem hst_g11_3_26_40 : statsWU 229 63 31 = (209616, 27209600, 8583168, 4238650768) := groupStats_229_63_31
private def ivs_g11_3_26 : List AQInterval := [⟨40, 229, 2, 3380403, 5561928, 0, 0, 0⟩, ⟨5, 260, 2, 5561929, 6950000, 0, 0, 0⟩]
private def mask_g11_3_26 (i : Nat) : Bool := (i == 5) || ((i == 40))
private def pSt_g11_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (343980, 50792300, 17194840, 8938276880)
  | 40 => (209616, 27209600, 8583168, 4238650768)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_26 : checkProfileCanon true 26 11 3 ivs_g11_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_26) (mask := mask_g11_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => subst hi; exact hpT_g11_3_40.symm)
    (by intro i hi; unfold mask_g11_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_26_5.symm | inr hi => subst hi; exact hst_g11_3_26_40.symm)
    (by decide +kernel)

private theorem hst_g11_3_27_5 : statsWU 257 77 40 = (342420, 50389820, 17115020, 8834437040) := groupStats_257_77_40
private theorem hst_g11_3_27_6 : statsWU 242 66 35 = (242760, 33268235, 10419640, 5474571795) := groupStats_242_66_35
private def ivs_g11_3_27 : List AQInterval := [⟨6, 238, 2, 3511474, 5981779, 1451707259, 1105097657, 0⟩, ⟨5, 261, 2, 5981780, 6950000, 0, 0, 0⟩]
private def mask_g11_3_27 (i : Nat) : Bool := (i == 5) || ((i == 6))
private def pSt_g11_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342420, 50389820, 17115020, 8834437040)
  | 6 => (242760, 33268235, 10419640, 5474571795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_27 : checkProfileCanon true 27 11 3 ivs_g11_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_27) (mask := mask_g11_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => subst hi; exact hpT_g11_3_6.symm)
    (by intro i hi; unfold mask_g11_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_27_5.symm | inr hi => subst hi; exact hst_g11_3_27_6.symm)
    (by decide +kernel)

private theorem hst_g11_3_28_5 : statsWU 256 77 40 = (340860, 49988900, 17035200, 8731400600) := groupStats_256_77_40
private theorem hst_g11_3_28_6 : statsWU 241 66 35 = (241604, 32988483, 10368963, 5406871811) := groupStats_241_66_35
private def ivs_g11_3_28 : List AQInterval := [⟨6, 241, 2, 3642545, 6001178, 200346122, 0, 0⟩, ⟨5, 262, 2, 6001179, 6950000, 0, 0, 0⟩]
private def mask_g11_3_28 (i : Nat) : Bool := (i == 5) || ((i == 6))
private def pSt_g11_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340860, 49988900, 17035200, 8731400600)
  | 6 => (241604, 32988483, 10368963, 5406871811)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_28 : checkProfileCanon true 28 11 3 ivs_g11_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_28) (mask := mask_g11_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => subst hi; exact hpT_g11_3_6.symm)
    (by intro i hi; unfold mask_g11_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_28_5.symm | inr hi => subst hi; exact hst_g11_3_28_6.symm)
    (by decide +kernel)

private theorem hst_g11_3_29_14 : statsWU 245 68 33 = (259488, 36073626, 11466704, 6013177134) := groupStats_245_68_33
private def ivs_g11_3_29 : List AQInterval := [⟨14, 244, 2, 3773616, 6045431, 19957527162, 19457313049, 0⟩, ⟨14, 253, 2, 6045432, 6950000, 0, 0, 0⟩]
private def mask_g11_3_29 (i : Nat) : Bool := (i == 14)
private def pSt_g11_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259488, 36073626, 11466704, 6013177134)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_29 : checkProfileCanon true 29 11 3 ivs_g11_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_29) (mask := mask_g11_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_14.symm)
    (by intro i hi; unfold mask_g11_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_29_14.symm)
    (by decide +kernel)

private theorem hst_g11_3_30_14 : statsWU 244 68 33 = (258264, 35773746, 11411437, 5939706534) := groupStats_244_68_33
private def ivs_g11_3_30 : List AQInterval := [⟨14, 245, 2, 3904687, 6189165, 9859757000, 9436731625, 0⟩, ⟨14, 256, 2, 6189166, 6950000, 0, 0, 0⟩]
private def mask_g11_3_30 (i : Nat) : Bool := (i == 14)
private def pSt_g11_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258264, 35773746, 11411437, 5939706534)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_30 : checkProfileCanon true 30 11 3 ivs_g11_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_30) (mask := mask_g11_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_14.symm)
    (by intro i hi; unfold mask_g11_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_30_14.symm)
    (by decide +kernel)

private theorem hst_g11_3_31_14 : statsWU 243 68 33 = (257040, 35475090, 11356170, 5866834470) := groupStats_243_68_33
private def ivs_g11_3_31 : List AQInterval := [⟨14, 246, 2, 4035758, 6202546, 4078612591, 3458191532, 0⟩, ⟨14, 212, 1, 6202547, 6950000, 0, 0, 0⟩]
private def mask_g11_3_31 (i : Nat) : Bool := (i == 14)
private def pSt_g11_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (257040, 35475090, 11356170, 5866834470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_31 : checkProfileCanon true 31 11 3 ivs_g11_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_31) (mask := mask_g11_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_14.symm)
    (by intro i hi; unfold mask_g11_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_31_14.symm)
    (by decide +kernel)

private theorem hst_g11_3_32_14 : statsWU 242 68 33 = (255816, 35177658, 11300903, 5794558494) := groupStats_242_68_33
private def ivs_g11_3_32 : List AQInterval := [⟨14, 247, 2, 4166829, 6088105, 393716879, 28804296, 0⟩, ⟨14, 212, 1, 6088106, 6950000, 9148735249, 9021696362, 0⟩]
private def mask_g11_3_32 (i : Nat) : Bool := (i == 14)
private def pSt_g11_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (255816, 35177658, 11300903, 5794558494)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_32 : checkProfileCanon true 32 11 3 ivs_g11_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_32) (mask := mask_g11_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_14.symm)
    (by intro i hi; unfold mask_g11_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_32_14.symm)
    (by decide +kernel)

private theorem hst_g11_3_33_5 : statsWU 251 77 40 = (333060, 48007700, 16636100, 8228160200) := groupStats_251_77_40
private theorem hst_g11_3_33_19 : statsWU 234 73 35 = (278694, 37528686, 13177776, 6001244964) := groupStats_234_73_35
private def ivs_g11_3_33 : List AQInterval := [⟨19, 246, 2, 4297900, 6829995, 2025785985, 1609620263, 0⟩, ⟨5, 267, 2, 6829996, 6950000, 0, 0, 0⟩]
private def mask_g11_3_33 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g11_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333060, 48007700, 16636100, 8228160200)
  | 19 => (278694, 37528686, 13177776, 6001244964)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_33 : checkProfileCanon true 33 11 3 ivs_g11_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_33) (mask := mask_g11_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => subst hi; exact hpT_g11_3_19.symm)
    (by intro i hi; unfold mask_g11_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_33_5.symm | inr hi => subst hi; exact hst_g11_3_33_19.symm)
    (by decide +kernel)

private theorem hst_g11_3_34_5 : statsWU 250 77 40 = (331500, 47616140, 16556280, 8129878640) := groupStats_250_77_40
private def ivs_g11_3_34 : List AQInterval := [⟨5, 260, 2, 4428971, 6195088, 25720842751, 25105692688, 0⟩, ⟨5, 268, 2, 6195089, 6950000, 0, 0, 0⟩]
private def mask_g11_3_34 (i : Nat) : Bool := (i == 5)
private def pSt_g11_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331500, 47616140, 16556280, 8129878640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_34 : checkProfileCanon true 34 11 3 ivs_g11_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_34) (mask := mask_g11_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_5.symm)
    (by intro i hi; unfold mask_g11_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_34_5.symm)
    (by decide +kernel)

private theorem hst_g11_3_35_5 : statsWU 249 77 40 = (329940, 47226140, 16476460, 8032378640) := groupStats_249_77_40
private def ivs_g11_3_35 : List AQInterval := [⟨5, 262, 2, 4560042, 6378231, 13800500313, 13211122253, 0⟩, ⟨5, 270, 2, 6378232, 6950000, 0, 0, 0⟩]
private def mask_g11_3_35 (i : Nat) : Bool := (i == 5)
private def pSt_g11_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329940, 47226140, 16476460, 8032378640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_35 : checkProfileCanon true 35 11 3 ivs_g11_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_35) (mask := mask_g11_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_5.symm)
    (by intro i hi; unfold mask_g11_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_35_5.symm)
    (by decide +kernel)

private theorem hst_g11_3_36_5 : statsWU 248 77 40 = (328380, 46837700, 16396640, 7935657080) := groupStats_248_77_40
private def ivs_g11_3_36 : List AQInterval := [⟨5, 264, 2, 4691113, 6514934, 4767699332, 4080110789, 0⟩, ⟨5, 273, 2, 6514935, 6950000, 0, 0, 0⟩]
private def mask_g11_3_36 (i : Nat) : Bool := (i == 5)
private def pSt_g11_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328380, 46837700, 16396640, 7935657080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_36 : checkProfileCanon true 36 11 3 ivs_g11_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_36) (mask := mask_g11_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_5.symm)
    (by intro i hi; unfold mask_g11_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_36_5.symm)
    (by decide +kernel)

private theorem hst_g11_3_37_5 : statsWU 247 77 40 = (326820, 46450820, 16316820, 7839710840) := groupStats_247_77_40
private def ivs_g11_3_37 : List AQInterval := [⟨5, 266, 2, 4822184, 6563428, 0, 0, 0⟩, ⟨5, 222, 1, 6563429, 6950000, 85406648697, 85185293437, 0⟩]
private def mask_g11_3_37 (i : Nat) : Bool := (i == 5)
private def pSt_g11_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (326820, 46450820, 16316820, 7839710840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_37 : checkProfileCanon true 37 11 3 ivs_g11_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_37) (mask := mask_g11_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_5.symm)
    (by intro i hi; unfold mask_g11_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_37_5.symm)
    (by decide +kernel)

private theorem hst_g11_3_38_51 : statsWU 262 82 40 = (391386, 59035818, 20807664, 10569586964) := groupStats_262_82_40
private def ivs_g11_3_38 : List AQInterval := [⟨51, 274, 2, 4953255, 6437126, 49137300683, 46929438942, 0⟩, ⟨51, 275, 2, 6437127, 6950000, 0, 0, 0⟩]
private def mask_g11_3_38 (i : Nat) : Bool := (i == 51)
private def pSt_g11_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (391386, 59035818, 20807664, 10569586964)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_38 : checkProfileCanon true 38 11 3 ivs_g11_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_38) (mask := mask_g11_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_38_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_39_51 : statsWU 261 82 40 = (389623, 58573912, 20711601, 10448567592) := groupStats_261_82_40
private def ivs_g11_3_39 : List AQInterval := [⟨51, 277, 2, 5084326, 6817292, 25131579251, 24446681658, 0⟩, ⟨51, 276, 2, 6817293, 6950000, 0, 0, 0⟩]
private def mask_g11_3_39 (i : Nat) : Bool := (i == 51)
private def pSt_g11_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389623, 58573912, 20711601, 10448567592)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_39 : checkProfileCanon true 39 11 3 ivs_g11_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_39) (mask := mask_g11_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_39_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_40_51 : statsWU 260 82 40 = (387860, 58113769, 20615538, 10328470269) := groupStats_260_82_40
private def ivs_g11_3_40 : List AQInterval := [⟨51, 278, 2, 5215397, 6950000, 7661506183, 7093360699, 0⟩]
private def mask_g11_3_40 (i : Nat) : Bool := (i == 51)
private def pSt_g11_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (387860, 58113769, 20615538, 10328470269)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_40 : checkProfileCanon true 40 11 3 ivs_g11_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_40) (mask := mask_g11_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_40_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_41_51 : statsWU 259 82 40 = (386097, 57655389, 20519475, 10209291469) := groupStats_259_82_40
private def ivs_g11_3_41 : List AQInterval := [⟨51, 278, 2, 5346468, 6950000, 0, 0, 0⟩]
private def mask_g11_3_41 (i : Nat) : Bool := (i == 51)
private def pSt_g11_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386097, 57655389, 20519475, 10209291469)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_41 : checkProfileCanon true 41 11 3 ivs_g11_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_41) (mask := mask_g11_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_41_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_42_51 : statsWU 258 82 40 = (384334, 57198772, 20423412, 10091027666) := groupStats_258_82_40
private def ivs_g11_3_42 : List AQInterval := [⟨51, 280, 2, 5477539, 6950000, 0, 0, 0⟩]
private def mask_g11_3_42 (i : Nat) : Bool := (i == 51)
private def pSt_g11_3_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (384334, 57198772, 20423412, 10091027666)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_42 : checkProfileCanon true 42 11 3 ivs_g11_3_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_42) (mask := mask_g11_3_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_42_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_43_51 : statsWU 257 82 40 = (382571, 56743918, 20327349, 9973675334) := groupStats_257_82_40
private def ivs_g11_3_43 : List AQInterval := [⟨51, 281, 2, 5608610, 6950000, 0, 0, 0⟩]
private def mask_g11_3_43 (i : Nat) : Bool := (i == 51)
private def pSt_g11_3_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (382571, 56743918, 20327349, 9973675334)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_43 : checkProfileCanon true 43 11 3 ivs_g11_3_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_43) (mask := mask_g11_3_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_43_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_44_51 : statsWU 256 82 40 = (380808, 56290827, 20231286, 9857230947) := groupStats_256_82_40
private def ivs_g11_3_44 : List AQInterval := [⟨51, 284, 2, 5739681, 6950000, 0, 0, 0⟩]
private def mask_g11_3_44 (i : Nat) : Bool := (i == 51)
private def pSt_g11_3_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (380808, 56290827, 20231286, 9857230947)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_44 : checkProfileCanon true 44 11 3 ivs_g11_3_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_44) (mask := mask_g11_3_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_44_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_45_36 : statsWU 260 89 44 = (448155, 67874610, 25801860, 12107311320) := groupStats_260_89_44
private def ivs_g11_3_45 : List AQInterval := [⟨36, 281, 2, 5870752, 6950000, 0, 0, 0⟩]
private def mask_g11_3_45 (i : Nat) : Bool := (i == 36)
private def pSt_g11_3_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (448155, 67874610, 25801860, 12107311320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_45 : checkProfileCanon true 45 11 3 ivs_g11_3_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_45) (mask := mask_g11_3_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_36.symm)
    (by intro i hi; unfold mask_g11_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_45_36.symm)
    (by decide +kernel)

private theorem hst_g11_3_46_0 : statsWU 145 60 29 = (111360, 9667120, 4280340, 972926480) := groupStats_145_60_29
private def ivs_g11_3_46 : List AQInterval := [⟨0, 170, 1, 6001823, 6950000, 13833556660, 13677859460, 0⟩]
private def mask_g11_3_46 (i : Nat) : Bool := (i == 0)
private def pSt_g11_3_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (111360, 9667120, 4280340, 972926480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_46 : checkProfileCanon true 46 11 3 ivs_g11_3_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_46) (mask := mask_g11_3_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_0.symm)
    (by intro i hi; unfold mask_g11_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_46_0.symm)
    (by decide +kernel)

private theorem hst_g11_3_47_0 : statsWU 144 60 29 = (110400, 9527920, 4242115, 952742480) := groupStats_144_60_29
private def ivs_g11_3_47 : List AQInterval := [⟨0, 169, 1, 6132894, 6950000, 6340239088, 6263886983, 0⟩]
private def mask_g11_3_47 (i : Nat) : Bool := (i == 0)
private def pSt_g11_3_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (110400, 9527920, 4242115, 952742480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_47 : checkProfileCanon true 47 11 3 ivs_g11_3_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_47) (mask := mask_g11_3_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_0.symm)
    (by intro i hi; unfold mask_g11_3_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_47_0.symm)
    (by decide +kernel)

private theorem hst_g11_3_48_0 : statsWU 143 60 29 = (109440, 9389680, 4203890, 932835920) := groupStats_143_60_29
private def ivs_g11_3_48 : List AQInterval := [⟨0, 169, 1, 6263965, 6950000, 0, 0, 0⟩]
private def mask_g11_3_48 (i : Nat) : Bool := (i == 0)
private def pSt_g11_3_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (109440, 9389680, 4203890, 932835920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_48 : checkProfileCanon true 48 11 3 ivs_g11_3_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_48) (mask := mask_g11_3_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_0.symm)
    (by intro i hi; unfold mask_g11_3_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_48_0.symm)
    (by decide +kernel)

private theorem hst_g11_3_49_0 : statsWU 142 60 29 = (108480, 9252400, 4165665, 913204880) := groupStats_142_60_29
private def ivs_g11_3_49 : List AQInterval := [⟨0, 169, 1, 6395036, 6950000, 0, 0, 0⟩]
private def mask_g11_3_49 (i : Nat) : Bool := (i == 0)
private def pSt_g11_3_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (108480, 9252400, 4165665, 913204880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_49 : checkProfileCanon true 49 11 3 ivs_g11_3_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_49) (mask := mask_g11_3_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_0.symm)
    (by intro i hi; unfold mask_g11_3_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_49_0.symm)
    (by decide +kernel)

private theorem hst_g11_3_50_0 : statsWU 141 60 29 = (107520, 9116080, 4127440, 893847440) := groupStats_141_60_29
private def ivs_g11_3_50 : List AQInterval := [⟨0, 169, 1, 6526107, 6950000, 0, 0, 0⟩]
private def mask_g11_3_50 (i : Nat) : Bool := (i == 0)
private def pSt_g11_3_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (107520, 9116080, 4127440, 893847440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_50 : checkProfileCanon true 50 11 3 ivs_g11_3_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_50) (mask := mask_g11_3_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_0.symm)
    (by intro i hi; unfold mask_g11_3_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_50_0.symm)
    (by decide +kernel)

theorem groupHi_11_3_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 11 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g11_3_8, hpr_g11_3_8⟩
  | 9 => exact ⟨ivs_g11_3_9, hpr_g11_3_9⟩
  | 10 => exact ⟨ivs_g11_3_10, hpr_g11_3_10⟩
  | 11 => exact ⟨ivs_g11_3_11, hpr_g11_3_11⟩
  | 12 => exact ⟨ivs_g11_3_12, hpr_g11_3_12⟩
  | 13 => exact ⟨ivs_g11_3_13, hpr_g11_3_13⟩
  | 14 => exact ⟨ivs_g11_3_14, hpr_g11_3_14⟩
  | 15 => exact ⟨ivs_g11_3_15, hpr_g11_3_15⟩
  | 16 => exact ⟨ivs_g11_3_16, hpr_g11_3_16⟩
  | 17 => exact ⟨ivs_g11_3_17, hpr_g11_3_17⟩
  | 18 => exact ⟨ivs_g11_3_18, hpr_g11_3_18⟩
  | 19 => exact ⟨ivs_g11_3_19, hpr_g11_3_19⟩
  | 20 => exact ⟨ivs_g11_3_20, hpr_g11_3_20⟩
  | 21 => exact ⟨ivs_g11_3_21, hpr_g11_3_21⟩
  | 22 => exact ⟨ivs_g11_3_22, hpr_g11_3_22⟩
  | 23 => exact ⟨ivs_g11_3_23, hpr_g11_3_23⟩
  | 24 => exact ⟨ivs_g11_3_24, hpr_g11_3_24⟩
  | 25 => exact ⟨ivs_g11_3_25, hpr_g11_3_25⟩
  | 26 => exact ⟨ivs_g11_3_26, hpr_g11_3_26⟩
  | 27 => exact ⟨ivs_g11_3_27, hpr_g11_3_27⟩
  | 28 => exact ⟨ivs_g11_3_28, hpr_g11_3_28⟩
  | 29 => exact ⟨ivs_g11_3_29, hpr_g11_3_29⟩
  | 30 => exact ⟨ivs_g11_3_30, hpr_g11_3_30⟩
  | 31 => exact ⟨ivs_g11_3_31, hpr_g11_3_31⟩
  | 32 => exact ⟨ivs_g11_3_32, hpr_g11_3_32⟩
  | 33 => exact ⟨ivs_g11_3_33, hpr_g11_3_33⟩
  | 34 => exact ⟨ivs_g11_3_34, hpr_g11_3_34⟩
  | 35 => exact ⟨ivs_g11_3_35, hpr_g11_3_35⟩
  | 36 => exact ⟨ivs_g11_3_36, hpr_g11_3_36⟩
  | 37 => exact ⟨ivs_g11_3_37, hpr_g11_3_37⟩
  | 38 => exact ⟨ivs_g11_3_38, hpr_g11_3_38⟩
  | 39 => exact ⟨ivs_g11_3_39, hpr_g11_3_39⟩
  | 40 => exact ⟨ivs_g11_3_40, hpr_g11_3_40⟩
  | 41 => exact ⟨ivs_g11_3_41, hpr_g11_3_41⟩
  | 42 => exact ⟨ivs_g11_3_42, hpr_g11_3_42⟩
  | 43 => exact ⟨ivs_g11_3_43, hpr_g11_3_43⟩
  | 44 => exact ⟨ivs_g11_3_44, hpr_g11_3_44⟩
  | 45 => exact ⟨ivs_g11_3_45, hpr_g11_3_45⟩
  | 46 => exact ⟨ivs_g11_3_46, hpr_g11_3_46⟩
  | 47 => exact ⟨ivs_g11_3_47, hpr_g11_3_47⟩
  | 48 => exact ⟨ivs_g11_3_48, hpr_g11_3_48⟩
  | 49 => exact ⟨ivs_g11_3_49, hpr_g11_3_49⟩
  | 50 => exact ⟨ivs_g11_3_50, hpr_g11_3_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
