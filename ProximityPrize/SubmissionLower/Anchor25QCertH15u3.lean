import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup7
import ProximityPrize.SubmissionLower.AnchorRankGroup9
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

private abbrev pB_g15_3_5 := baseRank_73_40
private abbrev pT_g15_3_5 := tailRank_73_40
private theorem hpT_g15_3_5 : buildWUTables 73 40 = (pB_g15_3_5, pT_g15_3_5) := rank_eq_73_40
private abbrev pB_g15_3_36 := baseRank_85_44
private abbrev pT_g15_3_36 := tailRank_85_44
private theorem hpT_g15_3_36 : buildWUTables 85 44 = (pB_g15_3_36, pT_g15_3_36) := rank_eq_85_44
private abbrev pB_g15_3_39 := baseRank_48_25
private abbrev pT_g15_3_39 := tailRank_48_25
private theorem hpT_g15_3_39 : buildWUTables 48 25 = (pB_g15_3_39, pT_g15_3_39) := rank_eq_48_25
private abbrev pB_g15_3_42 := baseRank_88_44
private abbrev pT_g15_3_42 := tailRank_88_44
private theorem hpT_g15_3_42 : buildWUTables 88 44 = (pB_g15_3_42, pT_g15_3_42) := rank_eq_88_44
private abbrev pB_g15_3_44 := baseRank_97_48
private abbrev pT_g15_3_44 := tailRank_97_48
private theorem hpT_g15_3_44 : buildWUTables 97 48 = (pB_g15_3_44, pT_g15_3_44) := rank_eq_97_48
private abbrev pB_g15_3_49 := baseRank_103_51
private abbrev pT_g15_3_49 := tailRank_103_51
private theorem hpT_g15_3_49 : buildWUTables 103 51 = (pB_g15_3_49, pT_g15_3_49) := rank_eq_103_51
private abbrev pB_g15_3_51 := baseRank_78_40
private abbrev pT_g15_3_51 := tailRank_78_40
private theorem hpT_g15_3_51 : buildWUTables 78 40 = (pB_g15_3_51, pT_g15_3_51) := rank_eq_78_40
private abbrev pB_g15_3_55 := baseRank_56_28
private abbrev pT_g15_3_55 := tailRank_56_28
private theorem hpT_g15_3_55 : buildWUTables 56 28 = (pB_g15_3_55, pT_g15_3_55) := rank_eq_56_28
private abbrev pB_g15_3_61 := baseRank_107_52
private abbrev pT_g15_3_61 := tailRank_107_52
private theorem hpT_g15_3_61 : buildWUTables 107 52 = (pB_g15_3_61, pT_g15_3_61) := rank_eq_107_52
private abbrev pB_g15_3_86 := baseRank_60_31
private abbrev pT_g15_3_86 := tailRank_60_31
private theorem hpT_g15_3_86 : buildWUTables 60 31 = (pB_g15_3_86, pT_g15_3_86) := rank_eq_60_31
private def pTbl_g15_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g15_3_5, pT_g15_3_5)
  | 36 => (pB_g15_3_36, pT_g15_3_36)
  | 39 => (pB_g15_3_39, pT_g15_3_39)
  | 42 => (pB_g15_3_42, pT_g15_3_42)
  | 44 => (pB_g15_3_44, pT_g15_3_44)
  | 49 => (pB_g15_3_49, pT_g15_3_49)
  | 51 => (pB_g15_3_51, pT_g15_3_51)
  | 55 => (pB_g15_3_55, pT_g15_3_55)
  | 61 => (pB_g15_3_61, pT_g15_3_61)
  | 86 => (pB_g15_3_86, pT_g15_3_86)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g15_3_12_5 : statsWU 272 73 40 = (332519, 51126378, 15797816, 9449638828) := groupStats_272_73_40
private def ivs_g15_3_12 : List AQInterval := [⟨5, 237, 2, 1531689, 4227487, 19139324886, 18621374959, 0⟩, ⟨5, 209, 1, 4227488, 6950000, 16081423165, 15980221216, 0⟩]
private def mask_g15_3_12 (i : Nat) : Bool := (i == 5)
private def pSt_g15_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332519, 51126378, 15797816, 9449638828)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_12 : checkProfileCanon true 12 15 3 ivs_g15_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_12) (mask := mask_g15_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_5.symm)
    (by intro i hi; unfold mask_g15_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_12_5.symm)
    (by decide +kernel)

private theorem hst_g15_3_13_51 : statsWU 287 78 40 = (398400, 64726000, 20225660, 12627073200) := groupStats_287_78_40
private def ivs_g15_3_13 : List AQInterval := [⟨51, 245, 2, 1662760, 3798043, 94437492019, 93139635201, 0⟩, ⟨51, 223, 1, 3798044, 6950000, 224588979149, 224247470476, 0⟩]
private def mask_g15_3_13 (i : Nat) : Bool := (i == 51)
private def pSt_g15_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (398400, 64726000, 20225660, 12627073200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_13 : checkProfileCanon true 13 15 3 ivs_g15_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_13) (mask := mask_g15_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_51.symm)
    (by intro i hi; unfold mask_g15_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_13_51.symm)
    (by decide +kernel)

private theorem hst_g15_3_14_51 : statsWU 286 78 40 = (396800, 64266800, 20142720, 12495282800) := groupStats_286_78_40
private def ivs_g15_3_14 : List AQInterval := [⟨51, 248, 2, 1793831, 4068440, 81092497386, 79979088982, 0⟩, ⟨51, 223, 1, 4068441, 6950000, 187863009567, 187609353070, 0⟩]
private def mask_g15_3_14 (i : Nat) : Bool := (i == 51)
private def pSt_g15_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (396800, 64266800, 20142720, 12495282800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_14 : checkProfileCanon true 14 15 3 ivs_g15_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_14) (mask := mask_g15_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_51.symm)
    (by intro i hi; unfold mask_g15_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_14_51.symm)
    (by decide +kernel)

private theorem hst_g15_3_15_51 : statsWU 285 78 40 = (395200, 63809200, 20059780, 12364409200) := groupStats_285_78_40
private def ivs_g15_3_15 : List AQInterval := [⟨51, 250, 2, 1924902, 4289247, 66164258820, 65193821388, 0⟩, ⟨51, 222, 1, 4289248, 6950000, 184514002240, 184275918499, 0⟩]
private def mask_g15_3_15 (i : Nat) : Bool := (i == 51)
private def pSt_g15_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (395200, 63809200, 20059780, 12364409200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_15 : checkProfileCanon true 15 15 3 ivs_g15_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_15) (mask := mask_g15_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_51.symm)
    (by intro i hi; unfold mask_g15_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_15_51.symm)
    (by decide +kernel)

private theorem hst_g15_3_16_51 : statsWU 284 78 40 = (393600, 63353200, 19976840, 12234449200) := groupStats_284_78_40
private def ivs_g15_3_16 : List AQInterval := [⟨51, 252, 2, 2055973, 4477593, 53519428657, 52653533411, 0⟩, ⟨51, 223, 1, 4477594, 6950000, 163272956713, 163055079224, 0⟩]
private def mask_g15_3_16 (i : Nat) : Bool := (i == 51)
private def pSt_g15_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (393600, 63353200, 19976840, 12234449200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_16 : checkProfileCanon true 16 15 3 ivs_g15_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_16) (mask := mask_g15_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_51.symm)
    (by intro i hi; unfold mask_g15_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_16_51.symm)
    (by decide +kernel)

private theorem hst_g15_3_17_51 : statsWU 283 78 40 = (392000, 62898800, 19893900, 12105399600) := groupStats_283_78_40
private def ivs_g15_3_17 : List AQInterval := [⟨51, 254, 2, 2187044, 4640318, 42746066780, 41919032047, 0⟩, ⟨51, 223, 1, 4640319, 6950000, 162037815836, 161823272021, 0⟩]
private def mask_g15_3_17 (i : Nat) : Bool := (i == 51)
private def pSt_g15_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (392000, 62898800, 19893900, 12105399600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_17 : checkProfileCanon true 17 15 3 ivs_g15_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_17) (mask := mask_g15_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_51.symm)
    (by intro i hi; unfold mask_g15_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_17_51.symm)
    (by decide +kernel)

private theorem hst_g15_3_18_51 : statsWU 282 78 40 = (390400, 62446000, 19810960, 11977257200) := groupStats_282_78_40
private def ivs_g15_3_18 : List AQInterval := [⟨51, 256, 2, 2318115, 4787111, 33109306677, 32364191210, 0⟩, ⟨51, 223, 1, 4787112, 6950000, 168101499537, 167880432575, 0⟩]
private def mask_g15_3_18 (i : Nat) : Bool := (i == 51)
private def pSt_g15_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (390400, 62446000, 19810960, 11977257200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_18 : checkProfileCanon true 18 15 3 ivs_g15_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_18) (mask := mask_g15_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_51.symm)
    (by intro i hi; unfold mask_g15_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_18_51.symm)
    (by decide +kernel)

private theorem hst_g15_3_19_51 : statsWU 281 78 40 = (388800, 61994800, 19728020, 11850018800) := groupStats_281_78_40
private def ivs_g15_3_19 : List AQInterval := [⟨51, 257, 2, 2449186, 4921579, 19180908842, 18505189394, 0⟩, ⟨51, 224, 1, 4921580, 6950000, 154075035159, 153857186956, 0⟩]
private def mask_g15_3_19 (i : Nat) : Bool := (i == 51)
private def pSt_g15_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (388800, 61994800, 19728020, 11850018800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_19 : checkProfileCanon true 19 15 3 ivs_g15_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_19) (mask := mask_g15_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_51.symm)
    (by intro i hi; unfold mask_g15_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_19_51.symm)
    (by decide +kernel)

private theorem hst_g15_3_20_51 : statsWU 280 78 40 = (387200, 61545200, 19645080, 11723681200) := groupStats_280_78_40
private def ivs_g15_3_20 : List AQInterval := [⟨51, 259, 2, 2580257, 5047077, 11059823125, 10443679562, 0⟩, ⟨51, 225, 1, 5047078, 6950000, 143274824655, 143051882345, 0⟩]
private def mask_g15_3_20 (i : Nat) : Bool := (i == 51)
private def pSt_g15_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (387200, 61545200, 19645080, 11723681200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_20 : checkProfileCanon true 20 15 3 ivs_g15_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_20) (mask := mask_g15_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_51.symm)
    (by intro i hi; unfold mask_g15_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_20_51.symm)
    (by decide +kernel)

private theorem hst_g15_3_21_51 : statsWU 279 78 40 = (385600, 61097200, 19562140, 11598241200) := groupStats_279_78_40
private def ivs_g15_3_21 : List AQInterval := [⟨51, 261, 2, 2711328, 5162891, 3446272204, 2882073380, 0⟩, ⟨51, 225, 1, 5162892, 6950000, 155144494425, 154896537847, 0⟩]
private def mask_g15_3_21 (i : Nat) : Bool := (i == 51)
private def pSt_g15_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (385600, 61097200, 19562140, 11598241200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_21 : checkProfileCanon true 21 15 3 ivs_g15_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_21) (mask := mask_g15_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_51.symm)
    (by intro i hi; unfold mask_g15_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_21_51.symm)
    (by decide +kernel)

private theorem hst_g15_3_22_51 : statsWU 278 78 40 = (384000, 60650800, 19479200, 11473695600) := groupStats_278_78_40
private def ivs_g15_3_22 : List AQInterval := [⟨51, 264, 2, 2842399, 5235238, 2501395881, 1943245005, 0⟩, ⟨51, 226, 1, 5235239, 6950000, 152746093352, 152484881697, 0⟩]
private def mask_g15_3_22 (i : Nat) : Bool := (i == 51)
private def pSt_g15_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (384000, 60650800, 19479200, 11473695600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_22 : checkProfileCanon true 22 15 3 ivs_g15_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_22) (mask := mask_g15_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_51.symm)
    (by intro i hi; unfold mask_g15_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_22_51.symm)
    (by decide +kernel)

private theorem hst_g15_3_23_51 : statsWU 277 78 40 = (382400, 60206000, 19396260, 11350041200) := groupStats_277_78_40
private def ivs_g15_3_23 : List AQInterval := [⟨51, 266, 2, 2973470, 5241715, 0, 0, 0⟩, ⟨51, 228, 1, 5241716, 6950000, 147388331806, 147103703334, 0⟩]
private def mask_g15_3_23 (i : Nat) : Bool := (i == 51)
private def pSt_g15_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (382400, 60206000, 19396260, 11350041200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_23 : checkProfileCanon true 23 15 3 ivs_g15_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_23) (mask := mask_g15_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_51.symm)
    (by intro i hi; unfold mask_g15_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_23_51.symm)
    (by decide +kernel)

private theorem hst_g15_3_24_51 : statsWU 276 78 40 = (380800, 59762800, 19313320, 11227274800) := groupStats_276_78_40
private def ivs_g15_3_24 : List AQInterval := [⟨51, 267, 2, 3104541, 5123507, 0, 0, 0⟩, ⟨51, 232, 1, 5123508, 6950000, 173072784214, 172606881691, 0⟩]
private def mask_g15_3_24 (i : Nat) : Bool := (i == 51)
private def pSt_g15_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (380800, 59762800, 19313320, 11227274800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_24 : checkProfileCanon true 24 15 3 ivs_g15_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_24) (mask := mask_g15_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_51.symm)
    (by intro i hi; unfold mask_g15_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_24_51.symm)
    (by decide +kernel)

private theorem hst_g15_3_25_36 : statsWU 280 85 44 = (451242, 72464546, 24898720, 13846880124) := groupStats_280_85_44
private def ivs_g15_3_25 : List AQInterval := [⟨36, 268, 2, 3235612, 5364061, 36851899401, 35857090734, 0⟩, ⟨36, 236, 1, 5364062, 6950000, 218225194495, 217675110259, 0⟩]
private def mask_g15_3_25 (i : Nat) : Bool := (i == 36)
private def pSt_g15_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (451242, 72464546, 24898720, 13846880124)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_25 : checkProfileCanon true 25 15 3 ivs_g15_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_25) (mask := mask_g15_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_36.symm)
    (by intro i hi; unfold mask_g15_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_25_36.symm)
    (by decide +kernel)

private theorem hst_g15_3_26_36 : statsWU 279 85 44 = (449350, 71934786, 24791822, 13698547324) := groupStats_279_85_44
private def ivs_g15_3_26 : List AQInterval := [⟨36, 269, 2, 3366683, 5524118, 18855175857, 18124658123, 0⟩, ⟨36, 236, 1, 5524119, 6950000, 196902727277, 196475892768, 0⟩]
private def mask_g15_3_26 (i : Nat) : Bool := (i == 36)
private def pSt_g15_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (449350, 71934786, 24791822, 13698547324)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_26 : checkProfileCanon true 26 15 3 ivs_g15_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_26) (mask := mask_g15_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_36.symm)
    (by intro i hi; unfold mask_g15_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_26_36.symm)
    (by decide +kernel)

private theorem hst_g15_3_27_36 : statsWU 278 85 44 = (447458, 71406918, 24684924, 13551272152) := groupStats_278_85_44
private def ivs_g15_3_27 : List AQInterval := [⟨36, 271, 2, 3497754, 5668464, 7405196472, 6655207248, 0⟩, ⟨36, 236, 1, 5668465, 6950000, 185595938579, 185188958696, 0⟩]
private def mask_g15_3_27 (i : Nat) : Bool := (i == 36)
private def pSt_g15_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (447458, 71406918, 24684924, 13551272152)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_27 : checkProfileCanon true 27 15 3 ivs_g15_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_27) (mask := mask_g15_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_36.symm)
    (by intro i hi; unfold mask_g15_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_27_36.symm)
    (by decide +kernel)

private theorem hst_g15_3_28_36 : statsWU 277 85 44 = (445566, 70880942, 24578026, 13405050824) := groupStats_277_85_44
private def ivs_g15_3_28 : List AQInterval := [⟨36, 274, 2, 3628825, 5778268, 2982484264, 2321197595, 0⟩, ⟨36, 236, 1, 5778269, 6950000, 189974258808, 189399400566, 0⟩]
private def mask_g15_3_28 (i : Nat) : Bool := (i == 36)
private def pSt_g15_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (445566, 70880942, 24578026, 13405050824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_28 : checkProfileCanon true 28 15 3 ivs_g15_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_28) (mask := mask_g15_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_36.symm)
    (by intro i hi; unfold mask_g15_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_28_36.symm)
    (by decide +kernel)

private theorem hst_g15_3_29_36 : statsWU 276 85 44 = (443674, 70356858, 24471128, 13259879556) := groupStats_276_85_44
private def ivs_g15_3_29 : List AQInterval := [⟨36, 277, 2, 3759896, 5807557, 951544394, 299799620, 0⟩, ⟨36, 238, 1, 5807558, 6950000, 194542373238, 193832014382, 0⟩]
private def mask_g15_3_29 (i : Nat) : Bool := (i == 36)
private def pSt_g15_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (443674, 70356858, 24471128, 13259879556)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_29 : checkProfileCanon true 29 15 3 ivs_g15_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_29) (mask := mask_g15_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_36.symm)
    (by intro i hi; unfold mask_g15_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_29_36.symm)
    (by decide +kernel)

private theorem hst_g15_3_30_5 : statsWU 254 73 40 = (307211, 44457720, 14570378, 7691766238) := groupStats_254_73_40
private theorem hst_g15_3_30_36 : statsWU 275 85 44 = (441782, 69834666, 24364230, 13115754564) := groupStats_275_85_44
private def ivs_g15_3_30 : List AQInterval := [⟨36, 276, 2, 3890967, 5591859, 0, 0, 0⟩, ⟨5, 219, 1, 5591860, 6950000, 91843099618, 91383417216, 0⟩]
private def mask_g15_3_30 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g15_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (307211, 44457720, 14570378, 7691766238)
  | 36 => (441782, 69834666, 24364230, 13115754564)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_30 : checkProfileCanon true 30 15 3 ivs_g15_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_30) (mask := mask_g15_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_3_5.symm | inr hi => subst hi; exact hpT_g15_3_36.symm)
    (by intro i hi; unfold mask_g15_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_3_30_5.symm | inr hi => subst hi; exact hst_g15_3_30_36.symm)
    (by decide +kernel)

private theorem hst_g15_3_31_36 : statsWU 274 85 44 = (439890, 69314366, 24257332, 12972672064) := groupStats_274_85_44
private theorem hst_g15_3_31_55 : statsWU 179 56 28 = (127832, 13171742, 4634084, 1612239050) := groupStats_179_56_28
private def ivs_g15_3_31 : List AQInterval := [⟨36, 272, 2, 4022038, 5038048, 0, 0, 0⟩, ⟨55, 178, 1, 5038049, 6950000, 0, 0, 0⟩]
private def mask_g15_3_31 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g15_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (439890, 69314366, 24257332, 12972672064)
  | 55 => (127832, 13171742, 4634084, 1612239050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_31 : checkProfileCanon true 31 15 3 ivs_g15_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_31) (mask := mask_g15_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_3_36.symm | inr hi => subst hi; exact hpT_g15_3_55.symm)
    (by intro i hi; unfold mask_g15_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_3_31_36.symm | inr hi => subst hi; exact hst_g15_3_31_55.symm)
    (by decide +kernel)

private theorem hst_g15_3_32_36 : statsWU 273 85 44 = (437998, 68795958, 24150434, 12830628272) := groupStats_273_85_44
private theorem hst_g15_3_32_39 : statsWU 185 48 25 = (101250, 10548125, 3158800, 1325573125) := groupStats_185_48_25
private def ivs_g15_3_32 : List AQInterval := [⟨36, 274, 2, 4153109, 4738790, 0, 0, 0⟩, ⟨39, 176, 1, 4738791, 6950000, 0, 0, 0⟩]
private def mask_g15_3_32 (i : Nat) : Bool := (i == 36) || ((i == 39))
private def pSt_g15_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (437998, 68795958, 24150434, 12830628272)
  | 39 => (101250, 10548125, 3158800, 1325573125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_32 : checkProfileCanon true 32 15 3 ivs_g15_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_32) (mask := mask_g15_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_3_36.symm | inr hi => subst hi; exact hpT_g15_3_39.symm)
    (by intro i hi; unfold mask_g15_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_3_32_36.symm | inr hi => subst hi; exact hst_g15_3_32_39.symm)
    (by decide +kernel)

private theorem hst_g15_3_33_36 : statsWU 272 85 44 = (436106, 68279442, 24043536, 12689619404) := groupStats_272_85_44
private theorem hst_g15_3_33_39 : statsWU 184 48 25 = (100625, 10432500, 3138900, 1304182500) := groupStats_184_48_25
private def ivs_g15_3_33 : List AQInterval := [⟨36, 276, 2, 4284180, 4661718, 0, 0, 0⟩, ⟨39, 180, 1, 4661719, 6950000, 0, 0, 0⟩]
private def mask_g15_3_33 (i : Nat) : Bool := (i == 36) || ((i == 39))
private def pSt_g15_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (436106, 68279442, 24043536, 12689619404)
  | 39 => (100625, 10432500, 3138900, 1304182500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_33 : checkProfileCanon true 33 15 3 ivs_g15_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_33) (mask := mask_g15_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_3_36.symm | inr hi => subst hi; exact hpT_g15_3_39.symm)
    (by intro i hi; unfold mask_g15_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_3_33_36.symm | inr hi => subst hi; exact hst_g15_3_33_39.symm)
    (by decide +kernel)

private theorem hst_g15_3_34_36 : statsWU 271 85 44 = (434214, 67764818, 23936638, 12549641676) := groupStats_271_85_44
private theorem hst_g15_3_34_39 : statsWU 183 48 25 = (100000, 10317500, 3119000, 1283022500) := groupStats_183_48_25
private def ivs_g15_3_34 : List AQInterval := [⟨36, 278, 2, 4415251, 4652713, 0, 0, 0⟩, ⟨39, 182, 1, 4652714, 6950000, 4123613569, 4011953397, 0⟩]
private def mask_g15_3_34 (i : Nat) : Bool := (i == 36) || ((i == 39))
private def pSt_g15_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (434214, 67764818, 23936638, 12549641676)
  | 39 => (100000, 10317500, 3119000, 1283022500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_34 : checkProfileCanon true 34 15 3 ivs_g15_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_34) (mask := mask_g15_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_3_36.symm | inr hi => subst hi; exact hpT_g15_3_39.symm)
    (by intro i hi; unfold mask_g15_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_3_34_36.symm | inr hi => subst hi; exact hst_g15_3_34_39.symm)
    (by decide +kernel)

private theorem hst_g15_3_35_42 : statsWU 320 88 44 = (560925, 101746800, 32133090, 22136919300) := groupStats_320_88_44
private def ivs_g15_3_35 : List AQInterval := [⟨42, 307, 2, 4546322, 6950000, 0, 0, 0⟩]
private def mask_g15_3_35 (i : Nat) : Bool := (i == 42)
private def pSt_g15_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (560925, 101746800, 32133090, 22136919300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_35 : checkProfileCanon true 35 15 3 ivs_g15_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_35) (mask := mask_g15_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_42.symm)
    (by intro i hi; unfold mask_g15_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_35_42.symm)
    (by decide +kernel)

private theorem hst_g15_3_36_42 : statsWU 319 88 44 = (558900, 101098800, 32014620, 21929559300) := groupStats_319_88_44
private def ivs_g15_3_36 : List AQInterval := [⟨42, 309, 2, 4677393, 6950000, 0, 0, 0⟩]
private def mask_g15_3_36 (i : Nat) : Bool := (i == 42)
private def pSt_g15_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (558900, 101098800, 32014620, 21929559300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_36 : checkProfileCanon true 36 15 3 ivs_g15_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_36) (mask := mask_g15_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_42.symm)
    (by intro i hi; unfold mask_g15_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_36_42.symm)
    (by decide +kernel)

private theorem hst_g15_3_37_42 : statsWU 318 88 44 = (556875, 100452825, 31896150, 21723493275) := groupStats_318_88_44
private def ivs_g15_3_37 : List AQInterval := [⟨42, 311, 2, 4808464, 6950000, 0, 0, 0⟩]
private def mask_g15_3_37 (i : Nat) : Bool := (i == 42)
private def pSt_g15_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (556875, 100452825, 31896150, 21723493275)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_37 : checkProfileCanon true 37 15 3 ivs_g15_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_37) (mask := mask_g15_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_42.symm)
    (by intro i hi; unfold mask_g15_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_37_42.symm)
    (by decide +kernel)

private theorem hst_g15_3_38_42 : statsWU 317 88 44 = (554850, 99808875, 31777680, 21518717175) := groupStats_317_88_44
private def ivs_g15_3_38 : List AQInterval := [⟨42, 314, 2, 4939535, 6950000, 0, 0, 0⟩]
private def mask_g15_3_38 (i : Nat) : Bool := (i == 42)
private def pSt_g15_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (554850, 99808875, 31777680, 21518717175)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_38 : checkProfileCanon true 38 15 3 ivs_g15_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_38) (mask := mask_g15_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_42.symm)
    (by intro i hi; unfold mask_g15_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_38_42.symm)
    (by decide +kernel)

private theorem hst_g15_3_39_5 : statsWU 245 73 40 = (294557, 41294220, 13956659, 6900806878) := groupStats_245_73_40
private theorem hst_g15_3_39_42 : statsWU 316 88 44 = (552825, 99166950, 31659210, 21315226950) := groupStats_316_88_44
private def ivs_g15_3_39 : List AQInterval := [⟨42, 318, 2, 5070606, 6495624, 0, 0, 0⟩, ⟨5, 223, 1, 6495625, 6950000, 49257983027, 49018155745, 0⟩]
private def mask_g15_3_39 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g15_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (294557, 41294220, 13956659, 6900806878)
  | 42 => (552825, 99166950, 31659210, 21315226950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_39 : checkProfileCanon true 39 15 3 ivs_g15_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_39) (mask := mask_g15_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_3_5.symm | inr hi => subst hi; exact hpT_g15_3_42.symm)
    (by intro i hi; unfold mask_g15_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_3_39_5.symm | inr hi => subst hi; exact hst_g15_3_39_42.symm)
    (by decide +kernel)

private theorem hst_g15_3_40_44 : statsWU 315 97 48 = (655375, 118614300, 41271475, 25508993300) := groupStats_315_97_48
private def ivs_g15_3_40 : List AQInterval := [⟨44, 310, 2, 5201677, 6950000, 12734749861, 11829499945, 0⟩]
private def mask_g15_3_40 (i : Nat) : Bool := (i == 44)
private def pSt_g15_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 44 => (655375, 118614300, 41271475, 25508993300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_40 : checkProfileCanon true 40 15 3 ivs_g15_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_40) (mask := mask_g15_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_44.symm)
    (by intro i hi; unfold mask_g15_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_40_44.symm)
    (by decide +kernel)

private theorem hst_g15_3_41_49 : statsWU 279 103 51 = (629746, 103432680, 41871908, 19872263398) := groupStats_279_103_51
private def ivs_g15_3_41 : List AQInterval := [⟨49, 297, 2, 5332748, 6950000, 34280667646, 31944751853, 0⟩]
private def mask_g15_3_41 (i : Nat) : Bool := (i == 49)
private def pSt_g15_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (629746, 103432680, 41871908, 19872263398)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_41 : checkProfileCanon true 41 15 3 ivs_g15_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_41) (mask := mask_g15_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_49.symm)
    (by intro i hi; unfold mask_g15_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_41_49.symm)
    (by decide +kernel)

private theorem hst_g15_3_42_61 : statsWU 294 107 52 = (716772, 123804184, 49523306, 25044356484) := groupStats_294_107_52
private def ivs_g15_3_42 : List AQInterval := [⟨61, 310, 2, 5463819, 6950000, 85862094435, 82738865615, 0⟩]
private def mask_g15_3_42 (i : Nat) : Bool := (i == 61)
private def pSt_g15_3_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (716772, 123804184, 49523306, 25044356484)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_42 : checkProfileCanon true 42 15 3 ivs_g15_3_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_42) (mask := mask_g15_3_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_61.symm)
    (by intro i hi; unfold mask_g15_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_42_61.symm)
    (by decide +kernel)

private theorem hst_g15_3_43_61 : statsWU 293 107 52 = (713804, 122931592, 49312154, 24787814436) := groupStats_293_107_52
private def ivs_g15_3_43 : List AQInterval := [⟨61, 308, 2, 5594890, 6950000, 45037712469, 43160915820, 0⟩]
private def mask_g15_3_43 (i : Nat) : Bool := (i == 61)
private def pSt_g15_3_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (713804, 122931592, 49312154, 24787814436)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_43 : checkProfileCanon true 43 15 3 ivs_g15_3_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_43) (mask := mask_g15_3_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_61.symm)
    (by intro i hi; unfold mask_g15_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_43_61.symm)
    (by decide +kernel)

private theorem hst_g15_3_44_61 : statsWU 292 107 52 = (710836, 122061968, 49101002, 24533014604) := groupStats_292_107_52
private def ivs_g15_3_44 : List AQInterval := [⟨61, 308, 2, 5725961, 6950000, 15114193138, 13810649430, 0⟩]
private def mask_g15_3_44 (i : Nat) : Bool := (i == 61)
private def pSt_g15_3_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (710836, 122061968, 49101002, 24533014604)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_44 : checkProfileCanon true 44 15 3 ivs_g15_3_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_44) (mask := mask_g15_3_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_61.symm)
    (by intro i hi; unfold mask_g15_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_44_61.symm)
    (by decide +kernel)

private theorem hst_g15_3_45_61 : statsWU 291 107 52 = (707868, 121195312, 48889850, 24279951052) := groupStats_291_107_52
private def ivs_g15_3_45 : List AQInterval := [⟨61, 308, 2, 5857032, 6950000, 0, 0, 0⟩]
private def mask_g15_3_45 (i : Nat) : Bool := (i == 61)
private def pSt_g15_3_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (707868, 121195312, 48889850, 24279951052)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_45 : checkProfileCanon true 45 15 3 ivs_g15_3_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_45) (mask := mask_g15_3_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_61.symm)
    (by intro i hi; unfold mask_g15_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_45_61.symm)
    (by decide +kernel)

private theorem hst_g15_3_46_61 : statsWU 290 107 52 = (704900, 120331624, 48678698, 24028617844) := groupStats_290_107_52
private def ivs_g15_3_46 : List AQInterval := [⟨61, 308, 2, 5988103, 6950000, 0, 0, 0⟩]
private def mask_g15_3_46 (i : Nat) : Bool := (i == 61)
private def pSt_g15_3_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (704900, 120331624, 48678698, 24028617844)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_46 : checkProfileCanon true 46 15 3 ivs_g15_3_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_46) (mask := mask_g15_3_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_61.symm)
    (by intro i hi; unfold mask_g15_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_46_61.symm)
    (by decide +kernel)

private theorem hst_g15_3_47_61 : statsWU 289 107 52 = (701932, 119470904, 48467546, 23779009044) := groupStats_289_107_52
private def ivs_g15_3_47 : List AQInterval := [⟨61, 309, 2, 6119174, 6950000, 0, 0, 0⟩]
private def mask_g15_3_47 (i : Nat) : Bool := (i == 61)
private def pSt_g15_3_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (701932, 119470904, 48467546, 23779009044)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_47 : checkProfileCanon true 47 15 3 ivs_g15_3_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_47) (mask := mask_g15_3_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_61.symm)
    (by intro i hi; unfold mask_g15_3_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_47_61.symm)
    (by decide +kernel)

private theorem hst_g15_3_48_61 : statsWU 288 107 52 = (698964, 118613152, 48256394, 23531118716) := groupStats_288_107_52
private def ivs_g15_3_48 : List AQInterval := [⟨61, 313, 2, 6250245, 6950000, 0, 0, 0⟩]
private def mask_g15_3_48 (i : Nat) : Bool := (i == 61)
private def pSt_g15_3_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (698964, 118613152, 48256394, 23531118716)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_48 : checkProfileCanon true 48 15 3 ivs_g15_3_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_48) (mask := mask_g15_3_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_61.symm)
    (by intro i hi; unfold mask_g15_3_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_48_61.symm)
    (by decide +kernel)

private theorem hst_g15_3_49_86 : statsWU 168 60 31 = (133579, 13147441, 5167855, 1519734049) := groupStats_168_60_31
private def ivs_g15_3_49 : List AQInterval := [⟨86, 195, 1, 6381316, 6950000, 1238190396, 1126788400, 0⟩]
private def mask_g15_3_49 (i : Nat) : Bool := (i == 86)
private def pSt_g15_3_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 86 => (133579, 13147441, 5167855, 1519734049)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_49 : checkProfileCanon true 49 15 3 ivs_g15_3_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_49) (mask := mask_g15_3_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_86.symm)
    (by intro i hi; unfold mask_g15_3_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_49_86.symm)
    (by decide +kernel)

private theorem hst_g15_3_50_86 : statsWU 167 60 31 = (132618, 12985993, 5129570, 1492610785) := groupStats_167_60_31
private def ivs_g15_3_50 : List AQInterval := [⟨86, 196, 1, 6512387, 6950000, 0, 0, 0⟩]
private def mask_g15_3_50 (i : Nat) : Bool := (i == 86)
private def pSt_g15_3_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 86 => (132618, 12985993, 5129570, 1492610785)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_3_50 : checkProfileCanon true 50 15 3 ivs_g15_3_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_3) (ySt := yStLit) (pSt := pSt_g15_3_50) (mask := mask_g15_3_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_3_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_3_86.symm)
    (by intro i hi; unfold mask_g15_3_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_3_50_86.symm)
    (by decide +kernel)

theorem groupHi_15_3_ok (d : Nat) (hd1 : 12 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 15 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
  | 9 => omega
  | 10 => omega
  | 11 => omega
  | 12 => exact ⟨ivs_g15_3_12, hpr_g15_3_12⟩
  | 13 => exact ⟨ivs_g15_3_13, hpr_g15_3_13⟩
  | 14 => exact ⟨ivs_g15_3_14, hpr_g15_3_14⟩
  | 15 => exact ⟨ivs_g15_3_15, hpr_g15_3_15⟩
  | 16 => exact ⟨ivs_g15_3_16, hpr_g15_3_16⟩
  | 17 => exact ⟨ivs_g15_3_17, hpr_g15_3_17⟩
  | 18 => exact ⟨ivs_g15_3_18, hpr_g15_3_18⟩
  | 19 => exact ⟨ivs_g15_3_19, hpr_g15_3_19⟩
  | 20 => exact ⟨ivs_g15_3_20, hpr_g15_3_20⟩
  | 21 => exact ⟨ivs_g15_3_21, hpr_g15_3_21⟩
  | 22 => exact ⟨ivs_g15_3_22, hpr_g15_3_22⟩
  | 23 => exact ⟨ivs_g15_3_23, hpr_g15_3_23⟩
  | 24 => exact ⟨ivs_g15_3_24, hpr_g15_3_24⟩
  | 25 => exact ⟨ivs_g15_3_25, hpr_g15_3_25⟩
  | 26 => exact ⟨ivs_g15_3_26, hpr_g15_3_26⟩
  | 27 => exact ⟨ivs_g15_3_27, hpr_g15_3_27⟩
  | 28 => exact ⟨ivs_g15_3_28, hpr_g15_3_28⟩
  | 29 => exact ⟨ivs_g15_3_29, hpr_g15_3_29⟩
  | 30 => exact ⟨ivs_g15_3_30, hpr_g15_3_30⟩
  | 31 => exact ⟨ivs_g15_3_31, hpr_g15_3_31⟩
  | 32 => exact ⟨ivs_g15_3_32, hpr_g15_3_32⟩
  | 33 => exact ⟨ivs_g15_3_33, hpr_g15_3_33⟩
  | 34 => exact ⟨ivs_g15_3_34, hpr_g15_3_34⟩
  | 35 => exact ⟨ivs_g15_3_35, hpr_g15_3_35⟩
  | 36 => exact ⟨ivs_g15_3_36, hpr_g15_3_36⟩
  | 37 => exact ⟨ivs_g15_3_37, hpr_g15_3_37⟩
  | 38 => exact ⟨ivs_g15_3_38, hpr_g15_3_38⟩
  | 39 => exact ⟨ivs_g15_3_39, hpr_g15_3_39⟩
  | 40 => exact ⟨ivs_g15_3_40, hpr_g15_3_40⟩
  | 41 => exact ⟨ivs_g15_3_41, hpr_g15_3_41⟩
  | 42 => exact ⟨ivs_g15_3_42, hpr_g15_3_42⟩
  | 43 => exact ⟨ivs_g15_3_43, hpr_g15_3_43⟩
  | 44 => exact ⟨ivs_g15_3_44, hpr_g15_3_44⟩
  | 45 => exact ⟨ivs_g15_3_45, hpr_g15_3_45⟩
  | 46 => exact ⟨ivs_g15_3_46, hpr_g15_3_46⟩
  | 47 => exact ⟨ivs_g15_3_47, hpr_g15_3_47⟩
  | 48 => exact ⟨ivs_g15_3_48, hpr_g15_3_48⟩
  | 49 => exact ⟨ivs_g15_3_49, hpr_g15_3_49⟩
  | 50 => exact ⟨ivs_g15_3_50, hpr_g15_3_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
