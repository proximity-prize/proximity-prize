import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup48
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

private abbrev pB_g15_1_5 := baseRank_73_42
private abbrev pT_g15_1_5 := tailRank_73_42
private theorem hpT_g15_1_5 : buildWUTables 73 42 = (pB_g15_1_5, pT_g15_1_5) := rank_eq_73_42
private abbrev pB_g15_1_36 := baseRank_85_46
private abbrev pT_g15_1_36 := tailRank_85_46
private theorem hpT_g15_1_36 : buildWUTables 85 46 = (pB_g15_1_36, pT_g15_1_36) := rank_eq_85_46
private abbrev pB_g15_1_39 := baseRank_48_27
private abbrev pT_g15_1_39 := tailRank_48_27
private theorem hpT_g15_1_39 : buildWUTables 48 27 = (pB_g15_1_39, pT_g15_1_39) := rank_eq_48_27
private abbrev pB_g15_1_42 := baseRank_88_46
private abbrev pT_g15_1_42 := tailRank_88_46
private theorem hpT_g15_1_42 : buildWUTables 88 46 = (pB_g15_1_42, pT_g15_1_42) := rank_eq_88_46
private abbrev pB_g15_1_44 := baseRank_97_50
private abbrev pT_g15_1_44 := tailRank_97_50
private theorem hpT_g15_1_44 : buildWUTables 97 50 = (pB_g15_1_44, pT_g15_1_44) := rank_eq_97_50
private abbrev pB_g15_1_49 := baseRank_103_53
private abbrev pT_g15_1_49 := tailRank_103_53
private theorem hpT_g15_1_49 : buildWUTables 103 53 = (pB_g15_1_49, pT_g15_1_49) := rank_eq_103_53
private abbrev pB_g15_1_51 := baseRank_78_42
private abbrev pT_g15_1_51 := tailRank_78_42
private theorem hpT_g15_1_51 : buildWUTables 78 42 = (pB_g15_1_51, pT_g15_1_51) := rank_eq_78_42
private abbrev pB_g15_1_55 := baseRank_56_30
private abbrev pT_g15_1_55 := tailRank_56_30
private theorem hpT_g15_1_55 : buildWUTables 56 30 = (pB_g15_1_55, pT_g15_1_55) := rank_eq_56_30
private abbrev pB_g15_1_61 := baseRank_107_54
private abbrev pT_g15_1_61 := tailRank_107_54
private theorem hpT_g15_1_61 : buildWUTables 107 54 = (pB_g15_1_61, pT_g15_1_61) := rank_eq_107_54
private abbrev pB_g15_1_86 := baseRank_60_33
private abbrev pT_g15_1_86 := tailRank_60_33
private theorem hpT_g15_1_86 : buildWUTables 60 33 = (pB_g15_1_86, pT_g15_1_86) := rank_eq_60_33
private def pTbl_g15_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g15_1_5, pT_g15_1_5)
  | 36 => (pB_g15_1_36, pT_g15_1_36)
  | 39 => (pB_g15_1_39, pT_g15_1_39)
  | 42 => (pB_g15_1_42, pT_g15_1_42)
  | 44 => (pB_g15_1_44, pT_g15_1_44)
  | 49 => (pB_g15_1_49, pT_g15_1_49)
  | 51 => (pB_g15_1_51, pT_g15_1_51)
  | 55 => (pB_g15_1_55, pT_g15_1_55)
  | 61 => (pB_g15_1_61, pT_g15_1_61)
  | 86 => (pB_g15_1_86, pT_g15_1_86)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g15_1_14_51 : statsWU 286 78 42 = (396800, 64266800, 20142720, 12495282800) := groupStats_286_78_42
private def ivs_g15_1_14 : List AQInterval := [⟨51, 248, 2, 1793831, 4068440, 81092497386, 79979088982, 0⟩, ⟨51, 223, 1, 4068441, 6950000, 187863009567, 187609353070, 0⟩]
private def mask_g15_1_14 (i : Nat) : Bool := (i == 51)
private def pSt_g15_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (396800, 64266800, 20142720, 12495282800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_14 : checkProfileCanon true 14 15 1 ivs_g15_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_14) (mask := mask_g15_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_51.symm)
    (by intro i hi; unfold mask_g15_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_14_51.symm)
    (by decide +kernel)

private theorem hst_g15_1_15_51 : statsWU 285 78 42 = (395200, 63809200, 20059780, 12364409200) := groupStats_285_78_42
private def ivs_g15_1_15 : List AQInterval := [⟨51, 250, 2, 1924902, 4289247, 66164258820, 65193821388, 0⟩, ⟨51, 222, 1, 4289248, 6950000, 184514002240, 184275918499, 0⟩]
private def mask_g15_1_15 (i : Nat) : Bool := (i == 51)
private def pSt_g15_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (395200, 63809200, 20059780, 12364409200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_15 : checkProfileCanon true 15 15 1 ivs_g15_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_15) (mask := mask_g15_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_51.symm)
    (by intro i hi; unfold mask_g15_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_15_51.symm)
    (by decide +kernel)

private theorem hst_g15_1_16_51 : statsWU 284 78 42 = (393600, 63353200, 19976840, 12234449200) := groupStats_284_78_42
private def ivs_g15_1_16 : List AQInterval := [⟨51, 252, 2, 2055973, 4477593, 53519428657, 52653533411, 0⟩, ⟨51, 223, 1, 4477594, 6950000, 163272956713, 163055079224, 0⟩]
private def mask_g15_1_16 (i : Nat) : Bool := (i == 51)
private def pSt_g15_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (393600, 63353200, 19976840, 12234449200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_16 : checkProfileCanon true 16 15 1 ivs_g15_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_16) (mask := mask_g15_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_51.symm)
    (by intro i hi; unfold mask_g15_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_16_51.symm)
    (by decide +kernel)

private theorem hst_g15_1_17_51 : statsWU 283 78 42 = (392000, 62898800, 19893900, 12105399600) := groupStats_283_78_42
private def ivs_g15_1_17 : List AQInterval := [⟨51, 254, 2, 2187044, 4640318, 42746066780, 41919032047, 0⟩, ⟨51, 223, 1, 4640319, 6950000, 162037815836, 161823272021, 0⟩]
private def mask_g15_1_17 (i : Nat) : Bool := (i == 51)
private def pSt_g15_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (392000, 62898800, 19893900, 12105399600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_17 : checkProfileCanon true 17 15 1 ivs_g15_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_17) (mask := mask_g15_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_51.symm)
    (by intro i hi; unfold mask_g15_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_17_51.symm)
    (by decide +kernel)

private theorem hst_g15_1_18_51 : statsWU 282 78 42 = (390400, 62446000, 19810960, 11977257200) := groupStats_282_78_42
private def ivs_g15_1_18 : List AQInterval := [⟨51, 256, 2, 2318115, 4787111, 33109306677, 32364191210, 0⟩, ⟨51, 223, 1, 4787112, 6950000, 168101499537, 167880432575, 0⟩]
private def mask_g15_1_18 (i : Nat) : Bool := (i == 51)
private def pSt_g15_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (390400, 62446000, 19810960, 11977257200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_18 : checkProfileCanon true 18 15 1 ivs_g15_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_18) (mask := mask_g15_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_51.symm)
    (by intro i hi; unfold mask_g15_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_18_51.symm)
    (by decide +kernel)

private theorem hst_g15_1_19_51 : statsWU 281 78 42 = (388800, 61994800, 19728020, 11850018800) := groupStats_281_78_42
private def ivs_g15_1_19 : List AQInterval := [⟨51, 257, 2, 2449186, 4921579, 19180908842, 18505189394, 0⟩, ⟨51, 224, 1, 4921580, 6950000, 154075035159, 153857186956, 0⟩]
private def mask_g15_1_19 (i : Nat) : Bool := (i == 51)
private def pSt_g15_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (388800, 61994800, 19728020, 11850018800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_19 : checkProfileCanon true 19 15 1 ivs_g15_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_19) (mask := mask_g15_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_51.symm)
    (by intro i hi; unfold mask_g15_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_19_51.symm)
    (by decide +kernel)

private theorem hst_g15_1_20_51 : statsWU 280 78 42 = (387200, 61545200, 19645080, 11723681200) := groupStats_280_78_42
private def ivs_g15_1_20 : List AQInterval := [⟨51, 259, 2, 2580257, 5047077, 11059823125, 10443679562, 0⟩, ⟨51, 225, 1, 5047078, 6950000, 143274824655, 143051882345, 0⟩]
private def mask_g15_1_20 (i : Nat) : Bool := (i == 51)
private def pSt_g15_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (387200, 61545200, 19645080, 11723681200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_20 : checkProfileCanon true 20 15 1 ivs_g15_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_20) (mask := mask_g15_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_51.symm)
    (by intro i hi; unfold mask_g15_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_20_51.symm)
    (by decide +kernel)

private theorem hst_g15_1_21_51 : statsWU 279 78 42 = (385600, 61097200, 19562140, 11598241200) := groupStats_279_78_42
private def ivs_g15_1_21 : List AQInterval := [⟨51, 261, 2, 2711328, 5162891, 3446272204, 2882073380, 0⟩, ⟨51, 225, 1, 5162892, 6950000, 155144494425, 154896537847, 0⟩]
private def mask_g15_1_21 (i : Nat) : Bool := (i == 51)
private def pSt_g15_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (385600, 61097200, 19562140, 11598241200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_21 : checkProfileCanon true 21 15 1 ivs_g15_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_21) (mask := mask_g15_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_51.symm)
    (by intro i hi; unfold mask_g15_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_21_51.symm)
    (by decide +kernel)

private theorem hst_g15_1_22_51 : statsWU 278 78 42 = (384000, 60650800, 19479200, 11473695600) := groupStats_278_78_42
private def ivs_g15_1_22 : List AQInterval := [⟨51, 264, 2, 2842399, 5235238, 2501395881, 1943245005, 0⟩, ⟨51, 226, 1, 5235239, 6950000, 152746093352, 152484881697, 0⟩]
private def mask_g15_1_22 (i : Nat) : Bool := (i == 51)
private def pSt_g15_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (384000, 60650800, 19479200, 11473695600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_22 : checkProfileCanon true 22 15 1 ivs_g15_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_22) (mask := mask_g15_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_51.symm)
    (by intro i hi; unfold mask_g15_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_22_51.symm)
    (by decide +kernel)

private theorem hst_g15_1_23_51 : statsWU 277 78 42 = (382400, 60206000, 19396260, 11350041200) := groupStats_277_78_42
private def ivs_g15_1_23 : List AQInterval := [⟨51, 266, 2, 2973470, 5241715, 0, 0, 0⟩, ⟨51, 228, 1, 5241716, 6950000, 147388331806, 147103703334, 0⟩]
private def mask_g15_1_23 (i : Nat) : Bool := (i == 51)
private def pSt_g15_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (382400, 60206000, 19396260, 11350041200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_23 : checkProfileCanon true 23 15 1 ivs_g15_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_23) (mask := mask_g15_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_51.symm)
    (by intro i hi; unfold mask_g15_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_23_51.symm)
    (by decide +kernel)

private theorem hst_g15_1_24_51 : statsWU 276 78 42 = (380800, 59762800, 19313320, 11227274800) := groupStats_276_78_42
private def ivs_g15_1_24 : List AQInterval := [⟨51, 267, 2, 3104541, 5123507, 0, 0, 0⟩, ⟨51, 232, 1, 5123508, 6950000, 173072784214, 172606881691, 0⟩]
private def mask_g15_1_24 (i : Nat) : Bool := (i == 51)
private def pSt_g15_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (380800, 59762800, 19313320, 11227274800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_24 : checkProfileCanon true 24 15 1 ivs_g15_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_24) (mask := mask_g15_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_51.symm)
    (by intro i hi; unfold mask_g15_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_24_51.symm)
    (by decide +kernel)

private theorem hst_g15_1_25_36 : statsWU 280 85 46 = (451242, 72464546, 24898720, 13846880124) := groupStats_280_85_46
private def ivs_g15_1_25 : List AQInterval := [⟨36, 268, 2, 3235612, 5364061, 36851899401, 35857090734, 0⟩, ⟨36, 236, 1, 5364062, 6950000, 218225194495, 217675110259, 0⟩]
private def mask_g15_1_25 (i : Nat) : Bool := (i == 36)
private def pSt_g15_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (451242, 72464546, 24898720, 13846880124)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_25 : checkProfileCanon true 25 15 1 ivs_g15_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_25) (mask := mask_g15_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_36.symm)
    (by intro i hi; unfold mask_g15_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_25_36.symm)
    (by decide +kernel)

private theorem hst_g15_1_26_36 : statsWU 279 85 46 = (449350, 71934786, 24791822, 13698547324) := groupStats_279_85_46
private def ivs_g15_1_26 : List AQInterval := [⟨36, 269, 2, 3366683, 5524118, 18855175857, 18124658123, 0⟩, ⟨36, 236, 1, 5524119, 6950000, 196902727277, 196475892768, 0⟩]
private def mask_g15_1_26 (i : Nat) : Bool := (i == 36)
private def pSt_g15_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (449350, 71934786, 24791822, 13698547324)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_26 : checkProfileCanon true 26 15 1 ivs_g15_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_26) (mask := mask_g15_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_36.symm)
    (by intro i hi; unfold mask_g15_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_26_36.symm)
    (by decide +kernel)

private theorem hst_g15_1_27_36 : statsWU 278 85 46 = (447458, 71406918, 24684924, 13551272152) := groupStats_278_85_46
private def ivs_g15_1_27 : List AQInterval := [⟨36, 271, 2, 3497754, 5668464, 7405196472, 6655207248, 0⟩, ⟨36, 236, 1, 5668465, 6950000, 185595938579, 185188958696, 0⟩]
private def mask_g15_1_27 (i : Nat) : Bool := (i == 36)
private def pSt_g15_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (447458, 71406918, 24684924, 13551272152)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_27 : checkProfileCanon true 27 15 1 ivs_g15_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_27) (mask := mask_g15_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_36.symm)
    (by intro i hi; unfold mask_g15_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_27_36.symm)
    (by decide +kernel)

private theorem hst_g15_1_28_36 : statsWU 277 85 46 = (445566, 70880942, 24578026, 13405050824) := groupStats_277_85_46
private def ivs_g15_1_28 : List AQInterval := [⟨36, 274, 2, 3628825, 5778268, 2982484264, 2321197595, 0⟩, ⟨36, 236, 1, 5778269, 6950000, 189974258808, 189399400566, 0⟩]
private def mask_g15_1_28 (i : Nat) : Bool := (i == 36)
private def pSt_g15_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (445566, 70880942, 24578026, 13405050824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_28 : checkProfileCanon true 28 15 1 ivs_g15_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_28) (mask := mask_g15_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_36.symm)
    (by intro i hi; unfold mask_g15_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_28_36.symm)
    (by decide +kernel)

private theorem hst_g15_1_29_36 : statsWU 276 85 46 = (443674, 70356858, 24471128, 13259879556) := groupStats_276_85_46
private def ivs_g15_1_29 : List AQInterval := [⟨36, 277, 2, 3759896, 5807557, 951544394, 299799620, 0⟩, ⟨36, 238, 1, 5807558, 6950000, 194542373238, 193832014382, 0⟩]
private def mask_g15_1_29 (i : Nat) : Bool := (i == 36)
private def pSt_g15_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (443674, 70356858, 24471128, 13259879556)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_29 : checkProfileCanon true 29 15 1 ivs_g15_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_29) (mask := mask_g15_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_36.symm)
    (by intro i hi; unfold mask_g15_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_29_36.symm)
    (by decide +kernel)

private theorem hst_g15_1_30_5 : statsWU 254 73 42 = (307211, 44457720, 14570378, 7691766238) := groupStats_254_73_42
private theorem hst_g15_1_30_36 : statsWU 275 85 46 = (441782, 69834666, 24364230, 13115754564) := groupStats_275_85_46
private def ivs_g15_1_30 : List AQInterval := [⟨36, 276, 2, 3890967, 5591859, 0, 0, 0⟩, ⟨5, 219, 1, 5591860, 6950000, 91843099618, 91383417216, 0⟩]
private def mask_g15_1_30 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g15_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (307211, 44457720, 14570378, 7691766238)
  | 36 => (441782, 69834666, 24364230, 13115754564)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_30 : checkProfileCanon true 30 15 1 ivs_g15_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_30) (mask := mask_g15_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_1_5.symm | inr hi => subst hi; exact hpT_g15_1_36.symm)
    (by intro i hi; unfold mask_g15_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_1_30_5.symm | inr hi => subst hi; exact hst_g15_1_30_36.symm)
    (by decide +kernel)

private theorem hst_g15_1_31_36 : statsWU 274 85 46 = (439890, 69314366, 24257332, 12972672064) := groupStats_274_85_46
private theorem hst_g15_1_31_55 : statsWU 179 56 30 = (127832, 13171742, 4634084, 1612239050) := groupStats_179_56_30
private def ivs_g15_1_31 : List AQInterval := [⟨36, 272, 2, 4022038, 5038048, 0, 0, 0⟩, ⟨55, 178, 1, 5038049, 6950000, 0, 0, 0⟩]
private def mask_g15_1_31 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g15_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (439890, 69314366, 24257332, 12972672064)
  | 55 => (127832, 13171742, 4634084, 1612239050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_31 : checkProfileCanon true 31 15 1 ivs_g15_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_31) (mask := mask_g15_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_1_36.symm | inr hi => subst hi; exact hpT_g15_1_55.symm)
    (by intro i hi; unfold mask_g15_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_1_31_36.symm | inr hi => subst hi; exact hst_g15_1_31_55.symm)
    (by decide +kernel)

private theorem hst_g15_1_32_36 : statsWU 273 85 46 = (437998, 68795958, 24150434, 12830628272) := groupStats_273_85_46
private theorem hst_g15_1_32_39 : statsWU 185 48 27 = (101250, 10548125, 3158800, 1325573125) := groupStats_185_48_27
private def ivs_g15_1_32 : List AQInterval := [⟨36, 274, 2, 4153109, 4738790, 0, 0, 0⟩, ⟨39, 176, 1, 4738791, 6950000, 0, 0, 0⟩]
private def mask_g15_1_32 (i : Nat) : Bool := (i == 36) || ((i == 39))
private def pSt_g15_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (437998, 68795958, 24150434, 12830628272)
  | 39 => (101250, 10548125, 3158800, 1325573125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_32 : checkProfileCanon true 32 15 1 ivs_g15_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_32) (mask := mask_g15_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_1_36.symm | inr hi => subst hi; exact hpT_g15_1_39.symm)
    (by intro i hi; unfold mask_g15_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_1_32_36.symm | inr hi => subst hi; exact hst_g15_1_32_39.symm)
    (by decide +kernel)

private theorem hst_g15_1_33_36 : statsWU 272 85 46 = (436106, 68279442, 24043536, 12689619404) := groupStats_272_85_46
private theorem hst_g15_1_33_39 : statsWU 184 48 27 = (100625, 10432500, 3138900, 1304182500) := groupStats_184_48_27
private def ivs_g15_1_33 : List AQInterval := [⟨36, 276, 2, 4284180, 4661718, 0, 0, 0⟩, ⟨39, 180, 1, 4661719, 6950000, 0, 0, 0⟩]
private def mask_g15_1_33 (i : Nat) : Bool := (i == 36) || ((i == 39))
private def pSt_g15_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (436106, 68279442, 24043536, 12689619404)
  | 39 => (100625, 10432500, 3138900, 1304182500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_33 : checkProfileCanon true 33 15 1 ivs_g15_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_33) (mask := mask_g15_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_1_36.symm | inr hi => subst hi; exact hpT_g15_1_39.symm)
    (by intro i hi; unfold mask_g15_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_1_33_36.symm | inr hi => subst hi; exact hst_g15_1_33_39.symm)
    (by decide +kernel)

private theorem hst_g15_1_34_36 : statsWU 271 85 46 = (434214, 67764818, 23936638, 12549641676) := groupStats_271_85_46
private theorem hst_g15_1_34_39 : statsWU 183 48 27 = (100000, 10317500, 3119000, 1283022500) := groupStats_183_48_27
private def ivs_g15_1_34 : List AQInterval := [⟨36, 278, 2, 4415251, 4652713, 0, 0, 0⟩, ⟨39, 182, 1, 4652714, 6950000, 4123613569, 4011953397, 0⟩]
private def mask_g15_1_34 (i : Nat) : Bool := (i == 36) || ((i == 39))
private def pSt_g15_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (434214, 67764818, 23936638, 12549641676)
  | 39 => (100000, 10317500, 3119000, 1283022500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_34 : checkProfileCanon true 34 15 1 ivs_g15_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_34) (mask := mask_g15_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_1_36.symm | inr hi => subst hi; exact hpT_g15_1_39.symm)
    (by intro i hi; unfold mask_g15_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_1_34_36.symm | inr hi => subst hi; exact hst_g15_1_34_39.symm)
    (by decide +kernel)

private theorem hst_g15_1_35_42 : statsWU 320 88 46 = (560925, 101746800, 32133090, 22136919300) := groupStats_320_88_46
private def ivs_g15_1_35 : List AQInterval := [⟨42, 307, 2, 4546322, 6950000, 0, 0, 0⟩]
private def mask_g15_1_35 (i : Nat) : Bool := (i == 42)
private def pSt_g15_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (560925, 101746800, 32133090, 22136919300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_35 : checkProfileCanon true 35 15 1 ivs_g15_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_35) (mask := mask_g15_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_42.symm)
    (by intro i hi; unfold mask_g15_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_35_42.symm)
    (by decide +kernel)

private theorem hst_g15_1_36_42 : statsWU 319 88 46 = (558900, 101098800, 32014620, 21929559300) := groupStats_319_88_46
private def ivs_g15_1_36 : List AQInterval := [⟨42, 309, 2, 4677393, 6950000, 0, 0, 0⟩]
private def mask_g15_1_36 (i : Nat) : Bool := (i == 42)
private def pSt_g15_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (558900, 101098800, 32014620, 21929559300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_36 : checkProfileCanon true 36 15 1 ivs_g15_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_36) (mask := mask_g15_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_42.symm)
    (by intro i hi; unfold mask_g15_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_36_42.symm)
    (by decide +kernel)

private theorem hst_g15_1_37_42 : statsWU 318 88 46 = (556875, 100452825, 31896150, 21723493275) := groupStats_318_88_46
private def ivs_g15_1_37 : List AQInterval := [⟨42, 311, 2, 4808464, 6950000, 0, 0, 0⟩]
private def mask_g15_1_37 (i : Nat) : Bool := (i == 42)
private def pSt_g15_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (556875, 100452825, 31896150, 21723493275)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_37 : checkProfileCanon true 37 15 1 ivs_g15_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_37) (mask := mask_g15_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_42.symm)
    (by intro i hi; unfold mask_g15_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_37_42.symm)
    (by decide +kernel)

private theorem hst_g15_1_38_42 : statsWU 317 88 46 = (554850, 99808875, 31777680, 21518717175) := groupStats_317_88_46
private def ivs_g15_1_38 : List AQInterval := [⟨42, 314, 2, 4939535, 6950000, 0, 0, 0⟩]
private def mask_g15_1_38 (i : Nat) : Bool := (i == 42)
private def pSt_g15_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (554850, 99808875, 31777680, 21518717175)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_38 : checkProfileCanon true 38 15 1 ivs_g15_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_38) (mask := mask_g15_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_42.symm)
    (by intro i hi; unfold mask_g15_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_38_42.symm)
    (by decide +kernel)

private theorem hst_g15_1_39_5 : statsWU 245 73 42 = (294557, 41294220, 13956659, 6900806878) := groupStats_245_73_42
private theorem hst_g15_1_39_42 : statsWU 316 88 46 = (552825, 99166950, 31659210, 21315226950) := groupStats_316_88_46
private def ivs_g15_1_39 : List AQInterval := [⟨42, 318, 2, 5070606, 6495624, 0, 0, 0⟩, ⟨5, 223, 1, 6495625, 6950000, 49257983027, 49018155745, 0⟩]
private def mask_g15_1_39 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g15_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (294557, 41294220, 13956659, 6900806878)
  | 42 => (552825, 99166950, 31659210, 21315226950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_39 : checkProfileCanon true 39 15 1 ivs_g15_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_39) (mask := mask_g15_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_1_5.symm | inr hi => subst hi; exact hpT_g15_1_42.symm)
    (by intro i hi; unfold mask_g15_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_1_39_5.symm | inr hi => subst hi; exact hst_g15_1_39_42.symm)
    (by decide +kernel)

private theorem hst_g15_1_40_44 : statsWU 315 97 50 = (655375, 118614300, 41271475, 25508993300) := groupStats_315_97_50
private def ivs_g15_1_40 : List AQInterval := [⟨44, 310, 2, 5201677, 6950000, 12734749861, 11829499945, 0⟩]
private def mask_g15_1_40 (i : Nat) : Bool := (i == 44)
private def pSt_g15_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 44 => (655375, 118614300, 41271475, 25508993300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_40 : checkProfileCanon true 40 15 1 ivs_g15_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_40) (mask := mask_g15_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_44.symm)
    (by intro i hi; unfold mask_g15_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_40_44.symm)
    (by decide +kernel)

private theorem hst_g15_1_41_49 : statsWU 279 103 53 = (629746, 103432680, 41871908, 19872263398) := groupStats_279_103_53
private def ivs_g15_1_41 : List AQInterval := [⟨49, 297, 2, 5332748, 6950000, 34280667646, 31944751853, 0⟩]
private def mask_g15_1_41 (i : Nat) : Bool := (i == 49)
private def pSt_g15_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (629746, 103432680, 41871908, 19872263398)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_41 : checkProfileCanon true 41 15 1 ivs_g15_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_41) (mask := mask_g15_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_49.symm)
    (by intro i hi; unfold mask_g15_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_41_49.symm)
    (by decide +kernel)

private theorem hst_g15_1_42_49 : statsWU 278 103 53 = (626990, 102663756, 41683122, 19657733602) := groupStats_278_103_53
private def ivs_g15_1_42 : List AQInterval := [⟨49, 297, 2, 5463819, 6950000, 0, 0, 0⟩]
private def mask_g15_1_42 (i : Nat) : Bool := (i == 49)
private def pSt_g15_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (626990, 102663756, 41683122, 19657733602)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_42 : checkProfileCanon true 42 15 1 ivs_g15_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_42) (mask := mask_g15_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_49.symm)
    (by intro i hi; unfold mask_g15_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_42_49.symm)
    (by decide +kernel)

private theorem hst_g15_1_43_61 : statsWU 293 107 54 = (714285, 123014925, 49363380, 24804570285) := groupStats_293_107_54
private def ivs_g15_1_43 : List AQInterval := [⟨61, 308, 2, 5594890, 6950000, 50435294463, 48557372980, 0⟩]
private def mask_g15_1_43 (i : Nat) : Bool := (i == 61)
private def pSt_g15_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (714285, 123014925, 49363380, 24804570285)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_43 : checkProfileCanon true 43 15 1 ivs_g15_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_43) (mask := mask_g15_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_61.symm)
    (by intro i hi; unfold mask_g15_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_43_61.symm)
    (by decide +kernel)

private theorem hst_g15_1_44_61 : statsWU 292 107 54 = (711315, 122144715, 49152015, 24549598755) := groupStats_292_107_54
private def ivs_g15_1_44 : List AQInterval := [⟨61, 308, 2, 5725961, 6950000, 18837964510, 17533644717, 0⟩]
private def mask_g15_1_44 (i : Nat) : Bool := (i == 61)
private def pSt_g15_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (711315, 122144715, 49152015, 24549598755)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_44 : checkProfileCanon true 44 15 1 ivs_g15_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_44) (mask := mask_g15_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_61.symm)
    (by intro i hi; unfold mask_g15_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_44_61.symm)
    (by decide +kernel)

private theorem hst_g15_1_45_61 : statsWU 291 107 54 = (708345, 121277475, 48940650, 24296364675) := groupStats_291_107_54
private def ivs_g15_1_45 : List AQInterval := [⟨61, 308, 2, 5857032, 6950000, 0, 0, 0⟩]
private def mask_g15_1_45 (i : Nat) : Bool := (i == 61)
private def pSt_g15_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (708345, 121277475, 48940650, 24296364675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_45 : checkProfileCanon true 45 15 1 ivs_g15_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_45) (mask := mask_g15_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_61.symm)
    (by intro i hi; unfold mask_g15_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_45_61.symm)
    (by decide +kernel)

private theorem hst_g15_1_46_61 : statsWU 290 107 54 = (705375, 120413205, 48729285, 24044862105) := groupStats_290_107_54
private def ivs_g15_1_46 : List AQInterval := [⟨61, 308, 2, 5988103, 6950000, 0, 0, 0⟩]
private def mask_g15_1_46 (i : Nat) : Bool := (i == 61)
private def pSt_g15_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (705375, 120413205, 48729285, 24044862105)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_46 : checkProfileCanon true 46 15 1 ivs_g15_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_46) (mask := mask_g15_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_61.symm)
    (by intro i hi; unfold mask_g15_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_46_61.symm)
    (by decide +kernel)

private theorem hst_g15_1_47_61 : statsWU 289 107 54 = (702405, 119551905, 48517920, 23795085105) := groupStats_289_107_54
private def ivs_g15_1_47 : List AQInterval := [⟨61, 309, 2, 6119174, 6950000, 0, 0, 0⟩]
private def mask_g15_1_47 (i : Nat) : Bool := (i == 61)
private def pSt_g15_1_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (702405, 119551905, 48517920, 23795085105)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_47 : checkProfileCanon true 47 15 1 ivs_g15_1_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_47) (mask := mask_g15_1_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_61.symm)
    (by intro i hi; unfold mask_g15_1_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_47_61.symm)
    (by decide +kernel)

private theorem hst_g15_1_48_61 : statsWU 288 107 54 = (699435, 118693575, 48306555, 23547027735) := groupStats_288_107_54
private def ivs_g15_1_48 : List AQInterval := [⟨61, 312, 2, 6250245, 6950000, 0, 0, 0⟩]
private def mask_g15_1_48 (i : Nat) : Bool := (i == 61)
private def pSt_g15_1_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (699435, 118693575, 48306555, 23547027735)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_48 : checkProfileCanon true 48 15 1 ivs_g15_1_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_48) (mask := mask_g15_1_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_61.symm)
    (by intro i hi; unfold mask_g15_1_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_48_61.symm)
    (by decide +kernel)

private theorem hst_g15_1_49_86 : statsWU 168 60 33 = (133579, 13147441, 5167855, 1519734049) := groupStats_168_60_33
private def ivs_g15_1_49 : List AQInterval := [⟨86, 195, 1, 6381316, 6950000, 1238190396, 1126788400, 0⟩]
private def mask_g15_1_49 (i : Nat) : Bool := (i == 86)
private def pSt_g15_1_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 86 => (133579, 13147441, 5167855, 1519734049)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_49 : checkProfileCanon true 49 15 1 ivs_g15_1_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_49) (mask := mask_g15_1_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_86.symm)
    (by intro i hi; unfold mask_g15_1_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_49_86.symm)
    (by decide +kernel)

private theorem hst_g15_1_50_86 : statsWU 167 60 33 = (132618, 12985993, 5129570, 1492610785) := groupStats_167_60_33
private def ivs_g15_1_50 : List AQInterval := [⟨86, 196, 1, 6512387, 6950000, 0, 0, 0⟩]
private def mask_g15_1_50 (i : Nat) : Bool := (i == 86)
private def pSt_g15_1_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 86 => (132618, 12985993, 5129570, 1492610785)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_1_50 : checkProfileCanon true 50 15 1 ivs_g15_1_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_1) (ySt := yStLit) (pSt := pSt_g15_1_50) (mask := mask_g15_1_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_1_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_1_86.symm)
    (by intro i hi; unfold mask_g15_1_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_1_50_86.symm)
    (by decide +kernel)

theorem groupHi_15_1_ok (d : Nat) (hd1 : 14 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 15 1 ivs = true := by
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
  | 12 => omega
  | 13 => omega
  | 14 => exact ⟨ivs_g15_1_14, hpr_g15_1_14⟩
  | 15 => exact ⟨ivs_g15_1_15, hpr_g15_1_15⟩
  | 16 => exact ⟨ivs_g15_1_16, hpr_g15_1_16⟩
  | 17 => exact ⟨ivs_g15_1_17, hpr_g15_1_17⟩
  | 18 => exact ⟨ivs_g15_1_18, hpr_g15_1_18⟩
  | 19 => exact ⟨ivs_g15_1_19, hpr_g15_1_19⟩
  | 20 => exact ⟨ivs_g15_1_20, hpr_g15_1_20⟩
  | 21 => exact ⟨ivs_g15_1_21, hpr_g15_1_21⟩
  | 22 => exact ⟨ivs_g15_1_22, hpr_g15_1_22⟩
  | 23 => exact ⟨ivs_g15_1_23, hpr_g15_1_23⟩
  | 24 => exact ⟨ivs_g15_1_24, hpr_g15_1_24⟩
  | 25 => exact ⟨ivs_g15_1_25, hpr_g15_1_25⟩
  | 26 => exact ⟨ivs_g15_1_26, hpr_g15_1_26⟩
  | 27 => exact ⟨ivs_g15_1_27, hpr_g15_1_27⟩
  | 28 => exact ⟨ivs_g15_1_28, hpr_g15_1_28⟩
  | 29 => exact ⟨ivs_g15_1_29, hpr_g15_1_29⟩
  | 30 => exact ⟨ivs_g15_1_30, hpr_g15_1_30⟩
  | 31 => exact ⟨ivs_g15_1_31, hpr_g15_1_31⟩
  | 32 => exact ⟨ivs_g15_1_32, hpr_g15_1_32⟩
  | 33 => exact ⟨ivs_g15_1_33, hpr_g15_1_33⟩
  | 34 => exact ⟨ivs_g15_1_34, hpr_g15_1_34⟩
  | 35 => exact ⟨ivs_g15_1_35, hpr_g15_1_35⟩
  | 36 => exact ⟨ivs_g15_1_36, hpr_g15_1_36⟩
  | 37 => exact ⟨ivs_g15_1_37, hpr_g15_1_37⟩
  | 38 => exact ⟨ivs_g15_1_38, hpr_g15_1_38⟩
  | 39 => exact ⟨ivs_g15_1_39, hpr_g15_1_39⟩
  | 40 => exact ⟨ivs_g15_1_40, hpr_g15_1_40⟩
  | 41 => exact ⟨ivs_g15_1_41, hpr_g15_1_41⟩
  | 42 => exact ⟨ivs_g15_1_42, hpr_g15_1_42⟩
  | 43 => exact ⟨ivs_g15_1_43, hpr_g15_1_43⟩
  | 44 => exact ⟨ivs_g15_1_44, hpr_g15_1_44⟩
  | 45 => exact ⟨ivs_g15_1_45, hpr_g15_1_45⟩
  | 46 => exact ⟨ivs_g15_1_46, hpr_g15_1_46⟩
  | 47 => exact ⟨ivs_g15_1_47, hpr_g15_1_47⟩
  | 48 => exact ⟨ivs_g15_1_48, hpr_g15_1_48⟩
  | 49 => exact ⟨ivs_g15_1_49, hpr_g15_1_49⟩
  | 50 => exact ⟨ivs_g15_1_50, hpr_g15_1_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
