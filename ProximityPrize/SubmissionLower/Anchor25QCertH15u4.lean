import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup35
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

private abbrev pB_g15_4_5 := baseRank_73_39
private abbrev pT_g15_4_5 := tailRank_73_39
private theorem hpT_g15_4_5 : buildWUTables 73 39 = (pB_g15_4_5, pT_g15_4_5) := rank_eq_73_39
private abbrev pB_g15_4_14 := baseRank_64_32
private abbrev pT_g15_4_14 := tailRank_64_32
private theorem hpT_g15_4_14 : buildWUTables 64 32 = (pB_g15_4_14, pT_g15_4_14) := rank_eq_64_32
private abbrev pB_g15_4_36 := baseRank_85_43
private abbrev pT_g15_4_36 := tailRank_85_43
private theorem hpT_g15_4_36 : buildWUTables 85 43 = (pB_g15_4_36, pT_g15_4_36) := rank_eq_85_43
private abbrev pB_g15_4_39 := baseRank_48_24
private abbrev pT_g15_4_39 := tailRank_48_24
private theorem hpT_g15_4_39 : buildWUTables 48 24 = (pB_g15_4_39, pT_g15_4_39) := rank_eq_48_24
private abbrev pB_g15_4_42 := baseRank_88_43
private abbrev pT_g15_4_42 := tailRank_88_43
private theorem hpT_g15_4_42 : buildWUTables 88 43 = (pB_g15_4_42, pT_g15_4_42) := rank_eq_88_43
private abbrev pB_g15_4_44 := baseRank_97_47
private abbrev pT_g15_4_44 := tailRank_97_47
private theorem hpT_g15_4_44 : buildWUTables 97 47 = (pB_g15_4_44, pT_g15_4_44) := rank_eq_97_47
private abbrev pB_g15_4_49 := baseRank_103_50
private abbrev pT_g15_4_49 := tailRank_103_50
private theorem hpT_g15_4_49 : buildWUTables 103 50 = (pB_g15_4_49, pT_g15_4_49) := rank_eq_103_50
private abbrev pB_g15_4_51 := baseRank_78_39
private abbrev pT_g15_4_51 := tailRank_78_39
private theorem hpT_g15_4_51 : buildWUTables 78 39 = (pB_g15_4_51, pT_g15_4_51) := rank_eq_78_39
private abbrev pB_g15_4_55 := baseRank_56_27
private abbrev pT_g15_4_55 := tailRank_56_27
private theorem hpT_g15_4_55 : buildWUTables 56 27 = (pB_g15_4_55, pT_g15_4_55) := rank_eq_56_27
private abbrev pB_g15_4_61 := baseRank_107_51
private abbrev pT_g15_4_61 := tailRank_107_51
private theorem hpT_g15_4_61 : buildWUTables 107 51 = (pB_g15_4_61, pT_g15_4_61) := rank_eq_107_51
private abbrev pB_g15_4_86 := baseRank_60_30
private abbrev pT_g15_4_86 := tailRank_60_30
private theorem hpT_g15_4_86 : buildWUTables 60 30 = (pB_g15_4_86, pT_g15_4_86) := rank_eq_60_30
private def pTbl_g15_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g15_4_5, pT_g15_4_5)
  | 14 => (pB_g15_4_14, pT_g15_4_14)
  | 36 => (pB_g15_4_36, pT_g15_4_36)
  | 39 => (pB_g15_4_39, pT_g15_4_39)
  | 42 => (pB_g15_4_42, pT_g15_4_42)
  | 44 => (pB_g15_4_44, pT_g15_4_44)
  | 49 => (pB_g15_4_49, pT_g15_4_49)
  | 51 => (pB_g15_4_51, pT_g15_4_51)
  | 55 => (pB_g15_4_55, pT_g15_4_55)
  | 61 => (pB_g15_4_61, pT_g15_4_61)
  | 86 => (pB_g15_4_86, pT_g15_4_86)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g15_4_11_14 : statsWU 263 64 32 = (252648, 37166844, 10541344, 6623642124) := groupStats_263_64_32
private def ivs_g15_4_11 : List AQInterval := [⟨14, 220, 2, 1400618, 3208078, 0, 0, 0⟩, ⟨14, 195, 1, 3208079, 6950000, 86222346407, 86081751803, 0⟩]
private def mask_g15_4_11 (i : Nat) : Bool := (i == 14)
private def pSt_g15_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (252648, 37166844, 10541344, 6623642124)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_11 : checkProfileCanon true 11 15 4 ivs_g15_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_11) (mask := mask_g15_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_14.symm)
    (by intro i hi; unfold mask_g15_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_11_14.symm)
    (by decide +kernel)

private theorem hst_g15_4_12_5 : statsWU 272 73 39 = (332519, 51126378, 15797816, 9449638828) := groupStats_272_73_39
private def ivs_g15_4_12 : List AQInterval := [⟨5, 237, 2, 1531689, 4227487, 19139324886, 18621374959, 0⟩, ⟨5, 209, 1, 4227488, 6950000, 16081423165, 15980221216, 0⟩]
private def mask_g15_4_12 (i : Nat) : Bool := (i == 5)
private def pSt_g15_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332519, 51126378, 15797816, 9449638828)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_12 : checkProfileCanon true 12 15 4 ivs_g15_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_12) (mask := mask_g15_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_5.symm)
    (by intro i hi; unfold mask_g15_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_12_5.symm)
    (by decide +kernel)

private theorem hst_g15_4_13_51 : statsWU 287 78 39 = (398400, 64726000, 20225660, 12627073200) := groupStats_287_78_39
private def ivs_g15_4_13 : List AQInterval := [⟨51, 245, 2, 1662760, 3798043, 94437492019, 93139635201, 0⟩, ⟨51, 223, 1, 3798044, 6950000, 224588979149, 224247470476, 0⟩]
private def mask_g15_4_13 (i : Nat) : Bool := (i == 51)
private def pSt_g15_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (398400, 64726000, 20225660, 12627073200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_13 : checkProfileCanon true 13 15 4 ivs_g15_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_13) (mask := mask_g15_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_51.symm)
    (by intro i hi; unfold mask_g15_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_13_51.symm)
    (by decide +kernel)

private theorem hst_g15_4_14_51 : statsWU 286 78 39 = (396800, 64266800, 20142720, 12495282800) := groupStats_286_78_39
private def ivs_g15_4_14 : List AQInterval := [⟨51, 248, 2, 1793831, 4068440, 81092497386, 79979088982, 0⟩, ⟨51, 223, 1, 4068441, 6950000, 187863009567, 187609353070, 0⟩]
private def mask_g15_4_14 (i : Nat) : Bool := (i == 51)
private def pSt_g15_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (396800, 64266800, 20142720, 12495282800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_14 : checkProfileCanon true 14 15 4 ivs_g15_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_14) (mask := mask_g15_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_51.symm)
    (by intro i hi; unfold mask_g15_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_14_51.symm)
    (by decide +kernel)

private theorem hst_g15_4_15_51 : statsWU 285 78 39 = (395200, 63809200, 20059780, 12364409200) := groupStats_285_78_39
private def ivs_g15_4_15 : List AQInterval := [⟨51, 250, 2, 1924902, 4289247, 66164258820, 65193821388, 0⟩, ⟨51, 222, 1, 4289248, 6950000, 184514002240, 184275918499, 0⟩]
private def mask_g15_4_15 (i : Nat) : Bool := (i == 51)
private def pSt_g15_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (395200, 63809200, 20059780, 12364409200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_15 : checkProfileCanon true 15 15 4 ivs_g15_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_15) (mask := mask_g15_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_51.symm)
    (by intro i hi; unfold mask_g15_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_15_51.symm)
    (by decide +kernel)

private theorem hst_g15_4_16_51 : statsWU 284 78 39 = (393600, 63353200, 19976840, 12234449200) := groupStats_284_78_39
private def ivs_g15_4_16 : List AQInterval := [⟨51, 252, 2, 2055973, 4477593, 53519428657, 52653533411, 0⟩, ⟨51, 223, 1, 4477594, 6950000, 163272956713, 163055079224, 0⟩]
private def mask_g15_4_16 (i : Nat) : Bool := (i == 51)
private def pSt_g15_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (393600, 63353200, 19976840, 12234449200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_16 : checkProfileCanon true 16 15 4 ivs_g15_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_16) (mask := mask_g15_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_51.symm)
    (by intro i hi; unfold mask_g15_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_16_51.symm)
    (by decide +kernel)

private theorem hst_g15_4_17_51 : statsWU 283 78 39 = (392000, 62898800, 19893900, 12105399600) := groupStats_283_78_39
private def ivs_g15_4_17 : List AQInterval := [⟨51, 254, 2, 2187044, 4640318, 42746066780, 41919032047, 0⟩, ⟨51, 223, 1, 4640319, 6950000, 162037815836, 161823272021, 0⟩]
private def mask_g15_4_17 (i : Nat) : Bool := (i == 51)
private def pSt_g15_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (392000, 62898800, 19893900, 12105399600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_17 : checkProfileCanon true 17 15 4 ivs_g15_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_17) (mask := mask_g15_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_51.symm)
    (by intro i hi; unfold mask_g15_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_17_51.symm)
    (by decide +kernel)

private theorem hst_g15_4_18_51 : statsWU 282 78 39 = (390400, 62446000, 19810960, 11977257200) := groupStats_282_78_39
private def ivs_g15_4_18 : List AQInterval := [⟨51, 256, 2, 2318115, 4787111, 33109306677, 32364191210, 0⟩, ⟨51, 223, 1, 4787112, 6950000, 168101499537, 167880432575, 0⟩]
private def mask_g15_4_18 (i : Nat) : Bool := (i == 51)
private def pSt_g15_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (390400, 62446000, 19810960, 11977257200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_18 : checkProfileCanon true 18 15 4 ivs_g15_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_18) (mask := mask_g15_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_51.symm)
    (by intro i hi; unfold mask_g15_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_18_51.symm)
    (by decide +kernel)

private theorem hst_g15_4_19_51 : statsWU 281 78 39 = (388800, 61994800, 19728020, 11850018800) := groupStats_281_78_39
private def ivs_g15_4_19 : List AQInterval := [⟨51, 257, 2, 2449186, 4921579, 19180908842, 18505189394, 0⟩, ⟨51, 224, 1, 4921580, 6950000, 154075035159, 153857186956, 0⟩]
private def mask_g15_4_19 (i : Nat) : Bool := (i == 51)
private def pSt_g15_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (388800, 61994800, 19728020, 11850018800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_19 : checkProfileCanon true 19 15 4 ivs_g15_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_19) (mask := mask_g15_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_51.symm)
    (by intro i hi; unfold mask_g15_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_19_51.symm)
    (by decide +kernel)

private theorem hst_g15_4_20_51 : statsWU 280 78 39 = (387200, 61545200, 19645080, 11723681200) := groupStats_280_78_39
private def ivs_g15_4_20 : List AQInterval := [⟨51, 259, 2, 2580257, 5047077, 11059823125, 10443679562, 0⟩, ⟨51, 225, 1, 5047078, 6950000, 143274824655, 143051882345, 0⟩]
private def mask_g15_4_20 (i : Nat) : Bool := (i == 51)
private def pSt_g15_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (387200, 61545200, 19645080, 11723681200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_20 : checkProfileCanon true 20 15 4 ivs_g15_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_20) (mask := mask_g15_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_51.symm)
    (by intro i hi; unfold mask_g15_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_20_51.symm)
    (by decide +kernel)

private theorem hst_g15_4_21_51 : statsWU 279 78 39 = (385600, 61097200, 19562140, 11598241200) := groupStats_279_78_39
private def ivs_g15_4_21 : List AQInterval := [⟨51, 261, 2, 2711328, 5162891, 3446272204, 2882073380, 0⟩, ⟨51, 225, 1, 5162892, 6950000, 155144494425, 154896537847, 0⟩]
private def mask_g15_4_21 (i : Nat) : Bool := (i == 51)
private def pSt_g15_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (385600, 61097200, 19562140, 11598241200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_21 : checkProfileCanon true 21 15 4 ivs_g15_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_21) (mask := mask_g15_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_51.symm)
    (by intro i hi; unfold mask_g15_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_21_51.symm)
    (by decide +kernel)

private theorem hst_g15_4_22_51 : statsWU 278 78 39 = (384000, 60650800, 19479200, 11473695600) := groupStats_278_78_39
private def ivs_g15_4_22 : List AQInterval := [⟨51, 264, 2, 2842399, 5235238, 2501395881, 1943245005, 0⟩, ⟨51, 226, 1, 5235239, 6950000, 152746093352, 152484881697, 0⟩]
private def mask_g15_4_22 (i : Nat) : Bool := (i == 51)
private def pSt_g15_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (384000, 60650800, 19479200, 11473695600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_22 : checkProfileCanon true 22 15 4 ivs_g15_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_22) (mask := mask_g15_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_51.symm)
    (by intro i hi; unfold mask_g15_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_22_51.symm)
    (by decide +kernel)

private theorem hst_g15_4_23_51 : statsWU 277 78 39 = (382400, 60206000, 19396260, 11350041200) := groupStats_277_78_39
private def ivs_g15_4_23 : List AQInterval := [⟨51, 266, 2, 2973470, 5241715, 0, 0, 0⟩, ⟨51, 228, 1, 5241716, 6950000, 147388331806, 147103703334, 0⟩]
private def mask_g15_4_23 (i : Nat) : Bool := (i == 51)
private def pSt_g15_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (382400, 60206000, 19396260, 11350041200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_23 : checkProfileCanon true 23 15 4 ivs_g15_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_23) (mask := mask_g15_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_51.symm)
    (by intro i hi; unfold mask_g15_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_23_51.symm)
    (by decide +kernel)

private theorem hst_g15_4_24_51 : statsWU 276 78 39 = (380800, 59762800, 19313320, 11227274800) := groupStats_276_78_39
private def ivs_g15_4_24 : List AQInterval := [⟨51, 267, 2, 3104541, 5123507, 0, 0, 0⟩, ⟨51, 232, 1, 5123508, 6950000, 173072784214, 172606881691, 0⟩]
private def mask_g15_4_24 (i : Nat) : Bool := (i == 51)
private def pSt_g15_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (380800, 59762800, 19313320, 11227274800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_24 : checkProfileCanon true 24 15 4 ivs_g15_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_24) (mask := mask_g15_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_51.symm)
    (by intro i hi; unfold mask_g15_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_24_51.symm)
    (by decide +kernel)

private theorem hst_g15_4_25_36 : statsWU 280 85 43 = (451242, 72464546, 24898720, 13846880124) := groupStats_280_85_43
private def ivs_g15_4_25 : List AQInterval := [⟨36, 268, 2, 3235612, 5364061, 36851899401, 35857090734, 0⟩, ⟨36, 236, 1, 5364062, 6950000, 218225194495, 217675110259, 0⟩]
private def mask_g15_4_25 (i : Nat) : Bool := (i == 36)
private def pSt_g15_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (451242, 72464546, 24898720, 13846880124)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_25 : checkProfileCanon true 25 15 4 ivs_g15_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_25) (mask := mask_g15_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_36.symm)
    (by intro i hi; unfold mask_g15_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_25_36.symm)
    (by decide +kernel)

private theorem hst_g15_4_26_36 : statsWU 279 85 43 = (449350, 71934786, 24791822, 13698547324) := groupStats_279_85_43
private def ivs_g15_4_26 : List AQInterval := [⟨36, 269, 2, 3366683, 5524118, 18855175857, 18124658123, 0⟩, ⟨36, 236, 1, 5524119, 6950000, 196902727277, 196475892768, 0⟩]
private def mask_g15_4_26 (i : Nat) : Bool := (i == 36)
private def pSt_g15_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (449350, 71934786, 24791822, 13698547324)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_26 : checkProfileCanon true 26 15 4 ivs_g15_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_26) (mask := mask_g15_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_36.symm)
    (by intro i hi; unfold mask_g15_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_26_36.symm)
    (by decide +kernel)

private theorem hst_g15_4_27_36 : statsWU 278 85 43 = (447458, 71406918, 24684924, 13551272152) := groupStats_278_85_43
private def ivs_g15_4_27 : List AQInterval := [⟨36, 271, 2, 3497754, 5668464, 7405196472, 6655207248, 0⟩, ⟨36, 236, 1, 5668465, 6950000, 185595938579, 185188958696, 0⟩]
private def mask_g15_4_27 (i : Nat) : Bool := (i == 36)
private def pSt_g15_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (447458, 71406918, 24684924, 13551272152)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_27 : checkProfileCanon true 27 15 4 ivs_g15_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_27) (mask := mask_g15_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_36.symm)
    (by intro i hi; unfold mask_g15_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_27_36.symm)
    (by decide +kernel)

private theorem hst_g15_4_28_36 : statsWU 277 85 43 = (445566, 70880942, 24578026, 13405050824) := groupStats_277_85_43
private def ivs_g15_4_28 : List AQInterval := [⟨36, 274, 2, 3628825, 5778268, 2982484264, 2321197595, 0⟩, ⟨36, 236, 1, 5778269, 6950000, 189974258808, 189399400566, 0⟩]
private def mask_g15_4_28 (i : Nat) : Bool := (i == 36)
private def pSt_g15_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (445566, 70880942, 24578026, 13405050824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_28 : checkProfileCanon true 28 15 4 ivs_g15_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_28) (mask := mask_g15_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_36.symm)
    (by intro i hi; unfold mask_g15_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_28_36.symm)
    (by decide +kernel)

private theorem hst_g15_4_29_36 : statsWU 276 85 43 = (443674, 70356858, 24471128, 13259879556) := groupStats_276_85_43
private def ivs_g15_4_29 : List AQInterval := [⟨36, 277, 2, 3759896, 5807557, 951544394, 299799620, 0⟩, ⟨36, 238, 1, 5807558, 6950000, 194542373238, 193832014382, 0⟩]
private def mask_g15_4_29 (i : Nat) : Bool := (i == 36)
private def pSt_g15_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (443674, 70356858, 24471128, 13259879556)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_29 : checkProfileCanon true 29 15 4 ivs_g15_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_29) (mask := mask_g15_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_36.symm)
    (by intro i hi; unfold mask_g15_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_29_36.symm)
    (by decide +kernel)

private theorem hst_g15_4_30_5 : statsWU 254 73 39 = (307211, 44457720, 14570378, 7691766238) := groupStats_254_73_39
private theorem hst_g15_4_30_36 : statsWU 275 85 43 = (441782, 69834666, 24364230, 13115754564) := groupStats_275_85_43
private def ivs_g15_4_30 : List AQInterval := [⟨36, 276, 2, 3890967, 5591859, 0, 0, 0⟩, ⟨5, 219, 1, 5591860, 6950000, 91843099618, 91383417216, 0⟩]
private def mask_g15_4_30 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g15_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (307211, 44457720, 14570378, 7691766238)
  | 36 => (441782, 69834666, 24364230, 13115754564)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_30 : checkProfileCanon true 30 15 4 ivs_g15_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_30) (mask := mask_g15_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_4_5.symm | inr hi => subst hi; exact hpT_g15_4_36.symm)
    (by intro i hi; unfold mask_g15_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_4_30_5.symm | inr hi => subst hi; exact hst_g15_4_30_36.symm)
    (by decide +kernel)

private theorem hst_g15_4_31_36 : statsWU 274 85 43 = (439890, 69314366, 24257332, 12972672064) := groupStats_274_85_43
private theorem hst_g15_4_31_55 : statsWU 179 56 27 = (127680, 13156010, 4625572, 1610318150) := groupStats_179_56_27
private def ivs_g15_4_31 : List AQInterval := [⟨36, 272, 2, 4022038, 5038048, 0, 0, 0⟩, ⟨55, 178, 1, 5038049, 6950000, 0, 0, 0⟩]
private def mask_g15_4_31 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g15_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (439890, 69314366, 24257332, 12972672064)
  | 55 => (127680, 13156010, 4625572, 1610318150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_31 : checkProfileCanon true 31 15 4 ivs_g15_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_31) (mask := mask_g15_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_4_36.symm | inr hi => subst hi; exact hpT_g15_4_55.symm)
    (by intro i hi; unfold mask_g15_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_4_31_36.symm | inr hi => subst hi; exact hst_g15_4_31_55.symm)
    (by decide +kernel)

private theorem hst_g15_4_32_36 : statsWU 273 85 43 = (437998, 68795958, 24150434, 12830628272) := groupStats_273_85_43
private theorem hst_g15_4_32_39 : statsWU 185 48 24 = (101250, 10548125, 3158800, 1325573125) := groupStats_185_48_24
private def ivs_g15_4_32 : List AQInterval := [⟨36, 274, 2, 4153109, 4738790, 0, 0, 0⟩, ⟨39, 176, 1, 4738791, 6950000, 0, 0, 0⟩]
private def mask_g15_4_32 (i : Nat) : Bool := (i == 36) || ((i == 39))
private def pSt_g15_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (437998, 68795958, 24150434, 12830628272)
  | 39 => (101250, 10548125, 3158800, 1325573125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_32 : checkProfileCanon true 32 15 4 ivs_g15_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_32) (mask := mask_g15_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_4_36.symm | inr hi => subst hi; exact hpT_g15_4_39.symm)
    (by intro i hi; unfold mask_g15_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_4_32_36.symm | inr hi => subst hi; exact hst_g15_4_32_39.symm)
    (by decide +kernel)

private theorem hst_g15_4_33_36 : statsWU 272 85 43 = (436106, 68279442, 24043536, 12689619404) := groupStats_272_85_43
private theorem hst_g15_4_33_39 : statsWU 184 48 24 = (100625, 10432500, 3138900, 1304182500) := groupStats_184_48_24
private def ivs_g15_4_33 : List AQInterval := [⟨36, 276, 2, 4284180, 4661718, 0, 0, 0⟩, ⟨39, 180, 1, 4661719, 6950000, 0, 0, 0⟩]
private def mask_g15_4_33 (i : Nat) : Bool := (i == 36) || ((i == 39))
private def pSt_g15_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (436106, 68279442, 24043536, 12689619404)
  | 39 => (100625, 10432500, 3138900, 1304182500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_33 : checkProfileCanon true 33 15 4 ivs_g15_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_33) (mask := mask_g15_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_4_36.symm | inr hi => subst hi; exact hpT_g15_4_39.symm)
    (by intro i hi; unfold mask_g15_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_4_33_36.symm | inr hi => subst hi; exact hst_g15_4_33_39.symm)
    (by decide +kernel)

private theorem hst_g15_4_34_36 : statsWU 271 85 43 = (434214, 67764818, 23936638, 12549641676) := groupStats_271_85_43
private theorem hst_g15_4_34_39 : statsWU 183 48 24 = (100000, 10317500, 3119000, 1283022500) := groupStats_183_48_24
private def ivs_g15_4_34 : List AQInterval := [⟨36, 278, 2, 4415251, 4652713, 0, 0, 0⟩, ⟨39, 182, 1, 4652714, 6950000, 4123613569, 4011953397, 0⟩]
private def mask_g15_4_34 (i : Nat) : Bool := (i == 36) || ((i == 39))
private def pSt_g15_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (434214, 67764818, 23936638, 12549641676)
  | 39 => (100000, 10317500, 3119000, 1283022500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_34 : checkProfileCanon true 34 15 4 ivs_g15_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_34) (mask := mask_g15_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_4_36.symm | inr hi => subst hi; exact hpT_g15_4_39.symm)
    (by intro i hi; unfold mask_g15_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_4_34_36.symm | inr hi => subst hi; exact hst_g15_4_34_39.symm)
    (by decide +kernel)

private theorem hst_g15_4_35_42 : statsWU 320 88 43 = (560648, 101696386, 32108714, 22125972814) := groupStats_320_88_43
private def ivs_g15_4_35 : List AQInterval := [⟨42, 308, 2, 4546322, 6950000, 0, 0, 0⟩]
private def mask_g15_4_35 (i : Nat) : Bool := (i == 42)
private def pSt_g15_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (560648, 101696386, 32108714, 22125972814)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_35 : checkProfileCanon true 35 15 4 ivs_g15_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_35) (mask := mask_g15_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_42.symm)
    (by intro i hi; unfold mask_g15_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_35_42.symm)
    (by decide +kernel)

private theorem hst_g15_4_36_42 : statsWU 319 88 43 = (558624, 101048706, 31990332, 21918715214) := groupStats_319_88_43
private def ivs_g15_4_36 : List AQInterval := [⟨42, 309, 2, 4677393, 6950000, 0, 0, 0⟩]
private def mask_g15_4_36 (i : Nat) : Bool := (i == 42)
private def pSt_g15_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (558624, 101048706, 31990332, 21918715214)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_36 : checkProfileCanon true 36 15 4 ivs_g15_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_36) (mask := mask_g15_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_42.symm)
    (by intro i hi; unfold mask_g15_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_36_42.symm)
    (by decide +kernel)

private theorem hst_g15_4_37_42 : statsWU 318 88 43 = (556600, 100403050, 31871950, 21712750950) := groupStats_318_88_43
private def ivs_g15_4_37 : List AQInterval := [⟨42, 311, 2, 4808464, 6950000, 0, 0, 0⟩]
private def mask_g15_4_37 (i : Nat) : Bool := (i == 42)
private def pSt_g15_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (556600, 100403050, 31871950, 21712750950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_37 : checkProfileCanon true 37 15 4 ivs_g15_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_37) (mask := mask_g15_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_42.symm)
    (by intro i hi; unfold mask_g15_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_37_42.symm)
    (by decide +kernel)

private theorem hst_g15_4_38_42 : statsWU 317 88 43 = (554576, 99759418, 31753568, 21508075974) := groupStats_317_88_43
private def ivs_g15_4_38 : List AQInterval := [⟨42, 314, 2, 4939535, 6950000, 0, 0, 0⟩]
private def mask_g15_4_38 (i : Nat) : Bool := (i == 42)
private def pSt_g15_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (554576, 99759418, 31753568, 21508075974)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_38 : checkProfileCanon true 38 15 4 ivs_g15_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_38) (mask := mask_g15_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_42.symm)
    (by intro i hi; unfold mask_g15_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_38_42.symm)
    (by decide +kernel)

private theorem hst_g15_4_39_5 : statsWU 245 73 39 = (294557, 41294220, 13956659, 6900806878) := groupStats_245_73_39
private theorem hst_g15_4_39_42 : statsWU 316 88 43 = (552552, 99117810, 31635186, 21304686238) := groupStats_316_88_43
private def ivs_g15_4_39 : List AQInterval := [⟨42, 318, 2, 5070606, 6357252, 0, 0, 0⟩, ⟨5, 224, 1, 6357253, 6950000, 62546605904, 62250581315, 0⟩]
private def mask_g15_4_39 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g15_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (294557, 41294220, 13956659, 6900806878)
  | 42 => (552552, 99117810, 31635186, 21304686238)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_39 : checkProfileCanon true 39 15 4 ivs_g15_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_39) (mask := mask_g15_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_4_5.symm | inr hi => subst hi; exact hpT_g15_4_42.symm)
    (by intro i hi; unfold mask_g15_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_4_39_5.symm | inr hi => subst hi; exact hst_g15_4_39_42.symm)
    (by decide +kernel)

private theorem hst_g15_4_40_44 : statsWU 315 97 47 = (654840, 118517064, 41219848, 25488130464) := groupStats_315_97_47
private def ivs_g15_4_40 : List AQInterval := [⟨44, 310, 2, 5201677, 6950000, 9378368907, 8473818176, 0⟩]
private def mask_g15_4_40 (i : Nat) : Bool := (i == 44)
private def pSt_g15_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 44 => (654840, 118517064, 41219848, 25488130464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_40 : checkProfileCanon true 40 15 4 ivs_g15_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_40) (mask := mask_g15_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_44.symm)
    (by intro i hi; unfold mask_g15_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_40_44.symm)
    (by decide +kernel)

private theorem hst_g15_4_41_49 : statsWU 279 103 50 = (629289, 103357161, 41825066, 19857795489) := groupStats_279_103_50
private def ivs_g15_4_41 : List AQInterval := [⟨49, 297, 2, 5332748, 6950000, 28413413809, 26078724270, 0⟩]
private def mask_g15_4_41 (i : Nat) : Bool := (i == 49)
private def pSt_g15_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (629289, 103357161, 41825066, 19857795489)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_41 : checkProfileCanon true 41 15 4 ivs_g15_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_41) (mask := mask_g15_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_49.symm)
    (by intro i hi; unfold mask_g15_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_41_49.symm)
    (by decide +kernel)

private theorem hst_g15_4_42_61 : statsWU 294 107 51 = (715806, 123636344, 49421398, 25010499254) := groupStats_294_107_51
private def ivs_g15_4_42 : List AQInterval := [⟨61, 309, 2, 5463819, 6950000, 73118186865, 70019956310, 0⟩]
private def mask_g15_4_42 (i : Nat) : Bool := (i == 61)
private def pSt_g15_4_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (715806, 123636344, 49421398, 25010499254)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_42 : checkProfileCanon true 42 15 4 ivs_g15_4_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_42) (mask := mask_g15_4_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_61.symm)
    (by intro i hi; unfold mask_g15_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_42_61.symm)
    (by decide +kernel)

private theorem hst_g15_4_43_61 : statsWU 293 107 51 = (712842, 122764928, 49210668, 24754302950) := groupStats_293_107_51
private def ivs_g15_4_43 : List AQInterval := [⟨61, 308, 2, 5594890, 6950000, 33793853569, 32337343780, 0⟩]
private def mask_g15_4_43 (i : Nat) : Bool := (i == 61)
private def pSt_g15_4_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (712842, 122764928, 49210668, 24754302950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_43 : checkProfileCanon true 43 15 4 ivs_g15_4_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_43) (mask := mask_g15_4_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_61.symm)
    (by intro i hi; unfold mask_g15_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_43_61.symm)
    (by decide +kernel)

private theorem hst_g15_4_44_61 : statsWU 292 107 51 = (709878, 121896476, 48999938, 24499846514) := groupStats_292_107_51
private def ivs_g15_4_44 : List AQInterval := [⟨61, 308, 2, 5725961, 6950000, 7633774977, 6639282035, 0⟩]
private def mask_g15_4_44 (i : Nat) : Bool := (i == 61)
private def pSt_g15_4_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (709878, 121896476, 48999938, 24499846514)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_44 : checkProfileCanon true 44 15 4 ivs_g15_4_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_44) (mask := mask_g15_4_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_61.symm)
    (by intro i hi; unfold mask_g15_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_44_61.symm)
    (by decide +kernel)

private theorem hst_g15_4_45_61 : statsWU 291 107 51 = (706914, 121030988, 48789208, 24247124018) := groupStats_291_107_51
private def ivs_g15_4_45 : List AQInterval := [⟨61, 308, 2, 5857032, 6950000, 0, 0, 0⟩]
private def mask_g15_4_45 (i : Nat) : Bool := (i == 61)
private def pSt_g15_4_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (706914, 121030988, 48789208, 24247124018)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_45 : checkProfileCanon true 45 15 4 ivs_g15_4_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_45) (mask := mask_g15_4_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_61.symm)
    (by intro i hi; unfold mask_g15_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_45_61.symm)
    (by decide +kernel)

private theorem hst_g15_4_46_61 : statsWU 290 107 51 = (703950, 120168464, 48578478, 23996129534) := groupStats_290_107_51
private def ivs_g15_4_46 : List AQInterval := [⟨61, 309, 2, 5988103, 6950000, 0, 0, 0⟩]
private def mask_g15_4_46 (i : Nat) : Bool := (i == 61)
private def pSt_g15_4_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (703950, 120168464, 48578478, 23996129534)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_46 : checkProfileCanon true 46 15 4 ivs_g15_4_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_46) (mask := mask_g15_4_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_61.symm)
    (by intro i hi; unfold mask_g15_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_46_61.symm)
    (by decide +kernel)

private theorem hst_g15_4_47_61 : statsWU 289 107 51 = (700986, 119308904, 48367748, 23746857134) := groupStats_289_107_51
private def ivs_g15_4_47 : List AQInterval := [⟨61, 310, 2, 6119174, 6950000, 0, 0, 0⟩]
private def mask_g15_4_47 (i : Nat) : Bool := (i == 61)
private def pSt_g15_4_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (700986, 119308904, 48367748, 23746857134)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_47 : checkProfileCanon true 47 15 4 ivs_g15_4_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_47) (mask := mask_g15_4_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_61.symm)
    (by intro i hi; unfold mask_g15_4_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_47_61.symm)
    (by decide +kernel)

private theorem hst_g15_4_48_61 : statsWU 288 107 51 = (698022, 118452308, 48157018, 23499300890) := groupStats_288_107_51
private def ivs_g15_4_48 : List AQInterval := [⟨61, 314, 2, 6250245, 6950000, 0, 0, 0⟩]
private def mask_g15_4_48 (i : Nat) : Bool := (i == 61)
private def pSt_g15_4_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (698022, 118452308, 48157018, 23499300890)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_48 : checkProfileCanon true 48 15 4 ivs_g15_4_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_48) (mask := mask_g15_4_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_61.symm)
    (by intro i hi; unfold mask_g15_4_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_48_61.symm)
    (by decide +kernel)

private theorem hst_g15_4_49_86 : statsWU 168 60 30 = (133579, 13147441, 5167855, 1519734049) := groupStats_168_60_30
private def ivs_g15_4_49 : List AQInterval := [⟨86, 195, 1, 6381316, 6950000, 1238190396, 1126788400, 0⟩]
private def mask_g15_4_49 (i : Nat) : Bool := (i == 86)
private def pSt_g15_4_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 86 => (133579, 13147441, 5167855, 1519734049)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_49 : checkProfileCanon true 49 15 4 ivs_g15_4_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_49) (mask := mask_g15_4_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_86.symm)
    (by intro i hi; unfold mask_g15_4_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_49_86.symm)
    (by decide +kernel)

private theorem hst_g15_4_50_86 : statsWU 167 60 30 = (132618, 12985993, 5129570, 1492610785) := groupStats_167_60_30
private def ivs_g15_4_50 : List AQInterval := [⟨86, 196, 1, 6512387, 6950000, 0, 0, 0⟩]
private def mask_g15_4_50 (i : Nat) : Bool := (i == 86)
private def pSt_g15_4_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 86 => (132618, 12985993, 5129570, 1492610785)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_4_50 : checkProfileCanon true 50 15 4 ivs_g15_4_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_4) (ySt := yStLit) (pSt := pSt_g15_4_50) (mask := mask_g15_4_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_4_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_4_86.symm)
    (by intro i hi; unfold mask_g15_4_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_4_50_86.symm)
    (by decide +kernel)

theorem groupHi_15_4_ok (d : Nat) (hd1 : 11 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 15 4 ivs = true := by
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
  | 11 => exact ⟨ivs_g15_4_11, hpr_g15_4_11⟩
  | 12 => exact ⟨ivs_g15_4_12, hpr_g15_4_12⟩
  | 13 => exact ⟨ivs_g15_4_13, hpr_g15_4_13⟩
  | 14 => exact ⟨ivs_g15_4_14, hpr_g15_4_14⟩
  | 15 => exact ⟨ivs_g15_4_15, hpr_g15_4_15⟩
  | 16 => exact ⟨ivs_g15_4_16, hpr_g15_4_16⟩
  | 17 => exact ⟨ivs_g15_4_17, hpr_g15_4_17⟩
  | 18 => exact ⟨ivs_g15_4_18, hpr_g15_4_18⟩
  | 19 => exact ⟨ivs_g15_4_19, hpr_g15_4_19⟩
  | 20 => exact ⟨ivs_g15_4_20, hpr_g15_4_20⟩
  | 21 => exact ⟨ivs_g15_4_21, hpr_g15_4_21⟩
  | 22 => exact ⟨ivs_g15_4_22, hpr_g15_4_22⟩
  | 23 => exact ⟨ivs_g15_4_23, hpr_g15_4_23⟩
  | 24 => exact ⟨ivs_g15_4_24, hpr_g15_4_24⟩
  | 25 => exact ⟨ivs_g15_4_25, hpr_g15_4_25⟩
  | 26 => exact ⟨ivs_g15_4_26, hpr_g15_4_26⟩
  | 27 => exact ⟨ivs_g15_4_27, hpr_g15_4_27⟩
  | 28 => exact ⟨ivs_g15_4_28, hpr_g15_4_28⟩
  | 29 => exact ⟨ivs_g15_4_29, hpr_g15_4_29⟩
  | 30 => exact ⟨ivs_g15_4_30, hpr_g15_4_30⟩
  | 31 => exact ⟨ivs_g15_4_31, hpr_g15_4_31⟩
  | 32 => exact ⟨ivs_g15_4_32, hpr_g15_4_32⟩
  | 33 => exact ⟨ivs_g15_4_33, hpr_g15_4_33⟩
  | 34 => exact ⟨ivs_g15_4_34, hpr_g15_4_34⟩
  | 35 => exact ⟨ivs_g15_4_35, hpr_g15_4_35⟩
  | 36 => exact ⟨ivs_g15_4_36, hpr_g15_4_36⟩
  | 37 => exact ⟨ivs_g15_4_37, hpr_g15_4_37⟩
  | 38 => exact ⟨ivs_g15_4_38, hpr_g15_4_38⟩
  | 39 => exact ⟨ivs_g15_4_39, hpr_g15_4_39⟩
  | 40 => exact ⟨ivs_g15_4_40, hpr_g15_4_40⟩
  | 41 => exact ⟨ivs_g15_4_41, hpr_g15_4_41⟩
  | 42 => exact ⟨ivs_g15_4_42, hpr_g15_4_42⟩
  | 43 => exact ⟨ivs_g15_4_43, hpr_g15_4_43⟩
  | 44 => exact ⟨ivs_g15_4_44, hpr_g15_4_44⟩
  | 45 => exact ⟨ivs_g15_4_45, hpr_g15_4_45⟩
  | 46 => exact ⟨ivs_g15_4_46, hpr_g15_4_46⟩
  | 47 => exact ⟨ivs_g15_4_47, hpr_g15_4_47⟩
  | 48 => exact ⟨ivs_g15_4_48, hpr_g15_4_48⟩
  | 49 => exact ⟨ivs_g15_4_49, hpr_g15_4_49⟩
  | 50 => exact ⟨ivs_g15_4_50, hpr_g15_4_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
