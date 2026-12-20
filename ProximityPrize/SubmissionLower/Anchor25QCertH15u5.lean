import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorRankGroup47
import ProximityPrize.SubmissionLower.AnchorRankGroup6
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

private abbrev pB_g15_5_5 := baseRank_73_38
private abbrev pT_g15_5_5 := tailRank_73_38
private theorem hpT_g15_5_5 : buildWUTables 73 38 = (pB_g15_5_5, pT_g15_5_5) := rank_eq_73_38
private abbrev pB_g15_5_14 := baseRank_64_31
private abbrev pT_g15_5_14 := tailRank_64_31
private theorem hpT_g15_5_14 : buildWUTables 64 31 = (pB_g15_5_14, pT_g15_5_14) := rank_eq_64_31
private abbrev pB_g15_5_36 := baseRank_85_42
private abbrev pT_g15_5_36 := tailRank_85_42
private theorem hpT_g15_5_36 : buildWUTables 85 42 = (pB_g15_5_36, pT_g15_5_36) := rank_eq_85_42
private abbrev pB_g15_5_39 := baseRank_48_23
private abbrev pT_g15_5_39 := tailRank_48_23
private theorem hpT_g15_5_39 : buildWUTables 48 23 = (pB_g15_5_39, pT_g15_5_39) := rank_eq_48_23
private abbrev pB_g15_5_42 := baseRank_88_42
private abbrev pT_g15_5_42 := tailRank_88_42
private theorem hpT_g15_5_42 : buildWUTables 88 42 = (pB_g15_5_42, pT_g15_5_42) := rank_eq_88_42
private abbrev pB_g15_5_44 := baseRank_97_46
private abbrev pT_g15_5_44 := tailRank_97_46
private theorem hpT_g15_5_44 : buildWUTables 97 46 = (pB_g15_5_44, pT_g15_5_44) := rank_eq_97_46
private abbrev pB_g15_5_49 := baseRank_103_49
private abbrev pT_g15_5_49 := tailRank_103_49
private theorem hpT_g15_5_49 : buildWUTables 103 49 = (pB_g15_5_49, pT_g15_5_49) := rank_eq_103_49
private abbrev pB_g15_5_51 := baseRank_78_38
private abbrev pT_g15_5_51 := tailRank_78_38
private theorem hpT_g15_5_51 : buildWUTables 78 38 = (pB_g15_5_51, pT_g15_5_51) := rank_eq_78_38
private abbrev pB_g15_5_55 := baseRank_56_26
private abbrev pT_g15_5_55 := tailRank_56_26
private theorem hpT_g15_5_55 : buildWUTables 56 26 = (pB_g15_5_55, pT_g15_5_55) := rank_eq_56_26
private abbrev pB_g15_5_61 := baseRank_107_50
private abbrev pT_g15_5_61 := tailRank_107_50
private theorem hpT_g15_5_61 : buildWUTables 107 50 = (pB_g15_5_61, pT_g15_5_61) := rank_eq_107_50
private abbrev pB_g15_5_86 := baseRank_60_29
private abbrev pT_g15_5_86 := tailRank_60_29
private theorem hpT_g15_5_86 : buildWUTables 60 29 = (pB_g15_5_86, pT_g15_5_86) := rank_eq_60_29
private def pTbl_g15_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g15_5_5, pT_g15_5_5)
  | 14 => (pB_g15_5_14, pT_g15_5_14)
  | 36 => (pB_g15_5_36, pT_g15_5_36)
  | 39 => (pB_g15_5_39, pT_g15_5_39)
  | 42 => (pB_g15_5_42, pT_g15_5_42)
  | 44 => (pB_g15_5_44, pT_g15_5_44)
  | 49 => (pB_g15_5_49, pT_g15_5_49)
  | 51 => (pB_g15_5_51, pT_g15_5_51)
  | 55 => (pB_g15_5_55, pT_g15_5_55)
  | 61 => (pB_g15_5_61, pT_g15_5_61)
  | 86 => (pB_g15_5_86, pT_g15_5_86)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g15_5_10_14 : statsWU 264 64 31 = (253504, 37419856, 10572720, 6693383344) := groupStats_264_64_31
private def ivs_g15_5_10 : List AQInterval := [⟨14, 222, 2, 1269547, 3613284, 0, 0, 0⟩, ⟨14, 198, 1, 3613285, 6950000, 0, 0, 0⟩]
private def mask_g15_5_10 (i : Nat) : Bool := (i == 14)
private def pSt_g15_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (253504, 37419856, 10572720, 6693383344)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_10 : checkProfileCanon true 10 15 5 ivs_g15_5_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_10) (mask := mask_g15_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_14.symm)
    (by intro i hi; unfold mask_g15_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_10_14.symm)
    (by decide +kernel)

private theorem hst_g15_5_11_14 : statsWU 263 64 31 = (252416, 37132624, 10526496, 6617554096) := groupStats_263_64_31
private def ivs_g15_5_11 : List AQInterval := [⟨14, 220, 2, 1400618, 3077730, 0, 0, 0⟩, ⟨14, 195, 1, 3077731, 6950000, 113750630268, 113564724641, 0⟩]
private def mask_g15_5_11 (i : Nat) : Bool := (i == 14)
private def pSt_g15_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (252416, 37132624, 10526496, 6617554096)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_11 : checkProfileCanon true 11 15 5 ivs_g15_5_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_11) (mask := mask_g15_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_14.symm)
    (by intro i hi; unfold mask_g15_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_11_14.symm)
    (by decide +kernel)

private theorem hst_g15_5_12_51 : statsWU 288 78 38 = (399750, 65145925, 20289100, 12751798475) := groupStats_288_78_38
private def ivs_g15_5_12 : List AQInterval := [⟨51, 242, 2, 1531689, 3373099, 116195835904, 112089246303, 0⟩, ⟨51, 265, 2, 3373100, 5855017, 0, 0, 0⟩, ⟨51, 229, 1, 5855018, 6950000, 0, 0, 0⟩]
private def mask_g15_5_12 (i : Nat) : Bool := (i == 51)
private def pSt_g15_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (399750, 65145925, 20289100, 12751798475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_12 : checkProfileCanon true 12 15 5 ivs_g15_5_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_12) (mask := mask_g15_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_51.symm)
    (by intro i hi; unfold mask_g15_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_12_51.symm)
    (by decide +kernel)

private theorem hst_g15_5_13_51 : statsWU 287 78 38 = (398151, 64685413, 20206238, 12619171019) := groupStats_287_78_38
private def ivs_g15_5_13 : List AQInterval := [⟨51, 246, 2, 1662760, 3827779, 95567773011, 94268902825, 0⟩, ⟨51, 223, 1, 3827780, 6950000, 212861259093, 212572250798, 0⟩]
private def mask_g15_5_13 (i : Nat) : Bool := (i == 51)
private def pSt_g15_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (398151, 64685413, 20206238, 12619171019)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_13 : checkProfileCanon true 13 15 5 ivs_g15_5_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_13) (mask := mask_g15_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_51.symm)
    (by intro i hi; unfold mask_g15_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_13_51.symm)
    (by decide +kernel)

private theorem hst_g15_5_14_51 : statsWU 286 78 38 = (396552, 64226500, 20123376, 12487462988) := groupStats_286_78_38
private def ivs_g15_5_14 : List AQInterval := [⟨51, 248, 2, 1793831, 4090330, 77831085812, 76718356246, 0⟩, ⟨51, 222, 1, 4090331, 6950000, 193714347898, 193458664091, 0⟩]
private def mask_g15_5_14 (i : Nat) : Bool := (i == 51)
private def pSt_g15_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (396552, 64226500, 20123376, 12487462988)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_14 : checkProfileCanon true 14 15 5 ivs_g15_5_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_14) (mask := mask_g15_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_51.symm)
    (by intro i hi; unfold mask_g15_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_14_51.symm)
    (by decide +kernel)

private theorem hst_g15_5_15_51 : statsWU 285 78 38 = (394953, 63769186, 20040514, 12356671184) := groupStats_285_78_38
private def ivs_g15_5_15 : List AQInterval := [⟨51, 250, 2, 1924902, 4304608, 63322397643, 62352551724, 0⟩, ⟨51, 222, 1, 4304609, 6950000, 180284554798, 180058371225, 0⟩]
private def mask_g15_5_15 (i : Nat) : Bool := (i == 51)
private def pSt_g15_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (394953, 63769186, 20040514, 12356671184)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_15 : checkProfileCanon true 15 15 5 ivs_g15_5_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_15) (mask := mask_g15_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_51.symm)
    (by intro i hi; unfold mask_g15_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_15_51.symm)
    (by decide +kernel)

private theorem hst_g15_5_16_51 : statsWU 284 78 38 = (393354, 63313471, 19957652, 12226792409) := groupStats_284_78_38
private def ivs_g15_5_16 : List AQInterval := [⟨51, 252, 2, 2055973, 4488678, 51001775553, 50270079199, 0⟩, ⟨51, 223, 1, 4488679, 6950000, 160593644289, 160377523413, 0⟩]
private def mask_g15_5_16 (i : Nat) : Bool := (i == 51)
private def pSt_g15_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (393354, 63313471, 19957652, 12226792409)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_16 : checkProfileCanon true 16 15 5 ivs_g15_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_16) (mask := mask_g15_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_51.symm)
    (by intro i hi; unfold mask_g15_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_16_51.symm)
    (by decide +kernel)

private theorem hst_g15_5_17_51 : statsWU 283 78 38 = (391755, 62859355, 19874790, 12097823465) := groupStats_283_78_38
private def ivs_g15_5_17 : List AQInterval := [⟨51, 254, 2, 2187044, 4650321, 40320880458, 39494350500, 0⟩, ⟨51, 223, 1, 4650322, 6950000, 159456124641, 159243485756, 0⟩]
private def mask_g15_5_17 (i : Nat) : Bool := (i == 51)
private def pSt_g15_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (391755, 62859355, 19874790, 12097823465)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_17 : checkProfileCanon true 17 15 5 ivs_g15_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_17) (mask := mask_g15_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_51.symm)
    (by intro i hi; unfold mask_g15_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_17_51.symm)
    (by decide +kernel)

private theorem hst_g15_5_18_51 : statsWU 282 78 38 = (390156, 62406838, 19791928, 11969761154) := groupStats_282_78_38
private def ivs_g15_5_18 : List AQInterval := [⟨51, 256, 2, 2318115, 4793827, 30924997886, 30180337060, 0⟩, ⟨51, 223, 1, 4793828, 6950000, 165461766592, 165242823439, 0⟩]
private def mask_g15_5_18 (i : Nat) : Bool := (i == 51)
private def pSt_g15_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (390156, 62406838, 19791928, 11969761154)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_18 : checkProfileCanon true 18 15 5 ivs_g15_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_18) (mask := mask_g15_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_51.symm)
    (by intro i hi; unfold mask_g15_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_18_51.symm)
    (by decide +kernel)

private theorem hst_g15_5_19_51 : statsWU 281 78 38 = (388557, 61955920, 19709066, 11842602278) := groupStats_281_78_38
private def ivs_g15_5_19 : List AQInterval := [⟨51, 257, 2, 2449186, 4925656, 17200695446, 16525388158, 0⟩, ⟨51, 224, 1, 4925657, 6950000, 152632278006, 152415341194, 0⟩]
private def mask_g15_5_19 (i : Nat) : Bool := (i == 51)
private def pSt_g15_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (388557, 61955920, 19709066, 11842602278)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_19 : checkProfileCanon true 19 15 5 ivs_g15_5_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_19) (mask := mask_g15_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_51.symm)
    (by intro i hi; unfold mask_g15_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_19_51.symm)
    (by decide +kernel)

private theorem hst_g15_5_20_51 : statsWU 280 78 38 = (386958, 61506601, 19626204, 11716343639) := groupStats_280_78_38
private def ivs_g15_5_20 : List AQInterval := [⟨51, 259, 2, 2580257, 5048843, 9254860430, 8639092552, 0⟩, ⟨51, 225, 1, 5048844, 6950000, 142288084619, 142065571595, 0⟩]
private def mask_g15_5_20 (i : Nat) : Bool := (i == 51)
private def pSt_g15_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386958, 61506601, 19626204, 11716343639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_20 : checkProfileCanon true 20 15 5 ivs_g15_5_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_20) (mask := mask_g15_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_51.symm)
    (by intro i hi; unfold mask_g15_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_20_51.symm)
    (by decide +kernel)

private theorem hst_g15_5_21_51 : statsWU 279 78 38 = (385359, 61058881, 19543342, 11590982039) := groupStats_279_78_38
private def ivs_g15_5_21 : List AQInterval := [⟨51, 261, 2, 2711328, 5162470, 1794153040, 1230298088, 0⟩, ⟨51, 225, 1, 5162471, 6950000, 154597170668, 154349258938, 0⟩]
private def mask_g15_5_21 (i : Nat) : Bool := (i == 51)
private def pSt_g15_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (385359, 61058881, 19543342, 11590982039)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_21 : checkProfileCanon true 21 15 5 ivs_g15_5_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_21) (mask := mask_g15_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_51.symm)
    (by intro i hi; unfold mask_g15_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_21_51.symm)
    (by decide +kernel)

private theorem hst_g15_5_22_51 : statsWU 278 78 38 = (383760, 60612760, 19460480, 11466514280) := groupStats_278_78_38
private def ivs_g15_5_22 : List AQInterval := [⟨51, 264, 2, 2842399, 5234276, 877448371, 319635525, 0⟩, ⟨51, 226, 1, 5234277, 6950000, 152243271410, 151982067470, 0⟩]
private def mask_g15_5_22 (i : Nat) : Bool := (i == 51)
private def pSt_g15_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (383760, 60612760, 19460480, 11466514280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_22 : checkProfileCanon true 22 15 5 ivs_g15_5_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_22) (mask := mask_g15_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_51.symm)
    (by intro i hi; unfold mask_g15_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_22_51.symm)
    (by decide +kernel)

private theorem hst_g15_5_23_51 : statsWU 277 78 38 = (382161, 60168238, 19377618, 11342937164) := groupStats_277_78_38
private def ivs_g15_5_23 : List AQInterval := [⟨51, 266, 2, 2973470, 5211378, 0, 0, 0⟩, ⟨51, 228, 1, 5211379, 6950000, 154676109377, 154357346390, 0⟩]
private def mask_g15_5_23 (i : Nat) : Bool := (i == 51)
private def pSt_g15_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (382161, 60168238, 19377618, 11342937164)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_23 : checkProfileCanon true 23 15 5 ivs_g15_5_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_23) (mask := mask_g15_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_51.symm)
    (by intro i hi; unfold mask_g15_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_23_51.symm)
    (by decide +kernel)

private theorem hst_g15_5_24_51 : statsWU 276 78 38 = (380562, 59725315, 19294756, 11220247493) := groupStats_276_78_38
private def ivs_g15_5_24 : List AQInterval := [⟨51, 267, 2, 3104541, 5071440, 0, 0, 0⟩, ⟨51, 233, 1, 5071441, 6950000, 194939975626, 193715599076, 0⟩]
private def mask_g15_5_24 (i : Nat) : Bool := (i == 51)
private def pSt_g15_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (380562, 59725315, 19294756, 11220247493)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_24 : checkProfileCanon true 24 15 5 ivs_g15_5_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_24) (mask := mask_g15_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_51.symm)
    (by intro i hi; unfold mask_g15_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_24_51.symm)
    (by decide +kernel)

private theorem hst_g15_5_25_36 : statsWU 280 85 42 = (451242, 72464546, 24898720, 13846880124) := groupStats_280_85_42
private def ivs_g15_5_25 : List AQInterval := [⟨36, 268, 2, 3235612, 5364061, 36851899401, 35857090734, 0⟩, ⟨36, 236, 1, 5364062, 6950000, 218225194495, 217675110259, 0⟩]
private def mask_g15_5_25 (i : Nat) : Bool := (i == 36)
private def pSt_g15_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (451242, 72464546, 24898720, 13846880124)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_25 : checkProfileCanon true 25 15 5 ivs_g15_5_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_25) (mask := mask_g15_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_36.symm)
    (by intro i hi; unfold mask_g15_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_25_36.symm)
    (by decide +kernel)

private theorem hst_g15_5_26_36 : statsWU 279 85 42 = (449350, 71934786, 24791822, 13698547324) := groupStats_279_85_42
private def ivs_g15_5_26 : List AQInterval := [⟨36, 269, 2, 3366683, 5524118, 18855175857, 18124658123, 0⟩, ⟨36, 236, 1, 5524119, 6950000, 196902727277, 196475892768, 0⟩]
private def mask_g15_5_26 (i : Nat) : Bool := (i == 36)
private def pSt_g15_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (449350, 71934786, 24791822, 13698547324)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_26 : checkProfileCanon true 26 15 5 ivs_g15_5_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_26) (mask := mask_g15_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_36.symm)
    (by intro i hi; unfold mask_g15_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_26_36.symm)
    (by decide +kernel)

private theorem hst_g15_5_27_36 : statsWU 278 85 42 = (447458, 71406918, 24684924, 13551272152) := groupStats_278_85_42
private def ivs_g15_5_27 : List AQInterval := [⟨36, 271, 2, 3497754, 5668464, 7405196472, 6655207248, 0⟩, ⟨36, 236, 1, 5668465, 6950000, 185595938579, 185188958696, 0⟩]
private def mask_g15_5_27 (i : Nat) : Bool := (i == 36)
private def pSt_g15_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (447458, 71406918, 24684924, 13551272152)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_27 : checkProfileCanon true 27 15 5 ivs_g15_5_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_27) (mask := mask_g15_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_36.symm)
    (by intro i hi; unfold mask_g15_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_27_36.symm)
    (by decide +kernel)

private theorem hst_g15_5_28_36 : statsWU 277 85 42 = (445566, 70880942, 24578026, 13405050824) := groupStats_277_85_42
private def ivs_g15_5_28 : List AQInterval := [⟨36, 274, 2, 3628825, 5778268, 2982484264, 2321197595, 0⟩, ⟨36, 236, 1, 5778269, 6950000, 189974258808, 189399400566, 0⟩]
private def mask_g15_5_28 (i : Nat) : Bool := (i == 36)
private def pSt_g15_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (445566, 70880942, 24578026, 13405050824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_28 : checkProfileCanon true 28 15 5 ivs_g15_5_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_28) (mask := mask_g15_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_36.symm)
    (by intro i hi; unfold mask_g15_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_28_36.symm)
    (by decide +kernel)

private theorem hst_g15_5_29_36 : statsWU 276 85 42 = (443674, 70356858, 24471128, 13259879556) := groupStats_276_85_42
private def ivs_g15_5_29 : List AQInterval := [⟨36, 277, 2, 3759896, 5807557, 951544394, 299799620, 0⟩, ⟨36, 238, 1, 5807558, 6950000, 194542373238, 193832014382, 0⟩]
private def mask_g15_5_29 (i : Nat) : Bool := (i == 36)
private def pSt_g15_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (443674, 70356858, 24471128, 13259879556)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_29 : checkProfileCanon true 29 15 5 ivs_g15_5_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_29) (mask := mask_g15_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_36.symm)
    (by intro i hi; unfold mask_g15_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_29_36.symm)
    (by decide +kernel)

private theorem hst_g15_5_30_5 : statsWU 254 73 38 = (307211, 44457720, 14570378, 7691766238) := groupStats_254_73_38
private theorem hst_g15_5_30_36 : statsWU 275 85 42 = (441782, 69834666, 24364230, 13115754564) := groupStats_275_85_42
private def ivs_g15_5_30 : List AQInterval := [⟨36, 276, 2, 3890967, 5591859, 0, 0, 0⟩, ⟨5, 219, 1, 5591860, 6950000, 91843099618, 91383417216, 0⟩]
private def mask_g15_5_30 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g15_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (307211, 44457720, 14570378, 7691766238)
  | 36 => (441782, 69834666, 24364230, 13115754564)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_30 : checkProfileCanon true 30 15 5 ivs_g15_5_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_30) (mask := mask_g15_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_5_5.symm | inr hi => subst hi; exact hpT_g15_5_36.symm)
    (by intro i hi; unfold mask_g15_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_5_30_5.symm | inr hi => subst hi; exact hst_g15_5_30_36.symm)
    (by decide +kernel)

private theorem hst_g15_5_31_36 : statsWU 274 85 42 = (439890, 69314366, 24257332, 12972672064) := groupStats_274_85_42
private theorem hst_g15_5_31_55 : statsWU 179 56 26 = (127224, 13108815, 4600494, 1604555505) := groupStats_179_56_26
private def ivs_g15_5_31 : List AQInterval := [⟨36, 272, 2, 4022038, 5038048, 0, 0, 0⟩, ⟨55, 178, 1, 5038049, 6950000, 0, 0, 0⟩]
private def mask_g15_5_31 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g15_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (439890, 69314366, 24257332, 12972672064)
  | 55 => (127224, 13108815, 4600494, 1604555505)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_31 : checkProfileCanon true 31 15 5 ivs_g15_5_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_31) (mask := mask_g15_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_5_36.symm | inr hi => subst hi; exact hpT_g15_5_55.symm)
    (by intro i hi; unfold mask_g15_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_5_31_36.symm | inr hi => subst hi; exact hst_g15_5_31_55.symm)
    (by decide +kernel)

private theorem hst_g15_5_32_36 : statsWU 273 85 42 = (437998, 68795958, 24150434, 12830628272) := groupStats_273_85_42
private theorem hst_g15_5_32_39 : statsWU 185 48 23 = (101088, 10531196, 3151024, 1323449764) := groupStats_185_48_23
private def ivs_g15_5_32 : List AQInterval := [⟨36, 274, 2, 4153109, 4738790, 0, 0, 0⟩, ⟨39, 176, 1, 4738791, 6950000, 0, 0, 0⟩]
private def mask_g15_5_32 (i : Nat) : Bool := (i == 36) || ((i == 39))
private def pSt_g15_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (437998, 68795958, 24150434, 12830628272)
  | 39 => (101088, 10531196, 3151024, 1323449764)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_32 : checkProfileCanon true 32 15 5 ivs_g15_5_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_32) (mask := mask_g15_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_5_36.symm | inr hi => subst hi; exact hpT_g15_5_39.symm)
    (by intro i hi; unfold mask_g15_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_5_32_36.symm | inr hi => subst hi; exact hst_g15_5_32_39.symm)
    (by decide +kernel)

private theorem hst_g15_5_33_36 : statsWU 272 85 42 = (436106, 68279442, 24043536, 12689619404) := groupStats_272_85_42
private theorem hst_g15_5_33_39 : statsWU 184 48 23 = (100464, 10415756, 3131172, 1302093364) := groupStats_184_48_23
private def ivs_g15_5_33 : List AQInterval := [⟨36, 276, 2, 4284180, 4661718, 0, 0, 0⟩, ⟨39, 180, 1, 4661719, 6950000, 0, 0, 0⟩]
private def mask_g15_5_33 (i : Nat) : Bool := (i == 36) || ((i == 39))
private def pSt_g15_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (436106, 68279442, 24043536, 12689619404)
  | 39 => (100464, 10415756, 3131172, 1302093364)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_33 : checkProfileCanon true 33 15 5 ivs_g15_5_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_33) (mask := mask_g15_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_5_36.symm | inr hi => subst hi; exact hpT_g15_5_39.symm)
    (by intro i hi; unfold mask_g15_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_5_33_36.symm | inr hi => subst hi; exact hst_g15_5_33_39.symm)
    (by decide +kernel)

private theorem hst_g15_5_34_36 : statsWU 271 85 42 = (434214, 67764818, 23936638, 12549641676) := groupStats_271_85_42
private theorem hst_g15_5_34_39 : statsWU 183 48 23 = (99840, 10300940, 3111320, 1280967220) := groupStats_183_48_23
private def ivs_g15_5_34 : List AQInterval := [⟨36, 278, 2, 4415251, 4652713, 0, 0, 0⟩, ⟨39, 182, 1, 4652714, 6950000, 3313947053, 3202455607, 0⟩]
private def mask_g15_5_34 (i : Nat) : Bool := (i == 36) || ((i == 39))
private def pSt_g15_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (434214, 67764818, 23936638, 12549641676)
  | 39 => (99840, 10300940, 3111320, 1280967220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_34 : checkProfileCanon true 34 15 5 ivs_g15_5_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_34) (mask := mask_g15_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_5_36.symm | inr hi => subst hi; exact hpT_g15_5_39.symm)
    (by intro i hi; unfold mask_g15_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_5_34_36.symm | inr hi => subst hi; exact hst_g15_5_34_39.symm)
    (by decide +kernel)

private theorem hst_g15_5_35_42 : statsWU 320 88 42 = (559817, 101545145, 32036419, 22093133443) := groupStats_320_88_42
private def ivs_g15_5_35 : List AQInterval := [⟨42, 308, 2, 4546322, 6950000, 0, 0, 0⟩]
private def mask_g15_5_35 (i : Nat) : Bool := (i == 42)
private def pSt_g15_5_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (559817, 101545145, 32036419, 22093133443)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_35 : checkProfileCanon true 35 15 5 ivs_g15_5_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_35) (mask := mask_g15_5_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_42.symm)
    (by intro i hi; unfold mask_g15_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_35_42.symm)
    (by decide +kernel)

private theorem hst_g15_5_36_42 : statsWU 319 88 42 = (557796, 100898425, 31918298, 21886183043) := groupStats_319_88_42
private def ivs_g15_5_36 : List AQInterval := [⟨42, 310, 2, 4677393, 6950000, 0, 0, 0⟩]
private def mask_g15_5_36 (i : Nat) : Bool := (i == 42)
private def pSt_g15_5_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (557796, 100898425, 31918298, 21886183043)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_36 : checkProfileCanon true 36 15 5 ivs_g15_5_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_36) (mask := mask_g15_5_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_42.symm)
    (by intro i hi; unfold mask_g15_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_36_42.symm)
    (by decide +kernel)

private theorem hst_g15_5_37_42 : statsWU 318 88 42 = (555775, 100253726, 31800177, 21680524062) := groupStats_318_88_42
private def ivs_g15_5_37 : List AQInterval := [⟨42, 312, 2, 4808464, 6950000, 0, 0, 0⟩]
private def mask_g15_5_37 (i : Nat) : Bool := (i == 42)
private def pSt_g15_5_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (555775, 100253726, 31800177, 21680524062)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_37 : checkProfileCanon true 37 15 5 ivs_g15_5_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_37) (mask := mask_g15_5_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_42.symm)
    (by intro i hi; unfold mask_g15_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_37_42.symm)
    (by decide +kernel)

private theorem hst_g15_5_38_42 : statsWU 317 88 42 = (553754, 99611048, 31682056, 21476152458) := groupStats_317_88_42
private def ivs_g15_5_38 : List AQInterval := [⟨42, 317, 2, 4939535, 6950000, 0, 0, 0⟩]
private def mask_g15_5_38 (i : Nat) : Bool := (i == 42)
private def pSt_g15_5_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (553754, 99611048, 31682056, 21476152458)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_38 : checkProfileCanon true 38 15 5 ivs_g15_5_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_38) (mask := mask_g15_5_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_42.symm)
    (by intro i hi; unfold mask_g15_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_38_42.symm)
    (by decide +kernel)

private theorem hst_g15_5_39_42 : statsWU 316 88 42 = (551733, 98970391, 31563935, 21273064189) := groupStats_316_88_42
private theorem hst_g15_5_39_55 : statsWU 171 56 26 = (120528, 11933667, 4352166, 1398281877) := groupStats_171_56_26
private def ivs_g15_5_39 : List AQInterval := [⟨42, 318, 2, 5070606, 6064654, 0, 0, 0⟩, ⟨55, 182, 1, 6064655, 6950000, 0, 0, 0⟩]
private def mask_g15_5_39 (i : Nat) : Bool := (i == 42) || ((i == 55))
private def pSt_g15_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (551733, 98970391, 31563935, 21273064189)
  | 55 => (120528, 11933667, 4352166, 1398281877)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_39 : checkProfileCanon true 39 15 5 ivs_g15_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_39) (mask := mask_g15_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_5_42.symm | inr hi => subst hi; exact hpT_g15_5_55.symm)
    (by intro i hi; unfold mask_g15_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_5_39_42.symm | inr hi => subst hi; exact hst_g15_5_39_55.symm)
    (by decide +kernel)

private theorem hst_g15_5_40_44 : statsWU 315 97 46 = (653770, 118322594, 41117668, 25446404984) := groupStats_315_97_46
private def ivs_g15_5_40 : List AQInterval := [⟨44, 310, 2, 5201677, 6950000, 2341349969, 1438265078, 0⟩]
private def mask_g15_5_40 (i : Nat) : Bool := (i == 44)
private def pSt_g15_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 44 => (653770, 118322594, 41117668, 25446404984)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_40 : checkProfileCanon true 40 15 5 ivs_g15_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_40) (mask := mask_g15_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_44.symm)
    (by intro i hi; unfold mask_g15_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_40_44.symm)
    (by decide +kernel)

private theorem hst_g15_5_41_49 : statsWU 279 103 49 = (628375, 103206125, 41732300, 19828859875) := groupStats_279_103_49
private def ivs_g15_5_41 : List AQInterval := [⟨49, 297, 2, 5332748, 6950000, 13482553518, 12106884994, 0⟩]
private def mask_g15_5_41 (i : Nat) : Bool := (i == 49)
private def pSt_g15_5_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (628375, 103206125, 41732300, 19828859875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_41 : checkProfileCanon true 41 15 5 ivs_g15_5_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_41) (mask := mask_g15_5_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_49.symm)
    (by intro i hi; unfold mask_g15_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_41_49.symm)
    (by decide +kernel)

private theorem hst_g15_5_42_61 : statsWU 294 107 50 = (714357, 123384589, 49269995, 24959713939) := groupStats_294_107_50
private def ivs_g15_5_42 : List AQInterval := [⟨61, 308, 2, 5463819, 6950000, 61209647642, 58793910497, 0⟩]
private def mask_g15_5_42 (i : Nat) : Bool := (i == 61)
private def pSt_g15_5_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (714357, 123384589, 49269995, 24959713939)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_42 : checkProfileCanon true 42 15 5 ivs_g15_5_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_42) (mask := mask_g15_5_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_61.symm)
    (by intro i hi; unfold mask_g15_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_42_61.symm)
    (by decide +kernel)

private theorem hst_g15_5_43_61 : statsWU 293 107 50 = (711399, 122514937, 49059892, 24704036251) := groupStats_293_107_50
private def ivs_g15_5_43 : List AQInterval := [⟨61, 307, 2, 5594890, 6950000, 37664631641, 36231151924, 0⟩]
private def mask_g15_5_43 (i : Nat) : Bool := (i == 61)
private def pSt_g15_5_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (711399, 122514937, 49059892, 24704036251)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_43 : checkProfileCanon true 43 15 5 ivs_g15_5_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_43) (mask := mask_g15_5_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_61.symm)
    (by intro i hi; unfold mask_g15_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_43_61.symm)
    (by decide +kernel)

private theorem hst_g15_5_44_61 : statsWU 292 107 50 = (708441, 121648243, 48849789, 24450094909) := groupStats_292_107_50
private def ivs_g15_5_44 : List AQInterval := [⟨61, 307, 2, 5725961, 6950000, 14884426052, 13909491091, 0⟩]
private def mask_g15_5_44 (i : Nat) : Bool := (i == 61)
private def pSt_g15_5_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (708441, 121648243, 48849789, 24450094909)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_44 : checkProfileCanon true 44 15 5 ivs_g15_5_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_44) (mask := mask_g15_5_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_61.symm)
    (by intro i hi; unfold mask_g15_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_44_61.symm)
    (by decide +kernel)

private theorem hst_g15_5_45_61 : statsWU 291 107 50 = (705483, 120784507, 48639686, 24197883997) := groupStats_291_107_50
private def ivs_g15_5_45 : List AQInterval := [⟨61, 308, 2, 5857032, 6950000, 0, 0, 0⟩]
private def mask_g15_5_45 (i : Nat) : Bool := (i == 61)
private def pSt_g15_5_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (705483, 120784507, 48639686, 24197883997)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_45 : checkProfileCanon true 45 15 5 ivs_g15_5_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_45) (mask := mask_g15_5_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_61.symm)
    (by intro i hi; unfold mask_g15_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_45_61.symm)
    (by decide +kernel)

private theorem hst_g15_5_46_61 : statsWU 290 107 50 = (702525, 119923729, 48429583, 23947397599) := groupStats_290_107_50
private def ivs_g15_5_46 : List AQInterval := [⟨61, 309, 2, 5988103, 6950000, 0, 0, 0⟩]
private def mask_g15_5_46 (i : Nat) : Bool := (i == 61)
private def pSt_g15_5_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (702525, 119923729, 48429583, 23947397599)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_46 : checkProfileCanon true 46 15 5 ivs_g15_5_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_46) (mask := mask_g15_5_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_61.symm)
    (by intro i hi; unfold mask_g15_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_46_61.symm)
    (by decide +kernel)

private theorem hst_g15_5_47_61 : statsWU 289 107 50 = (699567, 119065909, 48219480, 23698629799) := groupStats_289_107_50
private def ivs_g15_5_47 : List AQInterval := [⟨61, 311, 2, 6119174, 6950000, 0, 0, 0⟩]
private def mask_g15_5_47 (i : Nat) : Bool := (i == 61)
private def pSt_g15_5_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (699567, 119065909, 48219480, 23698629799)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_47 : checkProfileCanon true 47 15 5 ivs_g15_5_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_47) (mask := mask_g15_5_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_61.symm)
    (by intro i hi; unfold mask_g15_5_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_47_61.symm)
    (by decide +kernel)

private theorem hst_g15_5_48_61 : statsWU 288 107 50 = (696609, 118211047, 48009377, 23451574681) := groupStats_288_107_50
private def ivs_g15_5_48 : List AQInterval := [⟨61, 316, 2, 6250245, 6950000, 0, 0, 0⟩]
private def mask_g15_5_48 (i : Nat) : Bool := (i == 61)
private def pSt_g15_5_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (696609, 118211047, 48009377, 23451574681)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_48 : checkProfileCanon true 48 15 5 ivs_g15_5_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_48) (mask := mask_g15_5_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_61.symm)
    (by intro i hi; unfold mask_g15_5_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_48_61.symm)
    (by decide +kernel)

private theorem hst_g15_5_49_86 : statsWU 168 60 29 = (133440, 13133680, 5159515, 1518147920) := groupStats_168_60_29
private def ivs_g15_5_49 : List AQInterval := [⟨86, 195, 1, 6381316, 6950000, 938048256, 826709277, 0⟩]
private def mask_g15_5_49 (i : Nat) : Bool := (i == 86)
private def pSt_g15_5_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 86 => (133440, 13133680, 5159515, 1518147920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_49 : checkProfileCanon true 49 15 5 ivs_g15_5_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_49) (mask := mask_g15_5_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_86.symm)
    (by intro i hi; unfold mask_g15_5_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_49_86.symm)
    (by decide +kernel)

private theorem hst_g15_5_50_86 : statsWU 167 60 29 = (132480, 12972400, 5121290, 1491052880) := groupStats_167_60_29
private def ivs_g15_5_50 : List AQInterval := [⟨86, 196, 1, 6512387, 6950000, 0, 0, 0⟩]
private def mask_g15_5_50 (i : Nat) : Bool := (i == 86)
private def pSt_g15_5_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 86 => (132480, 12972400, 5121290, 1491052880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_5_50 : checkProfileCanon true 50 15 5 ivs_g15_5_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_5) (ySt := yStLit) (pSt := pSt_g15_5_50) (mask := mask_g15_5_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_5_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_5_86.symm)
    (by intro i hi; unfold mask_g15_5_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_5_50_86.symm)
    (by decide +kernel)

theorem groupHi_15_5_ok (d : Nat) (hd1 : 10 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 15 5 ivs = true := by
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
  | 10 => exact ⟨ivs_g15_5_10, hpr_g15_5_10⟩
  | 11 => exact ⟨ivs_g15_5_11, hpr_g15_5_11⟩
  | 12 => exact ⟨ivs_g15_5_12, hpr_g15_5_12⟩
  | 13 => exact ⟨ivs_g15_5_13, hpr_g15_5_13⟩
  | 14 => exact ⟨ivs_g15_5_14, hpr_g15_5_14⟩
  | 15 => exact ⟨ivs_g15_5_15, hpr_g15_5_15⟩
  | 16 => exact ⟨ivs_g15_5_16, hpr_g15_5_16⟩
  | 17 => exact ⟨ivs_g15_5_17, hpr_g15_5_17⟩
  | 18 => exact ⟨ivs_g15_5_18, hpr_g15_5_18⟩
  | 19 => exact ⟨ivs_g15_5_19, hpr_g15_5_19⟩
  | 20 => exact ⟨ivs_g15_5_20, hpr_g15_5_20⟩
  | 21 => exact ⟨ivs_g15_5_21, hpr_g15_5_21⟩
  | 22 => exact ⟨ivs_g15_5_22, hpr_g15_5_22⟩
  | 23 => exact ⟨ivs_g15_5_23, hpr_g15_5_23⟩
  | 24 => exact ⟨ivs_g15_5_24, hpr_g15_5_24⟩
  | 25 => exact ⟨ivs_g15_5_25, hpr_g15_5_25⟩
  | 26 => exact ⟨ivs_g15_5_26, hpr_g15_5_26⟩
  | 27 => exact ⟨ivs_g15_5_27, hpr_g15_5_27⟩
  | 28 => exact ⟨ivs_g15_5_28, hpr_g15_5_28⟩
  | 29 => exact ⟨ivs_g15_5_29, hpr_g15_5_29⟩
  | 30 => exact ⟨ivs_g15_5_30, hpr_g15_5_30⟩
  | 31 => exact ⟨ivs_g15_5_31, hpr_g15_5_31⟩
  | 32 => exact ⟨ivs_g15_5_32, hpr_g15_5_32⟩
  | 33 => exact ⟨ivs_g15_5_33, hpr_g15_5_33⟩
  | 34 => exact ⟨ivs_g15_5_34, hpr_g15_5_34⟩
  | 35 => exact ⟨ivs_g15_5_35, hpr_g15_5_35⟩
  | 36 => exact ⟨ivs_g15_5_36, hpr_g15_5_36⟩
  | 37 => exact ⟨ivs_g15_5_37, hpr_g15_5_37⟩
  | 38 => exact ⟨ivs_g15_5_38, hpr_g15_5_38⟩
  | 39 => exact ⟨ivs_g15_5_39, hpr_g15_5_39⟩
  | 40 => exact ⟨ivs_g15_5_40, hpr_g15_5_40⟩
  | 41 => exact ⟨ivs_g15_5_41, hpr_g15_5_41⟩
  | 42 => exact ⟨ivs_g15_5_42, hpr_g15_5_42⟩
  | 43 => exact ⟨ivs_g15_5_43, hpr_g15_5_43⟩
  | 44 => exact ⟨ivs_g15_5_44, hpr_g15_5_44⟩
  | 45 => exact ⟨ivs_g15_5_45, hpr_g15_5_45⟩
  | 46 => exact ⟨ivs_g15_5_46, hpr_g15_5_46⟩
  | 47 => exact ⟨ivs_g15_5_47, hpr_g15_5_47⟩
  | 48 => exact ⟨ivs_g15_5_48, hpr_g15_5_48⟩
  | 49 => exact ⟨ivs_g15_5_49, hpr_g15_5_49⟩
  | 50 => exact ⟨ivs_g15_5_50, hpr_g15_5_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
