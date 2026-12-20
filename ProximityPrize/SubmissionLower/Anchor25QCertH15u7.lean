import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup46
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

private abbrev pB_g15_7_5 := baseRank_73_36
private abbrev pT_g15_7_5 := tailRank_73_36
private theorem hpT_g15_7_5 : buildWUTables 73 36 = (pB_g15_7_5, pT_g15_7_5) := rank_eq_73_36
private abbrev pB_g15_7_13 := baseRank_65_29
private abbrev pT_g15_7_13 := tailRank_65_29
private theorem hpT_g15_7_13 : buildWUTables 65 29 = (pB_g15_7_13, pT_g15_7_13) := rank_eq_65_29
private abbrev pB_g15_7_14 := baseRank_64_29
private abbrev pT_g15_7_14 := tailRank_64_29
private theorem hpT_g15_7_14 : buildWUTables 64 29 = (pB_g15_7_14, pT_g15_7_14) := rank_eq_64_29
private abbrev pB_g15_7_15 := baseRank_50_22
private abbrev pT_g15_7_15 := tailRank_50_22
private theorem hpT_g15_7_15 : buildWUTables 50 22 = (pB_g15_7_15, pT_g15_7_15) := rank_eq_50_22
private abbrev pB_g15_7_36 := baseRank_85_40
private abbrev pT_g15_7_36 := tailRank_85_40
private theorem hpT_g15_7_36 : buildWUTables 85 40 = (pB_g15_7_36, pT_g15_7_36) := rank_eq_85_40
private abbrev pB_g15_7_39 := baseRank_48_21
private abbrev pT_g15_7_39 := tailRank_48_21
private theorem hpT_g15_7_39 : buildWUTables 48 21 = (pB_g15_7_39, pT_g15_7_39) := rank_eq_48_21
private abbrev pB_g15_7_42 := baseRank_88_40
private abbrev pT_g15_7_42 := tailRank_88_40
private theorem hpT_g15_7_42 : buildWUTables 88 40 = (pB_g15_7_42, pT_g15_7_42) := rank_eq_88_40
private abbrev pB_g15_7_44 := baseRank_97_44
private abbrev pT_g15_7_44 := tailRank_97_44
private theorem hpT_g15_7_44 : buildWUTables 97 44 = (pB_g15_7_44, pT_g15_7_44) := rank_eq_97_44
private abbrev pB_g15_7_49 := baseRank_103_47
private abbrev pT_g15_7_49 := tailRank_103_47
private theorem hpT_g15_7_49 : buildWUTables 103 47 = (pB_g15_7_49, pT_g15_7_49) := rank_eq_103_47
private abbrev pB_g15_7_51 := baseRank_78_36
private abbrev pT_g15_7_51 := tailRank_78_36
private theorem hpT_g15_7_51 : buildWUTables 78 36 = (pB_g15_7_51, pT_g15_7_51) := rank_eq_78_36
private abbrev pB_g15_7_55 := baseRank_56_24
private abbrev pT_g15_7_55 := tailRank_56_24
private theorem hpT_g15_7_55 : buildWUTables 56 24 = (pB_g15_7_55, pT_g15_7_55) := rank_eq_56_24
private abbrev pB_g15_7_61 := baseRank_107_48
private abbrev pT_g15_7_61 := tailRank_107_48
private theorem hpT_g15_7_61 : buildWUTables 107 48 = (pB_g15_7_61, pT_g15_7_61) := rank_eq_107_48
private abbrev pB_g15_7_85 := baseRank_60_27
private abbrev pT_g15_7_85 := tailRank_60_27
private theorem hpT_g15_7_85 : buildWUTables 60 27 = (pB_g15_7_85, pT_g15_7_85) := rank_eq_60_27
private abbrev pB_g15_7_86 := baseRank_60_27
private abbrev pT_g15_7_86 := tailRank_60_27
private theorem hpT_g15_7_86 : buildWUTables 60 27 = (pB_g15_7_86, pT_g15_7_86) := rank_eq_60_27
private def pTbl_g15_7 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g15_7_5, pT_g15_7_5)
  | 13 => (pB_g15_7_13, pT_g15_7_13)
  | 14 => (pB_g15_7_14, pT_g15_7_14)
  | 15 => (pB_g15_7_15, pT_g15_7_15)
  | 36 => (pB_g15_7_36, pT_g15_7_36)
  | 39 => (pB_g15_7_39, pT_g15_7_39)
  | 42 => (pB_g15_7_42, pT_g15_7_42)
  | 44 => (pB_g15_7_44, pT_g15_7_44)
  | 49 => (pB_g15_7_49, pT_g15_7_49)
  | 51 => (pB_g15_7_51, pT_g15_7_51)
  | 55 => (pB_g15_7_55, pT_g15_7_55)
  | 61 => (pB_g15_7_61, pT_g15_7_61)
  | 85 => (pB_g15_7_85, pT_g15_7_85)
  | 86 => (pB_g15_7_86, pT_g15_7_86)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g15_7_8_14 : statsWU 266 64 29 = (253800, 37717470, 10547915, 6796381410) := groupStats_266_64_29
private def ivs_g15_7_8 : List AQInterval := [⟨14, 221, 2, 1007405, 3542123, 0, 0, 0⟩, ⟨14, 197, 1, 3542124, 6950000, 0, 0, 0⟩]
private def mask_g15_7_8 (i : Nat) : Bool := (i == 14)
private def pSt_g15_7_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (253800, 37717470, 10547915, 6796381410)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_8 : checkProfileCanon true 8 15 7 ivs_g15_7_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_8) (mask := mask_g15_7_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_14.symm)
    (by intro i hi; unfold mask_g15_7_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_8_14.symm)
    (by decide +kernel)

private theorem hst_g15_7_9_14 : statsWU 265 64 29 = (252720, 37430190, 10502190, 6719964930) := groupStats_265_64_29
private def ivs_g15_7_9 : List AQInterval := [⟨14, 217, 2, 1138476, 3127675, 0, 0, 0⟩, ⟨14, 195, 1, 3127676, 6950000, 58504534956, 58380085016, 0⟩]
private def mask_g15_7_9 (i : Nat) : Bool := (i == 14)
private def pSt_g15_7_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (252720, 37430190, 10502190, 6719964930)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_9 : checkProfileCanon true 9 15 7 ivs_g15_7_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_9) (mask := mask_g15_7_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_14.symm)
    (by intro i hi; unfold mask_g15_7_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_9_14.symm)
    (by decide +kernel)

private theorem hst_g15_7_10_5 : statsWU 274 73 36 = (335331, 51895460, 15934198, 9659983458) := groupStats_274_73_36
private def ivs_g15_7_10 : List AQInterval := [⟨5, 234, 2, 1269547, 3951034, 39534143621, 38930521713, 0⟩, ⟨5, 208, 1, 3951035, 6950000, 0, 0, 0⟩]
private def mask_g15_7_10 (i : Nat) : Bool := (i == 5)
private def pSt_g15_7_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (335331, 51895460, 15934198, 9659983458)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_10 : checkProfileCanon true 10 15 7 ivs_g15_7_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_10) (mask := mask_g15_7_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_5.symm)
    (by intro i hi; unfold mask_g15_7_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_10_5.symm)
    (by decide +kernel)

private theorem hst_g15_7_11_51 : statsWU 289 78 36 = (399341, 65278730, 20218613, 12820799848) := groupStats_289_78_36
private def ivs_g15_7_11 : List AQInterval := [⟨51, 242, 2, 1400618, 3477681, 104893046891, 103122756894, 0⟩, ⟨51, 223, 1, 3477682, 6950000, 228056540485, 227745238653, 0⟩]
private def mask_g15_7_11 (i : Nat) : Bool := (i == 51)
private def pSt_g15_7_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (399341, 65278730, 20218613, 12820799848)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_11 : checkProfileCanon true 11 15 7 ivs_g15_7_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_11) (mask := mask_g15_7_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_51.symm)
    (by intro i hi; unfold mask_g15_7_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_11_51.symm)
    (by decide +kernel)

private theorem hst_g15_7_12_51 : statsWU 288 78 36 = (397750, 64818931, 20136362, 12687917937) := groupStats_288_78_36
private def ivs_g15_7_12 : List AQInterval := [⟨51, 245, 2, 1531689, 3803391, 87817359304, 86536252137, 0⟩, ⟨51, 222, 1, 3803392, 6950000, 186484383192, 186247541002, 0⟩]
private def mask_g15_7_12 (i : Nat) : Bool := (i == 51)
private def pSt_g15_7_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (397750, 64818931, 20136362, 12687917937)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_12 : checkProfileCanon true 12 15 7 ivs_g15_7_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_12) (mask := mask_g15_7_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_51.symm)
    (by intro i hi; unfold mask_g15_7_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_12_51.symm)
    (by decide +kernel)

private theorem hst_g15_7_13_51 : statsWU 287 78 36 = (396159, 64360723, 20054111, 12555954033) := groupStats_287_78_36
private def ivs_g15_7_13 : List AQInterval := [⟨51, 247, 2, 1662760, 4030401, 72525743464, 71621911401, 0⟩, ⟨51, 221, 1, 4030402, 6950000, 179853346566, 179633154479, 0⟩]
private def mask_g15_7_13 (i : Nat) : Bool := (i == 51)
private def pSt_g15_7_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (396159, 64360723, 20054111, 12555954033)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_13 : checkProfileCanon true 13 15 7 ivs_g15_7_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_13) (mask := mask_g15_7_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_51.symm)
    (by intro i hi; unfold mask_g15_7_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_13_51.symm)
    (by decide +kernel)

private theorem hst_g15_7_14_51 : statsWU 286 78 36 = (394568, 63904106, 19971860, 12424904954) := groupStats_286_78_36
private def ivs_g15_7_14 : List AQInterval := [⟨51, 250, 2, 1793831, 4225604, 64554858599, 63682604570, 0⟩, ⟨51, 222, 1, 4225605, 6950000, 160441399750, 160230742453, 0⟩]
private def mask_g15_7_14 (i : Nat) : Bool := (i == 51)
private def pSt_g15_7_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (394568, 63904106, 19971860, 12424904954)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_14 : checkProfileCanon true 14 15 7 ivs_g15_7_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_14) (mask := mask_g15_7_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_51.symm)
    (by intro i hi; unfold mask_g15_7_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_14_51.symm)
    (by decide +kernel)

private theorem hst_g15_7_15_51 : statsWU 285 78 36 = (392977, 63449080, 19889609, 12294767518) := groupStats_285_78_36
private def ivs_g15_7_15 : List AQInterval := [⟨51, 252, 2, 1924902, 4397082, 53187609900, 52395529572, 0⟩, ⟨51, 222, 1, 4397083, 6950000, 156671538728, 156468943508, 0⟩]
private def mask_g15_7_15 (i : Nat) : Bool := (i == 51)
private def pSt_g15_7_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (392977, 63449080, 19889609, 12294767518)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_15 : checkProfileCanon true 15 15 7 ivs_g15_7_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_15) (mask := mask_g15_7_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_51.symm)
    (by intro i hi; unfold mask_g15_7_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_15_51.symm)
    (by decide +kernel)

private theorem hst_g15_7_16_51 : statsWU 284 78 36 = (391386, 62995645, 19807358, 12165538543) := groupStats_284_78_36
private def ivs_g15_7_16 : List AQInterval := [⟨51, 253, 2, 2055973, 4553193, 37880309297, 37157165867, 0⟩, ⟨51, 222, 1, 4553194, 6950000, 157614731327, 157416573762, 0⟩]
private def mask_g15_7_16 (i : Nat) : Bool := (i == 51)
private def pSt_g15_7_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (391386, 62995645, 19807358, 12165538543)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_16 : checkProfileCanon true 16 15 7 ivs_g15_7_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_16) (mask := mask_g15_7_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_51.symm)
    (by intro i hi; unfold mask_g15_7_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_16_51.symm)
    (by decide +kernel)

private theorem hst_g15_7_17_51 : statsWU 283 78 36 = (389795, 62543801, 19725107, 12037214847) := groupStats_283_78_36
private def ivs_g15_7_17 : List AQInterval := [⟨51, 255, 2, 2187044, 4697359, 28459539850, 27795784839, 0⟩, ⟨51, 223, 1, 4697360, 6950000, 145812750008, 145612390578, 0⟩]
private def mask_g15_7_17 (i : Nat) : Bool := (i == 51)
private def pSt_g15_7_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389795, 62543801, 19725107, 12037214847)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_17 : checkProfileCanon true 17 15 7 ivs_g15_7_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_17) (mask := mask_g15_7_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_51.symm)
    (by intro i hi; unfold mask_g15_7_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_17_51.symm)
    (by decide +kernel)

private theorem hst_g15_7_18_51 : statsWU 282 78 36 = (388204, 62093548, 19642856, 11909793248) := groupStats_282_78_36
private def ivs_g15_7_18 : List AQInterval := [⟨51, 257, 2, 2318115, 4830910, 19719658282, 19108052457, 0⟩, ⟨51, 223, 1, 4830911, 6950000, 152046657887, 151844540686, 0⟩]
private def mask_g15_7_18 (i : Nat) : Bool := (i == 51)
private def pSt_g15_7_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (388204, 62093548, 19642856, 11909793248)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_18 : checkProfileCanon true 18 15 7 ivs_g15_7_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_18) (mask := mask_g15_7_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_51.symm)
    (by intro i hi; unfold mask_g15_7_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_18_51.symm)
    (by decide +kernel)

private theorem hst_g15_7_19_51 : statsWU 281 78 36 = (386613, 61644886, 19560605, 11783270564) := groupStats_281_78_36
private def ivs_g15_7_19 : List AQInterval := [⟨51, 258, 2, 2449186, 4951269, 6972924521, 6407559296, 0⟩, ⟨51, 224, 1, 4951270, 6950000, 142288862358, 142082805126, 0⟩]
private def mask_g15_7_19 (i : Nat) : Bool := (i == 51)
private def pSt_g15_7_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386613, 61644886, 19560605, 11783270564)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_19 : checkProfileCanon true 19 15 7 ivs_g15_7_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_19) (mask := mask_g15_7_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_51.symm)
    (by intro i hi; unfold mask_g15_7_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_19_51.symm)
    (by decide +kernel)

private theorem hst_g15_7_20_51 : statsWU 280 78 36 = (385022, 61197815, 19478354, 11657643613) := groupStats_280_78_36
private def ivs_g15_7_20 : List AQInterval := [⟨51, 260, 2, 2580257, 5051672, 0, 0, 0⟩, ⟨51, 225, 1, 5051673, 6950000, 136283201068, 136062299372, 0⟩]
private def mask_g15_7_20 (i : Nat) : Bool := (i == 51)
private def pSt_g15_7_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (385022, 61197815, 19478354, 11657643613)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_20 : checkProfileCanon true 20 15 7 ivs_g15_7_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_20) (mask := mask_g15_7_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_51.symm)
    (by intro i hi; unfold mask_g15_7_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_20_51.symm)
    (by decide +kernel)

private theorem hst_g15_7_21_51 : statsWU 279 78 36 = (383431, 60752335, 19396103, 11532909213) := groupStats_279_78_36
private def ivs_g15_7_21 : List AQInterval := [⟨51, 263, 2, 2711328, 5107483, 0, 0, 0⟩, ⟨51, 226, 1, 5107484, 6950000, 138519240509, 138271817684, 0⟩]
private def mask_g15_7_21 (i : Nat) : Bool := (i == 51)
private def pSt_g15_7_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (383431, 60752335, 19396103, 11532909213)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_21 : checkProfileCanon true 21 15 7 ivs_g15_7_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_21) (mask := mask_g15_7_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_51.symm)
    (by intro i hi; unfold mask_g15_7_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_21_51.symm)
    (by decide +kernel)

private theorem hst_g15_7_22_51 : statsWU 278 78 36 = (381840, 60308446, 19313852, 11409064182) := groupStats_278_78_36
private def ivs_g15_7_22 : List AQInterval := [⟨51, 265, 2, 2842399, 5065714, 0, 0, 0⟩, ⟨51, 227, 1, 5065715, 6950000, 173235696390, 172566564607, 0⟩]
private def mask_g15_7_22 (i : Nat) : Bool := (i == 51)
private def pSt_g15_7_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (381840, 60308446, 19313852, 11409064182)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_22 : checkProfileCanon true 22 15 7 ivs_g15_7_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_22) (mask := mask_g15_7_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_51.symm)
    (by intro i hi; unfold mask_g15_7_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_22_51.symm)
    (by decide +kernel)

private theorem hst_g15_7_23_36 : statsWU 282 85 40 = (453583, 73295618, 24991550, 14101791740) := groupStats_282_85_40
private def ivs_g15_7_23 : List AQInterval := [⟨36, 264, 2, 2973470, 5036881, 52730613690, 51797359169, 0⟩, ⟨36, 283, 2, 5036882, 6445513, 0, 0, 0⟩, ⟨36, 237, 1, 6445514, 6950000, 0, 0, 0⟩]
private def mask_g15_7_23 (i : Nat) : Bool := (i == 36)
private def pSt_g15_7_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (453583, 73295618, 24991550, 14101791740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_23 : checkProfileCanon true 23 15 7 ivs_g15_7_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_23) (mask := mask_g15_7_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_36.symm)
    (by intro i hi; unfold mask_g15_7_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_23_36.symm)
    (by decide +kernel)

private theorem hst_g15_7_24_36 : statsWU 281 85 40 = (451697, 72763766, 24885155, 13951809476) := groupStats_281_85_40
private def ivs_g15_7_24 : List AQInterval := [⟨36, 267, 2, 3104541, 5228789, 42708416385, 41659986839, 0⟩, ⟨36, 236, 1, 5228790, 6950000, 219339168033, 218741093052, 0⟩]
private def mask_g15_7_24 (i : Nat) : Bool := (i == 36)
private def pSt_g15_7_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (451697, 72763766, 24885155, 13951809476)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_24 : checkProfileCanon true 24 15 7 ivs_g15_7_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_24) (mask := mask_g15_7_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_36.symm)
    (by intro i hi; unfold mask_g15_7_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_24_36.symm)
    (by decide +kernel)

private theorem hst_g15_7_25_36 : statsWU 280 85 40 = (449811, 72233800, 24778760, 13802889030) := groupStats_280_85_40
private def ivs_g15_7_25 : List AQInterval := [⟨36, 268, 2, 3235612, 5396826, 24411266111, 23672699446, 0⟩, ⟨36, 235, 1, 5396827, 6950000, 209985436143, 209442662984, 0⟩]
private def mask_g15_7_25 (i : Nat) : Bool := (i == 36)
private def pSt_g15_7_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (449811, 72233800, 24778760, 13802889030)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_25 : checkProfileCanon true 25 15 7 ivs_g15_7_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_25) (mask := mask_g15_7_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_36.symm)
    (by intro i hi; unfold mask_g15_7_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_25_36.symm)
    (by decide +kernel)

private theorem hst_g15_7_26_36 : statsWU 279 85 40 = (447925, 71705720, 24672365, 13655026630) := groupStats_279_85_40
private def ivs_g15_7_26 : List AQInterval := [⟨36, 270, 2, 3366683, 5548010, 12384748350, 11720406818, 0⟩, ⟨36, 235, 1, 5548011, 6950000, 196701412779, 196197443789, 0⟩]
private def mask_g15_7_26 (i : Nat) : Bool := (i == 36)
private def pSt_g15_7_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (447925, 71705720, 24672365, 13655026630)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_26 : checkProfileCanon true 26 15 7 ivs_g15_7_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_26) (mask := mask_g15_7_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_36.symm)
    (by intro i hi; unfold mask_g15_7_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_26_36.symm)
    (by decide +kernel)

private theorem hst_g15_7_27_36 : statsWU 278 85 40 = (446039, 71179526, 24565970, 13508218504) := groupStats_278_85_40
private def ivs_g15_7_27 : List AQInterval := [⟨36, 272, 2, 3497754, 5679673, 1728840874, 981751280, 0⟩, ⟨36, 235, 1, 5679674, 6950000, 195688867310, 195038348531, 0⟩]
private def mask_g15_7_27 (i : Nat) : Bool := (i == 36)
private def pSt_g15_7_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (446039, 71179526, 24565970, 13508218504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_27 : checkProfileCanon true 27 15 7 ivs_g15_7_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_27) (mask := mask_g15_7_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_36.symm)
    (by intro i hi; unfold mask_g15_7_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_27_36.symm)
    (by decide +kernel)

private theorem hst_g15_7_28_36 : statsWU 277 85 40 = (444153, 70655218, 24459575, 13362460880) := groupStats_277_85_40
private def ivs_g15_7_28 : List AQInterval := [⟨36, 275, 2, 3628825, 5722190, 0, 0, 0⟩, ⟨36, 237, 1, 5722191, 6950000, 188874153103, 188309484715, 0⟩]
private def mask_g15_7_28 (i : Nat) : Bool := (i == 36)
private def pSt_g15_7_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (444153, 70655218, 24459575, 13362460880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_28 : checkProfileCanon true 28 15 7 ivs_g15_7_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_28) (mask := mask_g15_7_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_36.symm)
    (by intro i hi; unfold mask_g15_7_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_28_36.symm)
    (by decide +kernel)

private theorem hst_g15_7_29_5 : statsWU 255 73 36 = (308617, 44816250, 14638569, 7783191388) := groupStats_255_73_36
private theorem hst_g15_7_29_36 : statsWU 276 85 40 = (442267, 70132796, 24353180, 13217749986) := groupStats_276_85_40
private def ivs_g15_7_29 : List AQInterval := [⟨36, 276, 2, 3759896, 5577329, 0, 0, 0⟩, ⟨5, 218, 1, 5577330, 6950000, 86715484748, 86381774396, 0⟩]
private def mask_g15_7_29 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g15_7_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (308617, 44816250, 14638569, 7783191388)
  | 36 => (442267, 70132796, 24353180, 13217749986)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_29 : checkProfileCanon true 29 15 7 ivs_g15_7_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_29) (mask := mask_g15_7_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_7_5.symm | inr hi => subst hi; exact hpT_g15_7_36.symm)
    (by intro i hi; unfold mask_g15_7_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_7_29_5.symm | inr hi => subst hi; exact hst_g15_7_29_36.symm)
    (by decide +kernel)

private theorem hst_g15_7_30_36 : statsWU 275 85 40 = (440381, 69612260, 24246785, 13074082050) := groupStats_275_85_40
private theorem hst_g15_7_30_55 : statsWU 180 56 24 = (126225, 13068550, 4533500, 1608235750) := groupStats_180_56_24
private def ivs_g15_7_30 : List AQInterval := [⟨36, 271, 2, 3890967, 5170625, 0, 0, 0⟩, ⟨55, 179, 1, 5170626, 6950000, 0, 0, 0⟩]
private def mask_g15_7_30 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g15_7_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (440381, 69612260, 24246785, 13074082050)
  | 55 => (126225, 13068550, 4533500, 1608235750)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_30 : checkProfileCanon true 30 15 7 ivs_g15_7_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_30) (mask := mask_g15_7_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_7_36.symm | inr hi => subst hi; exact hpT_g15_7_55.symm)
    (by intro i hi; unfold mask_g15_7_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_7_30_36.symm | inr hi => subst hi; exact hst_g15_7_30_55.symm)
    (by decide +kernel)

private theorem hst_g15_7_31_39 : statsWU 186 48 21 = (100408, 10510346, 3110415, 1327774294) := groupStats_186_48_21
private def ivs_g15_7_31 : List AQInterval := [⟨39, 181, 1, 4022038, 6950000, 9449467255, 9320142207, 0⟩]
private def mask_g15_7_31 (i : Nat) : Bool := (i == 39)
private def pSt_g15_7_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (100408, 10510346, 3110415, 1327774294)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_31 : checkProfileCanon true 31 15 7 ivs_g15_7_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_31) (mask := mask_g15_7_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_39.symm)
    (by intro i hi; unfold mask_g15_7_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_31_39.symm)
    (by decide +kernel)

private theorem hst_g15_7_32_39 : statsWU 185 48 21 = (99792, 10395770, 3090934, 1306463158) := groupStats_185_48_21
private def ivs_g15_7_32 : List AQInterval := [⟨39, 181, 1, 4153109, 6950000, 7738024287, 7579623838, 0⟩]
private def mask_g15_7_32 (i : Nat) : Bool := (i == 39)
private def pSt_g15_7_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (99792, 10395770, 3090934, 1306463158)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_32 : checkProfileCanon true 32 15 7 ivs_g15_7_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_32) (mask := mask_g15_7_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_39.symm)
    (by intro i hi; unfold mask_g15_7_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_32_39.symm)
    (by decide +kernel)

private theorem hst_g15_7_33_39 : statsWU 184 48 21 = (99176, 10281810, 3071453, 1285380558) := groupStats_184_48_21
private def ivs_g15_7_33 : List AQInterval := [⟨39, 182, 1, 4284180, 6950000, 4648504196, 4533846972, 0⟩]
private def mask_g15_7_33 (i : Nat) : Bool := (i == 39)
private def pSt_g15_7_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (99176, 10281810, 3071453, 1285380558)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_33 : checkProfileCanon true 33 15 7 ivs_g15_7_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_33) (mask := mask_g15_7_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_39.symm)
    (by intro i hi; unfold mask_g15_7_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_33_39.symm)
    (by decide +kernel)

private theorem hst_g15_7_34_39 : statsWU 183 48 21 = (98560, 10168466, 3051972, 1264525262) := groupStats_183_48_21
private def ivs_g15_7_34 : List AQInterval := [⟨39, 182, 1, 4415251, 6950000, 4731901890, 4576881971, 0⟩]
private def mask_g15_7_34 (i : Nat) : Bool := (i == 39)
private def pSt_g15_7_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (98560, 10168466, 3051972, 1264525262)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_34 : checkProfileCanon true 34 15 7 ivs_g15_7_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_34) (mask := mask_g15_7_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_39.symm)
    (by intro i hi; unfold mask_g15_7_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_34_39.symm)
    (by decide +kernel)

private theorem hst_g15_7_35_39 : statsWU 182 48 21 = (97944, 10055738, 3032491, 1243896038) := groupStats_182_48_21
private def ivs_g15_7_35 : List AQInterval := [⟨39, 183, 1, 4546322, 6950000, 2654583351, 2526118742, 0⟩]
private def mask_g15_7_35 (i : Nat) : Bool := (i == 39)
private def pSt_g15_7_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (97944, 10055738, 3032491, 1243896038)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_35 : checkProfileCanon true 35 15 7 ivs_g15_7_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_35) (mask := mask_g15_7_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_39.symm)
    (by intro i hi; unfold mask_g15_7_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_35_39.symm)
    (by decide +kernel)

private theorem hst_g15_7_36_15 : statsWU 187 50 22 = (108721, 11486407, 3508006, 1460434519) := groupStats_187_50_22
private theorem hst_g15_7_36_39 : statsWU 181 48 21 = (97328, 9943626, 3013010, 1223491654) := groupStats_181_48_21
private def ivs_g15_7_36 : List AQInterval := [⟨39, 185, 1, 4677393, 4976241, 0, 0, 0⟩, ⟨15, 187, 1, 4976242, 6950000, 425170781, 336077180, 0⟩]
private def mask_g15_7_36 (i : Nat) : Bool := (i == 15) || ((i == 39))
private def pSt_g15_7_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (108721, 11486407, 3508006, 1460434519)
  | 39 => (97328, 9943626, 3013010, 1223491654)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_36 : checkProfileCanon true 36 15 7 ivs_g15_7_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_36) (mask := mask_g15_7_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_7_15.symm | inr hi => subst hi; exact hpT_g15_7_39.symm)
    (by intro i hi; unfold mask_g15_7_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_7_36_15.symm | inr hi => subst hi; exact hst_g15_7_36_39.symm)
    (by decide +kernel)

private theorem hst_g15_7_37_5 : statsWU 247 73 36 = (297369, 41987378, 14093041, 7071671028) := groupStats_247_73_36
private theorem hst_g15_7_37_42 : statsWU 318 88 40 = (552475, 99656445, 31518340, 21551617815) := groupStats_318_88_40
private def ivs_g15_7_37 : List AQInterval := [⟨42, 315, 2, 4808464, 6229087, 0, 0, 0⟩, ⟨5, 222, 1, 6229088, 6950000, 74348503994, 73899730446, 0⟩]
private def mask_g15_7_37 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g15_7_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (297369, 41987378, 14093041, 7071671028)
  | 42 => (552475, 99656445, 31518340, 21551617815)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_37 : checkProfileCanon true 37 15 7 ivs_g15_7_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_37) (mask := mask_g15_7_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_7_5.symm | inr hi => subst hi; exact hpT_g15_7_42.symm)
    (by intro i hi; unfold mask_g15_7_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_7_37_5.symm | inr hi => subst hi; exact hst_g15_7_37_42.symm)
    (by decide +kernel)

private theorem hst_g15_7_38_44 : statsWU 317 97 44 = (654885, 119180160, 41078235, 25787206170) := groupStats_317_97_44
private def ivs_g15_7_38 : List AQInterval := [⟨44, 307, 2, 4939535, 6950000, 17009884838, 15900354280, 0⟩]
private def mask_g15_7_38 (i : Nat) : Bool := (i == 44)
private def pSt_g15_7_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 44 => (654885, 119180160, 41078235, 25787206170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_38 : checkProfileCanon true 38 15 7 ivs_g15_7_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_38) (mask := mask_g15_7_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_44.symm)
    (by intro i hi; unfold mask_g15_7_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_38_44.symm)
    (by decide +kernel)

private theorem hst_g15_7_39_44 : statsWU 316 97 44 = (652455, 118409850, 40922100, 25543017900) := groupStats_316_97_44
private def ivs_g15_7_39 : List AQInterval := [⟨44, 308, 2, 5070606, 6950000, 3789651756, 2893193585, 0⟩]
private def mask_g15_7_39 (i : Nat) : Bool := (i == 44)
private def pSt_g15_7_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 44 => (652455, 118409850, 40922100, 25543017900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_39 : checkProfileCanon true 39 15 7 ivs_g15_7_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_39) (mask := mask_g15_7_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_44.symm)
    (by intro i hi; unfold mask_g15_7_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_39_44.symm)
    (by decide +kernel)

private theorem hst_g15_7_40_49 : statsWU 280 103 47 = (627912, 103443600, 41599464, 19942089768) := groupStats_280_103_47
private def ivs_g15_7_40 : List AQInterval := [⟨49, 297, 2, 5201677, 6950000, 19465794033, 18535601988, 0⟩]
private def mask_g15_7_40 (i : Nat) : Bool := (i == 49)
private def pSt_g15_7_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (627912, 103443600, 41599464, 19942089768)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_40 : checkProfileCanon true 40 15 7 ivs_g15_7_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_40) (mask := mask_g15_7_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_49.symm)
    (by intro i hi; unfold mask_g15_7_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_40_49.symm)
    (by decide +kernel)

private theorem hst_g15_7_41_61 : statsWU 295 107 48 = (712950, 123496660, 49030870, 25063215310) := groupStats_295_107_48
private def ivs_g15_7_41 : List AQInterval := [⟨61, 307, 2, 5332748, 6950000, 47776000468, 46465857482, 0⟩]
private def mask_g15_7_41 (i : Nat) : Bool := (i == 61)
private def pSt_g15_7_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (712950, 123496660, 49030870, 25063215310)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_41 : checkProfileCanon true 41 15 7 ivs_g15_7_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_41) (mask := mask_g15_7_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_61.symm)
    (by intro i hi; unfold mask_g15_7_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_41_61.symm)
    (by decide +kernel)

private theorem hst_g15_7_42_61 : statsWU 294 107 48 = (710010, 122629360, 48822620, 24807361810) := groupStats_294_107_48
private def ivs_g15_7_42 : List AQInterval := [⟨61, 306, 2, 5463819, 6950000, 34619714368, 32926707777, 0⟩]
private def mask_g15_7_42 (i : Nat) : Bool := (i == 61)
private def pSt_g15_7_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (710010, 122629360, 48822620, 24807361810)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_42 : checkProfileCanon true 42 15 7 ivs_g15_7_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_42) (mask := mask_g15_7_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_61.symm)
    (by intro i hi; unfold mask_g15_7_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_42_61.symm)
    (by decide +kernel)

private theorem hst_g15_7_43_61 : statsWU 293 107 48 = (707070, 121765000, 48614370, 24553239970) := groupStats_293_107_48
private def ivs_g15_7_43 : List AQInterval := [⟨61, 306, 2, 5594890, 6950000, 15209883968, 14226380914, 0⟩]
private def mask_g15_7_43 (i : Nat) : Bool := (i == 61)
private def pSt_g15_7_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (707070, 121765000, 48614370, 24553239970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_43 : checkProfileCanon true 43 15 7 ivs_g15_7_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_43) (mask := mask_g15_7_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_61.symm)
    (by intro i hi; unfold mask_g15_7_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_43_61.symm)
    (by decide +kernel)

private theorem hst_g15_7_44_61 : statsWU 292 107 48 = (704130, 120903580, 48406120, 24300843910) := groupStats_292_107_48
private def ivs_g15_7_44 : List AQInterval := [⟨61, 307, 2, 5725961, 6950000, 0, 0, 0⟩]
private def mask_g15_7_44 (i : Nat) : Bool := (i == 61)
private def pSt_g15_7_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (704130, 120903580, 48406120, 24300843910)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_44 : checkProfileCanon true 44 15 7 ivs_g15_7_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_44) (mask := mask_g15_7_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_61.symm)
    (by intro i hi; unfold mask_g15_7_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_44_61.symm)
    (by decide +kernel)

private theorem hst_g15_7_45_61 : statsWU 291 107 48 = (701190, 120045100, 48197870, 24050167750) := groupStats_291_107_48
private def ivs_g15_7_45 : List AQInterval := [⟨61, 308, 2, 5857032, 6950000, 0, 0, 0⟩]
private def mask_g15_7_45 (i : Nat) : Bool := (i == 61)
private def pSt_g15_7_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (701190, 120045100, 48197870, 24050167750)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_45 : checkProfileCanon true 45 15 7 ivs_g15_7_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_45) (mask := mask_g15_7_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_61.symm)
    (by intro i hi; unfold mask_g15_7_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_45_61.symm)
    (by decide +kernel)

private theorem hst_g15_7_46_61 : statsWU 290 107 48 = (698250, 119189560, 47989620, 23801205610) := groupStats_290_107_48
private def ivs_g15_7_46 : List AQInterval := [⟨61, 313, 2, 5988103, 6950000, 0, 0, 0⟩]
private def mask_g15_7_46 (i : Nat) : Bool := (i == 61)
private def pSt_g15_7_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (698250, 119189560, 47989620, 23801205610)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_46 : checkProfileCanon true 46 15 7 ivs_g15_7_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_46) (mask := mask_g15_7_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_61.symm)
    (by intro i hi; unfold mask_g15_7_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_46_61.symm)
    (by decide +kernel)

private theorem hst_g15_7_47_14 : statsWU 227 64 29 = (211680, 27313830, 8764640, 4221347130) := groupStats_227_64_29
private theorem hst_g15_7_47_61 : statsWU 289 107 48 = (695310, 118336960, 47781370, 23553951610) := groupStats_289_107_48
private def ivs_g15_7_47 : List AQInterval := [⟨61, 320, 2, 6119174, 6784561, 0, 0, 0⟩, ⟨14, 226, 1, 6784562, 6950000, 26308143539, 26012352075, 0⟩]
private def mask_g15_7_47 (i : Nat) : Bool := (i == 14) || ((i == 61))
private def pSt_g15_7_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (211680, 27313830, 8764640, 4221347130)
  | 61 => (695310, 118336960, 47781370, 23553951610)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_47 : checkProfileCanon true 47 15 7 ivs_g15_7_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_47) (mask := mask_g15_7_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_7_14.symm | inr hi => subst hi; exact hpT_g15_7_61.symm)
    (by intro i hi; unfold mask_g15_7_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_7_47_14.symm | inr hi => subst hi; exact hst_g15_7_47_61.symm)
    (by decide +kernel)

private theorem hst_g15_7_48_86 : statsWU 169 60 27 = (133280, 13184486, 5132372, 1532649314) := groupStats_169_60_27
private def ivs_g15_7_48 : List AQInterval := [⟨86, 196, 1, 6250245, 6950000, 2188092719, 1635746385, 0⟩]
private def mask_g15_7_48 (i : Nat) : Bool := (i == 86)
private def pSt_g15_7_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 86 => (133280, 13184486, 5132372, 1532649314)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_48 : checkProfileCanon true 48 15 7 ivs_g15_7_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_48) (mask := mask_g15_7_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_86.symm)
    (by intro i hi; unfold mask_g15_7_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_48_86.symm)
    (by decide +kernel)

private theorem hst_g15_7_49_13 : statsWU 168 65 29 = (151515, 15084530, 6297940, 1751267720) := groupStats_168_65_29
private theorem hst_g15_7_49_86 : statsWU 168 60 27 = (132328, 13023598, 5094614, 1505459242) := groupStats_168_60_27
private def ivs_g15_7_49 : List AQInterval := [⟨86, 196, 1, 6381316, 6687816, 0, 0, 0⟩, ⟨13, 194, 1, 6687817, 6950000, 0, 0, 0⟩]
private def mask_g15_7_49 (i : Nat) : Bool := (i == 13) || ((i == 86))
private def pSt_g15_7_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (151515, 15084530, 6297940, 1751267720)
  | 86 => (132328, 13023598, 5094614, 1505459242)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_49 : checkProfileCanon true 49 15 7 ivs_g15_7_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_49) (mask := mask_g15_7_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g15_7_13.symm | inr hi => subst hi; exact hpT_g15_7_86.symm)
    (by intro i hi; unfold mask_g15_7_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g15_7_49_13.symm | inr hi => subst hi; exact hst_g15_7_49_86.symm)
    (by decide +kernel)

private theorem hst_g15_7_50_85 : statsWU 189 60 27 = (152320, 16602166, 5887532, 2146755954) := groupStats_189_60_27
private def ivs_g15_7_50 : List AQInterval := [⟨85, 210, 1, 6512387, 6950000, 8095599808, 7879019158, 0⟩]
private def mask_g15_7_50 (i : Nat) : Bool := (i == 85)
private def pSt_g15_7_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (152320, 16602166, 5887532, 2146755954)
  | _ => (0, 0, 0, 0)
private theorem hpr_g15_7_50 : checkProfileCanon true 50 15 7 ivs_g15_7_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g15_7) (ySt := yStLit) (pSt := pSt_g15_7_50) (mask := mask_g15_7_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g15_7_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g15_7_85.symm)
    (by intro i hi; unfold mask_g15_7_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g15_7_50_85.symm)
    (by decide +kernel)

theorem groupHi_15_7_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 15 7 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g15_7_8, hpr_g15_7_8⟩
  | 9 => exact ⟨ivs_g15_7_9, hpr_g15_7_9⟩
  | 10 => exact ⟨ivs_g15_7_10, hpr_g15_7_10⟩
  | 11 => exact ⟨ivs_g15_7_11, hpr_g15_7_11⟩
  | 12 => exact ⟨ivs_g15_7_12, hpr_g15_7_12⟩
  | 13 => exact ⟨ivs_g15_7_13, hpr_g15_7_13⟩
  | 14 => exact ⟨ivs_g15_7_14, hpr_g15_7_14⟩
  | 15 => exact ⟨ivs_g15_7_15, hpr_g15_7_15⟩
  | 16 => exact ⟨ivs_g15_7_16, hpr_g15_7_16⟩
  | 17 => exact ⟨ivs_g15_7_17, hpr_g15_7_17⟩
  | 18 => exact ⟨ivs_g15_7_18, hpr_g15_7_18⟩
  | 19 => exact ⟨ivs_g15_7_19, hpr_g15_7_19⟩
  | 20 => exact ⟨ivs_g15_7_20, hpr_g15_7_20⟩
  | 21 => exact ⟨ivs_g15_7_21, hpr_g15_7_21⟩
  | 22 => exact ⟨ivs_g15_7_22, hpr_g15_7_22⟩
  | 23 => exact ⟨ivs_g15_7_23, hpr_g15_7_23⟩
  | 24 => exact ⟨ivs_g15_7_24, hpr_g15_7_24⟩
  | 25 => exact ⟨ivs_g15_7_25, hpr_g15_7_25⟩
  | 26 => exact ⟨ivs_g15_7_26, hpr_g15_7_26⟩
  | 27 => exact ⟨ivs_g15_7_27, hpr_g15_7_27⟩
  | 28 => exact ⟨ivs_g15_7_28, hpr_g15_7_28⟩
  | 29 => exact ⟨ivs_g15_7_29, hpr_g15_7_29⟩
  | 30 => exact ⟨ivs_g15_7_30, hpr_g15_7_30⟩
  | 31 => exact ⟨ivs_g15_7_31, hpr_g15_7_31⟩
  | 32 => exact ⟨ivs_g15_7_32, hpr_g15_7_32⟩
  | 33 => exact ⟨ivs_g15_7_33, hpr_g15_7_33⟩
  | 34 => exact ⟨ivs_g15_7_34, hpr_g15_7_34⟩
  | 35 => exact ⟨ivs_g15_7_35, hpr_g15_7_35⟩
  | 36 => exact ⟨ivs_g15_7_36, hpr_g15_7_36⟩
  | 37 => exact ⟨ivs_g15_7_37, hpr_g15_7_37⟩
  | 38 => exact ⟨ivs_g15_7_38, hpr_g15_7_38⟩
  | 39 => exact ⟨ivs_g15_7_39, hpr_g15_7_39⟩
  | 40 => exact ⟨ivs_g15_7_40, hpr_g15_7_40⟩
  | 41 => exact ⟨ivs_g15_7_41, hpr_g15_7_41⟩
  | 42 => exact ⟨ivs_g15_7_42, hpr_g15_7_42⟩
  | 43 => exact ⟨ivs_g15_7_43, hpr_g15_7_43⟩
  | 44 => exact ⟨ivs_g15_7_44, hpr_g15_7_44⟩
  | 45 => exact ⟨ivs_g15_7_45, hpr_g15_7_45⟩
  | 46 => exact ⟨ivs_g15_7_46, hpr_g15_7_46⟩
  | 47 => exact ⟨ivs_g15_7_47, hpr_g15_7_47⟩
  | 48 => exact ⟨ivs_g15_7_48, hpr_g15_7_48⟩
  | 49 => exact ⟨ivs_g15_7_49, hpr_g15_7_49⟩
  | 50 => exact ⟨ivs_g15_7_50, hpr_g15_7_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
