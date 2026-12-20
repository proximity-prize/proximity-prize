import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup45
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

private abbrev pB_g10_3_0 := baseRank_61_29
private abbrev pT_g10_3_0 := tailRank_61_29
private theorem hpT_g10_3_0 : buildWUTables 61 29 = (pB_g10_3_0, pT_g10_3_0) := rank_eq_61_29
private abbrev pB_g10_3_5 := baseRank_78_40
private abbrev pT_g10_3_5 := tailRank_78_40
private theorem hpT_g10_3_5 : buildWUTables 78 40 = (pB_g10_3_5, pT_g10_3_5) := rank_eq_78_40
private abbrev pB_g10_3_14 := baseRank_69_33
private abbrev pT_g10_3_14 := tailRank_69_33
private theorem hpT_g10_3_14 : buildWUTables 69 33 = (pB_g10_3_14, pT_g10_3_14) := rank_eq_69_33
private abbrev pB_g10_3_19 := baseRank_74_35
private abbrev pT_g10_3_19 := tailRank_74_35
private theorem hpT_g10_3_19 : buildWUTables 74 35 = (pB_g10_3_19, pT_g10_3_19) := rank_eq_74_35
private abbrev pB_g10_3_25 := baseRank_78_37
private abbrev pT_g10_3_25 := tailRank_78_37
private theorem hpT_g10_3_25 : buildWUTables 78 37 = (pB_g10_3_25, pT_g10_3_25) := rank_eq_78_37
private abbrev pB_g10_3_36 := baseRank_90_44
private abbrev pT_g10_3_36 := tailRank_90_44
private theorem hpT_g10_3_36 : buildWUTables 90 44 = (pB_g10_3_36, pT_g10_3_36) := rank_eq_90_44
private abbrev pB_g10_3_40 := baseRank_64_31
private abbrev pT_g10_3_40 := tailRank_64_31
private theorem hpT_g10_3_40 : buildWUTables 64 31 = (pB_g10_3_40, pT_g10_3_40) := rank_eq_64_31
private abbrev pB_g10_3_42 := baseRank_93_44
private abbrev pT_g10_3_42 := tailRank_93_44
private theorem hpT_g10_3_42 : buildWUTables 93 44 = (pB_g10_3_42, pT_g10_3_42) := rank_eq_93_44
private abbrev pB_g10_3_49 := baseRank_108_51
private abbrev pT_g10_3_49 := tailRank_108_51
private theorem hpT_g10_3_49 : buildWUTables 108 51 = (pB_g10_3_49, pT_g10_3_49) := rank_eq_108_51
private abbrev pB_g10_3_51 := baseRank_83_40
private abbrev pT_g10_3_51 := tailRank_83_40
private theorem hpT_g10_3_51 : buildWUTables 83 40 = (pB_g10_3_51, pT_g10_3_51) := rank_eq_83_40
private abbrev pB_g10_3_58 := baseRank_81_39
private abbrev pT_g10_3_58 := tailRank_81_39
private theorem hpT_g10_3_58 : buildWUTables 81 39 = (pB_g10_3_58, pT_g10_3_58) := rank_eq_81_39
private abbrev pB_g10_3_61 := baseRank_112_52
private abbrev pT_g10_3_61 := tailRank_112_52
private theorem hpT_g10_3_61 : buildWUTables 112 52 = (pB_g10_3_61, pT_g10_3_61) := rank_eq_112_52
private abbrev pB_g10_3_78 := baseRank_72_34
private abbrev pT_g10_3_78 := tailRank_72_34
private theorem hpT_g10_3_78 : buildWUTables 72 34 = (pB_g10_3_78, pT_g10_3_78) := rank_eq_72_34
private def pTbl_g10_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g10_3_0, pT_g10_3_0)
  | 5 => (pB_g10_3_5, pT_g10_3_5)
  | 14 => (pB_g10_3_14, pT_g10_3_14)
  | 19 => (pB_g10_3_19, pT_g10_3_19)
  | 25 => (pB_g10_3_25, pT_g10_3_25)
  | 36 => (pB_g10_3_36, pT_g10_3_36)
  | 40 => (pB_g10_3_40, pT_g10_3_40)
  | 42 => (pB_g10_3_42, pT_g10_3_42)
  | 49 => (pB_g10_3_49, pT_g10_3_49)
  | 51 => (pB_g10_3_51, pT_g10_3_51)
  | 58 => (pB_g10_3_58, pT_g10_3_58)
  | 61 => (pB_g10_3_61, pT_g10_3_61)
  | 78 => (pB_g10_3_78, pT_g10_3_78)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_3_7_14 : statsWU 267 69 33 = (293743, 44149510, 13188141, 8001085054) := groupStats_267_69_33
private def ivs_g10_3_7 : List AQInterval := [⟨14, 226, 3, 893484, 3355748, 26771845884, 26089046098, 0⟩, ⟨14, 225, 2, 3355749, 6950000, 0, 0, 0⟩]
private def mask_g10_3_7 (i : Nat) : Bool := (i == 14)
private def pSt_g10_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (293743, 44149510, 13188141, 8001085054)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_7 : checkProfileCanon true 7 10 3 ivs_g10_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_7) (mask := mask_g10_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_14.symm)
    (by intro i hi; unfold mask_g10_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_7_14.symm)
    (by decide +kernel)

private theorem hst_g10_3_8_14 : statsWU 266 69 33 = (292485, 43813624, 13130528, 7911403492) := groupStats_266_69_33
private def ivs_g10_3_8 : List AQInterval := [⟨14, 229, 3, 1024555, 3483287, 18559264328, 17843956351, 0⟩, ⟨14, 226, 2, 3483288, 6950000, 0, 0, 0⟩]
private def mask_g10_3_8 (i : Nat) : Bool := (i == 14)
private def pSt_g10_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (292485, 43813624, 13130528, 7911403492)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_8 : checkProfileCanon true 8 10 3 ivs_g10_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_8) (mask := mask_g10_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_14.symm)
    (by intro i hi; unfold mask_g10_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_8_14.symm)
    (by decide +kernel)

private theorem hst_g10_3_9_14 : statsWU 265 69 33 = (291227, 43478996, 13072915, 7822392444) := groupStats_265_69_33
private def ivs_g10_3_9 : List AQInterval := [⟨14, 231, 3, 1155626, 3596831, 7315647991, 6687065813, 0⟩, ⟨14, 227, 2, 3596832, 6950000, 0, 0, 0⟩]
private def mask_g10_3_9 (i : Nat) : Bool := (i == 14)
private def pSt_g10_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (291227, 43478996, 13072915, 7822392444)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_9 : checkProfileCanon true 9 10 3 ivs_g10_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_9) (mask := mask_g10_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_14.symm)
    (by intro i hi; unfold mask_g10_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_9_14.symm)
    (by decide +kernel)

private theorem hst_g10_3_10_14 : statsWU 264 69 33 = (289969, 43145626, 13015302, 7734049394) := groupStats_264_69_33
private def ivs_g10_3_10 : List AQInterval := [⟨14, 234, 3, 1286697, 3692553, 1139603668, 582936677, 0⟩, ⟨14, 228, 2, 3692554, 6950000, 0, 0, 0⟩]
private def mask_g10_3_10 (i : Nat) : Bool := (i == 14)
private def pSt_g10_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (289969, 43145626, 13015302, 7734049394)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_10 : checkProfileCanon true 10 10 3 ivs_g10_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_10) (mask := mask_g10_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_14.symm)
    (by intro i hi; unfold mask_g10_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_10_14.symm)
    (by decide +kernel)

private theorem hst_g10_3_11_14 : statsWU 263 69 33 = (288711, 42813514, 12957689, 7646371826) := groupStats_263_69_33
private def ivs_g10_3_11 : List AQInterval := [⟨14, 237, 3, 1417768, 3695210, 0, 0, 0⟩, ⟨14, 229, 2, 3695211, 6950000, 0, 0, 0⟩]
private def mask_g10_3_11 (i : Nat) : Bool := (i == 14)
private def pSt_g10_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (288711, 42813514, 12957689, 7646371826)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_11 : checkProfileCanon true 11 10 3 ivs_g10_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_11) (mask := mask_g10_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_14.symm)
    (by intro i hi; unfold mask_g10_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_11_14.symm)
    (by decide +kernel)

private theorem hst_g10_3_12_14 : statsWU 262 69 33 = (287453, 42482660, 12900076, 7559357224) := groupStats_262_69_33
private def ivs_g10_3_12 : List AQInterval := [⟨14, 238, 3, 1548839, 3535514, 0, 0, 0⟩, ⟨14, 230, 2, 3535515, 6950000, 0, 0, 0⟩]
private def mask_g10_3_12 (i : Nat) : Bool := (i == 14)
private def pSt_g10_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (287453, 42482660, 12900076, 7559357224)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_12 : checkProfileCanon true 12 10 3 ivs_g10_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_12) (mask := mask_g10_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_14.symm)
    (by intro i hi; unfold mask_g10_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_12_14.symm)
    (by decide +kernel)

private theorem hst_g10_3_13_14 : statsWU 261 69 33 = (286195, 42153064, 12842463, 7473003072) := groupStats_261_69_33
private def ivs_g10_3_13 : List AQInterval := [⟨14, 231, 3, 1679910, 2840695, 0, 0, 0⟩, ⟨14, 227, 2, 2840696, 6225960, 58518555937, 58017471266, 0⟩, ⟨14, 247, 2, 6225961, 6950000, 0, 0, 0⟩]
private def mask_g10_3_13 (i : Nat) : Bool := (i == 14)
private def pSt_g10_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (286195, 42153064, 12842463, 7473003072)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_13 : checkProfileCanon true 13 10 3 ivs_g10_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_13) (mask := mask_g10_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_14.symm)
    (by intro i hi; unfold mask_g10_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_13_14.symm)
    (by decide +kernel)

private theorem hst_g10_3_14_5 : statsWU 270 78 40 = (371200, 57137200, 18815680, 10509145200) := groupStats_270_78_40
private def ivs_g10_3_14 : List AQInterval := [⟨5, 247, 3, 1810981, 3401796, 29908666105, 29059490969, 0⟩, ⟨5, 244, 2, 3401797, 6205727, 73625038115, 73111597039, 0⟩, ⟨5, 255, 2, 6205728, 6950000, 0, 0, 0⟩]
private def mask_g10_3_14 (i : Nat) : Bool := (i == 5)
private def pSt_g10_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371200, 57137200, 18815680, 10509145200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_14 : checkProfileCanon true 14 10 3 ivs_g10_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_14) (mask := mask_g10_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_5.symm)
    (by intro i hi; unfold mask_g10_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_14_5.symm)
    (by decide +kernel)

private theorem hst_g10_3_15_5 : statsWU 269 78 40 = (369600, 56705200, 18732740, 10392505200) := groupStats_269_78_40
private def ivs_g10_3_15 : List AQInterval := [⟨5, 250, 3, 1942052, 3544019, 17572833593, 16742084089, 0⟩, ⟨5, 246, 2, 3544020, 6361194, 65128910319, 64618268577, 0⟩, ⟨5, 257, 2, 6361195, 6950000, 0, 0, 0⟩]
private def mask_g10_3_15 (i : Nat) : Bool := (i == 5)
private def pSt_g10_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369600, 56705200, 18732740, 10392505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_15 : checkProfileCanon true 15 10 3 ivs_g10_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_15) (mask := mask_g10_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_5.symm)
    (by intro i hi; unfold mask_g10_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_15_5.symm)
    (by decide +kernel)

private theorem hst_g10_3_16_5 : statsWU 268 78 40 = (368000, 56274800, 18649800, 10276727600) := groupStats_268_78_40
private def ivs_g10_3_16 : List AQInterval := [⟨5, 252, 3, 2073123, 3666630, 2403317653, 1681255975, 0⟩, ⟨5, 247, 2, 3666631, 6480468, 50173829490, 49671293916, 0⟩, ⟨5, 258, 2, 6480469, 6950000, 0, 0, 0⟩]
private def mask_g10_3_16 (i : Nat) : Bool := (i == 5)
private def pSt_g10_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (368000, 56274800, 18649800, 10276727600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_16 : checkProfileCanon true 16 10 3 ivs_g10_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_16) (mask := mask_g10_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_5.symm)
    (by intro i hi; unfold mask_g10_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_16_5.symm)
    (by decide +kernel)

private theorem hst_g10_3_17_51 : statsWU 283 83 40 = (437470, 70707780, 23577050, 13637937830) := groupStats_283_83_40
private def ivs_g10_3_17 : List AQInterval := [⟨51, 262, 3, 2204194, 3530526, 66234714322, 64203749189, 0⟩, ⟨51, 252, 2, 3530527, 5749446, 125106838920, 124366768828, 0⟩, ⟨51, 261, 2, 5749447, 6950000, 0, 0, 0⟩]
private def mask_g10_3_17 (i : Nat) : Bool := (i == 51)
private def pSt_g10_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (437470, 70707780, 23577050, 13637937830)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_17 : checkProfileCanon true 17 10 3 ivs_g10_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_17) (mask := mask_g10_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_17_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_18_51 : statsWU 282 83 40 = (435666, 70197248, 23477584, 13493457274) := groupStats_282_83_40
private def ivs_g10_3_18 : List AQInterval := [⟨51, 265, 3, 2335265, 3769305, 41668425422, 40244838992, 0⟩, ⟨51, 257, 2, 3769306, 6210620, 107786307493, 107007922775, 0⟩, ⟨51, 266, 2, 6210621, 6950000, 0, 0, 0⟩]
private def mask_g10_3_18 (i : Nat) : Bool := (i == 51)
private def pSt_g10_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (435666, 70197248, 23477584, 13493457274)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_18 : checkProfileCanon true 18 10 3 ivs_g10_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_18) (mask := mask_g10_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_18_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_19_51 : statsWU 281 83 40 = (433862, 69688520, 23378118, 13349995978) := groupStats_281_83_40
private def ivs_g10_3_19 : List AQInterval := [⟨51, 268, 3, 2466336, 3935352, 25497606220, 24203820429, 0⟩, ⟨51, 259, 2, 3935353, 6451034, 83796081613, 83125954370, 0⟩, ⟨51, 269, 2, 6451035, 6950000, 0, 0, 0⟩]
private def mask_g10_3_19 (i : Nat) : Bool := (i == 51)
private def pSt_g10_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (433862, 69688520, 23378118, 13349995978)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_19 : checkProfileCanon true 19 10 3 ivs_g10_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_19) (mask := mask_g10_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_19_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_20_51 : statsWU 280 83 40 = (432058, 69181596, 23278652, 13207550334) := groupStats_280_83_40
private def ivs_g10_3_20 : List AQInterval := [⟨51, 271, 3, 2597407, 4066755, 13160207887, 12126889177, 0⟩, ⟨51, 261, 2, 4066756, 6614808, 74582737866, 73920376811, 0⟩, ⟨51, 270, 2, 6614809, 6950000, 0, 0, 0⟩]
private def mask_g10_3_20 (i : Nat) : Bool := (i == 51)
private def pSt_g10_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (432058, 69181596, 23278652, 13207550334)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_20 : checkProfileCanon true 20 10 3 ivs_g10_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_20) (mask := mask_g10_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_20_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_21_51 : statsWU 279 83 40 = (430254, 68676476, 23179186, 13066116734) := groupStats_279_83_40
private def ivs_g10_3_21 : List AQInterval := [⟨51, 274, 3, 2728478, 4176756, 2418636513, 1569448383, 0⟩, ⟨51, 263, 2, 4176757, 6734370, 73818550115, 73086203162, 0⟩, ⟨51, 272, 2, 6734371, 6950000, 0, 0, 0⟩]
private def mask_g10_3_21 (i : Nat) : Bool := (i == 51)
private def pSt_g10_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (430254, 68676476, 23179186, 13066116734)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_21 : checkProfileCanon true 21 10 3 ivs_g10_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_21) (mask := mask_g10_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_21_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_22_51 : statsWU 278 83 40 = (428450, 68173160, 23079720, 12925691570) := groupStats_278_83_40
private def ivs_g10_3_22 : List AQInterval := [⟨51, 277, 3, 2859549, 4131695, 0, 0, 0⟩, ⟨51, 261, 2, 4131696, 6522132, 76962370524, 76251296581, 0⟩, ⟨51, 269, 2, 6522133, 6950000, 0, 0, 0⟩]
private def mask_g10_3_22 (i : Nat) : Bool := (i == 51)
private def pSt_g10_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (428450, 68173160, 23079720, 12925691570)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_22 : checkProfileCanon true 22 10 3 ivs_g10_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_22) (mask := mask_g10_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_22_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_23_36 : statsWU 282 90 44 = (503370, 81928050, 29367060, 15799052820) := groupStats_282_90_44
private def ivs_g10_3_23 : List AQInterval := [⟨36, 280, 3, 2990620, 4313675, 37297326602, 36045837381, 0⟩, ⟨36, 266, 2, 4313676, 6754273, 99005946913, 98140056330, 0⟩, ⟨36, 276, 2, 6754274, 6950000, 0, 0, 0⟩]
private def mask_g10_3_23 (i : Nat) : Bool := (i == 36)
private def pSt_g10_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (503370, 81928050, 29367060, 15799052820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_23 : checkProfileCanon true 23 10 3 ivs_g10_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_23) (mask := mask_g10_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_36.symm)
    (by intro i hi; unfold mask_g10_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_23_36.symm)
    (by decide +kernel)

private theorem hst_g10_3_24_36 : statsWU 281 90 44 = (501255, 81331620, 29240535, 15630859560) := groupStats_281_90_44
private def ivs_g10_3_24 : List AQInterval := [⟨36, 283, 3, 3121691, 4495672, 16281668603, 15278600471, 0⟩, ⟨36, 266, 2, 4495673, 6950000, 37509814601, 36850143245, 0⟩]
private def mask_g10_3_24 (i : Nat) : Bool := (i == 36)
private def pSt_g10_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (501255, 81331620, 29240535, 15630859560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_24 : checkProfileCanon true 24 10 3 ivs_g10_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_24) (mask := mask_g10_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_36.symm)
    (by intro i hi; unfold mask_g10_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_24_36.symm)
    (by decide +kernel)

private theorem hst_g10_3_25_36 : statsWU 280 90 44 = (499140, 80737305, 29114010, 15463857045) := groupStats_280_90_44
private def ivs_g10_3_25 : List AQInterval := [⟨36, 286, 3, 3252762, 4625101, 0, 0, 0⟩, ⟨36, 266, 2, 4625102, 6950000, 4835813953, 4225233707, 0⟩]
private def mask_g10_3_25 (i : Nat) : Bool := (i == 36)
private def pSt_g10_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (499140, 80737305, 29114010, 15463857045)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_25 : checkProfileCanon true 25 10 3 ivs_g10_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_25) (mask := mask_g10_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_36.symm)
    (by intro i hi; unfold mask_g10_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_25_36.symm)
    (by decide +kernel)

private theorem hst_g10_3_26_36 : statsWU 279 90 44 = (497025, 80145105, 28987485, 15298041045) := groupStats_279_90_44
private def ivs_g10_3_26 : List AQInterval := [⟨36, 285, 3, 3383833, 4389795, 0, 0, 0⟩, ⟨36, 266, 2, 4389796, 6533402, 119486817095, 118407026281, 0⟩, ⟨36, 273, 2, 6533403, 6950000, 0, 0, 0⟩]
private def mask_g10_3_26 (i : Nat) : Bool := (i == 36)
private def pSt_g10_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (497025, 80145105, 28987485, 15298041045)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_26 : checkProfileCanon true 26 10 3 ivs_g10_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_26) (mask := mask_g10_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_36.symm)
    (by intro i hi; unfold mask_g10_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_26_36.symm)
    (by decide +kernel)

private theorem hst_g10_3_27_5 : statsWU 257 78 40 = (350400, 51646000, 17737460, 9059177200) := groupStats_257_78_40
private theorem hst_g10_3_27_36 : statsWU 278 90 44 = (494910, 79555020, 28860960, 15133407330) := groupStats_278_90_44
private theorem hst_g10_3_27_40 : statsWU 228 64 31 = (214336, 27764944, 8908656, 4309220656) := groupStats_228_64_31
private def ivs_g10_3_27 : List AQInterval := [⟨36, 286, 3, 3514904, 3815977, 0, 0, 0⟩, ⟨40, 227, 2, 3815978, 6345013, 387629599, 92494771, 0⟩, ⟨5, 256, 2, 6345014, 6950000, 0, 0, 0⟩]
private def mask_g10_3_27 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 40)))
private def pSt_g10_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350400, 51646000, 17737460, 9059177200)
  | 36 => (494910, 79555020, 28860960, 15133407330)
  | 40 => (214336, 27764944, 8908656, 4309220656)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_27 : checkProfileCanon true 27 10 3 ivs_g10_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_27) (mask := mask_g10_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_36.symm | inr hi => subst hi; exact hpT_g10_3_40.symm)
    (by intro i hi; unfold mask_g10_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_27_36.symm | inr hi => subst hi; exact hst_g10_3_27_40.symm)
    (by decide +kernel)

private theorem hst_g10_3_28_5 : statsWU 256 78 40 = (348800, 51234800, 17654520, 8953498800) := groupStats_256_78_40
private theorem hst_g10_3_28_42 : statsWU 327 93 44 = (633375, 117858750, 38264955, 26232750750) := groupStats_327_93_44
private def ivs_g10_3_28 : List AQInterval := [⟨42, 324, 3, 3645975, 5630877, 40142504125, 38129035161, 0⟩, ⟨5, 256, 2, 5630878, 6950000, 0, 0, 0⟩]
private def mask_g10_3_28 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g10_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348800, 51234800, 17654520, 8953498800)
  | 42 => (633375, 117858750, 38264955, 26232750750)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_28 : checkProfileCanon true 28 10 3 ivs_g10_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_28) (mask := mask_g10_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => subst hi; exact hpT_g10_3_42.symm)
    (by intro i hi; unfold mask_g10_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_28_5.symm | inr hi => subst hi; exact hst_g10_3_28_42.symm)
    (by decide +kernel)

private theorem hst_g10_3_29_5 : statsWU 255 78 40 = (347200, 50825200, 17571580, 8848641200) := groupStats_255_78_40
private theorem hst_g10_3_29_42 : statsWU 326 93 44 = (631125, 117123000, 38126010, 25992160500) := groupStats_326_93_44
private def ivs_g10_3_29 : List AQInterval := [⟨42, 326, 3, 3777046, 5760576, 17777174110, 16089714245, 0⟩, ⟨5, 257, 2, 5760577, 6950000, 0, 0, 0⟩]
private def mask_g10_3_29 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g10_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (347200, 50825200, 17571580, 8848641200)
  | 42 => (631125, 117123000, 38126010, 25992160500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_29 : checkProfileCanon true 29 10 3 ivs_g10_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_29) (mask := mask_g10_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => subst hi; exact hpT_g10_3_42.symm)
    (by intro i hi; unfold mask_g10_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_29_5.symm | inr hi => subst hi; exact hst_g10_3_29_42.symm)
    (by decide +kernel)

private theorem hst_g10_3_30_5 : statsWU 254 78 40 = (345600, 50417200, 17488640, 8744601200) := groupStats_254_78_40
private theorem hst_g10_3_30_42 : statsWU 325 93 44 = (628875, 116389500, 37987065, 25753039500) := groupStats_325_93_44
private def ivs_g10_3_30 : List AQInterval := [⟨42, 329, 3, 3908117, 5856441, 6819933740, 5571618732, 0⟩, ⟨5, 258, 2, 5856442, 6950000, 0, 0, 0⟩]
private def mask_g10_3_30 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g10_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (345600, 50417200, 17488640, 8744601200)
  | 42 => (628875, 116389500, 37987065, 25753039500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_30 : checkProfileCanon true 30 10 3 ivs_g10_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_30) (mask := mask_g10_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => subst hi; exact hpT_g10_3_42.symm)
    (by intro i hi; unfold mask_g10_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_30_5.symm | inr hi => subst hi; exact hst_g10_3_30_42.symm)
    (by decide +kernel)

private theorem hst_g10_3_31_5 : statsWU 253 78 40 = (344000, 50010800, 17405700, 8641375600) := groupStats_253_78_40
private theorem hst_g10_3_31_49 : statsWU 289 108 51 = (711776, 121307290, 49533068, 24156898558) := groupStats_289_108_51
private def ivs_g10_3_31 : List AQInterval := [⟨49, 307, 3, 4039188, 6109684, 38875069986, 36476295642, 0⟩, ⟨5, 258, 2, 6109685, 6950000, 0, 0, 0⟩]
private def mask_g10_3_31 (i : Nat) : Bool := (i == 5) || ((i == 49))
private def pSt_g10_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (344000, 50010800, 17405700, 8641375600)
  | 49 => (711776, 121307290, 49533068, 24156898558)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_31 : checkProfileCanon true 31 10 3 ivs_g10_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_31) (mask := mask_g10_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => subst hi; exact hpT_g10_3_49.symm)
    (by intro i hi; unfold mask_g10_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_31_5.symm | inr hi => subst hi; exact hst_g10_3_31_49.symm)
    (by decide +kernel)

private theorem hst_g10_3_32_5 : statsWU 252 78 40 = (342400, 49606000, 17322760, 8538961200) := groupStats_252_78_40
private theorem hst_g10_3_32_61 : statsWU 304 112 52 = (805017, 144023684, 58076446, 30144194564) := groupStats_304_112_52
private def ivs_g10_3_32 : List AQInterval := [⟨61, 321, 3, 4170259, 6256523, 104010028122, 101024609981, 0⟩, ⟨5, 259, 2, 6256524, 6950000, 0, 0, 0⟩]
private def mask_g10_3_32 (i : Nat) : Bool := (i == 5) || ((i == 61))
private def pSt_g10_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342400, 49606000, 17322760, 8538961200)
  | 61 => (805017, 144023684, 58076446, 30144194564)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_32 : checkProfileCanon true 32 10 3 ivs_g10_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_32) (mask := mask_g10_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => subst hi; exact hpT_g10_3_61.symm)
    (by intro i hi; unfold mask_g10_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_32_5.symm | inr hi => subst hi; exact hst_g10_3_32_61.symm)
    (by decide +kernel)

private theorem hst_g10_3_33_5 : statsWU 251 78 40 = (340800, 49202800, 17239820, 8437354800) := groupStats_251_78_40
private theorem hst_g10_3_33_78 : statsWU 206 72 34 = (233415, 28087150, 10837925, 3975102950) := groupStats_206_72_34
private def ivs_g10_3_33 : List AQInterval := [⟨78, 226, 2, 4301330, 6715452, 1373331889, 1032939371, 0⟩, ⟨5, 261, 2, 6715453, 6950000, 0, 0, 0⟩]
private def mask_g10_3_33 (i : Nat) : Bool := (i == 5) || ((i == 78))
private def pSt_g10_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340800, 49202800, 17239820, 8437354800)
  | 78 => (233415, 28087150, 10837925, 3975102950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_33 : checkProfileCanon true 33 10 3 ivs_g10_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_33) (mask := mask_g10_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => subst hi; exact hpT_g10_3_78.symm)
    (by intro i hi; unfold mask_g10_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_33_5.symm | inr hi => subst hi; exact hst_g10_3_33_78.symm)
    (by decide +kernel)

private theorem hst_g10_3_34_5 : statsWU 250 78 40 = (339200, 48801200, 17156880, 8336553200) := groupStats_250_78_40
private theorem hst_g10_3_34_25 : statsWU 205 78 37 = (266532, 32303705, 13372979, 4570066333) := groupStats_205_78_37
private def ivs_g10_3_34 : List AQInterval := [⟨25, 227, 2, 4432401, 6747709, 20520903878, 19699634168, 0⟩, ⟨5, 261, 2, 6747710, 6950000, 0, 0, 0⟩]
private def mask_g10_3_34 (i : Nat) : Bool := (i == 5) || ((i == 25))
private def pSt_g10_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (339200, 48801200, 17156880, 8336553200)
  | 25 => (266532, 32303705, 13372979, 4570066333)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_34 : checkProfileCanon true 34 10 3 ivs_g10_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_34) (mask := mask_g10_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => subst hi; exact hpT_g10_3_25.symm)
    (by intro i hi; unfold mask_g10_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_34_5.symm | inr hi => subst hi; exact hst_g10_3_34_25.symm)
    (by decide +kernel)

private theorem hst_g10_3_35_25 : statsWU 204 78 37 = (264936, 31976525, 13290348, 4502994433) := groupStats_204_78_37
private def ivs_g10_3_35 : List AQInterval := [⟨25, 227, 2, 4563472, 6950000, 0, 0, 0⟩]
private def mask_g10_3_35 (i : Nat) : Bool := (i == 25)
private def pSt_g10_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 25 => (264936, 31976525, 13290348, 4502994433)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_35 : checkProfileCanon true 35 10 3 ivs_g10_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_35) (mask := mask_g10_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_25.symm)
    (by intro i hi; unfold mask_g10_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_35_25.symm)
    (by decide +kernel)

private theorem hst_g10_3_36_19 : statsWU 231 74 35 = (280800, 37453560, 13441170, 5919130680) := groupStats_231_74_35
private def ivs_g10_3_36 : List AQInterval := [⟨19, 246, 2, 4694543, 6950000, 10381904816, 9813302632, 0⟩]
private def mask_g10_3_36 (i : Nat) : Bool := (i == 19)
private def pSt_g10_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (280800, 37453560, 13441170, 5919130680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_36 : checkProfileCanon true 36 10 3 ivs_g10_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_36) (mask := mask_g10_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_19.symm)
    (by intro i hi; unfold mask_g10_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_36_19.symm)
    (by decide +kernel)

private theorem hst_g10_3_37_5 : statsWU 247 78 40 = (334400, 47606000, 16908060, 8038945200) := groupStats_247_78_40
private theorem hst_g10_3_37_58 : statsWU 237 81 39 = (339700, 46886340, 17782580, 7624166600) := groupStats_237_81_39
private def ivs_g10_3_37 : List AQInterval := [⟨58, 256, 2, 4825614, 6074785, 38430781589, 37638622153, 0⟩, ⟨5, 263, 2, 6074786, 6950000, 0, 0, 0⟩]
private def mask_g10_3_37 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g10_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334400, 47606000, 16908060, 8038945200)
  | 58 => (339700, 46886340, 17782580, 7624166600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_37 : checkProfileCanon true 37 10 3 ivs_g10_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_37) (mask := mask_g10_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => subst hi; exact hpT_g10_3_58.symm)
    (by intro i hi; unfold mask_g10_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_37_5.symm | inr hi => subst hi; exact hst_g10_3_37_58.symm)
    (by decide +kernel)

private theorem hst_g10_3_38_5 : statsWU 246 78 40 = (332800, 47210800, 16825120, 7941330800) := groupStats_246_78_40
private def ivs_g10_3_38 : List AQInterval := [⟨5, 262, 2, 4956685, 6526126, 28881415966, 27405175694, 0⟩, ⟨5, 264, 2, 6526127, 6950000, 0, 0, 0⟩]
private def mask_g10_3_38 (i : Nat) : Bool := (i == 5)
private def pSt_g10_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332800, 47210800, 16825120, 7941330800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_38 : checkProfileCanon true 38 10 3 ivs_g10_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_38) (mask := mask_g10_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_5.symm)
    (by intro i hi; unfold mask_g10_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_38_5.symm)
    (by decide +kernel)

private theorem hst_g10_3_39_5 : statsWU 245 78 40 = (331200, 46817200, 16742180, 7844505200) := groupStats_245_78_40
private def ivs_g10_3_39 : List AQInterval := [⟨5, 265, 2, 5087756, 6850353, 11471626719, 10706552420, 0⟩, ⟨5, 265, 2, 6850354, 6950000, 0, 0, 0⟩]
private def mask_g10_3_39 (i : Nat) : Bool := (i == 5)
private def pSt_g10_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331200, 46817200, 16742180, 7844505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_39 : checkProfileCanon true 39 10 3 ivs_g10_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_39) (mask := mask_g10_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_5.symm)
    (by intro i hi; unfold mask_g10_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_39_5.symm)
    (by decide +kernel)

private theorem hst_g10_3_40_5 : statsWU 244 78 40 = (329600, 46425200, 16659240, 7748465200) := groupStats_244_78_40
private def ivs_g10_3_40 : List AQInterval := [⟨5, 266, 2, 5218827, 6950000, 0, 0, 0⟩]
private def mask_g10_3_40 (i : Nat) : Bool := (i == 5)
private def pSt_g10_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329600, 46425200, 16659240, 7748465200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_40 : checkProfileCanon true 40 10 3 ivs_g10_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_40) (mask := mask_g10_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_5.symm)
    (by intro i hi; unfold mask_g10_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_40_5.symm)
    (by decide +kernel)

private theorem hst_g10_3_41_5 : statsWU 243 78 40 = (328000, 46034800, 16576300, 7653207600) := groupStats_243_78_40
private def ivs_g10_3_41 : List AQInterval := [⟨5, 268, 2, 5349898, 6950000, 0, 0, 0⟩]
private def mask_g10_3_41 (i : Nat) : Bool := (i == 5)
private def pSt_g10_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328000, 46034800, 16576300, 7653207600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_41 : checkProfileCanon true 41 10 3 ivs_g10_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_41) (mask := mask_g10_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_5.symm)
    (by intro i hi; unfold mask_g10_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_41_5.symm)
    (by decide +kernel)

private theorem hst_g10_3_42_51 : statsWU 258 83 40 = (392370, 58485680, 21090400, 10323403530) := groupStats_258_83_40
private def ivs_g10_3_42 : List AQInterval := [⟨51, 277, 2, 5480969, 6950000, 32795255658, 31317687946, 0⟩]
private def mask_g10_3_42 (i : Nat) : Bool := (i == 51)
private def pSt_g10_3_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (392370, 58485680, 21090400, 10323403530)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_42 : checkProfileCanon true 42 10 3 ivs_g10_3_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_42) (mask := mask_g10_3_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_42_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_43_51 : statsWU 257 83 40 = (390566, 58020248, 20990934, 10203322074) := groupStats_257_83_40
private def ivs_g10_3_43 : List AQInterval := [⟨51, 276, 2, 5612040, 6950000, 13352464741, 12566766966, 0⟩]
private def mask_g10_3_43 (i : Nat) : Bool := (i == 51)
private def pSt_g10_3_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (390566, 58020248, 20990934, 10203322074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_43 : checkProfileCanon true 43 10 3 ivs_g10_3_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_43) (mask := mask_g10_3_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_43_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_44_51 : statsWU 256 83 40 = (388762, 57556620, 20891468, 10084169678) := groupStats_256_83_40
private def ivs_g10_3_44 : List AQInterval := [⟨51, 276, 2, 5743111, 6950000, 2072033149, 1568256850, 0⟩]
private def mask_g10_3_44 (i : Nat) : Bool := (i == 51)
private def pSt_g10_3_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (388762, 57556620, 20891468, 10084169678)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_44 : checkProfileCanon true 44 10 3 ivs_g10_3_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_44) (mask := mask_g10_3_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_44_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_45_51 : statsWU 255 83 40 = (386958, 57094796, 20792002, 9965942734) := groupStats_255_83_40
private def ivs_g10_3_45 : List AQInterval := [⟨51, 277, 2, 5874182, 6950000, 0, 0, 0⟩]
private def mask_g10_3_45 (i : Nat) : Bool := (i == 51)
private def pSt_g10_3_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386958, 57094796, 20792002, 9965942734)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_45 : checkProfileCanon true 45 10 3 ivs_g10_3_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_45) (mask := mask_g10_3_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_45_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_46_0 : statsWU 145 61 29 = (114345, 9951810, 4462425, 1002652200) := groupStats_145_61_29
private def ivs_g10_3_46 : List AQInterval := [⟨0, 167, 1, 6005253, 6950000, 13098324151, 13000232611, 0⟩]
private def mask_g10_3_46 (i : Nat) : Bool := (i == 0)
private def pSt_g10_3_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (114345, 9951810, 4462425, 1002652200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_46 : checkProfileCanon true 46 10 3 ivs_g10_3_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_46) (mask := mask_g10_3_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_0.symm)
    (by intro i hi; unfold mask_g10_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_46_0.symm)
    (by decide +kernel)

private theorem hst_g10_3_47_0 : statsWU 144 61 29 = (113355, 9808260, 4422370, 981837450) := groupStats_144_61_29
private def ivs_g10_3_47 : List AQInterval := [⟨0, 166, 1, 6136324, 6950000, 7137718237, 7100409050, 0⟩]
private def mask_g10_3_47 (i : Nat) : Bool := (i == 0)
private def pSt_g10_3_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (113355, 9808260, 4422370, 981837450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_47 : checkProfileCanon true 47 10 3 ivs_g10_3_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_47) (mask := mask_g10_3_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_0.symm)
    (by intro i hi; unfold mask_g10_3_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_47_0.symm)
    (by decide +kernel)

private theorem hst_g10_3_48_0 : statsWU 143 61 29 = (112365, 9665700, 4382315, 961308810) := groupStats_143_61_29
private def ivs_g10_3_48 : List AQInterval := [⟨0, 166, 1, 6267395, 6950000, 0, 0, 0⟩]
private def mask_g10_3_48 (i : Nat) : Bool := (i == 0)
private def pSt_g10_3_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (112365, 9665700, 4382315, 961308810)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_48 : checkProfileCanon true 48 10 3 ivs_g10_3_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_48) (mask := mask_g10_3_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_0.symm)
    (by intro i hi; unfold mask_g10_3_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_48_0.symm)
    (by decide +kernel)

private theorem hst_g10_3_49_0 : statsWU 142 61 29 = (111375, 9524130, 4342260, 941064300) := groupStats_142_61_29
private def ivs_g10_3_49 : List AQInterval := [⟨0, 166, 1, 6398466, 6950000, 0, 0, 0⟩]
private def mask_g10_3_49 (i : Nat) : Bool := (i == 0)
private def pSt_g10_3_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (111375, 9524130, 4342260, 941064300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_49 : checkProfileCanon true 49 10 3 ivs_g10_3_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_49) (mask := mask_g10_3_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_0.symm)
    (by intro i hi; unfold mask_g10_3_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_49_0.symm)
    (by decide +kernel)

private theorem hst_g10_3_50_0 : statsWU 141 61 29 = (110385, 9383550, 4302205, 921101940) := groupStats_141_61_29
private def ivs_g10_3_50 : List AQInterval := [⟨0, 166, 1, 6529537, 6950000, 0, 0, 0⟩]
private def mask_g10_3_50 (i : Nat) : Bool := (i == 0)
private def pSt_g10_3_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (110385, 9383550, 4302205, 921101940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_50 : checkProfileCanon true 50 10 3 ivs_g10_3_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_50) (mask := mask_g10_3_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_0.symm)
    (by intro i hi; unfold mask_g10_3_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_50_0.symm)
    (by decide +kernel)

theorem groupHi_10_3_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 10 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g10_3_7, hpr_g10_3_7⟩
  | 8 => exact ⟨ivs_g10_3_8, hpr_g10_3_8⟩
  | 9 => exact ⟨ivs_g10_3_9, hpr_g10_3_9⟩
  | 10 => exact ⟨ivs_g10_3_10, hpr_g10_3_10⟩
  | 11 => exact ⟨ivs_g10_3_11, hpr_g10_3_11⟩
  | 12 => exact ⟨ivs_g10_3_12, hpr_g10_3_12⟩
  | 13 => exact ⟨ivs_g10_3_13, hpr_g10_3_13⟩
  | 14 => exact ⟨ivs_g10_3_14, hpr_g10_3_14⟩
  | 15 => exact ⟨ivs_g10_3_15, hpr_g10_3_15⟩
  | 16 => exact ⟨ivs_g10_3_16, hpr_g10_3_16⟩
  | 17 => exact ⟨ivs_g10_3_17, hpr_g10_3_17⟩
  | 18 => exact ⟨ivs_g10_3_18, hpr_g10_3_18⟩
  | 19 => exact ⟨ivs_g10_3_19, hpr_g10_3_19⟩
  | 20 => exact ⟨ivs_g10_3_20, hpr_g10_3_20⟩
  | 21 => exact ⟨ivs_g10_3_21, hpr_g10_3_21⟩
  | 22 => exact ⟨ivs_g10_3_22, hpr_g10_3_22⟩
  | 23 => exact ⟨ivs_g10_3_23, hpr_g10_3_23⟩
  | 24 => exact ⟨ivs_g10_3_24, hpr_g10_3_24⟩
  | 25 => exact ⟨ivs_g10_3_25, hpr_g10_3_25⟩
  | 26 => exact ⟨ivs_g10_3_26, hpr_g10_3_26⟩
  | 27 => exact ⟨ivs_g10_3_27, hpr_g10_3_27⟩
  | 28 => exact ⟨ivs_g10_3_28, hpr_g10_3_28⟩
  | 29 => exact ⟨ivs_g10_3_29, hpr_g10_3_29⟩
  | 30 => exact ⟨ivs_g10_3_30, hpr_g10_3_30⟩
  | 31 => exact ⟨ivs_g10_3_31, hpr_g10_3_31⟩
  | 32 => exact ⟨ivs_g10_3_32, hpr_g10_3_32⟩
  | 33 => exact ⟨ivs_g10_3_33, hpr_g10_3_33⟩
  | 34 => exact ⟨ivs_g10_3_34, hpr_g10_3_34⟩
  | 35 => exact ⟨ivs_g10_3_35, hpr_g10_3_35⟩
  | 36 => exact ⟨ivs_g10_3_36, hpr_g10_3_36⟩
  | 37 => exact ⟨ivs_g10_3_37, hpr_g10_3_37⟩
  | 38 => exact ⟨ivs_g10_3_38, hpr_g10_3_38⟩
  | 39 => exact ⟨ivs_g10_3_39, hpr_g10_3_39⟩
  | 40 => exact ⟨ivs_g10_3_40, hpr_g10_3_40⟩
  | 41 => exact ⟨ivs_g10_3_41, hpr_g10_3_41⟩
  | 42 => exact ⟨ivs_g10_3_42, hpr_g10_3_42⟩
  | 43 => exact ⟨ivs_g10_3_43, hpr_g10_3_43⟩
  | 44 => exact ⟨ivs_g10_3_44, hpr_g10_3_44⟩
  | 45 => exact ⟨ivs_g10_3_45, hpr_g10_3_45⟩
  | 46 => exact ⟨ivs_g10_3_46, hpr_g10_3_46⟩
  | 47 => exact ⟨ivs_g10_3_47, hpr_g10_3_47⟩
  | 48 => exact ⟨ivs_g10_3_48, hpr_g10_3_48⟩
  | 49 => exact ⟨ivs_g10_3_49, hpr_g10_3_49⟩
  | 50 => exact ⟨ivs_g10_3_50, hpr_g10_3_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
