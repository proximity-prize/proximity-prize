import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup45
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

private abbrev pB_g10_2_0 := baseRank_61_30
private abbrev pT_g10_2_0 := tailRank_61_30
private theorem hpT_g10_2_0 : buildWUTables 61 30 = (pB_g10_2_0, pT_g10_2_0) := rank_eq_61_30
private abbrev pB_g10_2_5 := baseRank_78_41
private abbrev pT_g10_2_5 := tailRank_78_41
private theorem hpT_g10_2_5 : buildWUTables 78 41 = (pB_g10_2_5, pT_g10_2_5) := rank_eq_78_41
private abbrev pB_g10_2_14 := baseRank_69_34
private abbrev pT_g10_2_14 := tailRank_69_34
private theorem hpT_g10_2_14 : buildWUTables 69 34 = (pB_g10_2_14, pT_g10_2_14) := rank_eq_69_34
private abbrev pB_g10_2_19 := baseRank_74_36
private abbrev pT_g10_2_19 := tailRank_74_36
private theorem hpT_g10_2_19 : buildWUTables 74 36 = (pB_g10_2_19, pT_g10_2_19) := rank_eq_74_36
private abbrev pB_g10_2_25 := baseRank_78_38
private abbrev pT_g10_2_25 := tailRank_78_38
private theorem hpT_g10_2_25 : buildWUTables 78 38 = (pB_g10_2_25, pT_g10_2_25) := rank_eq_78_38
private abbrev pB_g10_2_36 := baseRank_90_45
private abbrev pT_g10_2_36 := tailRank_90_45
private theorem hpT_g10_2_36 : buildWUTables 90 45 = (pB_g10_2_36, pT_g10_2_36) := rank_eq_90_45
private abbrev pB_g10_2_40 := baseRank_64_32
private abbrev pT_g10_2_40 := tailRank_64_32
private theorem hpT_g10_2_40 : buildWUTables 64 32 = (pB_g10_2_40, pT_g10_2_40) := rank_eq_64_32
private abbrev pB_g10_2_42 := baseRank_93_45
private abbrev pT_g10_2_42 := tailRank_93_45
private theorem hpT_g10_2_42 : buildWUTables 93 45 = (pB_g10_2_42, pT_g10_2_42) := rank_eq_93_45
private abbrev pB_g10_2_49 := baseRank_108_52
private abbrev pT_g10_2_49 := tailRank_108_52
private theorem hpT_g10_2_49 : buildWUTables 108 52 = (pB_g10_2_49, pT_g10_2_49) := rank_eq_108_52
private abbrev pB_g10_2_51 := baseRank_83_41
private abbrev pT_g10_2_51 := tailRank_83_41
private theorem hpT_g10_2_51 : buildWUTables 83 41 = (pB_g10_2_51, pT_g10_2_51) := rank_eq_83_41
private abbrev pB_g10_2_58 := baseRank_81_40
private abbrev pT_g10_2_58 := tailRank_81_40
private theorem hpT_g10_2_58 : buildWUTables 81 40 = (pB_g10_2_58, pT_g10_2_58) := rank_eq_81_40
private abbrev pB_g10_2_78 := baseRank_72_35
private abbrev pT_g10_2_78 := tailRank_72_35
private theorem hpT_g10_2_78 : buildWUTables 72 35 = (pB_g10_2_78, pT_g10_2_78) := rank_eq_72_35
private abbrev pB_g10_2_83 := baseRank_74_39
private abbrev pT_g10_2_83 := tailRank_74_39
private theorem hpT_g10_2_83 : buildWUTables 74 39 = (pB_g10_2_83, pT_g10_2_83) := rank_eq_74_39
private def pTbl_g10_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g10_2_0, pT_g10_2_0)
  | 5 => (pB_g10_2_5, pT_g10_2_5)
  | 14 => (pB_g10_2_14, pT_g10_2_14)
  | 19 => (pB_g10_2_19, pT_g10_2_19)
  | 25 => (pB_g10_2_25, pT_g10_2_25)
  | 36 => (pB_g10_2_36, pT_g10_2_36)
  | 40 => (pB_g10_2_40, pT_g10_2_40)
  | 42 => (pB_g10_2_42, pT_g10_2_42)
  | 49 => (pB_g10_2_49, pT_g10_2_49)
  | 51 => (pB_g10_2_51, pT_g10_2_51)
  | 58 => (pB_g10_2_58, pT_g10_2_58)
  | 78 => (pB_g10_2_78, pT_g10_2_78)
  | 83 => (pB_g10_2_83, pT_g10_2_83)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_2_8_14 : statsWU 266 69 34 = (292950, 43883490, 13162380, 7923995520) := groupStats_266_69_34
private def ivs_g10_2_8 : List AQInterval := [⟨14, 228, 3, 1024555, 3474175, 19476696019, 18759788779, 0⟩, ⟨14, 226, 2, 3474176, 6950000, 0, 0, 0⟩]
private def mask_g10_2_8 (i : Nat) : Bool := (i == 14)
private def pSt_g10_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (292950, 43883490, 13162380, 7923995520)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_8 : checkProfileCanon true 8 10 2 ivs_g10_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_8) (mask := mask_g10_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_14.symm)
    (by intro i hi; unfold mask_g10_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_8_14.symm)
    (by decide +kernel)

private theorem hst_g10_2_9_14 : statsWU 265 69 34 = (291690, 43548330, 13104630, 7834842960) := groupStats_265_69_34
private def ivs_g10_2_9 : List AQInterval := [⟨14, 231, 3, 1155626, 3591041, 12066324394, 11436753250, 0⟩, ⟨14, 227, 2, 3591042, 6950000, 0, 0, 0⟩]
private def mask_g10_2_9 (i : Nat) : Bool := (i == 14)
private def pSt_g10_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (291690, 43548330, 13104630, 7834842960)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_9 : checkProfileCanon true 9 10 2 ivs_g10_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_9) (mask := mask_g10_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_14.symm)
    (by intro i hi; unfold mask_g10_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_9_14.symm)
    (by decide +kernel)

private theorem hst_g10_2_10_14 : statsWU 264 69 34 = (290430, 43214430, 13046880, 7746359460) := groupStats_264_69_34
private def ivs_g10_2_10 : List AQInterval := [⟨14, 233, 3, 1286697, 3697932, 1308206335, 749990648, 0⟩, ⟨14, 228, 2, 3697933, 6950000, 0, 0, 0⟩]
private def mask_g10_2_10 (i : Nat) : Bool := (i == 14)
private def pSt_g10_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (290430, 43214430, 13046880, 7746359460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_10 : checkProfileCanon true 10 10 2 ivs_g10_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_10) (mask := mask_g10_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_14.symm)
    (by intro i hi; unfold mask_g10_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_10_14.symm)
    (by decide +kernel)

private theorem hst_g10_2_11_14 : statsWU 263 69 34 = (289170, 42881790, 12989130, 7658542500) := groupStats_263_69_34
private def ivs_g10_2_11 : List AQInterval := [⟨14, 237, 3, 1417768, 3758439, 333356237, 0, 0⟩, ⟨14, 229, 2, 3758440, 6950000, 0, 0, 0⟩]
private def mask_g10_2_11 (i : Nat) : Bool := (i == 14)
private def pSt_g10_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (289170, 42881790, 12989130, 7658542500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_11 : checkProfileCanon true 11 10 2 ivs_g10_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_11) (mask := mask_g10_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_14.symm)
    (by intro i hi; unfold mask_g10_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_11_14.symm)
    (by decide +kernel)

private theorem hst_g10_2_12_14 : statsWU 262 69 34 = (287910, 42550410, 12931380, 7571389560) := groupStats_262_69_34
private def ivs_g10_2_12 : List AQInterval := [⟨14, 240, 3, 1548839, 3686327, 0, 0, 0⟩, ⟨14, 230, 2, 3686328, 6950000, 0, 0, 0⟩]
private def mask_g10_2_12 (i : Nat) : Bool := (i == 14)
private def pSt_g10_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (287910, 42550410, 12931380, 7571389560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_12 : checkProfileCanon true 12 10 2 ivs_g10_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_12) (mask := mask_g10_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_14.symm)
    (by intro i hi; unfold mask_g10_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_12_14.symm)
    (by decide +kernel)

private theorem hst_g10_2_13_14 : statsWU 261 69 34 = (286650, 42220290, 12873630, 7484898120) := groupStats_261_69_34
private def ivs_g10_2_13 : List AQInterval := [⟨14, 234, 3, 1679910, 3268116, 0, 0, 0⟩, ⟨14, 230, 2, 3268117, 6950000, 0, 0, 0⟩]
private def mask_g10_2_13 (i : Nat) : Bool := (i == 14)
private def pSt_g10_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (286650, 42220290, 12873630, 7484898120)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_13 : checkProfileCanon true 13 10 2 ivs_g10_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_13) (mask := mask_g10_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_14.symm)
    (by intro i hi; unfold mask_g10_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_13_14.symm)
    (by decide +kernel)

private theorem hst_g10_2_14_5 : statsWU 270 78 41 = (371200, 57137200, 18815680, 10509145200) := groupStats_270_78_41
private def ivs_g10_2_14 : List AQInterval := [⟨5, 247, 3, 1810981, 3401796, 29908666105, 29059490969, 0⟩, ⟨5, 244, 2, 3401797, 6205727, 73625038115, 73111597039, 0⟩, ⟨5, 255, 2, 6205728, 6950000, 0, 0, 0⟩]
private def mask_g10_2_14 (i : Nat) : Bool := (i == 5)
private def pSt_g10_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371200, 57137200, 18815680, 10509145200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_14 : checkProfileCanon true 14 10 2 ivs_g10_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_14) (mask := mask_g10_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_5.symm)
    (by intro i hi; unfold mask_g10_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_14_5.symm)
    (by decide +kernel)

private theorem hst_g10_2_15_5 : statsWU 269 78 41 = (369600, 56705200, 18732740, 10392505200) := groupStats_269_78_41
private def ivs_g10_2_15 : List AQInterval := [⟨5, 250, 3, 1942052, 3544019, 17572833593, 16742084089, 0⟩, ⟨5, 246, 2, 3544020, 6361194, 65128910319, 64618268577, 0⟩, ⟨5, 257, 2, 6361195, 6950000, 0, 0, 0⟩]
private def mask_g10_2_15 (i : Nat) : Bool := (i == 5)
private def pSt_g10_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369600, 56705200, 18732740, 10392505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_15 : checkProfileCanon true 15 10 2 ivs_g10_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_15) (mask := mask_g10_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_5.symm)
    (by intro i hi; unfold mask_g10_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_15_5.symm)
    (by decide +kernel)

private theorem hst_g10_2_16_5 : statsWU 268 78 41 = (368000, 56274800, 18649800, 10276727600) := groupStats_268_78_41
private def ivs_g10_2_16 : List AQInterval := [⟨5, 252, 3, 2073123, 3666630, 2403317653, 1681255975, 0⟩, ⟨5, 247, 2, 3666631, 6480468, 50173829490, 49671293916, 0⟩, ⟨5, 258, 2, 6480469, 6950000, 0, 0, 0⟩]
private def mask_g10_2_16 (i : Nat) : Bool := (i == 5)
private def pSt_g10_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (368000, 56274800, 18649800, 10276727600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_16 : checkProfileCanon true 16 10 2 ivs_g10_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_16) (mask := mask_g10_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_5.symm)
    (by intro i hi; unfold mask_g10_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_16_5.symm)
    (by decide +kernel)

private theorem hst_g10_2_17_51 : statsWU 283 83 41 = (437955, 70786471, 23617062, 13653082177) := groupStats_283_83_41
private def ivs_g10_2_17 : List AQInterval := [⟨51, 261, 3, 2204194, 3478440, 70896923199, 68865527913, 0⟩, ⟨51, 251, 2, 3478441, 5572340, 143968286592, 143111150893, 0⟩, ⟨51, 259, 2, 5572341, 6950000, 0, 0, 0⟩]
private def mask_g10_2_17 (i : Nat) : Bool := (i == 51)
private def pSt_g10_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (437955, 70786471, 23617062, 13653082177)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_17 : checkProfileCanon true 17 10 2 ivs_g10_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_17) (mask := mask_g10_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_51.symm)
    (by intro i hi; unfold mask_g10_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_17_51.symm)
    (by decide +kernel)

private theorem hst_g10_2_18_51 : statsWU 282 83 41 = (436149, 70275373, 23517431, 13508441443) := groupStats_282_83_41
private def ivs_g10_2_18 : List AQInterval := [⟨51, 265, 3, 2335265, 3740500, 49552935699, 47856301905, 0⟩, ⟨51, 256, 2, 3740501, 6130479, 110215097752, 109453597120, 0⟩, ⟨51, 265, 2, 6130480, 6950000, 0, 0, 0⟩]
private def mask_g10_2_18 (i : Nat) : Bool := (i == 51)
private def pSt_g10_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (436149, 70275373, 23517431, 13508441443)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_18 : checkProfileCanon true 18 10 2 ivs_g10_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_18) (mask := mask_g10_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_51.symm)
    (by intro i hi; unfold mask_g10_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_18_51.symm)
    (by decide +kernel)

private theorem hst_g10_2_19_51 : statsWU 281 83 41 = (434343, 69766081, 23417800, 13364821099) := groupStats_281_83_41
private def ivs_g10_2_19 : List AQInterval := [⟨51, 268, 3, 2466336, 3916229, 32195011706, 30899831708, 0⟩, ⟨51, 259, 2, 3916230, 6406053, 95413214041, 94648736654, 0⟩, ⟨51, 268, 2, 6406054, 6950000, 0, 0, 0⟩]
private def mask_g10_2_19 (i : Nat) : Bool := (i == 51)
private def pSt_g10_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (434343, 69766081, 23417800, 13364821099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_19 : checkProfileCanon true 19 10 2 ivs_g10_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_19) (mask := mask_g10_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_51.symm)
    (by intro i hi; unfold mask_g10_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_19_51.symm)
    (by decide +kernel)

private theorem hst_g10_2_20_51 : statsWU 280 83 41 = (432537, 69258595, 23318169, 13222217533) := groupStats_280_83_41
private def ivs_g10_2_20 : List AQInterval := [⟨51, 270, 3, 2597407, 4059244, 12657016792, 11622018677, 0⟩, ⟨51, 261, 2, 4059245, 6597081, 81003262508, 80253042321, 0⟩, ⟨51, 270, 2, 6597082, 6950000, 0, 0, 0⟩]
private def mask_g10_2_20 (i : Nat) : Bool := (i == 51)
private def pSt_g10_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (432537, 69258595, 23318169, 13222217533)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_20 : checkProfileCanon true 20 10 2 ivs_g10_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_20) (mask := mask_g10_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_51.symm)
    (by intro i hi; unfold mask_g10_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_20_51.symm)
    (by decide +kernel)

private theorem hst_g10_2_21_51 : statsWU 279 83 41 = (430731, 68752915, 23218538, 13080627133) := groupStats_279_83_41
private def ivs_g10_2_21 : List AQInterval := [⟨51, 273, 3, 2728478, 4184209, 1074873744, 223598805, 0⟩, ⟨51, 263, 2, 4184210, 6745542, 74499590585, 73765282331, 0⟩, ⟨51, 272, 2, 6745543, 6950000, 0, 0, 0⟩]
private def mask_g10_2_21 (i : Nat) : Bool := (i == 51)
private def pSt_g10_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (430731, 68752915, 23218538, 13080627133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_21 : checkProfileCanon true 21 10 2 ivs_g10_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_21) (mask := mask_g10_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_51.symm)
    (by intro i hi; unfold mask_g10_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_21_51.symm)
    (by decide +kernel)

private theorem hst_g10_2_22_51 : statsWU 278 83 41 = (428925, 68249041, 23118907, 12940046287) := groupStats_278_83_41
private def ivs_g10_2_22 : List AQInterval := [⟨51, 277, 3, 2859549, 4212530, 0, 0, 0⟩, ⟨51, 263, 2, 4212531, 6697474, 76291888439, 75549896675, 0⟩, ⟨51, 271, 2, 6697475, 6950000, 0, 0, 0⟩]
private def mask_g10_2_22 (i : Nat) : Bool := (i == 51)
private def pSt_g10_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (428925, 68249041, 23118907, 12940046287)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_22 : checkProfileCanon true 22 10 2 ivs_g10_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_22) (mask := mask_g10_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_51.symm)
    (by intro i hi; unfold mask_g10_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_22_51.symm)
    (by decide +kernel)

private theorem hst_g10_2_23_36 : statsWU 282 90 45 = (503608, 81966963, 29388480, 15806538515) := groupStats_282_90_45
private def ivs_g10_2_23 : List AQInterval := [⟨36, 280, 3, 2990620, 4309637, 39963827619, 38711783269, 0⟩, ⟨36, 266, 2, 4309638, 6743681, 102816274651, 101950719375, 0⟩, ⟨36, 276, 2, 6743682, 6950000, 0, 0, 0⟩]
private def mask_g10_2_23 (i : Nat) : Bool := (i == 36)
private def pSt_g10_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (503608, 81966963, 29388480, 15806538515)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_23 : checkProfileCanon true 23 10 2 ivs_g10_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_23) (mask := mask_g10_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_36.symm)
    (by intro i hi; unfold mask_g10_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_23_36.symm)
    (by decide +kernel)

private theorem hst_g10_2_24_36 : statsWU 281 90 45 = (501492, 81370251, 29261865, 15638265731) := groupStats_281_90_45
private def ivs_g10_2_24 : List AQInterval := [⟨36, 283, 3, 3121691, 4496416, 18413820985, 17410308963, 0⟩, ⟨36, 266, 2, 4496417, 6950000, 38703083059, 38043161285, 0⟩]
private def mask_g10_2_24 (i : Nat) : Bool := (i == 36)
private def pSt_g10_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (501492, 81370251, 29261865, 15638265731)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_24 : checkProfileCanon true 24 10 2 ivs_g10_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_24) (mask := mask_g10_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_36.symm)
    (by intro i hi; unfold mask_g10_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_24_36.symm)
    (by decide +kernel)

private theorem hst_g10_2_25_36 : statsWU 280 90 45 = (499376, 80775655, 29135250, 15471184255) := groupStats_280_90_45
private def ivs_g10_2_25 : List AQInterval := [⟨36, 286, 3, 3252762, 4644217, 899259273, 0, 0⟩, ⟨36, 265, 2, 4644218, 6950000, 0, 0, 0⟩]
private def mask_g10_2_25 (i : Nat) : Bool := (i == 36)
private def pSt_g10_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (499376, 80775655, 29135250, 15471184255)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_25 : checkProfileCanon true 25 10 2 ivs_g10_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_25) (mask := mask_g10_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_36.symm)
    (by intro i hi; unfold mask_g10_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_25_36.symm)
    (by decide +kernel)

private theorem hst_g10_2_26_36 : statsWU 279 90 45 = (497260, 80183175, 29008635, 15305289855) := groupStats_279_90_45
private def ivs_g10_2_26 : List AQInterval := [⟨36, 287, 3, 3383833, 4477617, 0, 0, 0⟩, ⟨36, 268, 2, 4477618, 6774531, 104904066975, 103956258943, 0⟩, ⟨36, 276, 2, 6774532, 6950000, 0, 0, 0⟩]
private def mask_g10_2_26 (i : Nat) : Bool := (i == 36)
private def pSt_g10_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (497260, 80183175, 29008635, 15305289855)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_26 : checkProfileCanon true 26 10 2 ivs_g10_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_26) (mask := mask_g10_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_36.symm)
    (by intro i hi; unfold mask_g10_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_26_36.symm)
    (by decide +kernel)

private theorem hst_g10_2_27_5 : statsWU 257 78 41 = (350400, 51646000, 17737460, 9059177200) := groupStats_257_78_41
private theorem hst_g10_2_27_36 : statsWU 278 90 45 = (495144, 79592811, 28882020, 15140578299) := groupStats_278_90_45
private theorem hst_g10_2_27_40 : statsWU 228 64 32 = (214533, 27790554, 8921264, 4313187054) := groupStats_228_64_32
private def ivs_g10_2_27 : List AQInterval := [⟨36, 286, 3, 3514904, 3854471, 0, 0, 0⟩, ⟨40, 228, 2, 3854472, 6430959, 591275323, 294714765, 0⟩, ⟨5, 257, 2, 6430960, 6950000, 0, 0, 0⟩]
private def mask_g10_2_27 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 40)))
private def pSt_g10_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350400, 51646000, 17737460, 9059177200)
  | 36 => (495144, 79592811, 28882020, 15140578299)
  | 40 => (214533, 27790554, 8921264, 4313187054)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_27 : checkProfileCanon true 27 10 2 ivs_g10_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_27) (mask := mask_g10_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_2_36.symm | inr hi => subst hi; exact hpT_g10_2_40.symm)
    (by intro i hi; unfold mask_g10_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_2_27_36.symm | inr hi => subst hi; exact hst_g10_2_27_40.symm)
    (by decide +kernel)

private theorem hst_g10_2_28_5 : statsWU 256 78 41 = (348800, 51234800, 17654520, 8953498800) := groupStats_256_78_41
private theorem hst_g10_2_28_42 : statsWU 327 93 45 = (634501, 118069028, 38367979, 26279455874) := groupStats_327_93_45
private def ivs_g10_2_28 : List AQInterval := [⟨42, 322, 3, 3645975, 5578796, 43185706399, 41358459352, 0⟩, ⟨5, 256, 2, 5578797, 6950000, 0, 0, 0⟩]
private def mask_g10_2_28 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g10_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348800, 51234800, 17654520, 8953498800)
  | 42 => (634501, 118069028, 38367979, 26279455874)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_28 : checkProfileCanon true 28 10 2 ivs_g10_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_28) (mask := mask_g10_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_5.symm | inr hi => subst hi; exact hpT_g10_2_42.symm)
    (by intro i hi; unfold mask_g10_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_28_5.symm | inr hi => subst hi; exact hst_g10_2_28_42.symm)
    (by decide +kernel)

private theorem hst_g10_2_29_5 : statsWU 255 78 41 = (347200, 50825200, 17571580, 8848641200) := groupStats_255_78_41
private theorem hst_g10_2_29_42 : statsWU 326 93 45 = (632247, 117331970, 38228668, 26038437908) := groupStats_326_93_45
private def ivs_g10_2_29 : List AQInterval := [⟨42, 326, 3, 3777046, 5733020, 32112599669, 30422153200, 0⟩, ⟨5, 257, 2, 5733021, 6950000, 0, 0, 0⟩]
private def mask_g10_2_29 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g10_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (347200, 50825200, 17571580, 8848641200)
  | 42 => (632247, 117331970, 38228668, 26038437908)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_29 : checkProfileCanon true 29 10 2 ivs_g10_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_29) (mask := mask_g10_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_5.symm | inr hi => subst hi; exact hpT_g10_2_42.symm)
    (by intro i hi; unfold mask_g10_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_29_5.symm | inr hi => subst hi; exact hst_g10_2_29_42.symm)
    (by decide +kernel)

private theorem hst_g10_2_30_5 : statsWU 254 78 41 = (345600, 50417200, 17488640, 8744601200) := groupStats_254_78_41
private theorem hst_g10_2_30_42 : statsWU 325 93 45 = (629993, 116597166, 38089357, 25798891804) := groupStats_325_93_45
private def ivs_g10_2_30 : List AQInterval := [⟨42, 328, 3, 3908117, 5856204, 10634173542, 9289549088, 0⟩, ⟨5, 258, 2, 5856205, 6950000, 0, 0, 0⟩]
private def mask_g10_2_30 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g10_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (345600, 50417200, 17488640, 8744601200)
  | 42 => (629993, 116597166, 38089357, 25798891804)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_30 : checkProfileCanon true 30 10 2 ivs_g10_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_30) (mask := mask_g10_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_5.symm | inr hi => subst hi; exact hpT_g10_2_42.symm)
    (by intro i hi; unfold mask_g10_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_30_5.symm | inr hi => subst hi; exact hst_g10_2_30_42.symm)
    (by decide +kernel)

private theorem hst_g10_2_31_5 : statsWU 253 78 41 = (344000, 50010800, 17405700, 8641375600) := groupStats_253_78_41
private theorem hst_g10_2_31_49 : statsWU 289 108 52 = (712956, 121509655, 49658138, 24197081153) := groupStats_289_108_52
private def ivs_g10_2_31 : List AQInterval := [⟨49, 306, 3, 4039188, 6031427, 54693903619, 51332236484, 0⟩, ⟨5, 258, 2, 6031428, 6950000, 0, 0, 0⟩]
private def mask_g10_2_31 (i : Nat) : Bool := (i == 5) || ((i == 49))
private def pSt_g10_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (344000, 50010800, 17405700, 8641375600)
  | 49 => (712956, 121509655, 49658138, 24197081153)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_31 : checkProfileCanon true 31 10 2 ivs_g10_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_31) (mask := mask_g10_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_5.symm | inr hi => subst hi; exact hpT_g10_2_49.symm)
    (by intro i hi; unfold mask_g10_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_31_5.symm | inr hi => subst hi; exact hst_g10_2_31_49.symm)
    (by decide +kernel)

private theorem hst_g10_2_32_5 : statsWU 252 78 41 = (342400, 49606000, 17322760, 8538961200) := groupStats_252_78_41
private theorem hst_g10_2_32_49 : statsWU 288 108 52 = (709935, 120636586, 49441262, 23944764212) := groupStats_288_108_52
private def ivs_g10_2_32 : List AQInterval := [⟨49, 311, 3, 4170259, 6375442, 13736483766, 12356281764, 0⟩, ⟨5, 259, 2, 6375443, 6950000, 0, 0, 0⟩]
private def mask_g10_2_32 (i : Nat) : Bool := (i == 5) || ((i == 49))
private def pSt_g10_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342400, 49606000, 17322760, 8538961200)
  | 49 => (709935, 120636586, 49441262, 23944764212)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_32 : checkProfileCanon true 32 10 2 ivs_g10_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_32) (mask := mask_g10_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_5.symm | inr hi => subst hi; exact hpT_g10_2_49.symm)
    (by intro i hi; unfold mask_g10_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_32_5.symm | inr hi => subst hi; exact hst_g10_2_32_49.symm)
    (by decide +kernel)

private theorem hst_g10_2_33_5 : statsWU 251 78 41 = (340800, 49202800, 17239820, 8437354800) := groupStats_251_78_41
private theorem hst_g10_2_33_78 : statsWU 206 72 35 = (233928, 28149222, 10874346, 3983863722) := groupStats_206_72_35
private def ivs_g10_2_33 : List AQInterval := [⟨78, 225, 2, 4301330, 6718077, 2267258480, 1928152660, 0⟩, ⟨5, 261, 2, 6718078, 6950000, 0, 0, 0⟩]
private def mask_g10_2_33 (i : Nat) : Bool := (i == 5) || ((i == 78))
private def pSt_g10_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340800, 49202800, 17239820, 8437354800)
  | 78 => (233928, 28149222, 10874346, 3983863722)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_33 : checkProfileCanon true 33 10 2 ivs_g10_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_33) (mask := mask_g10_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_5.symm | inr hi => subst hi; exact hpT_g10_2_78.symm)
    (by intro i hi; unfold mask_g10_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_33_5.symm | inr hi => subst hi; exact hst_g10_2_33_78.symm)
    (by decide +kernel)

private theorem hst_g10_2_34_83 : statsWU 225 74 39 = (272916, 35578355, 13072285, 5483215643) := groupStats_225_74_39
private def ivs_g10_2_34 : List AQInterval := [⟨83, 240, 2, 4432401, 6950000, 7413918918, 7013472870, 0⟩]
private def mask_g10_2_34 (i : Nat) : Bool := (i == 83)
private def pSt_g10_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 83 => (272916, 35578355, 13072285, 5483215643)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_34 : checkProfileCanon true 34 10 2 ivs_g10_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_34) (mask := mask_g10_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_83.symm)
    (by intro i hi; unfold mask_g10_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_34_83.symm)
    (by decide +kernel)

private theorem hst_g10_2_35_25 : statsWU 204 78 38 = (265434, 32037031, 13328692, 4511489489) := groupStats_204_78_38
private def ivs_g10_2_35 : List AQInterval := [⟨25, 226, 2, 4563472, 6950000, 0, 0, 0⟩]
private def mask_g10_2_35 (i : Nat) : Bool := (i == 25)
private def pSt_g10_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 25 => (265434, 32037031, 13328692, 4511489489)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_35 : checkProfileCanon true 35 10 2 ivs_g10_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_35) (mask := mask_g10_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_25.symm)
    (by intro i hi; unfold mask_g10_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_35_25.symm)
    (by decide +kernel)

private theorem hst_g10_2_36_19 : statsWU 231 74 36 = (281385, 37531949, 13483873, 5931488537) := groupStats_231_74_36
private def ivs_g10_2_36 : List AQInterval := [⟨19, 246, 2, 4694543, 6950000, 15984853562, 15415083980, 0⟩]
private def mask_g10_2_36 (i : Nat) : Bool := (i == 19)
private def pSt_g10_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (281385, 37531949, 13483873, 5931488537)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_36 : checkProfileCanon true 36 10 2 ivs_g10_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_36) (mask := mask_g10_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_19.symm)
    (by intro i hi; unfold mask_g10_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_36_19.symm)
    (by decide +kernel)

private theorem hst_g10_2_37_5 : statsWU 247 78 41 = (334400, 47606000, 16908060, 8038945200) := groupStats_247_78_41
private theorem hst_g10_2_37_58 : statsWU 237 81 40 = (340095, 46941146, 17814377, 7633054870) := groupStats_237_81_40
private def ivs_g10_2_37 : List AQInterval := [⟨58, 256, 2, 4825614, 6059707, 42643367438, 41850331147, 0⟩, ⟨5, 263, 2, 6059708, 6950000, 0, 0, 0⟩]
private def mask_g10_2_37 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g10_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334400, 47606000, 16908060, 8038945200)
  | 58 => (340095, 46941146, 17814377, 7633054870)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_37 : checkProfileCanon true 37 10 2 ivs_g10_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_37) (mask := mask_g10_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_5.symm | inr hi => subst hi; exact hpT_g10_2_58.symm)
    (by intro i hi; unfold mask_g10_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_37_5.symm | inr hi => subst hi; exact hst_g10_2_37_58.symm)
    (by decide +kernel)

private theorem hst_g10_2_38_5 : statsWU 246 78 41 = (332800, 47210800, 16825120, 7941330800) := groupStats_246_78_41
private def ivs_g10_2_38 : List AQInterval := [⟨5, 262, 2, 4956685, 6526126, 28881415966, 27405175694, 0⟩, ⟨5, 264, 2, 6526127, 6950000, 0, 0, 0⟩]
private def mask_g10_2_38 (i : Nat) : Bool := (i == 5)
private def pSt_g10_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332800, 47210800, 16825120, 7941330800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_38 : checkProfileCanon true 38 10 2 ivs_g10_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_38) (mask := mask_g10_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_5.symm)
    (by intro i hi; unfold mask_g10_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_38_5.symm)
    (by decide +kernel)

private theorem hst_g10_2_39_5 : statsWU 245 78 41 = (331200, 46817200, 16742180, 7844505200) := groupStats_245_78_41
private def ivs_g10_2_39 : List AQInterval := [⟨5, 265, 2, 5087756, 6850353, 11471626719, 10706552420, 0⟩, ⟨5, 265, 2, 6850354, 6950000, 0, 0, 0⟩]
private def mask_g10_2_39 (i : Nat) : Bool := (i == 5)
private def pSt_g10_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331200, 46817200, 16742180, 7844505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_39 : checkProfileCanon true 39 10 2 ivs_g10_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_39) (mask := mask_g10_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_5.symm)
    (by intro i hi; unfold mask_g10_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_39_5.symm)
    (by decide +kernel)

private theorem hst_g10_2_40_5 : statsWU 244 78 41 = (329600, 46425200, 16659240, 7748465200) := groupStats_244_78_41
private def ivs_g10_2_40 : List AQInterval := [⟨5, 266, 2, 5218827, 6950000, 0, 0, 0⟩]
private def mask_g10_2_40 (i : Nat) : Bool := (i == 5)
private def pSt_g10_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329600, 46425200, 16659240, 7748465200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_40 : checkProfileCanon true 40 10 2 ivs_g10_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_40) (mask := mask_g10_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_5.symm)
    (by intro i hi; unfold mask_g10_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_40_5.symm)
    (by decide +kernel)

private theorem hst_g10_2_41_5 : statsWU 243 78 41 = (328000, 46034800, 16576300, 7653207600) := groupStats_243_78_41
private def ivs_g10_2_41 : List AQInterval := [⟨5, 268, 2, 5349898, 6950000, 0, 0, 0⟩]
private def mask_g10_2_41 (i : Nat) : Bool := (i == 5)
private def pSt_g10_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328000, 46034800, 16576300, 7653207600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_41 : checkProfileCanon true 41 10 2 ivs_g10_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_41) (mask := mask_g10_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_5.symm)
    (by intro i hi; unfold mask_g10_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_41_5.symm)
    (by decide +kernel)

private theorem hst_g10_2_42_51 : statsWU 258 83 41 = (392805, 58550821, 21126287, 10334873227) := groupStats_258_83_41
private def ivs_g10_2_42 : List AQInterval := [⟨51, 278, 2, 5480969, 6950000, 40458752110, 38956122048, 0⟩]
private def mask_g10_2_42 (i : Nat) : Bool := (i == 51)
private def pSt_g10_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (392805, 58550821, 21126287, 10334873227)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_42 : checkProfileCanon true 42 10 2 ivs_g10_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_42) (mask := mask_g10_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_51.symm)
    (by intro i hi; unfold mask_g10_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_42_51.symm)
    (by decide +kernel)

private theorem hst_g10_2_43_51 : statsWU 257 83 41 = (390999, 58084873, 21026656, 10214658643) := groupStats_257_83_41
private def ivs_g10_2_43 : List AQInterval := [⟨51, 276, 2, 5612040, 6950000, 17172061544, 16385568081, 0⟩]
private def mask_g10_2_43 (i : Nat) : Bool := (i == 51)
private def pSt_g10_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (390999, 58084873, 21026656, 10214658643)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_43 : checkProfileCanon true 43 10 2 ivs_g10_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_43) (mask := mask_g10_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_51.symm)
    (by intro i hi; unfold mask_g10_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_43_51.symm)
    (by decide +kernel)

private theorem hst_g10_2_44_51 : statsWU 256 83 41 = (389193, 57620731, 20927025, 10095374149) := groupStats_256_83_41
private def ivs_g10_2_44 : List AQInterval := [⟨51, 276, 2, 5743111, 6950000, 4496659613, 3992378163, 0⟩]
private def mask_g10_2_44 (i : Nat) : Bool := (i == 51)
private def pSt_g10_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389193, 57620731, 20927025, 10095374149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_44 : checkProfileCanon true 44 10 2 ivs_g10_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_44) (mask := mask_g10_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_51.symm)
    (by intro i hi; unfold mask_g10_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_44_51.symm)
    (by decide +kernel)

private theorem hst_g10_2_45_51 : statsWU 255 83 41 = (387387, 57158395, 20827394, 9977016133) := groupStats_255_83_41
private def ivs_g10_2_45 : List AQInterval := [⟨51, 277, 2, 5874182, 6950000, 0, 0, 0⟩]
private def mask_g10_2_45 (i : Nat) : Bool := (i == 51)
private def pSt_g10_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (387387, 57158395, 20827394, 9977016133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_45 : checkProfileCanon true 45 10 2 ivs_g10_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_45) (mask := mask_g10_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_51.symm)
    (by intro i hi; unfold mask_g10_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_45_51.symm)
    (by decide +kernel)

private theorem hst_g10_2_46_0 : statsWU 145 61 30 = (114576, 9972080, 4476400, 1004687680) := groupStats_145_61_30
private def ivs_g10_2_46 : List AQInterval := [⟨0, 167, 1, 6005253, 6950000, 14009878964, 13895905721, 0⟩]
private def mask_g10_2_46 (i : Nat) : Bool := (i == 0)
private def pSt_g10_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (114576, 9972080, 4476400, 1004687680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_46 : checkProfileCanon true 46 10 2 ivs_g10_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_46) (mask := mask_g10_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_0.symm)
    (by intro i hi; unfold mask_g10_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_46_0.symm)
    (by decide +kernel)

private theorem hst_g10_2_47_0 : statsWU 144 61 30 = (113584, 9828240, 4436224, 983830880) := groupStats_144_61_30
private def ivs_g10_2_47 : List AQInterval := [⟨0, 166, 1, 6136324, 6950000, 7624734304, 7548055057, 0⟩]
private def mask_g10_2_47 (i : Nat) : Bool := (i == 0)
private def pSt_g10_2_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (113584, 9828240, 4436224, 983830880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_47 : checkProfileCanon true 47 10 2 ivs_g10_2_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_47) (mask := mask_g10_2_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_0.symm)
    (by intro i hi; unfold mask_g10_2_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_47_0.symm)
    (by decide +kernel)

private theorem hst_g10_2_48_0 : statsWU 143 61 30 = (112592, 9685392, 4396048, 963260768) := groupStats_143_61_30
private def ivs_g10_2_48 : List AQInterval := [⟨0, 166, 1, 6267395, 6950000, 0, 0, 0⟩]
private def mask_g10_2_48 (i : Nat) : Bool := (i == 0)
private def pSt_g10_2_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (112592, 9685392, 4396048, 963260768)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_48 : checkProfileCanon true 48 10 2 ivs_g10_2_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_48) (mask := mask_g10_2_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_0.symm)
    (by intro i hi; unfold mask_g10_2_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_48_0.symm)
    (by decide +kernel)

private theorem hst_g10_2_49_0 : statsWU 142 61 30 = (111600, 9543536, 4355872, 942975360) := groupStats_142_61_30
private def ivs_g10_2_49 : List AQInterval := [⟨0, 166, 1, 6398466, 6950000, 0, 0, 0⟩]
private def mask_g10_2_49 (i : Nat) : Bool := (i == 0)
private def pSt_g10_2_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (111600, 9543536, 4355872, 942975360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_49 : checkProfileCanon true 49 10 2 ivs_g10_2_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_49) (mask := mask_g10_2_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_0.symm)
    (by intro i hi; unfold mask_g10_2_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_49_0.symm)
    (by decide +kernel)

private theorem hst_g10_2_50_0 : statsWU 141 61 30 = (110608, 9402672, 4315696, 922972672) := groupStats_141_61_30
private def ivs_g10_2_50 : List AQInterval := [⟨0, 166, 1, 6529537, 6950000, 0, 0, 0⟩]
private def mask_g10_2_50 (i : Nat) : Bool := (i == 0)
private def pSt_g10_2_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (110608, 9402672, 4315696, 922972672)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_50 : checkProfileCanon true 50 10 2 ivs_g10_2_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_50) (mask := mask_g10_2_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_0.symm)
    (by intro i hi; unfold mask_g10_2_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_50_0.symm)
    (by decide +kernel)

theorem groupHi_10_2_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 10 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g10_2_8, hpr_g10_2_8⟩
  | 9 => exact ⟨ivs_g10_2_9, hpr_g10_2_9⟩
  | 10 => exact ⟨ivs_g10_2_10, hpr_g10_2_10⟩
  | 11 => exact ⟨ivs_g10_2_11, hpr_g10_2_11⟩
  | 12 => exact ⟨ivs_g10_2_12, hpr_g10_2_12⟩
  | 13 => exact ⟨ivs_g10_2_13, hpr_g10_2_13⟩
  | 14 => exact ⟨ivs_g10_2_14, hpr_g10_2_14⟩
  | 15 => exact ⟨ivs_g10_2_15, hpr_g10_2_15⟩
  | 16 => exact ⟨ivs_g10_2_16, hpr_g10_2_16⟩
  | 17 => exact ⟨ivs_g10_2_17, hpr_g10_2_17⟩
  | 18 => exact ⟨ivs_g10_2_18, hpr_g10_2_18⟩
  | 19 => exact ⟨ivs_g10_2_19, hpr_g10_2_19⟩
  | 20 => exact ⟨ivs_g10_2_20, hpr_g10_2_20⟩
  | 21 => exact ⟨ivs_g10_2_21, hpr_g10_2_21⟩
  | 22 => exact ⟨ivs_g10_2_22, hpr_g10_2_22⟩
  | 23 => exact ⟨ivs_g10_2_23, hpr_g10_2_23⟩
  | 24 => exact ⟨ivs_g10_2_24, hpr_g10_2_24⟩
  | 25 => exact ⟨ivs_g10_2_25, hpr_g10_2_25⟩
  | 26 => exact ⟨ivs_g10_2_26, hpr_g10_2_26⟩
  | 27 => exact ⟨ivs_g10_2_27, hpr_g10_2_27⟩
  | 28 => exact ⟨ivs_g10_2_28, hpr_g10_2_28⟩
  | 29 => exact ⟨ivs_g10_2_29, hpr_g10_2_29⟩
  | 30 => exact ⟨ivs_g10_2_30, hpr_g10_2_30⟩
  | 31 => exact ⟨ivs_g10_2_31, hpr_g10_2_31⟩
  | 32 => exact ⟨ivs_g10_2_32, hpr_g10_2_32⟩
  | 33 => exact ⟨ivs_g10_2_33, hpr_g10_2_33⟩
  | 34 => exact ⟨ivs_g10_2_34, hpr_g10_2_34⟩
  | 35 => exact ⟨ivs_g10_2_35, hpr_g10_2_35⟩
  | 36 => exact ⟨ivs_g10_2_36, hpr_g10_2_36⟩
  | 37 => exact ⟨ivs_g10_2_37, hpr_g10_2_37⟩
  | 38 => exact ⟨ivs_g10_2_38, hpr_g10_2_38⟩
  | 39 => exact ⟨ivs_g10_2_39, hpr_g10_2_39⟩
  | 40 => exact ⟨ivs_g10_2_40, hpr_g10_2_40⟩
  | 41 => exact ⟨ivs_g10_2_41, hpr_g10_2_41⟩
  | 42 => exact ⟨ivs_g10_2_42, hpr_g10_2_42⟩
  | 43 => exact ⟨ivs_g10_2_43, hpr_g10_2_43⟩
  | 44 => exact ⟨ivs_g10_2_44, hpr_g10_2_44⟩
  | 45 => exact ⟨ivs_g10_2_45, hpr_g10_2_45⟩
  | 46 => exact ⟨ivs_g10_2_46, hpr_g10_2_46⟩
  | 47 => exact ⟨ivs_g10_2_47, hpr_g10_2_47⟩
  | 48 => exact ⟨ivs_g10_2_48, hpr_g10_2_48⟩
  | 49 => exact ⟨ivs_g10_2_49, hpr_g10_2_49⟩
  | 50 => exact ⟨ivs_g10_2_50, hpr_g10_2_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
