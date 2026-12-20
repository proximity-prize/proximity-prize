import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup8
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

private abbrev pB_g13_2_5 := baseRank_75_41
private abbrev pT_g13_2_5 := tailRank_75_41
private theorem hpT_g13_2_5 : buildWUTables 75 41 = (pB_g13_2_5, pT_g13_2_5) := rank_eq_75_41
private abbrev pB_g13_2_14 := baseRank_66_34
private abbrev pT_g13_2_14 := tailRank_66_34
private theorem hpT_g13_2_14 : buildWUTables 66 34 = (pB_g13_2_14, pT_g13_2_14) := rank_eq_66_34
private abbrev pB_g13_2_36 := baseRank_87_45
private abbrev pT_g13_2_36 := tailRank_87_45
private theorem hpT_g13_2_36 : buildWUTables 87 45 = (pB_g13_2_36, pT_g13_2_36) := rank_eq_87_45
private abbrev pB_g13_2_42 := baseRank_90_45
private abbrev pT_g13_2_42 := tailRank_90_45
private theorem hpT_g13_2_42 : buildWUTables 90 45 = (pB_g13_2_42, pT_g13_2_42) := rank_eq_90_45
private abbrev pB_g13_2_49 := baseRank_105_52
private abbrev pT_g13_2_49 := tailRank_105_52
private theorem hpT_g13_2_49 : buildWUTables 105 52 = (pB_g13_2_49, pT_g13_2_49) := rank_eq_105_52
private abbrev pB_g13_2_51 := baseRank_80_41
private abbrev pT_g13_2_51 := tailRank_80_41
private theorem hpT_g13_2_51 : buildWUTables 80 41 = (pB_g13_2_51, pT_g13_2_51) := rank_eq_80_41
private abbrev pB_g13_2_55 := baseRank_58_29
private abbrev pT_g13_2_55 := tailRank_58_29
private theorem hpT_g13_2_55 : buildWUTables 58 29 = (pB_g13_2_55, pT_g13_2_55) := rank_eq_58_29
private abbrev pB_g13_2_61 := baseRank_109_53
private abbrev pT_g13_2_61 := tailRank_109_53
private theorem hpT_g13_2_61 : buildWUTables 109 53 = (pB_g13_2_61, pT_g13_2_61) := rank_eq_109_53
private def pTbl_g13_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g13_2_5, pT_g13_2_5)
  | 14 => (pB_g13_2_14, pT_g13_2_14)
  | 36 => (pB_g13_2_36, pT_g13_2_36)
  | 42 => (pB_g13_2_42, pT_g13_2_42)
  | 49 => (pB_g13_2_49, pT_g13_2_49)
  | 51 => (pB_g13_2_51, pT_g13_2_51)
  | 55 => (pB_g13_2_55, pT_g13_2_55)
  | 61 => (pB_g13_2_61, pT_g13_2_61)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g13_2_11_14 : statsWU 263 66 34 = (267036, 39410063, 11483857, 7029344399) := groupStats_263_66_34
private def ivs_g13_2_11 : List AQInterval := [⟨14, 223, 2, 1407478, 4613825, 50453545979, 49746100855, 0⟩, ⟨14, 203, 1, 4613826, 6950000, 0, 0, 0⟩]
private def mask_g13_2_11 (i : Nat) : Bool := (i == 14)
private def pSt_g13_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (267036, 39410063, 11483857, 7029344399)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_11 : checkProfileCanon true 11 13 2 ivs_g13_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_11) (mask := mask_g13_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_14.symm)
    (by intro i hi; unfold mask_g13_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_11_14.symm)
    (by decide +kernel)

private theorem hst_g13_2_12_14 : statsWU 262 66 34 = (265880, 39106035, 11433180, 6949385035) := groupStats_262_66_34
private def ivs_g13_2_12 : List AQInterval := [⟨14, 225, 2, 1538549, 4798228, 41560762597, 40938054232, 0⟩, ⟨14, 204, 1, 4798229, 6950000, 0, 0, 0⟩]
private def mask_g13_2_12 (i : Nat) : Bool := (i == 14)
private def pSt_g13_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (265880, 39106035, 11433180, 6949385035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_12 : checkProfileCanon true 12 13 2 ivs_g13_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_12) (mask := mask_g13_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_14.symm)
    (by intro i hi; unfold mask_g13_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_12_14.symm)
    (by decide +kernel)

private theorem hst_g13_2_13_14 : statsWU 261 66 34 = (264724, 38803163, 11382503, 6870032571) := groupStats_261_66_34
private def ivs_g13_2_13 : List AQInterval := [⟨14, 227, 2, 1669620, 4958300, 33859792272, 33305517863, 0⟩, ⟨14, 205, 1, 4958301, 6950000, 0, 0, 0⟩]
private def mask_g13_2_13 (i : Nat) : Bool := (i == 14)
private def pSt_g13_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (264724, 38803163, 11382503, 6870032571)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_13 : checkProfileCanon true 13 13 2 ivs_g13_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_13) (mask := mask_g13_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_14.symm)
    (by intro i hi; unfold mask_g13_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_13_14.symm)
    (by decide +kernel)

private theorem hst_g13_2_14_14 : statsWU 260 66 34 = (263568, 38501447, 11331826, 6791284695) := groupStats_260_66_34
private def ivs_g13_2_14 : List AQInterval := [⟨14, 229, 2, 1800691, 5099919, 27024675744, 26526986206, 0⟩, ⟨14, 206, 1, 5099920, 6950000, 0, 0, 0⟩]
private def mask_g13_2_14 (i : Nat) : Bool := (i == 14)
private def pSt_g13_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (263568, 38501447, 11331826, 6791284695)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_14 : checkProfileCanon true 14 13 2 ivs_g13_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_14) (mask := mask_g13_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_14.symm)
    (by intro i hi; unfold mask_g13_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_14_14.symm)
    (by decide +kernel)

private theorem hst_g13_2_15_14 : statsWU 259 66 34 = (262412, 38200887, 11281149, 6713139095) := groupStats_259_66_34
private def ivs_g13_2_15 : List AQInterval := [⟨14, 230, 2, 1931762, 5231437, 17261987874, 16812237002, 0⟩, ⟨14, 207, 1, 5231438, 6950000, 0, 0, 0⟩]
private def mask_g13_2_15 (i : Nat) : Bool := (i == 14)
private def pSt_g13_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (262412, 38200887, 11281149, 6713139095)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_15 : checkProfileCanon true 15 13 2 ivs_g13_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_15) (mask := mask_g13_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_14.symm)
    (by intro i hi; unfold mask_g13_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_15_14.symm)
    (by decide +kernel)

private theorem hst_g13_2_16_14 : statsWU 258 66 34 = (261256, 37901483, 11230472, 6635593459) := groupStats_258_66_34
private def ivs_g13_2_16 : List AQInterval := [⟨14, 232, 2, 2062833, 5349966, 11549768790, 11140721787, 0⟩, ⟨14, 207, 1, 5349967, 6950000, 0, 0, 0⟩]
private def mask_g13_2_16 (i : Nat) : Bool := (i == 14)
private def pSt_g13_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261256, 37901483, 11230472, 6635593459)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_16 : checkProfileCanon true 16 13 2 ivs_g13_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_16) (mask := mask_g13_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_14.symm)
    (by intro i hi; unfold mask_g13_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_16_14.symm)
    (by decide +kernel)

private theorem hst_g13_2_17_14 : statsWU 257 66 34 = (260100, 37603235, 11179795, 6558645475) := groupStats_257_66_34
private def ivs_g13_2_17 : List AQInterval := [⟨14, 234, 2, 2193904, 5458050, 6225264304, 5851581228, 0⟩, ⟨14, 208, 1, 5458051, 6950000, 0, 0, 0⟩]
private def mask_g13_2_17 (i : Nat) : Bool := (i == 14)
private def pSt_g13_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260100, 37603235, 11179795, 6558645475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_17 : checkProfileCanon true 17 13 2 ivs_g13_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_17) (mask := mask_g13_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_14.symm)
    (by intro i hi; unfold mask_g13_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_17_14.symm)
    (by decide +kernel)

private theorem hst_g13_2_18_14 : statsWU 256 66 34 = (258944, 37306143, 11129118, 6482292831) := groupStats_256_66_34
private def ivs_g13_2_18 : List AQInterval := [⟨14, 236, 2, 2324975, 5548515, 1530039657, 1120150807, 0⟩, ⟨14, 208, 1, 5548516, 6950000, 0, 0, 0⟩]
private def mask_g13_2_18 (i : Nat) : Bool := (i == 14)
private def pSt_g13_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258944, 37306143, 11129118, 6482292831)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_18 : checkProfileCanon true 18 13 2 ivs_g13_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_18) (mask := mask_g13_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_14.symm)
    (by intro i hi; unfold mask_g13_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_18_14.symm)
    (by decide +kernel)

private theorem hst_g13_2_19_14 : statsWU 255 66 34 = (257788, 37010207, 11078441, 6406533215) := groupStats_255_66_34
private def ivs_g13_2_19 : List AQInterval := [⟨14, 238, 2, 2456046, 5555315, 0, 0, 0⟩, ⟨14, 209, 1, 5555316, 6950000, 0, 0, 0⟩]
private def mask_g13_2_19 (i : Nat) : Bool := (i == 14)
private def pSt_g13_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (257788, 37010207, 11078441, 6406533215)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_19 : checkProfileCanon true 19 13 2 ivs_g13_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_19) (mask := mask_g13_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_14.symm)
    (by intro i hi; unfold mask_g13_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_19_14.symm)
    (by decide +kernel)

private theorem hst_g13_2_20_14 : statsWU 254 66 34 = (256632, 36715427, 11027764, 6331364315) := groupStats_254_66_34
private def ivs_g13_2_20 : List AQInterval := [⟨14, 241, 2, 2587117, 5505329, 854330947, 493588077, 0⟩, ⟨14, 208, 1, 5505330, 6950000, 0, 0, 0⟩]
private def mask_g13_2_20 (i : Nat) : Bool := (i == 14)
private def pSt_g13_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (256632, 36715427, 11027764, 6331364315)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_20 : checkProfileCanon true 20 13 2 ivs_g13_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_20) (mask := mask_g13_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_14.symm)
    (by intro i hi; unfold mask_g13_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_20_14.symm)
    (by decide +kernel)

private theorem hst_g13_2_21_14 : statsWU 253 66 34 = (255476, 36421803, 10977087, 6256783819) := groupStats_253_66_34
private def ivs_g13_2_21 : List AQInterval := [⟨14, 240, 2, 2718188, 5258120, 0, 0, 0⟩, ⟨14, 207, 1, 5258121, 6950000, 0, 0, 0⟩]
private def mask_g13_2_21 (i : Nat) : Bool := (i == 14)
private def pSt_g13_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (255476, 36421803, 10977087, 6256783819)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_21 : checkProfileCanon true 21 13 2 ivs_g13_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_21) (mask := mask_g13_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_14.symm)
    (by intro i hi; unfold mask_g13_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_21_14.symm)
    (by decide +kernel)

private theorem hst_g13_2_22_14 : statsWU 252 66 34 = (254320, 36129335, 10926410, 6182789415) := groupStats_252_66_34
private def ivs_g13_2_22 : List AQInterval := [⟨14, 235, 2, 2849259, 4519953, 0, 0, 0⟩, ⟨14, 203, 1, 4519954, 6950000, 78470931564, 78313071264, 0⟩]
private def mask_g13_2_22 (i : Nat) : Bool := (i == 14)
private def pSt_g13_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (254320, 36129335, 10926410, 6182789415)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_22 : checkProfileCanon true 22 13 2 ivs_g13_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_22) (mask := mask_g13_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_14.symm)
    (by intro i hi; unfold mask_g13_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_22_14.symm)
    (by decide +kernel)

private theorem hst_g13_2_23_5 : statsWU 261 75 41 = (332709, 49473853, 16214068, 8795097701) := groupStats_261_75_41
private def ivs_g13_2_23 : List AQInterval := [⟨5, 248, 2, 2980330, 5140511, 29207584821, 28589745307, 0⟩, ⟨5, 214, 1, 5140512, 6950000, 111030266363, 110850015551, 0⟩]
private def mask_g13_2_23 (i : Nat) : Bool := (i == 5)
private def pSt_g13_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332709, 49473853, 16214068, 8795097701)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_23 : checkProfileCanon true 23 13 2 ivs_g13_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_23) (mask := mask_g13_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_5.symm)
    (by intro i hi; unfold mask_g13_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_23_5.symm)
    (by decide +kernel)

private theorem hst_g13_2_24_5 : statsWU 260 75 41 = (331227, 49087051, 16140215, 8694142379) := groupStats_260_75_41
private def ivs_g13_2_24 : List AQInterval := [⟨5, 250, 2, 3111401, 5291365, 19850892496, 19306147828, 0⟩, ⟨5, 215, 1, 5291366, 6950000, 98554080883, 98374074420, 0⟩]
private def mask_g13_2_24 (i : Nat) : Bool := (i == 5)
private def pSt_g13_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331227, 49087051, 16140215, 8694142379)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_24 : checkProfileCanon true 24 13 2 ivs_g13_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_24) (mask := mask_g13_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_5.symm)
    (by intro i hi; unfold mask_g13_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_24_5.symm)
    (by decide +kernel)

private theorem hst_g13_2_25_5 : statsWU 259 75 41 = (329745, 48701731, 16066362, 8593959179) := groupStats_259_75_41
private def ivs_g13_2_25 : List AQInterval := [⟨5, 252, 2, 3242472, 5425022, 11417706640, 10911408025, 0⟩, ⟨5, 216, 1, 5425023, 6950000, 89394965919, 89217593761, 0⟩]
private def mask_g13_2_25 (i : Nat) : Bool := (i == 5)
private def pSt_g13_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329745, 48701731, 16066362, 8593959179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_25 : checkProfileCanon true 25 13 2 ivs_g13_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_25) (mask := mask_g13_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_5.symm)
    (by intro i hi; unfold mask_g13_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_25_5.symm)
    (by decide +kernel)

private theorem hst_g13_2_26_5 : statsWU 258 75 41 = (328263, 48317893, 15992509, 8494545137) := groupStats_258_75_41
private def ivs_g13_2_26 : List AQInterval := [⟨5, 253, 2, 3373543, 5535399, 0, 0, 0⟩, ⟨5, 216, 1, 5535400, 6950000, 89732851075, 89553366787, 0⟩]
private def mask_g13_2_26 (i : Nat) : Bool := (i == 5)
private def pSt_g13_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328263, 48317893, 15992509, 8494545137)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_26 : checkProfileCanon true 26 13 2 ivs_g13_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_26) (mask := mask_g13_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_5.symm)
    (by intro i hi; unfold mask_g13_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_26_5.symm)
    (by decide +kernel)

private theorem hst_g13_2_27_51 : statsWU 273 80 41 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_41
private def ivs_g13_2_27 : List AQInterval := [⟨51, 262, 2, 3504614, 5275924, 65214386630, 62586606064, 0⟩, ⟨51, 281, 2, 5275925, 6950000, 0, 0, 0⟩]
private def mask_g13_2_27 (i : Nat) : Bool := (i == 51)
private def pSt_g13_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_27 : checkProfileCanon true 27 13 2 ivs_g13_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_27) (mask := mask_g13_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_51.symm)
    (by intro i hi; unfold mask_g13_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_27_51.symm)
    (by decide +kernel)

private theorem hst_g13_2_28_51 : statsWU 272 80 41 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_41
private def ivs_g13_2_28 : List AQInterval := [⟨51, 265, 2, 3635685, 5551454, 50819369395, 49923927347, 0⟩, ⟨51, 282, 2, 5551455, 6950000, 0, 0, 0⟩]
private def mask_g13_2_28 (i : Nat) : Bool := (i == 51)
private def pSt_g13_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_28 : checkProfileCanon true 28 13 2 ivs_g13_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_28) (mask := mask_g13_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_51.symm)
    (by intro i hi; unfold mask_g13_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_28_51.symm)
    (by decide +kernel)

private theorem hst_g13_2_29_51 : statsWU 271 80 41 = (389992, 60408416, 20265480, 11160723816) := groupStats_271_80_41
private def ivs_g13_2_29 : List AQInterval := [⟨51, 267, 2, 3766756, 5750969, 36788565569, 36029156983, 0⟩, ⟨51, 284, 2, 5750970, 6950000, 0, 0, 0⟩]
private def mask_g13_2_29 (i : Nat) : Bool := (i == 51)
private def pSt_g13_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389992, 60408416, 20265480, 11160723816)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_29 : checkProfileCanon true 29 13 2 ivs_g13_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_29) (mask := mask_g13_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_51.symm)
    (by intro i hi; unfold mask_g13_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_29_51.symm)
    (by decide +kernel)

private theorem hst_g13_2_30_51 : statsWU 270 80 41 = (388311, 59952865, 20176100, 11037269495) := groupStats_270_80_41
private def ivs_g13_2_30 : List AQInterval := [⟨51, 269, 2, 3897827, 5921647, 24823522662, 24168591948, 0⟩, ⟨51, 232, 1, 5921648, 6950000, 178806319710, 178140599372, 0⟩]
private def mask_g13_2_30 (i : Nat) : Bool := (i == 51)
private def pSt_g13_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (388311, 59952865, 20176100, 11037269495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_30 : checkProfileCanon true 30 13 2 ivs_g13_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_30) (mask := mask_g13_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_51.symm)
    (by intro i hi; unfold mask_g13_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_30_51.symm)
    (by decide +kernel)

private theorem hst_g13_2_31_51 : statsWU 269 80 41 = (386630, 59498995, 20086720, 10914724595) := groupStats_269_80_41
private def ivs_g13_2_31 : List AQInterval := [⟨51, 271, 2, 4028898, 6066717, 14711500383, 14068473714, 0⟩, ⟨51, 232, 1, 6066718, 6950000, 173452416929, 172883889769, 0⟩]
private def mask_g13_2_31 (i : Nat) : Bool := (i == 51)
private def pSt_g13_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386630, 59498995, 20086720, 10914724595)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_31 : checkProfileCanon true 31 13 2 ivs_g13_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_31) (mask := mask_g13_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_51.symm)
    (by intro i hi; unfold mask_g13_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_31_51.symm)
    (by decide +kernel)

private theorem hst_g13_2_32_51 : statsWU 268 80 41 = (384949, 59046806, 19997340, 10793085754) := groupStats_268_80_41
private def ivs_g13_2_32 : List AQInterval := [⟨51, 273, 2, 4159969, 6192931, 5800977281, 5128649232, 0⟩, ⟨51, 233, 1, 6192932, 6950000, 149368840594, 148989112330, 0⟩]
private def mask_g13_2_32 (i : Nat) : Bool := (i == 51)
private def pSt_g13_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (384949, 59046806, 19997340, 10793085754)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_32 : checkProfileCanon true 32 13 2 ivs_g13_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_32) (mask := mask_g13_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_51.symm)
    (by intro i hi; unfold mask_g13_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_32_51.symm)
    (by decide +kernel)

private theorem hst_g13_2_33_51 : statsWU 267 80 41 = (383268, 58596298, 19907960, 10672349610) := groupStats_267_80_41
private def ivs_g13_2_33 : List AQInterval := [⟨51, 275, 2, 4291040, 6262344, 0, 0, 0⟩, ⟨51, 234, 1, 6262345, 6950000, 149185634446, 148820025174, 0⟩]
private def mask_g13_2_33 (i : Nat) : Bool := (i == 51)
private def pSt_g13_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (383268, 58596298, 19907960, 10672349610)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_33 : checkProfileCanon true 33 13 2 ivs_g13_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_33) (mask := mask_g13_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_51.symm)
    (by intro i hi; unfold mask_g13_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_33_51.symm)
    (by decide +kernel)

private theorem hst_g13_2_34_51 : statsWU 266 80 41 = (381587, 58147471, 19818580, 10552512801) := groupStats_266_80_41
private def ivs_g13_2_34 : List AQInterval := [⟨51, 278, 2, 4422111, 6239371, 854584220, 298069841, 0⟩, ⟨51, 237, 1, 6239372, 6950000, 166994715220, 166461157059, 0⟩]
private def mask_g13_2_34 (i : Nat) : Bool := (i == 51)
private def pSt_g13_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (381587, 58147471, 19818580, 10552512801)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_34 : checkProfileCanon true 34 13 2 ivs_g13_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_34) (mask := mask_g13_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_51.symm)
    (by intro i hi; unfold mask_g13_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_34_51.symm)
    (by decide +kernel)

private theorem hst_g13_2_35_36 : statsWU 270 87 45 = (450450, 70281420, 25397790, 12982483470) := groupStats_270_87_45
private def ivs_g13_2_35 : List AQInterval := [⟨36, 279, 2, 4553182, 6565077, 17626374462, 16897168283, 0⟩, ⟨36, 283, 2, 6565078, 6950000, 0, 0, 0⟩]
private def mask_g13_2_35 (i : Nat) : Bool := (i == 36)
private def pSt_g13_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (450450, 70281420, 25397790, 12982483470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_35 : checkProfileCanon true 35 13 2 ivs_g13_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_35) (mask := mask_g13_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_36.symm)
    (by intro i hi; unfold mask_g13_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_35_36.symm)
    (by decide +kernel)

private theorem hst_g13_2_36_36 : statsWU 269 87 45 = (448470, 69746820, 25283280, 12838141470) := groupStats_269_87_45
private def ivs_g13_2_36 : List AQInterval := [⟨36, 281, 2, 4684253, 6729531, 4154231002, 3378742724, 0⟩, ⟨36, 285, 2, 6729532, 6950000, 0, 0, 0⟩]
private def mask_g13_2_36 (i : Nat) : Bool := (i == 36)
private def pSt_g13_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (448470, 69746820, 25283280, 12838141470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_36 : checkProfileCanon true 36 13 2 ivs_g13_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_36) (mask := mask_g13_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_36.symm)
    (by intro i hi; unfold mask_g13_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_36_36.symm)
    (by decide +kernel)

private theorem hst_g13_2_37_36 : statsWU 268 87 45 = (446490, 69214200, 25168770, 12694866690) := groupStats_268_87_45
private def ivs_g13_2_37 : List AQInterval := [⟨36, 284, 2, 4815324, 6851794, 0, 0, 0⟩, ⟨36, 286, 2, 6851795, 6950000, 0, 0, 0⟩]
private def mask_g13_2_37 (i : Nat) : Bool := (i == 36)
private def pSt_g13_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (446490, 69214200, 25168770, 12694866690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_37 : checkProfileCanon true 37 13 2 ivs_g13_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_37) (mask := mask_g13_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_36.symm)
    (by intro i hi; unfold mask_g13_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_37_36.symm)
    (by decide +kernel)

private theorem hst_g13_2_38_36 : statsWU 267 87 45 = (444510, 68683560, 25054260, 12552655170) := groupStats_267_87_45
private def ivs_g13_2_38 : List AQInterval := [⟨36, 287, 2, 4946395, 6900387, 0, 0, 0⟩, ⟨36, 289, 2, 6900388, 6950000, 0, 0, 0⟩]
private def mask_g13_2_38 (i : Nat) : Bool := (i == 36)
private def pSt_g13_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (444510, 68683560, 25054260, 12552655170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_38 : checkProfileCanon true 38 13 2 ivs_g13_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_38) (mask := mask_g13_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_36.symm)
    (by intro i hi; unfold mask_g13_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_38_36.symm)
    (by decide +kernel)

private theorem hst_g13_2_39_36 : statsWU 266 87 45 = (442530, 68154900, 24939750, 12411502950) := groupStats_266_87_45
private def ivs_g13_2_39 : List AQInterval := [⟨36, 289, 2, 5077466, 6802292, 0, 0, 0⟩, ⟨36, 242, 1, 6802293, 6950000, 179673037368, 179004466257, 0⟩]
private def mask_g13_2_39 (i : Nat) : Bool := (i == 36)
private def pSt_g13_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (442530, 68154900, 24939750, 12411502950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_39 : checkProfileCanon true 39 13 2 ivs_g13_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_39) (mask := mask_g13_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_36.symm)
    (by intro i hi; unfold mask_g13_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_39_36.symm)
    (by decide +kernel)

private theorem hst_g13_2_40_36 : statsWU 265 87 45 = (440550, 67628220, 24825240, 12271406070) := groupStats_265_87_45
private theorem hst_g13_2_40_55 : statsWU 170 58 29 = (127800, 12648675, 4786160, 1476144675) := groupStats_170_58_29
private def ivs_g13_2_40 : List AQInterval := [⟨36, 284, 2, 5208537, 6278633, 0, 0, 0⟩, ⟨55, 177, 1, 6278634, 6950000, 0, 0, 0⟩]
private def mask_g13_2_40 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g13_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (440550, 67628220, 24825240, 12271406070)
  | 55 => (127800, 12648675, 4786160, 1476144675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_40 : checkProfileCanon true 40 13 2 ivs_g13_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_40) (mask := mask_g13_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_2_36.symm | inr hi => subst hi; exact hpT_g13_2_55.symm)
    (by intro i hi; unfold mask_g13_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_2_40_36.symm | inr hi => subst hi; exact hst_g13_2_40_55.symm)
    (by decide +kernel)

private theorem hst_g13_2_41_36 : statsWU 264 87 45 = (438570, 67103520, 24710730, 12132360570) := groupStats_264_87_45
private theorem hst_g13_2_41_55 : statsWU 169 58 29 = (126900, 12495675, 4751505, 1450134675) := groupStats_169_58_29
private def ivs_g13_2_41 : List AQInterval := [⟨36, 286, 2, 5339608, 5829783, 0, 0, 0⟩, ⟨55, 179, 1, 5829784, 6950000, 11510964324, 11386390576, 0⟩]
private def mask_g13_2_41 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g13_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (438570, 67103520, 24710730, 12132360570)
  | 55 => (126900, 12495675, 4751505, 1450134675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_41 : checkProfileCanon true 41 13 2 ivs_g13_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_41) (mask := mask_g13_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_2_36.symm | inr hi => subst hi; exact hpT_g13_2_55.symm)
    (by intro i hi; unfold mask_g13_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_2_41_36.symm | inr hi => subst hi; exact hst_g13_2_41_55.symm)
    (by decide +kernel)

private theorem hst_g13_2_42_42 : statsWU 313 90 45 = (569204, 101514571, 33313545, 21636973379) := groupStats_313_90_45
private def ivs_g13_2_42 : List AQInterval := [⟨42, 319, 2, 5470679, 6950000, 65213528416, 62603770374, 0⟩]
private def mask_g13_2_42 (i : Nat) : Bool := (i == 42)
private def pSt_g13_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (569204, 101514571, 33313545, 21636973379)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_42 : checkProfileCanon true 42 13 2 ivs_g13_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_42) (mask := mask_g13_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_42.symm)
    (by intro i hi; unfold mask_g13_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_42_42.symm)
    (by decide +kernel)

private theorem hst_g13_2_43_49 : statsWU 277 105 52 = (645381, 105644052, 43704171, 20181079134) := groupStats_277_105_52
private def ivs_g13_2_43 : List AQInterval := [⟨49, 294, 2, 5601750, 6950000, 71297734049, 69689958988, 0⟩]
private def mask_g13_2_43 (i : Nat) : Bool := (i == 49)
private def pSt_g13_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (645381, 105644052, 43704171, 20181079134)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_43 : checkProfileCanon true 43 13 2 ivs_g13_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_43) (mask := mask_g13_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_49.symm)
    (by intro i hi; unfold mask_g13_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_43_49.symm)
    (by decide +kernel)

private theorem hst_g13_2_44_49 : statsWU 276 105 52 = (642519, 104851278, 43504308, 19961480736) := groupStats_276_105_52
private def ivs_g13_2_44 : List AQInterval := [⟨49, 293, 2, 5732821, 6950000, 43345099536, 42286904395, 0⟩]
private def mask_g13_2_44 (i : Nat) : Bool := (i == 49)
private def pSt_g13_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (642519, 104851278, 43504308, 19961480736)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_44 : checkProfileCanon true 44 13 2 ivs_g13_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_44) (mask := mask_g13_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_49.symm)
    (by intro i hi; unfold mask_g13_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_44_49.symm)
    (by decide +kernel)

private theorem hst_g13_2_45_61 : statsWU 291 109 53 = (731025, 125494164, 51401403, 25166432862) := groupStats_291_109_53
private def ivs_g13_2_45 : List AQInterval := [⟨61, 307, 2, 5863892, 6950000, 115695310668, 109855038706, 0⟩]
private def mask_g13_2_45 (i : Nat) : Bool := (i == 61)
private def pSt_g13_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (731025, 125494164, 51401403, 25166432862)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_45 : checkProfileCanon true 45 13 2 ivs_g13_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_45) (mask := mask_g13_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_61.symm)
    (by intro i hi; unfold mask_g13_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_45_61.symm)
    (by decide +kernel)

private theorem hst_g13_2_46_61 : statsWU 290 109 53 = (727947, 124598466, 51178320, 24905784744) := groupStats_290_109_53
private def ivs_g13_2_46 : List AQInterval := [⟨61, 306, 2, 5994963, 6950000, 62412963238, 61109563105, 0⟩]
private def mask_g13_2_46 (i : Nat) : Bool := (i == 61)
private def pSt_g13_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (727947, 124598466, 51178320, 24905784744)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_46 : checkProfileCanon true 46 13 2 ivs_g13_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_46) (mask := mask_g13_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_61.symm)
    (by intro i hi; unfold mask_g13_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_46_61.symm)
    (by decide +kernel)

private theorem hst_g13_2_47_61 : statsWU 289 109 53 = (724869, 123705846, 50955237, 24646924944) := groupStats_289_109_53
private def ivs_g13_2_47 : List AQInterval := [⟨61, 305, 2, 6126034, 6950000, 53470303519, 51974026422, 0⟩]
private def mask_g13_2_47 (i : Nat) : Bool := (i == 61)
private def pSt_g13_2_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (724869, 123705846, 50955237, 24646924944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_47 : checkProfileCanon true 47 13 2 ivs_g13_2_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_47) (mask := mask_g13_2_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_61.symm)
    (by intro i hi; unfold mask_g13_2_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_47_61.symm)
    (by decide +kernel)

private theorem hst_g13_2_48_61 : statsWU 288 109 53 = (721791, 122816304, 50732154, 24389847306) := groupStats_288_109_53
private def ivs_g13_2_48 : List AQInterval := [⟨61, 305, 2, 6257105, 6950000, 28959910223, 27951161911, 0⟩]
private def mask_g13_2_48 (i : Nat) : Bool := (i == 61)
private def pSt_g13_2_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (721791, 122816304, 50732154, 24389847306)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_48 : checkProfileCanon true 48 13 2 ivs_g13_2_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_48) (mask := mask_g13_2_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_61.symm)
    (by intro i hi; unfold mask_g13_2_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_48_61.symm)
    (by decide +kernel)

private theorem hst_g13_2_49_55 : statsWU 161 58 29 = (119700, 11304075, 4474265, 1252887075) := groupStats_161_58_29
private def ivs_g13_2_49 : List AQInterval := [⟨55, 189, 1, 6388176, 6950000, 9208857783, 8894118043, 0⟩]
private def mask_g13_2_49 (i : Nat) : Bool := (i == 55)
private def pSt_g13_2_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (119700, 11304075, 4474265, 1252887075)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_49 : checkProfileCanon true 49 13 2 ivs_g13_2_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_49) (mask := mask_g13_2_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_55.symm)
    (by intro i hi; unfold mask_g13_2_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_49_55.symm)
    (by decide +kernel)

private theorem hst_g13_2_50_55 : statsWU 160 58 29 = (118800, 11159175, 4439610, 1229558175) := groupStats_160_58_29
private def ivs_g13_2_50 : List AQInterval := [⟨55, 188, 1, 6519247, 6950000, 953487282, 851131942, 0⟩]
private def mask_g13_2_50 (i : Nat) : Bool := (i == 55)
private def pSt_g13_2_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (118800, 11159175, 4439610, 1229558175)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_2_50 : checkProfileCanon true 50 13 2 ivs_g13_2_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_2) (ySt := yStLit) (pSt := pSt_g13_2_50) (mask := mask_g13_2_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_2_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_2_55.symm)
    (by intro i hi; unfold mask_g13_2_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_2_50_55.symm)
    (by decide +kernel)

theorem groupHi_13_2_ok (d : Nat) (hd1 : 11 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 13 2 ivs = true := by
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
  | 11 => exact ⟨ivs_g13_2_11, hpr_g13_2_11⟩
  | 12 => exact ⟨ivs_g13_2_12, hpr_g13_2_12⟩
  | 13 => exact ⟨ivs_g13_2_13, hpr_g13_2_13⟩
  | 14 => exact ⟨ivs_g13_2_14, hpr_g13_2_14⟩
  | 15 => exact ⟨ivs_g13_2_15, hpr_g13_2_15⟩
  | 16 => exact ⟨ivs_g13_2_16, hpr_g13_2_16⟩
  | 17 => exact ⟨ivs_g13_2_17, hpr_g13_2_17⟩
  | 18 => exact ⟨ivs_g13_2_18, hpr_g13_2_18⟩
  | 19 => exact ⟨ivs_g13_2_19, hpr_g13_2_19⟩
  | 20 => exact ⟨ivs_g13_2_20, hpr_g13_2_20⟩
  | 21 => exact ⟨ivs_g13_2_21, hpr_g13_2_21⟩
  | 22 => exact ⟨ivs_g13_2_22, hpr_g13_2_22⟩
  | 23 => exact ⟨ivs_g13_2_23, hpr_g13_2_23⟩
  | 24 => exact ⟨ivs_g13_2_24, hpr_g13_2_24⟩
  | 25 => exact ⟨ivs_g13_2_25, hpr_g13_2_25⟩
  | 26 => exact ⟨ivs_g13_2_26, hpr_g13_2_26⟩
  | 27 => exact ⟨ivs_g13_2_27, hpr_g13_2_27⟩
  | 28 => exact ⟨ivs_g13_2_28, hpr_g13_2_28⟩
  | 29 => exact ⟨ivs_g13_2_29, hpr_g13_2_29⟩
  | 30 => exact ⟨ivs_g13_2_30, hpr_g13_2_30⟩
  | 31 => exact ⟨ivs_g13_2_31, hpr_g13_2_31⟩
  | 32 => exact ⟨ivs_g13_2_32, hpr_g13_2_32⟩
  | 33 => exact ⟨ivs_g13_2_33, hpr_g13_2_33⟩
  | 34 => exact ⟨ivs_g13_2_34, hpr_g13_2_34⟩
  | 35 => exact ⟨ivs_g13_2_35, hpr_g13_2_35⟩
  | 36 => exact ⟨ivs_g13_2_36, hpr_g13_2_36⟩
  | 37 => exact ⟨ivs_g13_2_37, hpr_g13_2_37⟩
  | 38 => exact ⟨ivs_g13_2_38, hpr_g13_2_38⟩
  | 39 => exact ⟨ivs_g13_2_39, hpr_g13_2_39⟩
  | 40 => exact ⟨ivs_g13_2_40, hpr_g13_2_40⟩
  | 41 => exact ⟨ivs_g13_2_41, hpr_g13_2_41⟩
  | 42 => exact ⟨ivs_g13_2_42, hpr_g13_2_42⟩
  | 43 => exact ⟨ivs_g13_2_43, hpr_g13_2_43⟩
  | 44 => exact ⟨ivs_g13_2_44, hpr_g13_2_44⟩
  | 45 => exact ⟨ivs_g13_2_45, hpr_g13_2_45⟩
  | 46 => exact ⟨ivs_g13_2_46, hpr_g13_2_46⟩
  | 47 => exact ⟨ivs_g13_2_47, hpr_g13_2_47⟩
  | 48 => exact ⟨ivs_g13_2_48, hpr_g13_2_48⟩
  | 49 => exact ⟨ivs_g13_2_49, hpr_g13_2_49⟩
  | 50 => exact ⟨ivs_g13_2_50, hpr_g13_2_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
