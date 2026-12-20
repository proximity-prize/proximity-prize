import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup8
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

private abbrev pB_g13_5_5 := baseRank_75_38
private abbrev pT_g13_5_5 := tailRank_75_38
private theorem hpT_g13_5_5 : buildWUTables 75 38 = (pB_g13_5_5, pT_g13_5_5) := rank_eq_75_38
private abbrev pB_g13_5_14 := baseRank_66_31
private abbrev pT_g13_5_14 := tailRank_66_31
private theorem hpT_g13_5_14 : buildWUTables 66 31 = (pB_g13_5_14, pT_g13_5_14) := rank_eq_66_31
private abbrev pB_g13_5_18 := baseRank_53_25
private abbrev pT_g13_5_18 := tailRank_53_25
private theorem hpT_g13_5_18 : buildWUTables 53 25 = (pB_g13_5_18, pT_g13_5_18) := rank_eq_53_25
private abbrev pB_g13_5_36 := baseRank_87_42
private abbrev pT_g13_5_36 := tailRank_87_42
private theorem hpT_g13_5_36 : buildWUTables 87 42 = (pB_g13_5_36, pT_g13_5_36) := rank_eq_87_42
private abbrev pB_g13_5_49 := baseRank_105_49
private abbrev pT_g13_5_49 := tailRank_105_49
private theorem hpT_g13_5_49 : buildWUTables 105 49 = (pB_g13_5_49, pT_g13_5_49) := rank_eq_105_49
private abbrev pB_g13_5_51 := baseRank_80_38
private abbrev pT_g13_5_51 := tailRank_80_38
private theorem hpT_g13_5_51 : buildWUTables 80 38 = (pB_g13_5_51, pT_g13_5_51) := rank_eq_80_38
private abbrev pB_g13_5_55 := baseRank_58_26
private abbrev pT_g13_5_55 := tailRank_58_26
private theorem hpT_g13_5_55 : buildWUTables 58 26 = (pB_g13_5_55, pT_g13_5_55) := rank_eq_58_26
private abbrev pB_g13_5_61 := baseRank_109_50
private abbrev pT_g13_5_61 := tailRank_109_50
private theorem hpT_g13_5_61 : buildWUTables 109 50 = (pB_g13_5_61, pT_g13_5_61) := rank_eq_109_50
private def pTbl_g13_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g13_5_5, pT_g13_5_5)
  | 14 => (pB_g13_5_14, pT_g13_5_14)
  | 18 => (pB_g13_5_18, pT_g13_5_18)
  | 36 => (pB_g13_5_36, pT_g13_5_36)
  | 49 => (pB_g13_5_49, pT_g13_5_49)
  | 51 => (pB_g13_5_51, pT_g13_5_51)
  | 55 => (pB_g13_5_55, pT_g13_5_55)
  | 61 => (pB_g13_5_61, pT_g13_5_61)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g13_5_8_14 : statsWU 266 66 31 = (269568, 40189152, 11574816, 7247696352) := groupStats_266_66_31
private def ivs_g13_5_8 : List AQInterval := [⟨14, 217, 2, 1014265, 3996874, 73694136617, 72621658042, 0⟩, ⟨14, 200, 1, 3996875, 6950000, 0, 0, 0⟩]
private def mask_g13_5_8 (i : Nat) : Bool := (i == 14)
private def pSt_g13_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (269568, 40189152, 11574816, 7247696352)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_8 : checkProfileCanon true 8 13 5 ivs_g13_5_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_8) (mask := mask_g13_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_8_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_9_14 : statsWU 265 66 31 = (268416, 39882720, 11524400, 7166185440) := groupStats_265_66_31
private def ivs_g13_5_9 : List AQInterval := [⟨14, 219, 2, 1145336, 4286731, 59726233278, 59075790866, 0⟩, ⟨14, 201, 1, 4286732, 6950000, 0, 0, 0⟩]
private def mask_g13_5_9 (i : Nat) : Bool := (i == 14)
private def pSt_g13_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (268416, 39882720, 11524400, 7166185440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_9 : checkProfileCanon true 9 13 5 ivs_g13_5_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_9) (mask := mask_g13_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_9_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_10_14 : statsWU 264 66 31 = (267264, 39577440, 11473984, 7085286240) := groupStats_264_66_31
private def ivs_g13_5_10 : List AQInterval := [⟨14, 222, 2, 1276407, 4510142, 52438935539, 51852858532, 0⟩, ⟨14, 203, 1, 4510143, 6950000, 0, 0, 0⟩]
private def mask_g13_5_10 (i : Nat) : Bool := (i == 14)
private def pSt_g13_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (267264, 39577440, 11473984, 7085286240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_10 : checkProfileCanon true 10 13 5 ivs_g13_5_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_10) (mask := mask_g13_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_10_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_11_14 : statsWU 263 66 31 = (266112, 39273312, 11423568, 7004996448) := groupStats_263_66_31
private def ivs_g13_5_11 : List AQInterval := [⟨14, 224, 2, 1407478, 4693642, 43624641216, 43093782230, 0⟩, ⟨14, 204, 1, 4693643, 6950000, 0, 0, 0⟩]
private def mask_g13_5_11 (i : Nat) : Bool := (i == 14)
private def pSt_g13_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (266112, 39273312, 11423568, 7004996448)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_11 : checkProfileCanon true 11 13 5 ivs_g13_5_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_11) (mask := mask_g13_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_11_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_12_14 : statsWU 262 66 31 = (264960, 38970336, 11373152, 6925313760) := groupStats_262_66_31
private def ivs_g13_5_12 : List AQInterval := [⟨14, 226, 2, 1538549, 4857153, 35773075402, 35258580780, 0⟩, ⟨14, 205, 1, 4857154, 6950000, 0, 0, 0⟩]
private def mask_g13_5_12 (i : Nat) : Bool := (i == 14)
private def pSt_g13_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (264960, 38970336, 11373152, 6925313760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_12 : checkProfileCanon true 12 13 5 ivs_g13_5_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_12) (mask := mask_g13_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_12_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_13_14 : statsWU 261 66 31 = (263808, 38668512, 11322736, 6846235872) := groupStats_261_66_31
private def ivs_g13_5_13 : List AQInterval := [⟨14, 228, 2, 1669620, 5002079, 28798128092, 28260644081, 0⟩, ⟨14, 205, 1, 5002080, 6950000, 0, 0, 0⟩]
private def mask_g13_5_13 (i : Nat) : Bool := (i == 14)
private def pSt_g13_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (263808, 38668512, 11322736, 6846235872)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_13 : checkProfileCanon true 13 13 5 ivs_g13_5_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_13) (mask := mask_g13_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_13_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_14_14 : statsWU 260 66 31 = (262656, 38367840, 11272320, 6767760480) := groupStats_260_66_31
private def ivs_g13_5_14 : List AQInterval := [⟨14, 229, 2, 1800691, 5133540, 19074614658, 18637595070, 0⟩, ⟨14, 206, 1, 5133541, 6950000, 0, 0, 0⟩]
private def mask_g13_5_14 (i : Nat) : Bool := (i == 14)
private def pSt_g13_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (262656, 38367840, 11272320, 6767760480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_14 : checkProfileCanon true 14 13 5 ivs_g13_5_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_14) (mask := mask_g13_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_14_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_15_14 : statsWU 259 66 31 = (261504, 38068320, 11221904, 6689885280) := groupStats_259_66_31
private def ivs_g13_5_15 : List AQInterval := [⟨14, 231, 2, 1931762, 5251659, 13390782685, 12942345709, 0⟩, ⟨14, 207, 1, 5251660, 6950000, 0, 0, 0⟩]
private def mask_g13_5_15 (i : Nat) : Bool := (i == 14)
private def pSt_g13_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261504, 38068320, 11221904, 6689885280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_15 : checkProfileCanon true 15 13 5 ivs_g13_5_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_15) (mask := mask_g13_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_15_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_16_14 : statsWU 258 66 31 = (260352, 37769952, 11171488, 6612607968) := groupStats_258_66_31
private def ivs_g13_5_16 : List AQInterval := [⟨14, 232, 2, 2062833, 5360209, 4782202580, 4374564389, 0⟩, ⟨14, 207, 1, 5360210, 6950000, 0, 0, 0⟩]
private def mask_g13_5_16 (i : Nat) : Bool := (i == 14)
private def pSt_g13_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260352, 37769952, 11171488, 6612607968)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_16 : checkProfileCanon true 16 13 5 ivs_g13_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_16) (mask := mask_g13_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_16_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_17_14 : statsWU 257 66 31 = (259200, 37472736, 11121072, 6535926240) := groupStats_257_66_31
private def ivs_g13_5_17 : List AQInterval := [⟨14, 234, 2, 2193904, 5450507, 43275990, 0, 0⟩, ⟨14, 208, 1, 5450508, 6950000, 0, 0, 0⟩]
private def mask_g13_5_17 (i : Nat) : Bool := (i == 14)
private def pSt_g13_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259200, 37472736, 11121072, 6535926240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_17 : checkProfileCanon true 17 13 5 ivs_g13_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_17) (mask := mask_g13_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_17_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_18_14 : statsWU 256 66 31 = (258048, 37176672, 11070656, 6459837792) := groupStats_256_66_31
private def ivs_g13_5_18 : List AQInterval := [⟨14, 237, 2, 2324975, 5494510, 0, 0, 0⟩, ⟨14, 208, 1, 5494511, 6950000, 0, 0, 0⟩]
private def mask_g13_5_18 (i : Nat) : Bool := (i == 14)
private def pSt_g13_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258048, 37176672, 11070656, 6459837792)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_18 : checkProfileCanon true 18 13 5 ivs_g13_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_18) (mask := mask_g13_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_18_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_19_14 : statsWU 255 66 31 = (256896, 36881760, 11020240, 6384340320) := groupStats_255_66_31
private def ivs_g13_5_19 : List AQInterval := [⟨14, 239, 2, 2456046, 5442712, 0, 0, 0⟩, ⟨14, 208, 1, 5442713, 6950000, 0, 0, 0⟩]
private def mask_g13_5_19 (i : Nat) : Bool := (i == 14)
private def pSt_g13_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (256896, 36881760, 11020240, 6384340320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_19 : checkProfileCanon true 19 13 5 ivs_g13_5_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_19) (mask := mask_g13_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_19_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_20_14 : statsWU 254 66 31 = (255744, 36588000, 10969824, 6309431520) := groupStats_254_66_31
private def ivs_g13_5_20 : List AQInterval := [⟨14, 240, 2, 2587117, 5260977, 0, 0, 0⟩, ⟨14, 207, 1, 5260978, 6950000, 0, 0, 0⟩]
private def mask_g13_5_20 (i : Nat) : Bool := (i == 14)
private def pSt_g13_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (255744, 36588000, 10969824, 6309431520)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_20 : checkProfileCanon true 20 13 5 ivs_g13_5_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_20) (mask := mask_g13_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_20_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_21_14 : statsWU 253 66 31 = (254592, 36295392, 10919408, 6235109088) := groupStats_253_66_31
private def ivs_g13_5_21 : List AQInterval := [⟨14, 235, 2, 2718188, 4785648, 0, 0, 0⟩, ⟨14, 204, 1, 4785649, 6950000, 19918853065, 19799499316, 0⟩]
private def mask_g13_5_21 (i : Nat) : Bool := (i == 14)
private def pSt_g13_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (254592, 36295392, 10919408, 6235109088)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_21 : checkProfileCanon true 21 13 5 ivs_g13_5_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_21) (mask := mask_g13_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_21_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_22_5 : statsWU 262 75 38 = (334191, 49862137, 16287921, 8896828109) := groupStats_262_75_38
private def ivs_g13_5_22 : List AQInterval := [⟨5, 246, 2, 2849259, 4969112, 39821453362, 39112838688, 0⟩, ⟨5, 213, 1, 4969113, 6950000, 128214860720, 128026767225, 0⟩]
private def mask_g13_5_22 (i : Nat) : Bool := (i == 5)
private def pSt_g13_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334191, 49862137, 16287921, 8896828109)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_22 : checkProfileCanon true 22 13 5 ivs_g13_5_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_22) (mask := mask_g13_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_5.symm)
    (by intro i hi; unfold mask_g13_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_22_5.symm)
    (by decide +kernel)

private theorem hst_g13_5_23_5 : statsWU 261 75 38 = (332709, 49473853, 16214068, 8795097701) := groupStats_261_75_38
private def ivs_g13_5_23 : List AQInterval := [⟨5, 248, 2, 2980330, 5140511, 29207584821, 28589745307, 0⟩, ⟨5, 214, 1, 5140512, 6950000, 111030266363, 110850015551, 0⟩]
private def mask_g13_5_23 (i : Nat) : Bool := (i == 5)
private def pSt_g13_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332709, 49473853, 16214068, 8795097701)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_23 : checkProfileCanon true 23 13 5 ivs_g13_5_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_23) (mask := mask_g13_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_5.symm)
    (by intro i hi; unfold mask_g13_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_23_5.symm)
    (by decide +kernel)

private theorem hst_g13_5_24_5 : statsWU 260 75 38 = (331227, 49087051, 16140215, 8694142379) := groupStats_260_75_38
private def ivs_g13_5_24 : List AQInterval := [⟨5, 250, 2, 3111401, 5291365, 19850892496, 19306147828, 0⟩, ⟨5, 215, 1, 5291366, 6950000, 98554080883, 98374074420, 0⟩]
private def mask_g13_5_24 (i : Nat) : Bool := (i == 5)
private def pSt_g13_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331227, 49087051, 16140215, 8694142379)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_24 : checkProfileCanon true 24 13 5 ivs_g13_5_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_24) (mask := mask_g13_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_5.symm)
    (by intro i hi; unfold mask_g13_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_24_5.symm)
    (by decide +kernel)

private theorem hst_g13_5_25_5 : statsWU 259 75 38 = (329745, 48701731, 16066362, 8593959179) := groupStats_259_75_38
private def ivs_g13_5_25 : List AQInterval := [⟨5, 252, 2, 3242472, 5425022, 11417706640, 10911408025, 0⟩, ⟨5, 216, 1, 5425023, 6950000, 89394965919, 89217593761, 0⟩]
private def mask_g13_5_25 (i : Nat) : Bool := (i == 5)
private def pSt_g13_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329745, 48701731, 16066362, 8593959179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_25 : checkProfileCanon true 25 13 5 ivs_g13_5_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_25) (mask := mask_g13_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_5.symm)
    (by intro i hi; unfold mask_g13_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_25_5.symm)
    (by decide +kernel)

private theorem hst_g13_5_26_51 : statsWU 274 80 38 = (394095, 61637576, 20459127, 11509081064) := groupStats_274_80_38
private def ivs_g13_5_26 : List AQInterval := [⟨51, 259, 2, 3373543, 4935387, 77381412532, 71035466523, 0⟩, ⟨51, 279, 2, 4935388, 6882168, 0, 0, 0⟩, ⟨51, 281, 2, 6882169, 6950000, 0, 0, 0⟩]
private def mask_g13_5_26 (i : Nat) : Bool := (i == 51)
private def pSt_g13_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (394095, 61637576, 20459127, 11509081064)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_26 : checkProfileCanon true 26 13 5 ivs_g13_5_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_26) (mask := mask_g13_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_51.symm)
    (by intro i hi; unfold mask_g13_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_26_51.symm)
    (by decide +kernel)

private theorem hst_g13_5_27_51 : statsWU 273 80 38 = (392418, 61178078, 20370064, 11383178612) := groupStats_273_80_38
private def ivs_g13_5_27 : List AQInterval := [⟨51, 263, 2, 3504614, 5384946, 55945545182, 54867220937, 0⟩, ⟨51, 282, 2, 5384947, 6950000, 0, 0, 0⟩]
private def mask_g13_5_27 (i : Nat) : Bool := (i == 51)
private def pSt_g13_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (392418, 61178078, 20370064, 11383178612)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_27 : checkProfileCanon true 27 13 5 ivs_g13_5_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_27) (mask := mask_g13_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_51.symm)
    (by intro i hi; unfold mask_g13_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_27_51.symm)
    (by decide +kernel)

private theorem hst_g13_5_28_51 : statsWU 272 80 38 = (390741, 60720257, 20281001, 11258193479) := groupStats_272_80_38
private def ivs_g13_5_28 : List AQInterval := [⟨51, 265, 2, 3635685, 5600060, 40755444458, 39862097342, 0⟩, ⟨51, 284, 2, 5600061, 6950000, 0, 0, 0⟩]
private def mask_g13_5_28 (i : Nat) : Bool := (i == 51)
private def pSt_g13_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (390741, 60720257, 20281001, 11258193479)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_28 : checkProfileCanon true 28 13 5 ivs_g13_5_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_28) (mask := mask_g13_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_51.symm)
    (by intro i hi; unfold mask_g13_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_28_51.symm)
    (by decide +kernel)

private theorem hst_g13_5_29_51 : statsWU 271 80 38 = (389064, 60264113, 20191938, 11134122311) := groupStats_271_80_38
private def ivs_g13_5_29 : List AQInterval := [⟨51, 267, 2, 3766756, 5778772, 28256164210, 27498531757, 0⟩, ⟨51, 232, 1, 5778773, 6950000, 180128977941, 179667755824, 0⟩]
private def mask_g13_5_29 (i : Nat) : Bool := (i == 51)
private def pSt_g13_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389064, 60264113, 20191938, 11134122311)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_29 : checkProfileCanon true 29 13 5 ivs_g13_5_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_29) (mask := mask_g13_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_51.symm)
    (by intro i hi; unfold mask_g13_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_29_51.symm)
    (by decide +kernel)

private theorem hst_g13_5_30_51 : statsWU 270 80 38 = (387387, 59809646, 20102875, 11010961754) := groupStats_270_80_38
private def ivs_g13_5_30 : List AQInterval := [⟨51, 269, 2, 3897827, 5934096, 17467598896, 16814199422, 0⟩, ⟨51, 232, 1, 5934097, 6950000, 167507998145, 167081292604, 0⟩]
private def mask_g13_5_30 (i : Nat) : Bool := (i == 51)
private def pSt_g13_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (387387, 59809646, 20102875, 11010961754)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_30 : checkProfileCanon true 30 13 5 ivs_g13_5_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_30) (mask := mask_g13_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_51.symm)
    (by intro i hi; unfold mask_g13_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_30_51.symm)
    (by decide +kernel)

private theorem hst_g13_5_31_51 : statsWU 269 80 38 = (385710, 59356856, 20013812, 10888708454) := groupStats_269_80_38
private def ivs_g13_5_31 : List AQInterval := [⟨51, 271, 2, 4028898, 6073149, 7839879416, 7269371167, 0⟩, ⟨51, 232, 1, 6073150, 6950000, 163277118496, 162883425623, 0⟩]
private def mask_g13_5_31 (i : Nat) : Bool := (i == 51)
private def pSt_g13_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (385710, 59356856, 20013812, 10888708454)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_31 : checkProfileCanon true 31 13 5 ivs_g13_5_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_31) (mask := mask_g13_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_51.symm)
    (by intro i hi; unfold mask_g13_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_31_51.symm)
    (by decide +kernel)

private theorem hst_g13_5_32_51 : statsWU 268 80 38 = (384033, 58905743, 19924749, 10767359057) := groupStats_268_80_38
private def ivs_g13_5_32 : List AQInterval := [⟨51, 273, 2, 4159969, 6180559, 0, 0, 0⟩, ⟨51, 233, 1, 6180560, 6950000, 149402026627, 149024230264, 0⟩]
private def mask_g13_5_32 (i : Nat) : Bool := (i == 51)
private def pSt_g13_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (384033, 58905743, 19924749, 10767359057)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_32 : checkProfileCanon true 32 13 5 ivs_g13_5_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_32) (mask := mask_g13_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_51.symm)
    (by intro i hi; unfold mask_g13_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_32_51.symm)
    (by decide +kernel)

private theorem hst_g13_5_33_51 : statsWU 267 80 38 = (382356, 58456307, 19835686, 10646910209) := groupStats_267_80_38
private def ivs_g13_5_33 : List AQInterval := [⟨51, 276, 2, 4291040, 6210134, 0, 0, 0⟩, ⟨51, 234, 1, 6210135, 6950000, 167898837784, 167283573587, 0⟩]
private def mask_g13_5_33 (i : Nat) : Bool := (i == 51)
private def pSt_g13_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (382356, 58456307, 19835686, 10646910209)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_33 : checkProfileCanon true 33 13 5 ivs_g13_5_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_33) (mask := mask_g13_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_51.symm)
    (by intro i hi; unfold mask_g13_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_33_51.symm)
    (by decide +kernel)

private theorem hst_g13_5_34_36 : statsWU 271 87 42 = (451973, 70746137, 25472770, 13114607797) := groupStats_271_87_42
private def ivs_g13_5_34 : List AQInterval := [⟨36, 278, 2, 4422111, 6376856, 36336741571, 35332257268, 0⟩, ⟨36, 283, 2, 6376857, 6950000, 0, 0, 0⟩]
private def mask_g13_5_34 (i : Nat) : Bool := (i == 36)
private def pSt_g13_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (451973, 70746137, 25472770, 13114607797)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_34 : checkProfileCanon true 34 13 5 ivs_g13_5_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_34) (mask := mask_g13_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_36.symm)
    (by intro i hi; unfold mask_g13_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_34_36.symm)
    (by decide +kernel)

private theorem hst_g13_5_35_36 : statsWU 270 87 42 = (449995, 70210099, 25358433, 12969341499) := groupStats_270_87_42
private def ivs_g13_5_35 : List AQInterval := [⟨36, 280, 2, 4553182, 6578470, 19637629632, 18804540903, 0⟩, ⟨36, 284, 2, 6578471, 6950000, 0, 0, 0⟩]
private def mask_g13_5_35 (i : Nat) : Bool := (i == 36)
private def pSt_g13_5_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (449995, 70210099, 25358433, 12969341499)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_35 : checkProfileCanon true 35 13 5 ivs_g13_5_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_35) (mask := mask_g13_5_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_36.symm)
    (by intro i hi; unfold mask_g13_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_35_36.symm)
    (by decide +kernel)

private theorem hst_g13_5_36_36 : statsWU 269 87 42 = (448017, 69676039, 25244096, 12825145299) := groupStats_269_87_42
private def ivs_g13_5_36 : List AQInterval := [⟨36, 282, 2, 4684253, 6735231, 6759735928, 5974465910, 0⟩, ⟨36, 285, 2, 6735232, 6950000, 0, 0, 0⟩]
private def mask_g13_5_36 (i : Nat) : Bool := (i == 36)
private def pSt_g13_5_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (448017, 69676039, 25244096, 12825145299)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_36 : checkProfileCanon true 36 13 5 ivs_g13_5_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_36) (mask := mask_g13_5_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_36.symm)
    (by intro i hi; unfold mask_g13_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_36_36.symm)
    (by decide +kernel)

private theorem hst_g13_5_37_36 : statsWU 268 87 42 = (446039, 69143957, 25129759, 12682015241) := groupStats_268_87_42
private def ivs_g13_5_37 : List AQInterval := [⟨36, 285, 2, 4815324, 6850792, 2539601565, 1872361377, 0⟩, ⟨36, 287, 2, 6850793, 6950000, 0, 0, 0⟩]
private def mask_g13_5_37 (i : Nat) : Bool := (i == 36)
private def pSt_g13_5_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (446039, 69143957, 25129759, 12682015241)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_37 : checkProfileCanon true 37 13 5 ivs_g13_5_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_37) (mask := mask_g13_5_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_36.symm)
    (by intro i hi; unfold mask_g13_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_37_36.symm)
    (by decide +kernel)

private theorem hst_g13_5_38_36 : statsWU 267 87 42 = (444061, 68613853, 25015422, 12539947369) := groupStats_267_87_42
private def ivs_g13_5_38 : List AQInterval := [⟨36, 288, 2, 4946395, 6865375, 2348286144, 1687256244, 0⟩, ⟨36, 290, 2, 6865376, 6950000, 0, 0, 0⟩]
private def mask_g13_5_38 (i : Nat) : Bool := (i == 36)
private def pSt_g13_5_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (444061, 68613853, 25015422, 12539947369)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_38 : checkProfileCanon true 38 13 5 ivs_g13_5_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_38) (mask := mask_g13_5_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_36.symm)
    (by intro i hi; unfold mask_g13_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_38_36.symm)
    (by decide +kernel)

private theorem hst_g13_5_39_5 : statsWU 245 75 38 = (308997, 43462861, 15032420, 7270807349) := groupStats_245_75_38
private theorem hst_g13_5_39_36 : statsWU 266 87 42 = (442083, 68085727, 24901085, 12398937727) := groupStats_266_87_42
private def ivs_g13_5_39 : List AQInterval := [⟨36, 288, 2, 5077466, 6694050, 0, 0, 0⟩, ⟨5, 223, 1, 6694051, 6950000, 52630748204, 52412479549, 0⟩]
private def mask_g13_5_39 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g13_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (308997, 43462861, 15032420, 7270807349)
  | 36 => (442083, 68085727, 24901085, 12398937727)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_39 : checkProfileCanon true 39 13 5 ivs_g13_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_39) (mask := mask_g13_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_5.symm | inr hi => subst hi; exact hpT_g13_5_36.symm)
    (by intro i hi; unfold mask_g13_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_39_5.symm | inr hi => subst hi; exact hst_g13_5_39_36.symm)
    (by decide +kernel)

private theorem hst_g13_5_40_36 : statsWU 265 87 42 = (440105, 67559579, 24786748, 12258982359) := groupStats_265_87_42
private theorem hst_g13_5_40_55 : statsWU 170 58 26 = (126522, 12521520, 4713894, 1461345138) := groupStats_170_58_26
private def ivs_g13_5_40 : List AQInterval := [⟨36, 284, 2, 5208537, 6071400, 0, 0, 0⟩, ⟨55, 178, 1, 6071401, 6950000, 0, 0, 0⟩]
private def mask_g13_5_40 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g13_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (440105, 67559579, 24786748, 12258982359)
  | 55 => (126522, 12521520, 4713894, 1461345138)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_40 : checkProfileCanon true 40 13 5 ivs_g13_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_40) (mask := mask_g13_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_36.symm | inr hi => subst hi; exact hpT_g13_5_55.symm)
    (by intro i hi; unfold mask_g13_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_40_36.symm | inr hi => subst hi; exact hst_g13_5_40_55.symm)
    (by decide +kernel)

private theorem hst_g13_5_41_18 : statsWU 150 53 25 = (93873, 8236696, 3201692, 849860544) := groupStats_150_53_25
private theorem hst_g13_5_41_36 : statsWU 264 87 42 = (438127, 67035409, 24672411, 12120077309) := groupStats_264_87_42
private def ivs_g13_5_41 : List AQInterval := [⟨36, 286, 2, 5339608, 5763150, 0, 0, 0⟩, ⟨18, 168, 1, 5763151, 6950000, 0, 0, 0⟩]
private def mask_g13_5_41 (i : Nat) : Bool := (i == 18) || ((i == 36))
private def pSt_g13_5_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 18 => (93873, 8236696, 3201692, 849860544)
  | 36 => (438127, 67035409, 24672411, 12120077309)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_41 : checkProfileCanon true 41 13 5 ivs_g13_5_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_41) (mask := mask_g13_5_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_18.symm | inr hi => subst hi; exact hpT_g13_5_36.symm)
    (by intro i hi; unfold mask_g13_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_41_18.symm | inr hi => subst hi; exact hst_g13_5_41_36.symm)
    (by decide +kernel)

private theorem hst_g13_5_42_49 : statsWU 278 105 49 = (645525, 105990550, 43623650, 20316425450) := groupStats_278_105_49
private def ivs_g13_5_42 : List AQInterval := [⟨49, 295, 2, 5470679, 6950000, 91995447017, 89212974510, 0⟩]
private def mask_g13_5_42 (i : Nat) : Bool := (i == 49)
private def pSt_g13_5_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (645525, 105990550, 43623650, 20316425450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_42 : checkProfileCanon true 42 13 5 ivs_g13_5_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_42) (mask := mask_g13_5_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_49.symm)
    (by intro i hi; unfold mask_g13_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_42_49.symm)
    (by decide +kernel)

private theorem hst_g13_5_43_49 : statsWU 277 105 49 = (642675, 105198250, 43425025, 20096166050) := groupStats_277_105_49
private def ivs_g13_5_43 : List AQInterval := [⟨49, 293, 2, 5601750, 6950000, 56224501023, 54654316715, 0⟩]
private def mask_g13_5_43 (i : Nat) : Bool := (i == 49)
private def pSt_g13_5_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (642675, 105198250, 43425025, 20096166050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_43 : checkProfileCanon true 43 13 5 ivs_g13_5_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_43) (mask := mask_g13_5_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_49.symm)
    (by intro i hi; unfold mask_g13_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_43_49.symm)
    (by decide +kernel)

private theorem hst_g13_5_44_61 : statsWU 292 109 50 = (729810, 125649210, 51168300, 25279672860) := groupStats_292_109_50
private def ivs_g13_5_44 : List AQInterval := [⟨61, 307, 2, 5732821, 6950000, 104214874306, 102280235394, 0⟩]
private def mask_g13_5_44 (i : Nat) : Bool := (i == 61)
private def pSt_g13_5_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (729810, 125649210, 51168300, 25279672860)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_44 : checkProfileCanon true 44 13 5 ivs_g13_5_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_44) (mask := mask_g13_5_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_61.symm)
    (by intro i hi; unfold mask_g13_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_44_61.symm)
    (by decide +kernel)

private theorem hst_g13_5_45_61 : statsWU 291 109 50 = (726750, 124755690, 50947130, 25018765020) := groupStats_291_109_50
private def ivs_g13_5_45 : List AQInterval := [⟨61, 305, 2, 5863892, 6950000, 94361460143, 90010249940, 0⟩]
private def mask_g13_5_45 (i : Nat) : Bool := (i == 61)
private def pSt_g13_5_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (726750, 124755690, 50947130, 25018765020)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_45 : checkProfileCanon true 45 13 5 ivs_g13_5_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_45) (mask := mask_g13_5_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_61.symm)
    (by intro i hi; unfold mask_g13_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_45_61.symm)
    (by decide +kernel)

private theorem hst_g13_5_46_61 : statsWU 290 109 50 = (723690, 123865230, 50725960, 24759641160) := groupStats_290_109_50
private def ivs_g13_5_46 : List AQInterval := [⟨61, 305, 2, 5994963, 6950000, 39877285352, 38801693182, 0⟩]
private def mask_g13_5_46 (i : Nat) : Bool := (i == 61)
private def pSt_g13_5_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (723690, 123865230, 50725960, 24759641160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_46 : checkProfileCanon true 46 13 5 ivs_g13_5_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_46) (mask := mask_g13_5_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_61.symm)
    (by intro i hi; unfold mask_g13_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_46_61.symm)
    (by decide +kernel)

private theorem hst_g13_5_47_61 : statsWU 289 109 50 = (720630, 122977830, 50504790, 24502295160) := groupStats_289_109_50
private def ivs_g13_5_47 : List AQInterval := [⟨61, 305, 2, 6126034, 6950000, 18688848169, 17580617387, 0⟩]
private def mask_g13_5_47 (i : Nat) : Bool := (i == 61)
private def pSt_g13_5_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (720630, 122977830, 50504790, 24502295160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_47 : checkProfileCanon true 47 13 5 ivs_g13_5_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_47) (mask := mask_g13_5_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_61.symm)
    (by intro i hi; unfold mask_g13_5_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_47_61.symm)
    (by decide +kernel)

private theorem hst_g13_5_48_61 : statsWU 288 109 50 = (717570, 122093490, 50283620, 24246720900) := groupStats_288_109_50
private def ivs_g13_5_48 : List AQInterval := [⟨61, 305, 2, 6257105, 6950000, 6167155984, 5446485387, 0⟩]
private def mask_g13_5_48 (i : Nat) : Bool := (i == 61)
private def pSt_g13_5_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (717570, 122093490, 50283620, 24246720900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_48 : checkProfileCanon true 48 13 5 ivs_g13_5_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_48) (mask := mask_g13_5_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_61.symm)
    (by intro i hi; unfold mask_g13_5_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_48_61.symm)
    (by decide +kernel)

private theorem hst_g13_5_49_55 : statsWU 161 58 26 = (118503, 11190366, 4406580, 1240320114) := groupStats_161_58_26
private def ivs_g13_5_49 : List AQInterval := [⟨55, 188, 1, 6388176, 6950000, 1904039007, 1800441659, 0⟩]
private def mask_g13_5_49 (i : Nat) : Bool := (i == 55)
private def pSt_g13_5_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (118503, 11190366, 4406580, 1240320114)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_49 : checkProfileCanon true 49 13 5 ivs_g13_5_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_49) (mask := mask_g13_5_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_55.symm)
    (by intro i hi; unfold mask_g13_5_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_49_55.symm)
    (by decide +kernel)

private theorem hst_g13_5_50_55 : statsWU 160 58 26 = (117612, 11046915, 4372434, 1217224503) := groupStats_160_58_26
private def ivs_g13_5_50 : List AQInterval := [⟨55, 187, 1, 6519247, 6950000, 1262305342, 1177826106, 0⟩]
private def mask_g13_5_50 (i : Nat) : Bool := (i == 55)
private def pSt_g13_5_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (117612, 11046915, 4372434, 1217224503)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_50 : checkProfileCanon true 50 13 5 ivs_g13_5_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_50) (mask := mask_g13_5_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_55.symm)
    (by intro i hi; unfold mask_g13_5_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_50_55.symm)
    (by decide +kernel)

theorem groupHi_13_5_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 13 5 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g13_5_8, hpr_g13_5_8⟩
  | 9 => exact ⟨ivs_g13_5_9, hpr_g13_5_9⟩
  | 10 => exact ⟨ivs_g13_5_10, hpr_g13_5_10⟩
  | 11 => exact ⟨ivs_g13_5_11, hpr_g13_5_11⟩
  | 12 => exact ⟨ivs_g13_5_12, hpr_g13_5_12⟩
  | 13 => exact ⟨ivs_g13_5_13, hpr_g13_5_13⟩
  | 14 => exact ⟨ivs_g13_5_14, hpr_g13_5_14⟩
  | 15 => exact ⟨ivs_g13_5_15, hpr_g13_5_15⟩
  | 16 => exact ⟨ivs_g13_5_16, hpr_g13_5_16⟩
  | 17 => exact ⟨ivs_g13_5_17, hpr_g13_5_17⟩
  | 18 => exact ⟨ivs_g13_5_18, hpr_g13_5_18⟩
  | 19 => exact ⟨ivs_g13_5_19, hpr_g13_5_19⟩
  | 20 => exact ⟨ivs_g13_5_20, hpr_g13_5_20⟩
  | 21 => exact ⟨ivs_g13_5_21, hpr_g13_5_21⟩
  | 22 => exact ⟨ivs_g13_5_22, hpr_g13_5_22⟩
  | 23 => exact ⟨ivs_g13_5_23, hpr_g13_5_23⟩
  | 24 => exact ⟨ivs_g13_5_24, hpr_g13_5_24⟩
  | 25 => exact ⟨ivs_g13_5_25, hpr_g13_5_25⟩
  | 26 => exact ⟨ivs_g13_5_26, hpr_g13_5_26⟩
  | 27 => exact ⟨ivs_g13_5_27, hpr_g13_5_27⟩
  | 28 => exact ⟨ivs_g13_5_28, hpr_g13_5_28⟩
  | 29 => exact ⟨ivs_g13_5_29, hpr_g13_5_29⟩
  | 30 => exact ⟨ivs_g13_5_30, hpr_g13_5_30⟩
  | 31 => exact ⟨ivs_g13_5_31, hpr_g13_5_31⟩
  | 32 => exact ⟨ivs_g13_5_32, hpr_g13_5_32⟩
  | 33 => exact ⟨ivs_g13_5_33, hpr_g13_5_33⟩
  | 34 => exact ⟨ivs_g13_5_34, hpr_g13_5_34⟩
  | 35 => exact ⟨ivs_g13_5_35, hpr_g13_5_35⟩
  | 36 => exact ⟨ivs_g13_5_36, hpr_g13_5_36⟩
  | 37 => exact ⟨ivs_g13_5_37, hpr_g13_5_37⟩
  | 38 => exact ⟨ivs_g13_5_38, hpr_g13_5_38⟩
  | 39 => exact ⟨ivs_g13_5_39, hpr_g13_5_39⟩
  | 40 => exact ⟨ivs_g13_5_40, hpr_g13_5_40⟩
  | 41 => exact ⟨ivs_g13_5_41, hpr_g13_5_41⟩
  | 42 => exact ⟨ivs_g13_5_42, hpr_g13_5_42⟩
  | 43 => exact ⟨ivs_g13_5_43, hpr_g13_5_43⟩
  | 44 => exact ⟨ivs_g13_5_44, hpr_g13_5_44⟩
  | 45 => exact ⟨ivs_g13_5_45, hpr_g13_5_45⟩
  | 46 => exact ⟨ivs_g13_5_46, hpr_g13_5_46⟩
  | 47 => exact ⟨ivs_g13_5_47, hpr_g13_5_47⟩
  | 48 => exact ⟨ivs_g13_5_48, hpr_g13_5_48⟩
  | 49 => exact ⟨ivs_g13_5_49, hpr_g13_5_49⟩
  | 50 => exact ⟨ivs_g13_5_50, hpr_g13_5_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
