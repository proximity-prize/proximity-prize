import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup7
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

private abbrev pB_g10_5_0 := baseRank_61_27
private abbrev pT_g10_5_0 := tailRank_61_27
private theorem hpT_g10_5_0 : buildWUTables 61 27 = (pB_g10_5_0, pT_g10_5_0) := rank_eq_61_27
private abbrev pB_g10_5_5 := baseRank_78_38
private abbrev pT_g10_5_5 := tailRank_78_38
private theorem hpT_g10_5_5 : buildWUTables 78 38 = (pB_g10_5_5, pT_g10_5_5) := rank_eq_78_38
private abbrev pB_g10_5_14 := baseRank_69_31
private abbrev pT_g10_5_14 := tailRank_69_31
private theorem hpT_g10_5_14 : buildWUTables 69 31 = (pB_g10_5_14, pT_g10_5_14) := rank_eq_69_31
private abbrev pB_g10_5_19 := baseRank_74_33
private abbrev pT_g10_5_19 := tailRank_74_33
private theorem hpT_g10_5_19 : buildWUTables 74 33 = (pB_g10_5_19, pT_g10_5_19) := rank_eq_74_33
private abbrev pB_g10_5_36 := baseRank_90_42
private abbrev pT_g10_5_36 := tailRank_90_42
private theorem hpT_g10_5_36 : buildWUTables 90 42 = (pB_g10_5_36, pT_g10_5_36) := rank_eq_90_42
private abbrev pB_g10_5_40 := baseRank_64_29
private abbrev pT_g10_5_40 := tailRank_64_29
private theorem hpT_g10_5_40 : buildWUTables 64 29 = (pB_g10_5_40, pT_g10_5_40) := rank_eq_64_29
private abbrev pB_g10_5_42 := baseRank_93_42
private abbrev pT_g10_5_42 := tailRank_93_42
private theorem hpT_g10_5_42 : buildWUTables 93 42 = (pB_g10_5_42, pT_g10_5_42) := rank_eq_93_42
private abbrev pB_g10_5_49 := baseRank_108_49
private abbrev pT_g10_5_49 := tailRank_108_49
private theorem hpT_g10_5_49 : buildWUTables 108 49 = (pB_g10_5_49, pT_g10_5_49) := rank_eq_108_49
private abbrev pB_g10_5_51 := baseRank_83_38
private abbrev pT_g10_5_51 := tailRank_83_38
private theorem hpT_g10_5_51 : buildWUTables 83 38 = (pB_g10_5_51, pT_g10_5_51) := rank_eq_83_38
private abbrev pB_g10_5_58 := baseRank_81_37
private abbrev pT_g10_5_58 := tailRank_81_37
private theorem hpT_g10_5_58 : buildWUTables 81 37 = (pB_g10_5_58, pT_g10_5_58) := rank_eq_81_37
private abbrev pB_g10_5_61 := baseRank_112_50
private abbrev pT_g10_5_61 := tailRank_112_50
private theorem hpT_g10_5_61 : buildWUTables 112 50 = (pB_g10_5_61, pT_g10_5_61) := rank_eq_112_50
private abbrev pB_g10_5_84 := baseRank_70_31
private abbrev pT_g10_5_84 := tailRank_70_31
private theorem hpT_g10_5_84 : buildWUTables 70 31 = (pB_g10_5_84, pT_g10_5_84) := rank_eq_70_31
private abbrev pB_g10_5_85 := baseRank_65_29
private abbrev pT_g10_5_85 := tailRank_65_29
private theorem hpT_g10_5_85 : buildWUTables 65 29 = (pB_g10_5_85, pT_g10_5_85) := rank_eq_65_29
private def pTbl_g10_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g10_5_0, pT_g10_5_0)
  | 5 => (pB_g10_5_5, pT_g10_5_5)
  | 14 => (pB_g10_5_14, pT_g10_5_14)
  | 19 => (pB_g10_5_19, pT_g10_5_19)
  | 36 => (pB_g10_5_36, pT_g10_5_36)
  | 40 => (pB_g10_5_40, pT_g10_5_40)
  | 42 => (pB_g10_5_42, pT_g10_5_42)
  | 49 => (pB_g10_5_49, pT_g10_5_49)
  | 51 => (pB_g10_5_51, pT_g10_5_51)
  | 58 => (pB_g10_5_58, pT_g10_5_58)
  | 61 => (pB_g10_5_61, pT_g10_5_61)
  | 84 => (pB_g10_5_84, pT_g10_5_84)
  | 85 => (pB_g10_5_85, pT_g10_5_85)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_5_5_14 : statsWU 269 69 31 = (293904, 44467696, 13145840, 8117355584) := groupStats_269_69_31
private def ivs_g10_5_5 : List AQInterval := [⟨14, 223, 3, 631342, 3155655, 29331012304, 28625302434, 0⟩, ⟨14, 225, 2, 3155656, 6950000, 0, 0, 0⟩]
private def mask_g10_5_5 (i : Nat) : Bool := (i == 14)
private def pSt_g10_5_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (293904, 44467696, 13145840, 8117355584)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_5 : checkProfileCanon true 5 10 5 ivs_g10_5_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_5) (mask := mask_g10_5_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_14.symm)
    (by intro i hi; unfold mask_g10_5_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_5_14.symm)
    (by decide +kernel)

private theorem hst_g10_5_6_14 : statsWU 268 69 31 = (292656, 44131984, 13088896, 8027049056) := groupStats_268_69_31
private def ivs_g10_5_6 : List AQInterval := [⟨14, 225, 3, 762413, 3284930, 16926941778, 16300990139, 0⟩, ⟨14, 226, 2, 3284931, 6950000, 0, 0, 0⟩]
private def mask_g10_5_6 (i : Nat) : Bool := (i == 14)
private def pSt_g10_5_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (292656, 44131984, 13088896, 8027049056)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_6 : checkProfileCanon true 6 10 5 ivs_g10_5_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_6) (mask := mask_g10_5_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_14.symm)
    (by intro i hi; unfold mask_g10_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_6_14.symm)
    (by decide +kernel)

private theorem hst_g10_5_7_14 : statsWU 267 69 31 = (291408, 43797520, 13031952, 7937412704) := groupStats_267_69_31
private def ivs_g10_5_7 : List AQInterval := [⟨14, 228, 3, 893484, 3399764, 9707143948, 9088036103, 0⟩, ⟨14, 227, 2, 3399765, 6950000, 0, 0, 0⟩]
private def mask_g10_5_7 (i : Nat) : Bool := (i == 14)
private def pSt_g10_5_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (291408, 43797520, 13031952, 7937412704)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_7 : checkProfileCanon true 7 10 5 ivs_g10_5_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_7) (mask := mask_g10_5_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_14.symm)
    (by intro i hi; unfold mask_g10_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_7_14.symm)
    (by decide +kernel)

private theorem hst_g10_5_8_14 : statsWU 266 69 31 = (290160, 43464304, 12975008, 7848444032) := groupStats_266_69_31
private def ivs_g10_5_8 : List AQInterval := [⟨14, 231, 3, 1024555, 3492222, 3691463826, 3063230318, 0⟩, ⟨14, 228, 2, 3492223, 6950000, 0, 0, 0⟩]
private def mask_g10_5_8 (i : Nat) : Bool := (i == 14)
private def pSt_g10_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (290160, 43464304, 12975008, 7848444032)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_8 : checkProfileCanon true 8 10 5 ivs_g10_5_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_8) (mask := mask_g10_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_14.symm)
    (by intro i hi; unfold mask_g10_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_8_14.symm)
    (by decide +kernel)

private theorem hst_g10_5_9_14 : statsWU 265 69 31 = (288912, 43132336, 12918064, 7760140544) := groupStats_265_69_31
private def ivs_g10_5_9 : List AQInterval := [⟨14, 234, 3, 1155626, 3527504, 0, 0, 0⟩, ⟨14, 229, 2, 3527505, 6950000, 0, 0, 0⟩]
private def mask_g10_5_9 (i : Nat) : Bool := (i == 14)
private def pSt_g10_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (288912, 43132336, 12918064, 7760140544)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_9 : checkProfileCanon true 9 10 5 ivs_g10_5_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_9) (mask := mask_g10_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_14.symm)
    (by intro i hi; unfold mask_g10_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_9_14.symm)
    (by decide +kernel)

private theorem hst_g10_5_10_14 : statsWU 264 69 31 = (287664, 42801616, 12861120, 7672499744) := groupStats_264_69_31
private def ivs_g10_5_10 : List AQInterval := [⟨14, 236, 3, 1286697, 3400381, 0, 0, 0⟩, ⟨14, 230, 2, 3400382, 6950000, 0, 0, 0⟩]
private def mask_g10_5_10 (i : Nat) : Bool := (i == 14)
private def pSt_g10_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (287664, 42801616, 12861120, 7672499744)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_10 : checkProfileCanon true 10 10 5 ivs_g10_5_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_10) (mask := mask_g10_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_14.symm)
    (by intro i hi; unfold mask_g10_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_10_14.symm)
    (by decide +kernel)

private theorem hst_g10_5_11_14 : statsWU 263 69 31 = (286416, 42472144, 12804176, 7585519136) := groupStats_263_69_31
private def ivs_g10_5_11 : List AQInterval := [⟨14, 229, 3, 1417768, 2984569, 0, 0, 0⟩, ⟨14, 194, 1, 2984570, 6950000, 148582247432, 148462291581, 0⟩]
private def mask_g10_5_11 (i : Nat) : Bool := (i == 14)
private def pSt_g10_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (286416, 42472144, 12804176, 7585519136)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_11 : checkProfileCanon true 11 10 5 ivs_g10_5_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_11) (mask := mask_g10_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_14.symm)
    (by intro i hi; unfold mask_g10_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_11_14.symm)
    (by decide +kernel)

private theorem hst_g10_5_12_5 : statsWU 272 78 38 = (374166, 57969613, 18963308, 10738299299) := groupStats_272_78_38
private def ivs_g10_5_12 : List AQInterval := [⟨5, 241, 3, 1548839, 3038311, 59675599675, 58439220597, 0⟩, ⟨5, 238, 2, 3038312, 5715129, 92763360151, 92254520441, 0⟩, ⟨5, 249, 2, 5715130, 6950000, 0, 0, 0⟩]
private def mask_g10_5_12 (i : Nat) : Bool := (i == 5)
private def pSt_g10_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (374166, 57969613, 18963308, 10738299299)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_12 : checkProfileCanon true 12 10 5 ivs_g10_5_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_12) (mask := mask_g10_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_5.symm)
    (by intro i hi; unfold mask_g10_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_12_5.symm)
    (by decide +kernel)

private theorem hst_g10_5_13_5 : statsWU 271 78 38 = (372567, 57534685, 18880446, 10619998883) := groupStats_271_78_38
private def ivs_g10_5_13 : List AQInterval := [⟨5, 244, 3, 1679910, 3239653, 41831969464, 40820118219, 0⟩, ⟨5, 242, 2, 3239654, 6010116, 87356677855, 86839869621, 0⟩, ⟨5, 253, 2, 6010117, 6950000, 0, 0, 0⟩]
private def mask_g10_5_13 (i : Nat) : Bool := (i == 5)
private def pSt_g10_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (372567, 57534685, 18880446, 10619998883)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_13 : checkProfileCanon true 13 10 5 ivs_g10_5_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_13) (mask := mask_g10_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_5.symm)
    (by intro i hi; unfold mask_g10_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_13_5.symm)
    (by decide +kernel)

private theorem hst_g10_5_14_5 : statsWU 270 78 38 = (370968, 57101356, 18797584, 10502566724) := groupStats_270_78_38
private def ivs_g10_5_14 : List AQInterval := [⟨5, 247, 3, 1810981, 3405049, 27445103578, 26596441257, 0⟩, ⟨5, 244, 2, 3405050, 6212823, 70979163695, 70466177046, 0⟩, ⟨5, 255, 2, 6212824, 6950000, 0, 0, 0⟩]
private def mask_g10_5_14 (i : Nat) : Bool := (i == 5)
private def pSt_g10_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (370968, 57101356, 18797584, 10502566724)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_14 : checkProfileCanon true 14 10 5 ivs_g10_5_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_14) (mask := mask_g10_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_5.symm)
    (by intro i hi; unfold mask_g10_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_14_5.symm)
    (by decide +kernel)

private theorem hst_g10_5_15_51 : statsWU 285 83 38 = (438633, 71335121, 23578204, 13852631429) := groupStats_285_83_38
private def ivs_g10_5_15 : List AQInterval := [⟨51, 257, 3, 1942052, 3251911, 75653911871, 74098754297, 0⟩, ⟨51, 249, 2, 3251912, 5398593, 148259807701, 147267959570, 0⟩, ⟨51, 259, 2, 5398594, 6950000, 0, 0, 0⟩]
private def mask_g10_5_15 (i : Nat) : Bool := (i == 51)
private def pSt_g10_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (438633, 71335121, 23578204, 13852631429)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_15 : checkProfileCanon true 15 10 5 ivs_g10_5_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_15) (mask := mask_g10_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_15_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_16_51 : statsWU 284 83 38 = (436839, 70823831, 23479547, 13706913779) := groupStats_284_83_38
private def ivs_g10_5_16 : List AQInterval := [⟨51, 262, 3, 2073123, 3506443, 60856353642, 59560341274, 0⟩, ⟨51, 254, 2, 3506444, 5929437, 119286852857, 118585985173, 0⟩, ⟨51, 263, 2, 5929438, 6950000, 0, 0, 0⟩]
private def mask_g10_5_16 (i : Nat) : Bool := (i == 51)
private def pSt_g10_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (436839, 70823831, 23479547, 13706913779)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_16 : checkProfileCanon true 16 10 5 ivs_g10_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_16) (mask := mask_g10_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_16_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_17_51 : statsWU 283 83 38 = (435045, 70314335, 23380890, 13562216915) := groupStats_283_83_38
private def ivs_g10_5_17 : List AQInterval := [⟨51, 264, 3, 2204194, 3688094, 37399853337, 36226980925, 0⟩, ⟨51, 257, 2, 3688095, 6204855, 103855775650, 103151369706, 0⟩, ⟨51, 266, 2, 6204856, 6950000, 0, 0, 0⟩]
private def mask_g10_5_17 (i : Nat) : Bool := (i == 51)
private def pSt_g10_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (435045, 70314335, 23380890, 13562216915)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_17 : checkProfileCanon true 17 10 5 ivs_g10_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_17) (mask := mask_g10_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_17_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_18_51 : statsWU 282 83 38 = (433251, 69806633, 23282233, 13418537249) := groupStats_282_83_38
private def ivs_g10_5_18 : List AQInterval := [⟨51, 267, 3, 2335265, 3841455, 22659436779, 21668579528, 0⟩, ⟨51, 259, 2, 3841456, 6408674, 86570916708, 85875137659, 0⟩, ⟨51, 268, 2, 6408675, 6950000, 0, 0, 0⟩]
private def mask_g10_5_18 (i : Nat) : Bool := (i == 51)
private def pSt_g10_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (433251, 69806633, 23282233, 13418537249)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_18 : checkProfileCanon true 18 10 5 ivs_g10_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_18) (mask := mask_g10_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_18_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_19_51 : statsWU 281 83 38 = (431457, 69300725, 23183576, 13275871193) := groupStats_281_83_38
private def ivs_g10_5_19 : List AQInterval := [⟨51, 270, 3, 2466336, 3973814, 9973762037, 8960952890, 0⟩, ⟨51, 261, 2, 3973815, 6564290, 78316388880, 77630503103, 0⟩, ⟨51, 270, 2, 6564291, 6950000, 0, 0, 0⟩]
private def mask_g10_5_19 (i : Nat) : Bool := (i == 51)
private def pSt_g10_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (431457, 69300725, 23183576, 13275871193)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_19 : checkProfileCanon true 19 10 5 ivs_g10_5_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_19) (mask := mask_g10_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_19_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_20_51 : statsWU 280 83 38 = (429663, 68796611, 23084919, 13134215159) := groupStats_280_83_38
private def ivs_g10_5_20 : List AQInterval := [⟨51, 273, 3, 2597407, 4047244, 1951090106, 1108783225, 0⟩, ⟨51, 262, 2, 4047245, 6597710, 78579734014, 77827396192, 0⟩, ⟨51, 270, 2, 6597711, 6950000, 0, 0, 0⟩]
private def mask_g10_5_20 (i : Nat) : Bool := (i == 51)
private def pSt_g10_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (429663, 68796611, 23084919, 13134215159)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_20 : checkProfileCanon true 20 10 5 ivs_g10_5_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_20) (mask := mask_g10_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_20_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_21_51 : statsWU 279 83 38 = (427869, 68294291, 22986262, 12993565559) := groupStats_279_83_38
private def ivs_g10_5_21 : List AQInterval := [⟨51, 273, 3, 2728478, 3883140, 0, 0, 0⟩, ⟨51, 257, 2, 3883141, 6086653, 92032708578, 91246425265, 0⟩, ⟨51, 265, 2, 6086654, 6950000, 0, 0, 0⟩]
private def mask_g10_5_21 (i : Nat) : Bool := (i == 51)
private def pSt_g10_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (427869, 68294291, 22986262, 12993565559)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_21 : checkProfileCanon true 21 10 5 ivs_g10_5_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_21) (mask := mask_g10_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_21_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_22_36 : statsWU 283 90 42 = (503573, 82213033, 29324624, 15907915317) := groupStats_283_90_42
private def ivs_g10_5_22 : List AQInterval := [⟨36, 277, 3, 2859549, 4169857, 36170655367, 34848834524, 0⟩, ⟨36, 264, 2, 4169858, 6552901, 105423112665, 104545471064, 0⟩, ⟨36, 274, 2, 6552902, 6950000, 0, 0, 0⟩]
private def mask_g10_5_22 (i : Nat) : Bool := (i == 36)
private def pSt_g10_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (503573, 82213033, 29324624, 15907915317)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_22 : checkProfileCanon true 22 10 5 ivs_g10_5_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_22) (mask := mask_g10_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_36.symm)
    (by intro i hi; unfold mask_g10_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_22_36.symm)
    (by decide +kernel)

private theorem hst_g10_5_23_36 : statsWU 282 90 42 = (501466, 81616752, 29198806, 15739167794) := groupStats_282_90_42
private def ivs_g10_5_23 : List AQInterval := [⟨36, 280, 3, 2990620, 4357358, 14494272357, 13247530268, 0⟩, ⟨36, 268, 2, 4357359, 6886368, 94666287080, 93771471507, 0⟩, ⟨36, 277, 2, 6886369, 6950000, 0, 0, 0⟩]
private def mask_g10_5_23 (i : Nat) : Bool := (i == 36)
private def pSt_g10_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (501466, 81616752, 29198806, 15739167794)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_23 : checkProfileCanon true 23 10 5 ivs_g10_5_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_23) (mask := mask_g10_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_36.symm)
    (by intro i hi; unfold mask_g10_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_23_36.symm)
    (by decide +kernel)

private theorem hst_g10_5_24_36 : statsWU 281 90 42 = (499359, 81022578, 29072988, 15571610726) := groupStats_281_90_42
private def ivs_g10_5_24 : List AQInterval := [⟨36, 284, 3, 3121691, 4487107, 4328940901, 3330650353, 0⟩, ⟨36, 267, 2, 4487108, 6950000, 39380294262, 38743158510, 0⟩]
private def mask_g10_5_24 (i : Nat) : Bool := (i == 36)
private def pSt_g10_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (499359, 81022578, 29072988, 15571610726)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_24 : checkProfileCanon true 24 10 5 ivs_g10_5_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_24) (mask := mask_g10_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_36.symm)
    (by intro i hi; unfold mask_g10_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_24_36.symm)
    (by decide +kernel)

private theorem hst_g10_5_25_36 : statsWU 280 90 42 = (497252, 80430511, 28947170, 15405239899) := groupStats_280_90_42
private def ivs_g10_5_25 : List AQInterval := [⟨36, 284, 3, 3252762, 4332790, 0, 0, 0⟩, ⟨36, 266, 2, 4332791, 6567809, 110948736505, 109980749157, 0⟩, ⟨36, 274, 2, 6567810, 6950000, 0, 0, 0⟩]
private def mask_g10_5_25 (i : Nat) : Bool := (i == 36)
private def pSt_g10_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (497252, 80430511, 28947170, 15405239899)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_25 : checkProfileCanon true 25 10 5 ivs_g10_5_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_25) (mask := mask_g10_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_36.symm)
    (by intro i hi; unfold mask_g10_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_25_36.symm)
    (by decide +kernel)

private theorem hst_g10_5_26_5 : statsWU 258 78 38 = (351780, 52026130, 17803240, 9159940790) := groupStats_258_78_38
private theorem hst_g10_5_26_36 : statsWU 279 90 42 = (495145, 79840551, 28821352, 15240051099) := groupStats_279_90_42
private theorem hst_g10_5_26_40 : statsWU 229 64 29 = (213840, 27807390, 8856090, 4334126130) := groupStats_229_64_29
private def ivs_g10_5_26 : List AQInterval := [⟨36, 283, 3, 3383833, 3707440, 0, 0, 0⟩, ⟨40, 227, 2, 3707441, 6258394, 0, 0, 0⟩, ⟨5, 255, 2, 6258395, 6950000, 0, 0, 0⟩]
private def mask_g10_5_26 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 40)))
private def pSt_g10_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (351780, 52026130, 17803240, 9159940790)
  | 36 => (495145, 79840551, 28821352, 15240051099)
  | 40 => (213840, 27807390, 8856090, 4334126130)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_26 : checkProfileCanon true 26 10 5 ivs_g10_5_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_26) (mask := mask_g10_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_5_36.symm | inr hi => subst hi; exact hpT_g10_5_40.symm)
    (by intro i hi; unfold mask_g10_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_5_26_36.symm | inr hi => subst hi; exact hst_g10_5_26_40.symm)
    (by decide +kernel)

private theorem hst_g10_5_27_5 : statsWU 257 78 38 = (350181, 51613588, 17720378, 9053504954) := groupStats_257_78_38
private theorem hst_g10_5_27_42 : statsWU 328 93 42 = (631670, 117856206, 38048292, 26309842572) := groupStats_328_93_42
private def ivs_g10_5_27 : List AQInterval := [⟨42, 323, 3, 3514904, 5578304, 21982044801, 20450751832, 0⟩, ⟨5, 256, 2, 5578305, 6950000, 0, 0, 0⟩]
private def mask_g10_5_27 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g10_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350181, 51613588, 17720378, 9053504954)
  | 42 => (631670, 117856206, 38048292, 26309842572)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_27 : checkProfileCanon true 27 10 5 ivs_g10_5_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_27) (mask := mask_g10_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => subst hi; exact hpT_g10_5_42.symm)
    (by intro i hi; unfold mask_g10_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_27_5.symm | inr hi => subst hi; exact hst_g10_5_27_42.symm)
    (by decide +kernel)

private theorem hst_g10_5_28_5 : statsWU 256 78 38 = (348582, 51202645, 17637516, 8947892603) := groupStats_256_78_38
private theorem hst_g10_5_28_85 : statsWU 211 65 29 = (199245, 24153230, 8347965, 3481671140) := groupStats_211_65_29
private def ivs_g10_5_28 : List AQInterval := [⟨85, 217, 2, 3645975, 5604620, 5107255757, 4813943005, 0⟩, ⟨5, 257, 2, 5604621, 6950000, 0, 0, 0⟩]
private def mask_g10_5_28 (i : Nat) : Bool := (i == 5) || ((i == 85))
private def pSt_g10_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348582, 51202645, 17637516, 8947892603)
  | 85 => (199245, 24153230, 8347965, 3481671140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_28 : checkProfileCanon true 28 10 5 ivs_g10_5_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_28) (mask := mask_g10_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => subst hi; exact hpT_g10_5_85.symm)
    (by intro i hi; unfold mask_g10_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_28_5.symm | inr hi => subst hi; exact hst_g10_5_28_85.symm)
    (by decide +kernel)

private theorem hst_g10_5_29_5 : statsWU 255 78 38 = (346983, 50793301, 17554654, 8843100539) := groupStats_255_78_38
private theorem hst_g10_5_29_42 : statsWU 326 93 42 = (627198, 116391626, 37772920, 25830191504) := groupStats_326_93_42
private def ivs_g10_5_29 : List AQInterval := [⟨42, 329, 3, 3777046, 5750495, 0, 0, 0⟩, ⟨5, 257, 2, 5750496, 6950000, 0, 0, 0⟩]
private def mask_g10_5_29 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g10_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (346983, 50793301, 17554654, 8843100539)
  | 42 => (627198, 116391626, 37772920, 25830191504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_29 : checkProfileCanon true 29 10 5 ivs_g10_5_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_29) (mask := mask_g10_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => subst hi; exact hpT_g10_5_42.symm)
    (by intro i hi; unfold mask_g10_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_29_5.symm | inr hi => subst hi; exact hst_g10_5_29_42.symm)
    (by decide +kernel)

private theorem hst_g10_5_30_5 : statsWU 254 78 38 = (345384, 50385556, 17471792, 8739125564) := groupStats_254_78_38
private theorem hst_g10_5_30_49 : statsWU 290 108 49 = (711000, 121529750, 49353475, 24280617250) := groupStats_290_108_49
private def ivs_g10_5_30 : List AQInterval := [⟨49, 304, 3, 3908117, 5781975, 56134798979, 49589922971, 0⟩, ⟨5, 258, 2, 5781976, 6950000, 0, 0, 0⟩]
private def mask_g10_5_30 (i : Nat) : Bool := (i == 5) || ((i == 49))
private def pSt_g10_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (345384, 50385556, 17471792, 8739125564)
  | 49 => (711000, 121529750, 49353475, 24280617250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_30 : checkProfileCanon true 30 10 5 ivs_g10_5_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_30) (mask := mask_g10_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => subst hi; exact hpT_g10_5_49.symm)
    (by intro i hi; unfold mask_g10_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_30_5.symm | inr hi => subst hi; exact hst_g10_5_30_49.symm)
    (by decide +kernel)

private theorem hst_g10_5_31_5 : statsWU 253 78 38 = (343785, 49979410, 17388930, 8635964480) := groupStats_253_78_38
private theorem hst_g10_5_31_61 : statsWU 305 112 50 = (803250, 144107334, 57779668, 30256011324) := groupStats_305_112_50
private def ivs_g10_5_31 : List AQInterval := [⟨61, 318, 3, 4039188, 6118139, 81210876552, 77356973923, 0⟩, ⟨5, 259, 2, 6118140, 6950000, 0, 0, 0⟩]
private def mask_g10_5_31 (i : Nat) : Bool := (i == 5) || ((i == 61))
private def pSt_g10_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (343785, 49979410, 17388930, 8635964480)
  | 61 => (803250, 144107334, 57779668, 30256011324)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_31 : checkProfileCanon true 31 10 5 ivs_g10_5_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_31) (mask := mask_g10_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => subst hi; exact hpT_g10_5_61.symm)
    (by intro i hi; unfold mask_g10_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_31_5.symm | inr hi => subst hi; exact hst_g10_5_31_61.symm)
    (by decide +kernel)

private theorem hst_g10_5_32_5 : statsWU 252 78 38 = (342186, 49574863, 17306068, 8533614089) := groupStats_252_78_38
private theorem hst_g10_5_32_84 : statsWU 223 70 31 = (241920, 31067840, 10906096, 4736256960) := groupStats_223_70_31
private def ivs_g10_5_32 : List AQInterval := [⟨84, 235, 2, 4170259, 6477965, 7282028165, 6921195209, 0⟩, ⟨5, 259, 2, 6477966, 6950000, 0, 0, 0⟩]
private def mask_g10_5_32 (i : Nat) : Bool := (i == 5) || ((i == 84))
private def pSt_g10_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342186, 49574863, 17306068, 8533614089)
  | 84 => (241920, 31067840, 10906096, 4736256960)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_32 : checkProfileCanon true 32 10 5 ivs_g10_5_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_32) (mask := mask_g10_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => subst hi; exact hpT_g10_5_84.symm)
    (by intro i hi; unfold mask_g10_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_32_5.symm | inr hi => subst hi; exact hst_g10_5_32_84.symm)
    (by decide +kernel)

private theorem hst_g10_5_33_5 : statsWU 251 78 38 = (340587, 49171915, 17223206, 8432071193) := groupStats_251_78_38
private theorem hst_g10_5_33_84 : statsWU 222 70 31 = (240640, 30782400, 10846912, 4672603840) := groupStats_222_70_31
private def ivs_g10_5_33 : List AQInterval := [⟨84, 237, 2, 4301330, 6580191, 0, 0, 0⟩, ⟨5, 260, 2, 6580192, 6950000, 0, 0, 0⟩]
private def mask_g10_5_33 (i : Nat) : Bool := (i == 5) || ((i == 84))
private def pSt_g10_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340587, 49171915, 17223206, 8432071193)
  | 84 => (240640, 30782400, 10846912, 4672603840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_33 : checkProfileCanon true 33 10 5 ivs_g10_5_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_33) (mask := mask_g10_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => subst hi; exact hpT_g10_5_84.symm)
    (by intro i hi; unfold mask_g10_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_33_5.symm | inr hi => subst hi; exact hst_g10_5_33_84.symm)
    (by decide +kernel)

private theorem hst_g10_5_34_5 : statsWU 250 78 38 = (338988, 48770566, 17140344, 8331332594) := groupStats_250_78_38
private theorem hst_g10_5_34_19 : statsWU 233 74 33 = (281316, 37804039, 13413799, 6024085711) := groupStats_233_74_33
private def ivs_g10_5_34 : List AQInterval := [⟨19, 245, 2, 4432401, 6808669, 19533062716, 18029333560, 0⟩, ⟨5, 262, 2, 6808670, 6950000, 0, 0, 0⟩]
private def mask_g10_5_34 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g10_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (338988, 48770566, 17140344, 8331332594)
  | 19 => (281316, 37804039, 13413799, 6024085711)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_34 : checkProfileCanon true 34 10 5 ivs_g10_5_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_34) (mask := mask_g10_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => subst hi; exact hpT_g10_5_19.symm)
    (by intro i hi; unfold mask_g10_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_34_5.symm | inr hi => subst hi; exact hst_g10_5_34_19.symm)
    (by decide +kernel)

private theorem hst_g10_5_35_19 : statsWU 232 74 33 = (279888, 37471315, 13343946, 5946561019) := groupStats_232_74_33
private def ivs_g10_5_35 : List AQInterval := [⟨19, 245, 2, 4563472, 6950000, 1524660065, 1122606616, 0⟩]
private def mask_g10_5_35 (i : Nat) : Bool := (i == 19)
private def pSt_g10_5_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (279888, 37471315, 13343946, 5946561019)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_35 : checkProfileCanon true 35 10 5 ivs_g10_5_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_35) (mask := mask_g10_5_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_19.symm)
    (by intro i hi; unfold mask_g10_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_35_19.symm)
    (by decide +kernel)

private theorem hst_g10_5_36_5 : statsWU 248 78 38 = (335790, 47972665, 16974620, 8132255495) := groupStats_248_78_38
private theorem hst_g10_5_36_58 : statsWU 238 81 37 = (339435, 47019300, 17718526, 7676587290) := groupStats_238_81_37
private def ivs_g10_5_36 : List AQInterval := [⟨58, 255, 2, 4694543, 5907752, 43556213302, 42653550495, 0⟩, ⟨5, 262, 2, 5907753, 6950000, 0, 0, 0⟩]
private def mask_g10_5_36 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g10_5_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (335790, 47972665, 16974620, 8132255495)
  | 58 => (339435, 47019300, 17718526, 7676587290)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_36 : checkProfileCanon true 36 10 5 ivs_g10_5_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_36) (mask := mask_g10_5_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => subst hi; exact hpT_g10_5_58.symm)
    (by intro i hi; unfold mask_g10_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_36_5.symm | inr hi => subst hi; exact hst_g10_5_36_58.symm)
    (by decide +kernel)

private theorem hst_g10_5_37_5 : statsWU 247 78 38 = (334191, 47576113, 16891758, 8033910599) := groupStats_247_78_38
private theorem hst_g10_5_37_58 : statsWU 237 81 37 = (337725, 46612320, 17626775, 7579726050) := groupStats_237_81_37
private def ivs_g10_5_37 : List AQInterval := [⟨58, 257, 2, 4825614, 6184526, 21645507086, 20852951685, 0⟩, ⟨5, 263, 2, 6184527, 6950000, 0, 0, 0⟩]
private def mask_g10_5_37 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g10_5_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334191, 47576113, 16891758, 8033910599)
  | 58 => (337725, 46612320, 17626775, 7579726050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_37 : checkProfileCanon true 37 10 5 ivs_g10_5_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_37) (mask := mask_g10_5_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_5.symm | inr hi => subst hi; exact hpT_g10_5_58.symm)
    (by intro i hi; unfold mask_g10_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_37_5.symm | inr hi => subst hi; exact hst_g10_5_37_58.symm)
    (by decide +kernel)

private theorem hst_g10_5_38_5 : statsWU 246 78 38 = (332592, 47181160, 16808896, 7936357208) := groupStats_246_78_38
private def ivs_g10_5_38 : List AQInterval := [⟨5, 262, 2, 4956685, 6558652, 24974557852, 23499131446, 0⟩, ⟨5, 264, 2, 6558653, 6950000, 0, 0, 0⟩]
private def mask_g10_5_38 (i : Nat) : Bool := (i == 5)
private def pSt_g10_5_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332592, 47181160, 16808896, 7936357208)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_38 : checkProfileCanon true 38 10 5 ivs_g10_5_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_38) (mask := mask_g10_5_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_5.symm)
    (by intro i hi; unfold mask_g10_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_38_5.symm)
    (by decide +kernel)

private theorem hst_g10_5_39_5 : statsWU 245 78 38 = (330993, 46787806, 16726034, 7839592124) := groupStats_245_78_38
private def ivs_g10_5_39 : List AQInterval := [⟨5, 265, 2, 5087756, 6855656, 9617030635, 9131782428, 0⟩, ⟨5, 265, 2, 6855657, 6950000, 0, 0, 0⟩]
private def mask_g10_5_39 (i : Nat) : Bool := (i == 5)
private def pSt_g10_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (330993, 46787806, 16726034, 7839592124)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_39 : checkProfileCanon true 39 10 5 ivs_g10_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_39) (mask := mask_g10_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_5.symm)
    (by intro i hi; unfold mask_g10_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_39_5.symm)
    (by decide +kernel)

private theorem hst_g10_5_40_5 : statsWU 244 78 38 = (329394, 46396051, 16643172, 7743612149) := groupStats_244_78_38
private def ivs_g10_5_40 : List AQInterval := [⟨5, 267, 2, 5218827, 6950000, 0, 0, 0⟩]
private def mask_g10_5_40 (i : Nat) : Bool := (i == 5)
private def pSt_g10_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329394, 46396051, 16643172, 7743612149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_40 : checkProfileCanon true 40 10 5 ivs_g10_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_40) (mask := mask_g10_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_5.symm)
    (by intro i hi; unfold mask_g10_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_40_5.symm)
    (by decide +kernel)

private theorem hst_g10_5_41_51 : statsWU 259 83 38 = (391989, 58624631, 21013122, 10386399179) := groupStats_259_83_38
private def ivs_g10_5_41 : List AQInterval := [⟨51, 277, 2, 5349898, 6950000, 32186521112, 31308569112, 0⟩]
private def mask_g10_5_41 (i : Nat) : Bool := (i == 51)
private def pSt_g10_5_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (391989, 58624631, 21013122, 10386399179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_41 : checkProfileCanon true 41 10 5 ivs_g10_5_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_41) (mask := mask_g10_5_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_41_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_42_51 : statsWU 258 83 38 = (390195, 58159985, 20914465, 10266055865) := groupStats_258_83_38
private def ivs_g10_5_42 : List AQInterval := [⟨51, 276, 2, 5480969, 6950000, 10435299010, 9890778776, 0⟩]
private def mask_g10_5_42 (i : Nat) : Bool := (i == 51)
private def pSt_g10_5_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (390195, 58159985, 20914465, 10266055865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_42 : checkProfileCanon true 42 10 5 ivs_g10_5_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_42) (mask := mask_g10_5_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_42_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_43_51 : statsWU 257 83 38 = (388401, 57697133, 20815808, 10146640049) := groupStats_257_83_38
private def ivs_g10_5_43 : List AQInterval := [⟨51, 276, 2, 5612040, 6950000, 0, 0, 0⟩]
private def mask_g10_5_43 (i : Nat) : Bool := (i == 51)
private def pSt_g10_5_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (388401, 57697133, 20815808, 10146640049)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_43 : checkProfileCanon true 43 10 5 ivs_g10_5_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_43) (mask := mask_g10_5_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_43_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_44_51 : statsWU 256 83 38 = (386607, 57236075, 20717151, 10028148143) := groupStats_256_83_38
private def ivs_g10_5_44 : List AQInterval := [⟨51, 277, 2, 5743111, 6950000, 0, 0, 0⟩]
private def mask_g10_5_44 (i : Nat) : Bool := (i == 51)
private def pSt_g10_5_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386607, 57236075, 20717151, 10028148143)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_44 : checkProfileCanon true 44 10 5 ivs_g10_5_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_44) (mask := mask_g10_5_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_51.symm)
    (by intro i hi; unfold mask_g10_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_44_51.symm)
    (by decide +kernel)

private theorem hst_g10_5_45_0 : statsWU 146 61 27 = (114170, 9993550, 4433884, 1013365080) := groupStats_146_61_27
private def ivs_g10_5_45 : List AQInterval := [⟨0, 168, 1, 5874182, 6950000, 16728546869, 16615639601, 0⟩]
private def mask_g10_5_45 (i : Nat) : Bool := (i == 0)
private def pSt_g10_5_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (114170, 9993550, 4433884, 1013365080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_45 : checkProfileCanon true 45 10 5 ivs_g10_5_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_45) (mask := mask_g10_5_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_0.symm)
    (by intro i hi; unfold mask_g10_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_45_0.symm)
    (by decide +kernel)

private theorem hst_g10_5_46_0 : statsWU 145 61 27 = (113190, 9850470, 4394418, 992475400) := groupStats_145_61_27
private def ivs_g10_5_46 : List AQInterval := [⟨0, 167, 1, 6005253, 6950000, 8122836314, 8045466372, 0⟩]
private def mask_g10_5_46 (i : Nat) : Bool := (i == 0)
private def pSt_g10_5_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (113190, 9850470, 4394418, 992475400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_46 : checkProfileCanon true 46 10 5 ivs_g10_5_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_46) (mask := mask_g10_5_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_0.symm)
    (by intro i hi; unfold mask_g10_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_46_0.symm)
    (by decide +kernel)

private theorem hst_g10_5_47_0 : statsWU 144 61 27 = (112210, 9708370, 4354952, 971870900) := groupStats_144_61_27
private def ivs_g10_5_47 : List AQInterval := [⟨0, 166, 1, 6136324, 6950000, 3850393624, 3813770411, 0⟩]
private def mask_g10_5_47 (i : Nat) : Bool := (i == 0)
private def pSt_g10_5_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (112210, 9708370, 4354952, 971870900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_47 : checkProfileCanon true 47 10 5 ivs_g10_5_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_47) (mask := mask_g10_5_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_0.symm)
    (by intro i hi; unfold mask_g10_5_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_47_0.symm)
    (by decide +kernel)

private theorem hst_g10_5_48_0 : statsWU 143 61 27 = (111230, 9567250, 4315486, 951549620) := groupStats_143_61_27
private def ivs_g10_5_48 : List AQInterval := [⟨0, 166, 1, 6267395, 6950000, 0, 0, 0⟩]
private def mask_g10_5_48 (i : Nat) : Bool := (i == 0)
private def pSt_g10_5_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (111230, 9567250, 4315486, 951549620)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_48 : checkProfileCanon true 48 10 5 ivs_g10_5_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_48) (mask := mask_g10_5_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_0.symm)
    (by intro i hi; unfold mask_g10_5_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_48_0.symm)
    (by decide +kernel)

private theorem hst_g10_5_49_0 : statsWU 142 61 27 = (110250, 9427110, 4276020, 931509600) := groupStats_142_61_27
private def ivs_g10_5_49 : List AQInterval := [⟨0, 166, 1, 6398466, 6950000, 0, 0, 0⟩]
private def mask_g10_5_49 (i : Nat) : Bool := (i == 0)
private def pSt_g10_5_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (110250, 9427110, 4276020, 931509600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_49 : checkProfileCanon true 49 10 5 ivs_g10_5_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_49) (mask := mask_g10_5_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_0.symm)
    (by intro i hi; unfold mask_g10_5_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_49_0.symm)
    (by decide +kernel)

private theorem hst_g10_5_50_0 : statsWU 141 61 27 = (109270, 9287950, 4236554, 911748880) := groupStats_141_61_27
private def ivs_g10_5_50 : List AQInterval := [⟨0, 166, 1, 6529537, 6950000, 0, 0, 0⟩]
private def mask_g10_5_50 (i : Nat) : Bool := (i == 0)
private def pSt_g10_5_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (109270, 9287950, 4236554, 911748880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_50 : checkProfileCanon true 50 10 5 ivs_g10_5_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_50) (mask := mask_g10_5_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_0.symm)
    (by intro i hi; unfold mask_g10_5_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_50_0.symm)
    (by decide +kernel)

theorem groupHi_10_5_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 10 5 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g10_5_5, hpr_g10_5_5⟩
  | 6 => exact ⟨ivs_g10_5_6, hpr_g10_5_6⟩
  | 7 => exact ⟨ivs_g10_5_7, hpr_g10_5_7⟩
  | 8 => exact ⟨ivs_g10_5_8, hpr_g10_5_8⟩
  | 9 => exact ⟨ivs_g10_5_9, hpr_g10_5_9⟩
  | 10 => exact ⟨ivs_g10_5_10, hpr_g10_5_10⟩
  | 11 => exact ⟨ivs_g10_5_11, hpr_g10_5_11⟩
  | 12 => exact ⟨ivs_g10_5_12, hpr_g10_5_12⟩
  | 13 => exact ⟨ivs_g10_5_13, hpr_g10_5_13⟩
  | 14 => exact ⟨ivs_g10_5_14, hpr_g10_5_14⟩
  | 15 => exact ⟨ivs_g10_5_15, hpr_g10_5_15⟩
  | 16 => exact ⟨ivs_g10_5_16, hpr_g10_5_16⟩
  | 17 => exact ⟨ivs_g10_5_17, hpr_g10_5_17⟩
  | 18 => exact ⟨ivs_g10_5_18, hpr_g10_5_18⟩
  | 19 => exact ⟨ivs_g10_5_19, hpr_g10_5_19⟩
  | 20 => exact ⟨ivs_g10_5_20, hpr_g10_5_20⟩
  | 21 => exact ⟨ivs_g10_5_21, hpr_g10_5_21⟩
  | 22 => exact ⟨ivs_g10_5_22, hpr_g10_5_22⟩
  | 23 => exact ⟨ivs_g10_5_23, hpr_g10_5_23⟩
  | 24 => exact ⟨ivs_g10_5_24, hpr_g10_5_24⟩
  | 25 => exact ⟨ivs_g10_5_25, hpr_g10_5_25⟩
  | 26 => exact ⟨ivs_g10_5_26, hpr_g10_5_26⟩
  | 27 => exact ⟨ivs_g10_5_27, hpr_g10_5_27⟩
  | 28 => exact ⟨ivs_g10_5_28, hpr_g10_5_28⟩
  | 29 => exact ⟨ivs_g10_5_29, hpr_g10_5_29⟩
  | 30 => exact ⟨ivs_g10_5_30, hpr_g10_5_30⟩
  | 31 => exact ⟨ivs_g10_5_31, hpr_g10_5_31⟩
  | 32 => exact ⟨ivs_g10_5_32, hpr_g10_5_32⟩
  | 33 => exact ⟨ivs_g10_5_33, hpr_g10_5_33⟩
  | 34 => exact ⟨ivs_g10_5_34, hpr_g10_5_34⟩
  | 35 => exact ⟨ivs_g10_5_35, hpr_g10_5_35⟩
  | 36 => exact ⟨ivs_g10_5_36, hpr_g10_5_36⟩
  | 37 => exact ⟨ivs_g10_5_37, hpr_g10_5_37⟩
  | 38 => exact ⟨ivs_g10_5_38, hpr_g10_5_38⟩
  | 39 => exact ⟨ivs_g10_5_39, hpr_g10_5_39⟩
  | 40 => exact ⟨ivs_g10_5_40, hpr_g10_5_40⟩
  | 41 => exact ⟨ivs_g10_5_41, hpr_g10_5_41⟩
  | 42 => exact ⟨ivs_g10_5_42, hpr_g10_5_42⟩
  | 43 => exact ⟨ivs_g10_5_43, hpr_g10_5_43⟩
  | 44 => exact ⟨ivs_g10_5_44, hpr_g10_5_44⟩
  | 45 => exact ⟨ivs_g10_5_45, hpr_g10_5_45⟩
  | 46 => exact ⟨ivs_g10_5_46, hpr_g10_5_46⟩
  | 47 => exact ⟨ivs_g10_5_47, hpr_g10_5_47⟩
  | 48 => exact ⟨ivs_g10_5_48, hpr_g10_5_48⟩
  | 49 => exact ⟨ivs_g10_5_49, hpr_g10_5_49⟩
  | 50 => exact ⟨ivs_g10_5_50, hpr_g10_5_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
