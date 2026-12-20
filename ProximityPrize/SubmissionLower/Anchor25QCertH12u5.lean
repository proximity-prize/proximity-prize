import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup33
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

private abbrev pB_g12_5_0 := baseRank_59_27
private abbrev pT_g12_5_0 := tailRank_59_27
private theorem hpT_g12_5_0 : buildWUTables 59 27 = (pB_g12_5_0, pT_g12_5_0) := rank_eq_59_27
private abbrev pB_g12_5_5 := baseRank_76_38
private abbrev pT_g12_5_5 := tailRank_76_38
private theorem hpT_g12_5_5 : buildWUTables 76 38 = (pB_g12_5_5, pT_g12_5_5) := rank_eq_76_38
private abbrev pB_g12_5_14 := baseRank_67_31
private abbrev pT_g12_5_14 := tailRank_67_31
private theorem hpT_g12_5_14 : buildWUTables 67 31 = (pB_g12_5_14, pT_g12_5_14) := rank_eq_67_31
private abbrev pB_g12_5_36 := baseRank_88_42
private abbrev pT_g12_5_36 := tailRank_88_42
private theorem hpT_g12_5_36 : buildWUTables 88 42 = (pB_g12_5_36, pT_g12_5_36) := rank_eq_88_42
private abbrev pB_g12_5_51 := baseRank_81_38
private abbrev pT_g12_5_51 := tailRank_81_38
private theorem hpT_g12_5_51 : buildWUTables 81 38 = (pB_g12_5_51, pT_g12_5_51) := rank_eq_81_38
private abbrev pB_g12_5_55 := baseRank_59_26
private abbrev pT_g12_5_55 := tailRank_59_26
private theorem hpT_g12_5_55 : buildWUTables 59 26 = (pB_g12_5_55, pT_g12_5_55) := rank_eq_59_26
private def pTbl_g12_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g12_5_0, pT_g12_5_0)
  | 5 => (pB_g12_5_5, pT_g12_5_5)
  | 14 => (pB_g12_5_14, pT_g12_5_14)
  | 36 => (pB_g12_5_36, pT_g12_5_36)
  | 51 => (pB_g12_5_51, pT_g12_5_51)
  | 55 => (pB_g12_5_55, pT_g12_5_55)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g12_5_7_51 : statsWU 293 81 38 = (435006, 72290218, 22884212, 14405326364) := groupStats_293_81_38
private def ivs_g12_5_7 : List AQInterval := [⟨51, 250, 3, 886624, 2825543, 33860235737, 32926805776, 0⟩, ⟨51, 216, 1, 2825544, 6950000, 289200940083, 288983021697, 0⟩]
private def mask_g12_5_7 (i : Nat) : Bool := (i == 51)
private def pSt_g12_5_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (435006, 72290218, 22884212, 14405326364)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_7 : checkProfileCanon true 7 12 5 ivs_g12_5_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_7) (mask := mask_g12_5_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_7_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_8_51 : statsWU 292 81 38 = (433290, 71787430, 22791990, 14258009480) := groupStats_292_81_38
private def ivs_g12_5_8 : List AQInterval := [⟨51, 252, 3, 1017695, 2954561, 16873540528, 15948580595, 0⟩, ⟨51, 217, 1, 2954562, 6950000, 291366774337, 291138696168, 0⟩]
private def mask_g12_5_8 (i : Nat) : Bool := (i == 51)
private def pSt_g12_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (433290, 71787430, 22791990, 14258009480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_8 : checkProfileCanon true 8 12 5 ivs_g12_5_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_8) (mask := mask_g12_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_8_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_9_51 : statsWU 291 81 38 = (431574, 71286358, 22699768, 14111696456) := groupStats_291_81_38
private def ivs_g12_5_9 : List AQInterval := [⟨51, 254, 3, 1148766, 3070700, 1271800438, 429984645, 0⟩, ⟨51, 218, 1, 3070701, 6950000, 296776062018, 296536649117, 0⟩]
private def mask_g12_5_9 (i : Nat) : Bool := (i == 51)
private def pSt_g12_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (431574, 71286358, 22699768, 14111696456)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_9 : checkProfileCanon true 9 12 5 ivs_g12_5_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_9) (mask := mask_g12_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_9_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_10_51 : statsWU 290 81 38 = (429858, 70787002, 22607546, 13966383860) := groupStats_290_81_38
private def ivs_g12_5_10 : List AQInterval := [⟨51, 258, 3, 1279837, 3122898, 436939748, 0, 0⟩, ⟨51, 220, 1, 3122899, 6950000, 322293962814, 321999397564, 0⟩]
private def mask_g12_5_10 (i : Nat) : Bool := (i == 51)
private def pSt_g12_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (429858, 70787002, 22607546, 13966383860)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_10 : checkProfileCanon true 10 12 5 ivs_g12_5_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_10) (mask := mask_g12_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_10_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_11_51 : statsWU 289 81 38 = (428142, 70289362, 22515324, 13822068260) := groupStats_289_81_38
private def ivs_g12_5_11 : List AQInterval := [⟨51, 259, 3, 1410908, 3020916, 0, 0, 0⟩, ⟨51, 252, 2, 3020917, 5658575, 75899324404, 75257178344, 0⟩, ⟨51, 264, 2, 5658576, 6950000, 0, 0, 0⟩]
private def mask_g12_5_11 (i : Nat) : Bool := (i == 51)
private def pSt_g12_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (428142, 70289362, 22515324, 13822068260)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_11 : checkProfileCanon true 11 12 5 ivs_g12_5_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_11) (mask := mask_g12_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_11_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_12_51 : statsWU 288 81 38 = (426426, 69793438, 22423102, 13678746224) := groupStats_288_81_38
private def ivs_g12_5_12 : List AQInterval := [⟨51, 255, 3, 1541979, 2821588, 0, 0, 0⟩, ⟨51, 247, 2, 2821589, 5021792, 109076016061, 108076210123, 0⟩, ⟨51, 265, 2, 5021793, 6950000, 0, 0, 0⟩]
private def mask_g12_5_12 (i : Nat) : Bool := (i == 51)
private def pSt_g12_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (426426, 69793438, 22423102, 13678746224)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_12 : checkProfileCanon true 12 12 5 ivs_g12_5_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_12) (mask := mask_g12_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_12_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_13_36 : statsWU 292 88 42 = (503229, 84200923, 28729031, 16773437033) := groupStats_292_88_42
private def ivs_g12_5_13 : List AQInterval := [⟨36, 262, 3, 1673050, 3268008, 29428292306, 28057296048, 0⟩, ⟨36, 257, 2, 3268009, 5760558, 124373311757, 123435651026, 0⟩, ⟨36, 265, 2, 5760559, 6950000, 0, 0, 0⟩]
private def mask_g12_5_13 (i : Nat) : Bool := (i == 36)
private def pSt_g12_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (503229, 84200923, 28729031, 16773437033)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_13 : checkProfileCanon true 13 12 5 ivs_g12_5_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_13) (mask := mask_g12_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_36.symm)
    (by intro i hi; unfold mask_g12_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_13_36.symm)
    (by decide +kernel)

private theorem hst_g12_5_14_36 : statsWU 291 88 42 = (501208, 83610791, 28610910, 16601118489) := groupStats_291_88_42
private def ivs_g12_5_14 : List AQInterval := [⟨36, 265, 3, 1804121, 3408380, 13809224473, 12656655981, 0⟩, ⟨36, 259, 2, 3408381, 5944400, 109618860305, 108703437836, 0⟩, ⟨36, 267, 2, 5944401, 6950000, 0, 0, 0⟩]
private def mask_g12_5_14 (i : Nat) : Bool := (i == 36)
private def pSt_g12_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (501208, 83610791, 28610910, 16601118489)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_14 : checkProfileCanon true 14 12 5 ivs_g12_5_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_14) (mask := mask_g12_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_36.symm)
    (by intro i hi; unfold mask_g12_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_14_36.symm)
    (by decide +kernel)

private theorem hst_g12_5_15_36 : statsWU 290 88 42 = (499187, 83022680, 28492789, 16429978188) := groupStats_290_88_42
private def ivs_g12_5_15 : List AQInterval := [⟨36, 268, 3, 1935192, 3517987, 305182295, 0, 0⟩, ⟨36, 260, 2, 3517988, 6061439, 92461091128, 91584319489, 0⟩, ⟨36, 268, 2, 6061440, 6950000, 0, 0, 0⟩]
private def mask_g12_5_15 (i : Nat) : Bool := (i == 36)
private def pSt_g12_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (499187, 83022680, 28492789, 16429978188)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_15 : checkProfileCanon true 15 12 5 ivs_g12_5_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_15) (mask := mask_g12_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_36.symm)
    (by intro i hi; unfold mask_g12_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_15_36.symm)
    (by decide +kernel)

private theorem hst_g12_5_16_14 : statsWU 258 67 31 = (266992, 38796128, 11616368, 6795304560) := groupStats_258_67_31
private def ivs_g12_5_16 : List AQInterval := [⟨14, 226, 2, 2066263, 4562254, 67757929677, 65866925332, 0⟩, ⟨14, 249, 2, 4562255, 6950000, 0, 0, 0⟩]
private def mask_g12_5_16 (i : Nat) : Bool := (i == 14)
private def pSt_g12_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (266992, 38796128, 11616368, 6795304560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_16 : checkProfileCanon true 16 12 5 ivs_g12_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_16) (mask := mask_g12_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_16_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_17_14 : statsWU 257 67 31 = (265808, 38490656, 11563808, 6716492784) := groupStats_257_67_31
private def ivs_g12_5_17 : List AQInterval := [⟨14, 229, 2, 2197334, 5000229, 50910245365, 50192687117, 0⟩, ⟨14, 250, 2, 5000230, 6950000, 0, 0, 0⟩]
private def mask_g12_5_17 (i : Nat) : Bool := (i == 14)
private def pSt_g12_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (265808, 38490656, 11563808, 6716492784)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_17 : checkProfileCanon true 17 12 5 ivs_g12_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_17) (mask := mask_g12_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_17_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_18_14 : statsWU 256 67 31 = (264624, 38186368, 11511248, 6638290768) := groupStats_256_67_31
private def ivs_g12_5_18 : List AQInterval := [⟨14, 231, 2, 2328405, 5213355, 40495565396, 39881555567, 0⟩, ⟨14, 252, 2, 5213356, 6950000, 0, 0, 0⟩]
private def mask_g12_5_18 (i : Nat) : Bool := (i == 14)
private def pSt_g12_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (264624, 38186368, 11511248, 6638290768)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_18 : checkProfileCanon true 18 12 5 ivs_g12_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_18) (mask := mask_g12_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_18_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_19_14 : statsWU 255 67 31 = (263440, 37883264, 11458688, 6560696144) := groupStats_255_67_31
private def ivs_g12_5_19 : List AQInterval := [⟨14, 233, 2, 2459476, 5390304, 31757591707, 31223416649, 0⟩, ⟨14, 254, 2, 5390305, 6950000, 0, 0, 0⟩]
private def mask_g12_5_19 (i : Nat) : Bool := (i == 14)
private def pSt_g12_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (263440, 37883264, 11458688, 6560696144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_19 : checkProfileCanon true 19 12 5 ivs_g12_5_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_19) (mask := mask_g12_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_19_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_20_14 : statsWU 254 67 31 = (262256, 37581344, 11406128, 6483706544) := groupStats_254_67_31
private def ivs_g12_5_20 : List AQInterval := [⟨14, 235, 2, 2590547, 5542454, 24163142858, 23692623599, 0⟩, ⟨14, 258, 2, 5542455, 6950000, 0, 0, 0⟩]
private def mask_g12_5_20 (i : Nat) : Bool := (i == 14)
private def pSt_g12_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (262256, 37581344, 11406128, 6483706544)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_20 : checkProfileCanon true 20 12 5 ivs_g12_5_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_20) (mask := mask_g12_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_20_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_21_14 : statsWU 253 67 31 = (261072, 37280608, 11353568, 6407319600) := groupStats_253_67_31
private def ivs_g12_5_21 : List AQInterval := [⟨14, 237, 2, 2721618, 5676435, 17380944588, 16962550486, 0⟩, ⟨14, 209, 1, 5676436, 6950000, 0, 0, 0⟩]
private def mask_g12_5_21 (i : Nat) : Bool := (i == 14)
private def pSt_g12_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261072, 37280608, 11353568, 6407319600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_21 : checkProfileCanon true 21 12 5 ivs_g12_5_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_21) (mask := mask_g12_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_21_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_22_14 : statsWU 252 67 31 = (259888, 36981056, 11301008, 6331532944) := groupStats_252_67_31
private def ivs_g12_5_22 : List AQInterval := [⟨14, 238, 2, 2852689, 5795501, 8115228564, 7740837040, 0⟩, ⟨14, 210, 1, 5795502, 6950000, 0, 0, 0⟩]
private def mask_g12_5_22 (i : Nat) : Bool := (i == 14)
private def pSt_g12_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259888, 36981056, 11301008, 6331532944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_22 : checkProfileCanon true 22 12 5 ivs_g12_5_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_22) (mask := mask_g12_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_22_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_23_14 : statsWU 251 67 31 = (258704, 36682688, 11248448, 6256344208) := groupStats_251_67_31
private def ivs_g12_5_23 : List AQInterval := [⟨14, 240, 2, 2983760, 5883083, 3315654724, 2923191818, 0⟩, ⟨14, 210, 1, 5883084, 6950000, 0, 0, 0⟩]
private def mask_g12_5_23 (i : Nat) : Bool := (i == 14)
private def pSt_g12_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258704, 36682688, 11248448, 6256344208)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_23 : checkProfileCanon true 23 12 5 ivs_g12_5_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_23) (mask := mask_g12_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_23_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_24_14 : statsWU 250 67 31 = (257520, 36385504, 11195888, 6181751024) := groupStats_250_67_31
private def ivs_g12_5_24 : List AQInterval := [⟨14, 242, 2, 3114831, 5920772, 0, 0, 0⟩, ⟨14, 211, 1, 5920773, 6950000, 0, 0, 0⟩]
private def mask_g12_5_24 (i : Nat) : Bool := (i == 14)
private def pSt_g12_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (257520, 36385504, 11195888, 6181751024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_24 : checkProfileCanon true 24 12 5 ivs_g12_5_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_24) (mask := mask_g12_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_24_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_25_14 : statsWU 249 67 31 = (256336, 36089504, 11143328, 6107751024) := groupStats_249_67_31
private def ivs_g12_5_25 : List AQInterval := [⟨14, 244, 2, 3245902, 5836503, 0, 0, 0⟩, ⟨14, 210, 1, 5836504, 6950000, 0, 0, 0⟩]
private def mask_g12_5_25 (i : Nat) : Bool := (i == 14)
private def pSt_g12_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (256336, 36089504, 11143328, 6107751024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_25 : checkProfileCanon true 25 12 5 ivs_g12_5_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_25) (mask := mask_g12_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_25_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_26_14 : statsWU 248 67 31 = (255152, 35794688, 11090768, 6034341840) := groupStats_248_67_31
private def ivs_g12_5_26 : List AQInterval := [⟨14, 241, 2, 3376973, 5385346, 0, 0, 0⟩, ⟨14, 208, 1, 5385347, 6950000, 14791165862, 14666946744, 0⟩]
private def mask_g12_5_26 (i : Nat) : Bool := (i == 14)
private def pSt_g12_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (255152, 35794688, 11090768, 6034341840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_26 : checkProfileCanon true 26 12 5 ivs_g12_5_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_26) (mask := mask_g12_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_26_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_27_5 : statsWU 257 76 38 = (334620, 49163790, 16514420, 8615232990) := groupStats_257_76_38
private def ivs_g12_5_27 : List AQInterval := [⟨5, 249, 2, 3508044, 5216757, 48662793240, 46662558891, 0⟩, ⟨5, 269, 2, 5216758, 6874791, 0, 0, 0⟩, ⟨5, 272, 2, 6874792, 6950000, 0, 0, 0⟩]
private def mask_g12_5_27 (i : Nat) : Bool := (i == 5)
private def pSt_g12_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334620, 49163790, 16514420, 8615232990)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_27 : checkProfileCanon true 27 12 5 ivs_g12_5_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_27) (mask := mask_g12_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_5.symm)
    (by intro i hi; unfold mask_g12_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_27_5.symm)
    (by decide +kernel)

private theorem hst_g12_5_28_5 : statsWU 256 76 38 = (333099, 48772893, 16437603, 8514772461) := groupStats_256_76_38
private def ivs_g12_5_28 : List AQInterval := [⟨5, 252, 2, 3639115, 5526796, 33537059091, 32864200829, 0⟩, ⟨5, 217, 1, 5526797, 6950000, 136726809526, 136479853041, 0⟩]
private def mask_g12_5_28 (i : Nat) : Bool := (i == 5)
private def pSt_g12_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333099, 48772893, 16437603, 8514772461)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_28 : checkProfileCanon true 28 12 5 ivs_g12_5_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_28) (mask := mask_g12_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_5.symm)
    (by intro i hi; unfold mask_g12_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_28_5.symm)
    (by decide +kernel)

private theorem hst_g12_5_29_5 : statsWU 255 76 38 = (331578, 48383517, 16360786, 8415092205) := groupStats_255_76_38
private def ivs_g12_5_29 : List AQInterval := [⟨5, 254, 2, 3770186, 5714730, 21601652321, 21033921614, 0⟩, ⟨5, 217, 1, 5714731, 6950000, 119552850538, 119322739006, 0⟩]
private def mask_g12_5_29 (i : Nat) : Bool := (i == 5)
private def pSt_g12_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331578, 48383517, 16360786, 8415092205)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_29 : checkProfileCanon true 29 12 5 ivs_g12_5_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_29) (mask := mask_g12_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_5.symm)
    (by intro i hi; unfold mask_g12_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_29_5.symm)
    (by decide +kernel)

private theorem hst_g12_5_30_5 : statsWU 254 76 38 = (330057, 47995662, 16283969, 8316189180) := groupStats_254_76_38
private def ivs_g12_5_30 : List AQInterval := [⟨5, 256, 2, 3901257, 5876151, 11361184244, 10874137774, 0⟩, ⟨5, 218, 1, 5876152, 6950000, 100941301787, 100741157898, 0⟩]
private def mask_g12_5_30 (i : Nat) : Bool := (i == 5)
private def pSt_g12_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (330057, 47995662, 16283969, 8316189180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_30 : checkProfileCanon true 30 12 5 ivs_g12_5_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_30) (mask := mask_g12_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_5.symm)
    (by intro i hi; unfold mask_g12_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_30_5.symm)
    (by decide +kernel)

private theorem hst_g12_5_31_5 : statsWU 253 76 38 = (328536, 47609328, 16207152, 8218060344) := groupStats_253_76_38
private def ivs_g12_5_31 : List AQInterval := [⟨5, 258, 2, 4032328, 6007631, 2936557696, 2346004602, 0⟩, ⟨5, 219, 1, 6007632, 6950000, 89636006441, 89435317095, 0⟩]
private def mask_g12_5_31 (i : Nat) : Bool := (i == 5)
private def pSt_g12_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328536, 47609328, 16207152, 8218060344)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_31 : checkProfileCanon true 31 12 5 ivs_g12_5_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_31) (mask := mask_g12_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_5.symm)
    (by intro i hi; unfold mask_g12_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_31_5.symm)
    (by decide +kernel)

private theorem hst_g12_5_32_51 : statsWU 268 81 38 = (392106, 60235318, 20578662, 11015668664) := groupStats_268_81_38
private def ivs_g12_5_32 : List AQInterval := [⟨51, 267, 2, 4163399, 5732754, 58392668501, 57086451911, 0⟩, ⟨51, 278, 2, 5732755, 6950000, 0, 0, 0⟩]
private def mask_g12_5_32 (i : Nat) : Bool := (i == 51)
private def pSt_g12_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (392106, 60235318, 20578662, 11015668664)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_32 : checkProfileCanon true 32 12 5 ivs_g12_5_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_32) (mask := mask_g12_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_32_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_33_51 : statsWU 267 81 38 = (390390, 59775430, 20486440, 10892418680) := groupStats_267_81_38
private def ivs_g12_5_33 : List AQInterval := [⟨51, 270, 2, 4294470, 6060921, 39742293313, 38631417532, 0⟩, ⟨51, 279, 2, 6060922, 6950000, 0, 0, 0⟩]
private def mask_g12_5_33 (i : Nat) : Bool := (i == 51)
private def pSt_g12_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (390390, 59775430, 20486440, 10892418680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_33 : checkProfileCanon true 33 12 5 ivs_g12_5_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_33) (mask := mask_g12_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_33_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_34_51 : statsWU 266 81 38 = (388674, 59317258, 20394218, 10770086756) := groupStats_266_81_38
private def ivs_g12_5_34 : List AQInterval := [⟨51, 272, 2, 4425541, 6269640, 24595030983, 23736113852, 0⟩, ⟨51, 280, 2, 6269641, 6950000, 0, 0, 0⟩]
private def mask_g12_5_34 (i : Nat) : Bool := (i == 51)
private def pSt_g12_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (388674, 59317258, 20394218, 10770086756)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_34 : checkProfileCanon true 34 12 5 ivs_g12_5_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_34) (mask := mask_g12_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_34_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_35_51 : statsWU 265 81 38 = (386958, 58860802, 20301996, 10648669460) := groupStats_265_81_38
private def ivs_g12_5_35 : List AQInterval := [⟨51, 274, 2, 4556612, 6437257, 12664742126, 11972202995, 0⟩, ⟨51, 281, 2, 6437258, 6950000, 0, 0, 0⟩]
private def mask_g12_5_35 (i : Nat) : Bool := (i == 51)
private def pSt_g12_5_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386958, 58860802, 20301996, 10648669460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_35 : checkProfileCanon true 35 12 5 ivs_g12_5_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_35) (mask := mask_g12_5_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_35_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_36_51 : statsWU 264 81 38 = (385242, 58406062, 20209774, 10528163360) := groupStats_264_81_38
private def ivs_g12_5_36 : List AQInterval := [⟨51, 276, 2, 4687683, 6581490, 2540038921, 1966205539, 0⟩, ⟨51, 283, 2, 6581491, 6950000, 0, 0, 0⟩]
private def mask_g12_5_36 (i : Nat) : Bool := (i == 51)
private def pSt_g12_5_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (385242, 58406062, 20209774, 10528163360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_36 : checkProfileCanon true 36 12 5 ivs_g12_5_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_36) (mask := mask_g12_5_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_36_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_37_51 : statsWU 263 81 38 = (383526, 57953038, 20117552, 10408565024) := groupStats_263_81_38
private def ivs_g12_5_37 : List AQInterval := [⟨51, 279, 2, 4818754, 6682017, 0, 0, 0⟩, ⟨51, 287, 2, 6682018, 6950000, 0, 0, 0⟩]
private def mask_g12_5_37 (i : Nat) : Bool := (i == 51)
private def pSt_g12_5_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (383526, 57953038, 20117552, 10408565024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_37 : checkProfileCanon true 37 12 5 ivs_g12_5_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_37) (mask := mask_g12_5_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_37_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_38_51 : statsWU 262 81 38 = (381810, 57501730, 20025330, 10289871020) := groupStats_262_81_38
private def ivs_g12_5_38 : List AQInterval := [⟨51, 281, 2, 4949825, 6646904, 0, 0, 0⟩, ⟨51, 238, 1, 6646905, 6950000, 170518615286, 169493956056, 0⟩]
private def mask_g12_5_38 (i : Nat) : Bool := (i == 51)
private def pSt_g12_5_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (381810, 57501730, 20025330, 10289871020)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_38 : checkProfileCanon true 38 12 5 ivs_g12_5_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_38) (mask := mask_g12_5_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_38_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_39_36 : statsWU 266 88 42 = (450683, 69514316, 25657885, 12665574664) := groupStats_266_88_42
private def ivs_g12_5_39 : List AQInterval := [⟨36, 281, 2, 5080896, 6950000, 0, 0, 0⟩]
private def mask_g12_5_39 (i : Nat) : Bool := (i == 36)
private def pSt_g12_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (450683, 69514316, 25657885, 12665574664)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_39 : checkProfileCanon true 39 12 5 ivs_g12_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_39) (mask := mask_g12_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_36.symm)
    (by intro i hi; unfold mask_g12_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_39_36.symm)
    (by decide +kernel)

private theorem hst_g12_5_40_36 : statsWU 265 88 42 = (448662, 68976730, 25539764, 12522576788) := groupStats_265_88_42
private def ivs_g12_5_40 : List AQInterval := [⟨36, 282, 2, 5211967, 6950000, 0, 0, 0⟩]
private def mask_g12_5_40 (i : Nat) : Bool := (i == 36)
private def pSt_g12_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (448662, 68976730, 25539764, 12522576788)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_40 : checkProfileCanon true 40 12 5 ivs_g12_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_40) (mask := mask_g12_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_36.symm)
    (by intro i hi; unfold mask_g12_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_40_36.symm)
    (by decide +kernel)

private theorem hst_g12_5_41_36 : statsWU 264 88 42 = (446641, 68441165, 25421643, 12380652063) := groupStats_264_88_42
private def ivs_g12_5_41 : List AQInterval := [⟨36, 283, 2, 5343038, 6950000, 0, 0, 0⟩]
private def mask_g12_5_41 (i : Nat) : Bool := (i == 36)
private def pSt_g12_5_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (446641, 68441165, 25421643, 12380652063)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_41 : checkProfileCanon true 41 12 5 ivs_g12_5_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_41) (mask := mask_g12_5_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_36.symm)
    (by intro i hi; unfold mask_g12_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_41_36.symm)
    (by decide +kernel)

private theorem hst_g12_5_42_36 : statsWU 263 88 42 = (444620, 67907621, 25303522, 12239796447) := groupStats_263_88_42
private def ivs_g12_5_42 : List AQInterval := [⟨36, 285, 2, 5474109, 6950000, 0, 0, 0⟩]
private def mask_g12_5_42 (i : Nat) : Bool := (i == 36)
private def pSt_g12_5_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (444620, 67907621, 25303522, 12239796447)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_42 : checkProfileCanon true 42 12 5 ivs_g12_5_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_42) (mask := mask_g12_5_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_36.symm)
    (by intro i hi; unfold mask_g12_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_42_36.symm)
    (by decide +kernel)

private theorem hst_g12_5_43_36 : statsWU 262 88 42 = (442599, 67376098, 25185401, 12100005898) := groupStats_262_88_42
private def ivs_g12_5_43 : List AQInterval := [⟨36, 287, 2, 5605180, 6950000, 0, 0, 0⟩]
private def mask_g12_5_43 (i : Nat) : Bool := (i == 36)
private def pSt_g12_5_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (442599, 67376098, 25185401, 12100005898)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_43 : checkProfileCanon true 43 12 5 ivs_g12_5_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_43) (mask := mask_g12_5_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_36.symm)
    (by intro i hi; unfold mask_g12_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_43_36.symm)
    (by decide +kernel)

private theorem hst_g12_5_44_5 : statsWU 240 76 38 = (308763, 42725397, 15208531, 7011452565) := groupStats_240_76_38
private theorem hst_g12_5_44_36 : statsWU 261 88 42 = (440578, 66846596, 25067280, 11961276374) := groupStats_261_88_42
private def ivs_g12_5_44 : List AQInterval := [⟨36, 290, 2, 5736251, 6928688, 0, 0, 0⟩, ⟨5, 226, 1, 6928689, 6950000, 89968664419, 89625380420, 0⟩]
private def mask_g12_5_44 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g12_5_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (308763, 42725397, 15208531, 7011452565)
  | 36 => (440578, 66846596, 25067280, 11961276374)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_44 : checkProfileCanon true 44 12 5 ivs_g12_5_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_44) (mask := mask_g12_5_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => subst hi; exact hpT_g12_5_36.symm)
    (by intro i hi; unfold mask_g12_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_44_5.symm | inr hi => subst hi; exact hst_g12_5_44_36.symm)
    (by decide +kernel)

private theorem hst_g12_5_45_36 : statsWU 260 88 42 = (438557, 66319115, 24949159, 11823603833) := groupStats_260_88_42
private theorem hst_g12_5_45_55 : statsWU 165 59 26 = (125307, 12114081, 4734324, 1375473519) := groupStats_165_59_26
private def ivs_g12_5_45 : List AQInterval := [⟨36, 290, 2, 5867322, 6384208, 0, 0, 0⟩, ⟨55, 179, 1, 6384209, 6950000, 0, 0, 0⟩]
private def mask_g12_5_45 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g12_5_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (438557, 66319115, 24949159, 11823603833)
  | 55 => (125307, 12114081, 4734324, 1375473519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_45 : checkProfileCanon true 45 12 5 ivs_g12_5_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_45) (mask := mask_g12_5_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_36.symm | inr hi => subst hi; exact hpT_g12_5_55.symm)
    (by intro i hi; unfold mask_g12_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_45_36.symm | inr hi => subst hi; exact hst_g12_5_45_55.symm)
    (by decide +kernel)

private theorem hst_g12_5_46_0 : statsWU 145 59 27 = (107646, 9320080, 4059020, 937024858) := groupStats_145_59_27
private def ivs_g12_5_46 : List AQInterval := [⟨0, 174, 1, 5998393, 6950000, 9029420335, 8902831550, 0⟩]
private def mask_g12_5_46 (i : Nat) : Bool := (i == 0)
private def pSt_g12_5_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (107646, 9320080, 4059020, 937024858)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_46 : checkProfileCanon true 46 12 5 ivs_g12_5_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_46) (mask := mask_g12_5_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_0.symm)
    (by intro i hi; unfold mask_g12_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_46_0.symm)
    (by decide +kernel)

private theorem hst_g12_5_47_0 : statsWU 144 59 27 = (106722, 9186100, 4022942, 917597758) := groupStats_144_59_27
private def ivs_g12_5_47 : List AQInterval := [⟨0, 172, 1, 6129464, 6950000, 1700359797, 1638597032, 0⟩]
private def mask_g12_5_47 (i : Nat) : Bool := (i == 0)
private def pSt_g12_5_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (106722, 9186100, 4022942, 917597758)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_47 : checkProfileCanon true 47 12 5 ivs_g12_5_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_47) (mask := mask_g12_5_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_0.symm)
    (by intro i hi; unfold mask_g12_5_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_47_0.symm)
    (by decide +kernel)

private theorem hst_g12_5_48_0 : statsWU 143 59 27 = (105798, 9053044, 3986864, 898437694) := groupStats_143_59_27
private def ivs_g12_5_48 : List AQInterval := [⟨0, 172, 1, 6260535, 6950000, 0, 0, 0⟩]
private def mask_g12_5_48 (i : Nat) : Bool := (i == 0)
private def pSt_g12_5_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (105798, 9053044, 3986864, 898437694)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_48 : checkProfileCanon true 48 12 5 ivs_g12_5_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_48) (mask := mask_g12_5_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_0.symm)
    (by intro i hi; unfold mask_g12_5_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_48_0.symm)
    (by decide +kernel)

private theorem hst_g12_5_49_0 : statsWU 142 59 27 = (104874, 8920912, 3950786, 879542818) := groupStats_142_59_27
private def ivs_g12_5_49 : List AQInterval := [⟨0, 172, 1, 6391606, 6950000, 0, 0, 0⟩]
private def mask_g12_5_49 (i : Nat) : Bool := (i == 0)
private def pSt_g12_5_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (104874, 8920912, 3950786, 879542818)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_49 : checkProfileCanon true 49 12 5 ivs_g12_5_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_49) (mask := mask_g12_5_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_0.symm)
    (by intro i hi; unfold mask_g12_5_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_49_0.symm)
    (by decide +kernel)

private theorem hst_g12_5_50_0 : statsWU 141 59 27 = (103950, 8789704, 3914708, 860911282) := groupStats_141_59_27
private def ivs_g12_5_50 : List AQInterval := [⟨0, 173, 1, 6522677, 6950000, 0, 0, 0⟩]
private def mask_g12_5_50 (i : Nat) : Bool := (i == 0)
private def pSt_g12_5_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (103950, 8789704, 3914708, 860911282)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_50 : checkProfileCanon true 50 12 5 ivs_g12_5_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_50) (mask := mask_g12_5_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_0.symm)
    (by intro i hi; unfold mask_g12_5_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_50_0.symm)
    (by decide +kernel)

theorem groupHi_12_5_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 12 5 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g12_5_7, hpr_g12_5_7⟩
  | 8 => exact ⟨ivs_g12_5_8, hpr_g12_5_8⟩
  | 9 => exact ⟨ivs_g12_5_9, hpr_g12_5_9⟩
  | 10 => exact ⟨ivs_g12_5_10, hpr_g12_5_10⟩
  | 11 => exact ⟨ivs_g12_5_11, hpr_g12_5_11⟩
  | 12 => exact ⟨ivs_g12_5_12, hpr_g12_5_12⟩
  | 13 => exact ⟨ivs_g12_5_13, hpr_g12_5_13⟩
  | 14 => exact ⟨ivs_g12_5_14, hpr_g12_5_14⟩
  | 15 => exact ⟨ivs_g12_5_15, hpr_g12_5_15⟩
  | 16 => exact ⟨ivs_g12_5_16, hpr_g12_5_16⟩
  | 17 => exact ⟨ivs_g12_5_17, hpr_g12_5_17⟩
  | 18 => exact ⟨ivs_g12_5_18, hpr_g12_5_18⟩
  | 19 => exact ⟨ivs_g12_5_19, hpr_g12_5_19⟩
  | 20 => exact ⟨ivs_g12_5_20, hpr_g12_5_20⟩
  | 21 => exact ⟨ivs_g12_5_21, hpr_g12_5_21⟩
  | 22 => exact ⟨ivs_g12_5_22, hpr_g12_5_22⟩
  | 23 => exact ⟨ivs_g12_5_23, hpr_g12_5_23⟩
  | 24 => exact ⟨ivs_g12_5_24, hpr_g12_5_24⟩
  | 25 => exact ⟨ivs_g12_5_25, hpr_g12_5_25⟩
  | 26 => exact ⟨ivs_g12_5_26, hpr_g12_5_26⟩
  | 27 => exact ⟨ivs_g12_5_27, hpr_g12_5_27⟩
  | 28 => exact ⟨ivs_g12_5_28, hpr_g12_5_28⟩
  | 29 => exact ⟨ivs_g12_5_29, hpr_g12_5_29⟩
  | 30 => exact ⟨ivs_g12_5_30, hpr_g12_5_30⟩
  | 31 => exact ⟨ivs_g12_5_31, hpr_g12_5_31⟩
  | 32 => exact ⟨ivs_g12_5_32, hpr_g12_5_32⟩
  | 33 => exact ⟨ivs_g12_5_33, hpr_g12_5_33⟩
  | 34 => exact ⟨ivs_g12_5_34, hpr_g12_5_34⟩
  | 35 => exact ⟨ivs_g12_5_35, hpr_g12_5_35⟩
  | 36 => exact ⟨ivs_g12_5_36, hpr_g12_5_36⟩
  | 37 => exact ⟨ivs_g12_5_37, hpr_g12_5_37⟩
  | 38 => exact ⟨ivs_g12_5_38, hpr_g12_5_38⟩
  | 39 => exact ⟨ivs_g12_5_39, hpr_g12_5_39⟩
  | 40 => exact ⟨ivs_g12_5_40, hpr_g12_5_40⟩
  | 41 => exact ⟨ivs_g12_5_41, hpr_g12_5_41⟩
  | 42 => exact ⟨ivs_g12_5_42, hpr_g12_5_42⟩
  | 43 => exact ⟨ivs_g12_5_43, hpr_g12_5_43⟩
  | 44 => exact ⟨ivs_g12_5_44, hpr_g12_5_44⟩
  | 45 => exact ⟨ivs_g12_5_45, hpr_g12_5_45⟩
  | 46 => exact ⟨ivs_g12_5_46, hpr_g12_5_46⟩
  | 47 => exact ⟨ivs_g12_5_47, hpr_g12_5_47⟩
  | 48 => exact ⟨ivs_g12_5_48, hpr_g12_5_48⟩
  | 49 => exact ⟨ivs_g12_5_49, hpr_g12_5_49⟩
  | 50 => exact ⟨ivs_g12_5_50, hpr_g12_5_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
