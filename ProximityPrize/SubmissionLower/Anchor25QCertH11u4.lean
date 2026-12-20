import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup44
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

private abbrev pB_g11_4_0 := baseRank_60_28
private abbrev pT_g11_4_0 := tailRank_60_28
private theorem hpT_g11_4_0 : buildWUTables 60 28 = (pB_g11_4_0, pT_g11_4_0) := rank_eq_60_28
private abbrev pB_g11_4_5 := baseRank_77_39
private abbrev pT_g11_4_5 := tailRank_77_39
private theorem hpT_g11_4_5 : buildWUTables 77 39 = (pB_g11_4_5, pT_g11_4_5) := rank_eq_77_39
private abbrev pB_g11_4_6 := baseRank_66_34
private abbrev pT_g11_4_6 := tailRank_66_34
private theorem hpT_g11_4_6 : buildWUTables 66 34 = (pB_g11_4_6, pT_g11_4_6) := rank_eq_66_34
private abbrev pB_g11_4_14 := baseRank_68_32
private abbrev pT_g11_4_14 := tailRank_68_32
private theorem hpT_g11_4_14 : buildWUTables 68 32 = (pB_g11_4_14, pT_g11_4_14) := rank_eq_68_32
private abbrev pB_g11_4_19 := baseRank_73_34
private abbrev pT_g11_4_19 := tailRank_73_34
private theorem hpT_g11_4_19 : buildWUTables 73 34 = (pB_g11_4_19, pT_g11_4_19) := rank_eq_73_34
private abbrev pB_g11_4_36 := baseRank_89_43
private abbrev pT_g11_4_36 := tailRank_89_43
private theorem hpT_g11_4_36 : buildWUTables 89 43 = (pB_g11_4_36, pT_g11_4_36) := rank_eq_89_43
private abbrev pB_g11_4_40 := baseRank_63_30
private abbrev pT_g11_4_40 := tailRank_63_30
private theorem hpT_g11_4_40 : buildWUTables 63 30 = (pB_g11_4_40, pT_g11_4_40) := rank_eq_63_30
private abbrev pB_g11_4_51 := baseRank_82_39
private abbrev pT_g11_4_51 := tailRank_82_39
private theorem hpT_g11_4_51 : buildWUTables 82 39 = (pB_g11_4_51, pT_g11_4_51) := rank_eq_82_39
private def pTbl_g11_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g11_4_0, pT_g11_4_0)
  | 5 => (pB_g11_4_5, pT_g11_4_5)
  | 6 => (pB_g11_4_6, pT_g11_4_6)
  | 14 => (pB_g11_4_14, pT_g11_4_14)
  | 19 => (pB_g11_4_19, pT_g11_4_19)
  | 36 => (pB_g11_4_36, pT_g11_4_36)
  | 40 => (pB_g11_4_40, pT_g11_4_40)
  | 51 => (pB_g11_4_51, pT_g11_4_51)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g11_4_7_14 : statsWU 267 68 32 = (285714, 42875008, 12635546, 7766811118) := groupStats_267_68_32
private def ivs_g11_4_7 : List AQInterval := [⟨14, 220, 3, 890054, 2456627, 0, 0, 0⟩, ⟨14, 191, 1, 2456628, 6950000, 163088103885, 162966296521, 0⟩]
private def mask_g11_4_7 (i : Nat) : Bool := (i == 14)
private def pSt_g11_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (285714, 42875008, 12635546, 7766811118)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_7 : checkProfileCanon true 7 11 4 ivs_g11_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_7) (mask := mask_g11_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_14.symm)
    (by intro i hi; unfold mask_g11_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_7_14.symm)
    (by decide +kernel)

private theorem hst_g11_4_8_14 : statsWU 266 68 32 = (284493, 42549001, 12580480, 7679767249) := groupStats_266_68_32
private def ivs_g11_4_8 : List AQInterval := [⟨14, 222, 3, 1021125, 1939431, 0, 0, 0⟩, ⟨14, 214, 2, 1939432, 4800898, 84110942908, 83133210179, 0⟩, ⟨14, 233, 2, 4800899, 6950000, 0, 0, 0⟩]
private def mask_g11_4_8 (i : Nat) : Bool := (i == 14)
private def pSt_g11_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (284493, 42549001, 12580480, 7679767249)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_8 : checkProfileCanon true 8 11 4 ivs_g11_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_8) (mask := mask_g11_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_14.symm)
    (by intro i hi; unfold mask_g11_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_8_14.symm)
    (by decide +kernel)

private theorem hst_g11_4_9_51 : statsWU 291 82 39 = (441760, 73073000, 23532500, 14471386600) := groupStats_291_82_39
private def ivs_g11_4_9 : List AQInterval := [⟨51, 245, 3, 1152196, 2447296, 113202314780, 109566956593, 0⟩, ⟨51, 238, 2, 2447297, 4375586, 175218247213, 174404382423, 0⟩, ⟨51, 256, 2, 4375587, 6950000, 0, 0, 0⟩]
private def mask_g11_4_9 (i : Nat) : Bool := (i == 51)
private def pSt_g11_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (441760, 73073000, 23532500, 14471386600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_9 : checkProfileCanon true 9 11 4 ivs_g11_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_9) (mask := mask_g11_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_9_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_10_51 : statsWU 290 82 39 = (440000, 72560840, 23436680, 14322348040) := groupStats_290_82_39
private def ivs_g11_4_10 : List AQInterval := [⟨51, 249, 3, 1283267, 2828028, 80020509672, 78585784760, 0⟩, ⟨51, 247, 2, 2828029, 5373119, 129423313715, 128756286742, 0⟩, ⟨51, 257, 2, 5373120, 6950000, 0, 0, 0⟩]
private def mask_g11_4_10 (i : Nat) : Bool := (i == 51)
private def pSt_g11_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (440000, 72560840, 23436680, 14322348040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_10 : checkProfileCanon true 10 11 4 ivs_g11_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_10) (mask := mask_g11_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_10_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_11_51 : statsWU 289 82 39 = (438240, 72050440, 23340860, 14174332040) := groupStats_289_82_39
private def ivs_g11_4_11 : List AQInterval := [⟨51, 253, 3, 1414338, 3046981, 64132103462, 62895067429, 0⟩, ⟨51, 251, 2, 3046982, 5721081, 114999331358, 114392217194, 0⟩, ⟨51, 260, 2, 5721082, 6950000, 0, 0, 0⟩]
private def mask_g11_4_11 (i : Nat) : Bool := (i == 51)
private def pSt_g11_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (438240, 72050440, 23340860, 14174332040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_11 : checkProfileCanon true 11 11 4 ivs_g11_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_11) (mask := mask_g11_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_11_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_12_51 : statsWU 288 82 39 = (436480, 71541800, 23245040, 14027335080) := groupStats_288_82_39
private def ivs_g11_4_12 : List AQInterval := [⟨51, 256, 3, 1545409, 3223064, 47207321211, 46126931715, 0⟩, ⟨51, 254, 2, 3223065, 5947620, 107043581710, 106433830525, 0⟩, ⟨51, 263, 2, 5947621, 6950000, 0, 0, 0⟩]
private def mask_g11_4_12 (i : Nat) : Bool := (i == 51)
private def pSt_g11_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (436480, 71541800, 23245040, 14027335080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_12 : checkProfileCanon true 12 11 4 ivs_g11_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_12) (mask := mask_g11_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_12_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_13_51 : statsWU 287 82 39 = (434720, 71034920, 23149220, 13881353640) := groupStats_287_82_39
private def ivs_g11_4_13 : List AQInterval := [⟨51, 259, 3, 1676480, 3377031, 32711597486, 31548975926, 0⟩, ⟨51, 256, 2, 3377032, 6122297, 94003096324, 93397039151, 0⟩, ⟨51, 265, 2, 6122298, 6950000, 0, 0, 0⟩]
private def mask_g11_4_13 (i : Nat) : Bool := (i == 51)
private def pSt_g11_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (434720, 71034920, 23149220, 13881353640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_13 : checkProfileCanon true 13 11 4 ivs_g11_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_13) (mask := mask_g11_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_13_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_14_51 : statsWU 286 82 39 = (432960, 70529800, 23053400, 13736384200) := groupStats_286_82_39
private def ivs_g11_4_14 : List AQInterval := [⟨51, 261, 3, 1807551, 3512450, 14579101644, 13730234381, 0⟩, ⟨51, 257, 2, 3512451, 6257924, 73772077757, 73175796560, 0⟩, ⟨51, 266, 2, 6257925, 6950000, 0, 0, 0⟩]
private def mask_g11_4_14 (i : Nat) : Bool := (i == 51)
private def pSt_g11_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (432960, 70529800, 23053400, 13736384200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_14 : checkProfileCanon true 14 11 4 ivs_g11_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_14) (mask := mask_g11_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_14_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_15_51 : statsWU 285 82 39 = (431200, 70026440, 22957580, 13592423240) := groupStats_285_82_39
private def ivs_g11_4_15 : List AQInterval := [⟨51, 264, 3, 1938622, 3622981, 4629047218, 3787461240, 0⟩, ⟨51, 259, 2, 3622982, 6347955, 76870623455, 76217213751, 0⟩, ⟨51, 267, 2, 6347956, 6950000, 0, 0, 0⟩]
private def mask_g11_4_15 (i : Nat) : Bool := (i == 51)
private def pSt_g11_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (431200, 70026440, 22957580, 13592423240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_15 : checkProfileCanon true 15 11 4 ivs_g11_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_15) (mask := mask_g11_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_15_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_16_51 : statsWU 284 82 39 = (429440, 69524840, 22861760, 13449467240) := groupStats_284_82_39
private def ivs_g11_4_16 : List AQInterval := [⟨51, 268, 3, 2069693, 3668381, 2721788899, 1717628984, 0⟩, ⟨51, 259, 2, 3668382, 6315040, 74721251511, 74016095074, 0⟩, ⟨51, 267, 2, 6315041, 6950000, 0, 0, 0⟩]
private def mask_g11_4_16 (i : Nat) : Bool := (i == 51)
private def pSt_g11_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (429440, 69524840, 22861760, 13449467240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_16 : checkProfileCanon true 16 11 4 ivs_g11_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_16) (mask := mask_g11_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_16_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_17_51 : statsWU 283 82 39 = (427680, 69025000, 22765940, 13307512680) := groupStats_283_82_39
private def ivs_g11_4_17 : List AQInterval := [⟨51, 267, 3, 2200764, 3517520, 0, 0, 0⟩, ⟨51, 255, 2, 3517521, 5852991, 94224037579, 93425585014, 0⟩, ⟨51, 263, 2, 5852992, 6950000, 0, 0, 0⟩]
private def mask_g11_4_17 (i : Nat) : Bool := (i == 51)
private def pSt_g11_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (427680, 69025000, 22765940, 13307512680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_17 : checkProfileCanon true 17 11 4 ivs_g11_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_17) (mask := mask_g11_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_17_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_18_36 : statsWU 287 89 43 = (503558, 83107750, 29065586, 16290914024) := groupStats_287_89_43
private def ivs_g11_4_18 : List AQInterval := [⟨36, 270, 3, 2331835, 3749563, 34781066861, 33310094280, 0⟩, ⟨36, 260, 2, 3749564, 6116072, 115775975964, 114831980939, 0⟩, ⟨36, 269, 2, 6116073, 6950000, 0, 0, 0⟩]
private def mask_g11_4_18 (i : Nat) : Bool := (i == 36)
private def pSt_g11_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (503558, 83107750, 29065586, 16290914024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_18 : checkProfileCanon true 18 11 4 ivs_g11_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_18) (mask := mask_g11_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_36.symm)
    (by intro i hi; unfold mask_g11_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_18_36.symm)
    (by decide +kernel)

private theorem hst_g11_4_19_36 : statsWU 286 89 43 = (501490, 82514234, 28943288, 16120574932) := groupStats_286_89_43
private def ivs_g11_4_19 : List AQInterval := [⟨36, 273, 3, 2462906, 3919022, 15560692210, 14306828497, 0⟩, ⟨36, 263, 2, 3919023, 6401007, 98111156140, 97283375866, 0⟩, ⟨36, 272, 2, 6401008, 6950000, 0, 0, 0⟩]
private def mask_g11_4_19 (i : Nat) : Bool := (i == 36)
private def pSt_g11_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (501490, 82514234, 28943288, 16120574932)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_19 : checkProfileCanon true 19 11 4 ivs_g11_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_19) (mask := mask_g11_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_36.symm)
    (by intro i hi; unfold mask_g11_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_19_36.symm)
    (by decide +kernel)

private theorem hst_g11_4_20_36 : statsWU 285 89 43 = (499422, 81922786, 28820990, 15951420804) := groupStats_285_89_43
private def ivs_g11_4_20 : List AQInterval := [⟨36, 276, 3, 2593977, 4046056, 387161894, 0, 0⟩, ⟨36, 265, 2, 4046057, 6573972, 86496272367, 85577590462, 0⟩, ⟨36, 274, 2, 6573973, 6950000, 0, 0, 0⟩]
private def mask_g11_4_20 (i : Nat) : Bool := (i == 36)
private def pSt_g11_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (499422, 81922786, 28820990, 15951420804)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_20 : checkProfileCanon true 20 11 4 ivs_g11_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_20) (mask := mask_g11_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_36.symm)
    (by intro i hi; unfold mask_g11_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_20_36.symm)
    (by decide +kernel)

private theorem hst_g11_4_21_36 : statsWU 284 89 43 = (497354, 81333406, 28698692, 15783447504) := groupStats_284_89_43
private def ivs_g11_4_21 : List AQInterval := [⟨36, 278, 3, 2725048, 3940671, 0, 0, 0⟩, ⟨36, 262, 2, 3940672, 6188563, 108415550461, 107466961967, 0⟩, ⟨36, 270, 2, 6188564, 6950000, 0, 0, 0⟩]
private def mask_g11_4_21 (i : Nat) : Bool := (i == 36)
private def pSt_g11_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (497354, 81333406, 28698692, 15783447504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_21 : checkProfileCanon true 21 11 4 ivs_g11_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_21) (mask := mask_g11_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_36.symm)
    (by intro i hi; unfold mask_g11_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_21_36.symm)
    (by decide +kernel)

private theorem hst_g11_4_22_5 : statsWU 262 77 39 = (350220, 52417820, 17514120, 9361732640) := groupStats_262_77_39
private theorem hst_g11_4_22_40 : statsWU 233 63 30 = (213435, 28133895, 8734560, 4456562325) := groupStats_233_63_30
private def ivs_g11_4_22 : List AQInterval := [⟨40, 222, 2, 2856119, 5513183, 13169156161, 12815443233, 0⟩, ⟨5, 258, 2, 5513184, 6950000, 0, 0, 0⟩]
private def mask_g11_4_22 (i : Nat) : Bool := (i == 5) || ((i == 40))
private def pSt_g11_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350220, 52417820, 17514120, 9361732640)
  | 40 => (213435, 28133895, 8734560, 4456562325)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_22 : checkProfileCanon true 22 11 4 ivs_g11_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_22) (mask := mask_g11_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => subst hi; exact hpT_g11_4_40.symm)
    (by intro i hi; unfold mask_g11_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_22_5.symm | inr hi => subst hi; exact hst_g11_4_22_40.symm)
    (by decide +kernel)

private theorem hst_g11_4_23_5 : statsWU 261 77 39 = (348660, 52009100, 17434300, 9254648000) := groupStats_261_77_39
private theorem hst_g11_4_23_40 : statsWU 232 63 30 = (212381, 27888313, 8690509, 4399341719) := groupStats_232_63_30
private def ivs_g11_4_23 : List AQInterval := [⟨40, 223, 2, 2987190, 5625548, 5251713681, 4946794318, 0⟩, ⟨5, 258, 2, 5625549, 6950000, 0, 0, 0⟩]
private def mask_g11_4_23 (i : Nat) : Bool := (i == 5) || ((i == 40))
private def pSt_g11_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348660, 52009100, 17434300, 9254648000)
  | 40 => (212381, 27888313, 8690509, 4399341719)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_23 : checkProfileCanon true 23 11 4 ivs_g11_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_23) (mask := mask_g11_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => subst hi; exact hpT_g11_4_40.symm)
    (by intro i hi; unfold mask_g11_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_23_5.symm | inr hi => subst hi; exact hst_g11_4_23_40.symm)
    (by decide +kernel)

private theorem hst_g11_4_24_5 : statsWU 260 77 39 = (347100, 51601940, 17354480, 9148379240) := groupStats_260_77_39
private theorem hst_g11_4_24_40 : statsWU 231 63 30 = (211327, 27643785, 8646458, 4342611223) := groupStats_231_63_30
private def ivs_g11_4_24 : List AQInterval := [⟨40, 225, 2, 3118261, 5713658, 696985155, 394571862, 0⟩, ⟨5, 259, 2, 5713659, 6950000, 0, 0, 0⟩]
private def mask_g11_4_24 (i : Nat) : Bool := (i == 5) || ((i == 40))
private def pSt_g11_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (347100, 51601940, 17354480, 9148379240)
  | 40 => (211327, 27643785, 8646458, 4342611223)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_24 : checkProfileCanon true 24 11 4 ivs_g11_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_24) (mask := mask_g11_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => subst hi; exact hpT_g11_4_40.symm)
    (by intro i hi; unfold mask_g11_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_24_5.symm | inr hi => subst hi; exact hst_g11_4_24_40.symm)
    (by decide +kernel)

private theorem hst_g11_4_25_5 : statsWU 259 77 39 = (345540, 51196340, 17274660, 9042923240) := groupStats_259_77_39
private theorem hst_g11_4_25_40 : statsWU 230 63 30 = (210273, 27400311, 8602407, 4286368729) := groupStats_230_63_30
private def ivs_g11_4_25 : List AQInterval := [⟨40, 228, 2, 3249332, 5709391, 303887322, 1617668, 0⟩, ⟨5, 260, 2, 5709392, 6950000, 0, 0, 0⟩]
private def mask_g11_4_25 (i : Nat) : Bool := (i == 5) || ((i == 40))
private def pSt_g11_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (345540, 51196340, 17274660, 9042923240)
  | 40 => (210273, 27400311, 8602407, 4286368729)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_25 : checkProfileCanon true 25 11 4 ivs_g11_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_25) (mask := mask_g11_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => subst hi; exact hpT_g11_4_40.symm)
    (by intro i hi; unfold mask_g11_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_25_5.symm | inr hi => subst hi; exact hst_g11_4_25_40.symm)
    (by decide +kernel)

private theorem hst_g11_4_26_5 : statsWU 258 77 39 = (343980, 50792300, 17194840, 8938276880) := groupStats_258_77_39
private theorem hst_g11_4_26_6 : statsWU 243 66 34 = (243916, 33549143, 10470317, 5542832439) := groupStats_243_66_34
private def ivs_g11_4_26 : List AQInterval := [⟨6, 237, 2, 3380403, 5907699, 8626885272, 8180551646, 0⟩, ⟨5, 260, 2, 5907700, 6950000, 0, 0, 0⟩]
private def mask_g11_4_26 (i : Nat) : Bool := (i == 5) || ((i == 6))
private def pSt_g11_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (343980, 50792300, 17194840, 8938276880)
  | 6 => (243916, 33549143, 10470317, 5542832439)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_26 : checkProfileCanon true 26 11 4 ivs_g11_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_26) (mask := mask_g11_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => subst hi; exact hpT_g11_4_6.symm)
    (by intro i hi; unfold mask_g11_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_26_5.symm | inr hi => subst hi; exact hst_g11_4_26_6.symm)
    (by decide +kernel)

private theorem hst_g11_4_27_5 : statsWU 257 77 39 = (342420, 50389820, 17115020, 8834437040) := groupStats_257_77_39
private theorem hst_g11_4_27_6 : statsWU 242 66 34 = (242760, 33268235, 10419640, 5474571795) := groupStats_242_66_34
private def ivs_g11_4_27 : List AQInterval := [⟨6, 238, 2, 3511474, 5981779, 1451707259, 1105097657, 0⟩, ⟨5, 261, 2, 5981780, 6950000, 0, 0, 0⟩]
private def mask_g11_4_27 (i : Nat) : Bool := (i == 5) || ((i == 6))
private def pSt_g11_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342420, 50389820, 17115020, 8834437040)
  | 6 => (242760, 33268235, 10419640, 5474571795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_27 : checkProfileCanon true 27 11 4 ivs_g11_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_27) (mask := mask_g11_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => subst hi; exact hpT_g11_4_6.symm)
    (by intro i hi; unfold mask_g11_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_27_5.symm | inr hi => subst hi; exact hst_g11_4_27_6.symm)
    (by decide +kernel)

private theorem hst_g11_4_28_14 : statsWU 246 68 32 = (260073, 36285271, 11479160, 6072308539) := groupStats_246_68_32
private def ivs_g11_4_28 : List AQInterval := [⟨14, 242, 2, 3642545, 5929243, 22400247988, 21670539480, 0⟩, ⟨14, 252, 2, 5929244, 6950000, 0, 0, 0⟩]
private def mask_g11_4_28 (i : Nat) : Bool := (i == 14)
private def pSt_g11_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260073, 36285271, 11479160, 6072308539)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_28 : checkProfileCanon true 28 11 4 ivs_g11_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_28) (mask := mask_g11_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_14.symm)
    (by intro i hi; unfold mask_g11_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_28_14.symm)
    (by decide +kernel)

private theorem hst_g11_4_29_14 : statsWU 245 68 32 = (258852, 35984905, 11424094, 5998418503) := groupStats_245_68_32
private def ivs_g11_4_29 : List AQInterval := [⟨14, 244, 2, 3773616, 6087135, 14089629026, 13590637404, 0⟩, ⟨14, 255, 2, 6087136, 6950000, 0, 0, 0⟩]
private def mask_g11_4_29 (i : Nat) : Bool := (i == 14)
private def pSt_g11_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258852, 35984905, 11424094, 5998418503)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_29 : checkProfileCanon true 29 11 4 ivs_g11_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_29) (mask := mask_g11_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_14.symm)
    (by intro i hi; unfold mask_g11_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_29_14.symm)
    (by decide +kernel)

private theorem hst_g11_4_30_14 : statsWU 244 68 32 = (257631, 35685760, 11369028, 5925127978) := groupStats_244_68_32
private def ivs_g11_4_30 : List AQInterval := [⟨14, 245, 2, 3904687, 6187827, 5458067137, 5088132350, 0⟩, ⟨14, 212, 1, 6187828, 6950000, 0, 0, 0⟩]
private def mask_g11_4_30 (i : Nat) : Bool := (i == 14)
private def pSt_g11_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (257631, 35685760, 11369028, 5925127978)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_30 : checkProfileCanon true 30 11 4 ivs_g11_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_30) (mask := mask_g11_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_14.symm)
    (by intro i hi; unfold mask_g11_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_30_14.symm)
    (by decide +kernel)

private theorem hst_g11_4_31_14 : statsWU 243 68 32 = (256410, 35387836, 11313962, 5852434522) := groupStats_243_68_32
private def ivs_g11_4_31 : List AQInterval := [⟨14, 247, 2, 4035758, 6199186, 1522576595, 1164273583, 0⟩, ⟨14, 212, 1, 6199187, 6950000, 0, 0, 0⟩]
private def mask_g11_4_31 (i : Nat) : Bool := (i == 14)
private def pSt_g11_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (256410, 35387836, 11313962, 5852434522)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_31 : checkProfileCanon true 31 11 4 ivs_g11_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_31) (mask := mask_g11_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_14.symm)
    (by intro i hi; unfold mask_g11_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_31_14.symm)
    (by decide +kernel)

private theorem hst_g11_4_32_5 : statsWU 252 77 39 = (334620, 48400820, 16715920, 8327226440) := groupStats_252_77_39
private theorem hst_g11_4_32_19 : statsWU 235 73 34 = (279300, 37750300, 13188770, 6061428800) := groupStats_235_73_34
private def ivs_g11_4_32 : List AQInterval := [⟨19, 244, 2, 4166829, 6696877, 4703967100, 4293121752, 0⟩, ⟨5, 266, 2, 6696878, 6950000, 0, 0, 0⟩]
private def mask_g11_4_32 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g11_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334620, 48400820, 16715920, 8327226440)
  | 19 => (279300, 37750300, 13188770, 6061428800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_32 : checkProfileCanon true 32 11 4 ivs_g11_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_32) (mask := mask_g11_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => subst hi; exact hpT_g11_4_19.symm)
    (by intro i hi; unfold mask_g11_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_32_5.symm | inr hi => subst hi; exact hst_g11_4_32_19.symm)
    (by decide +kernel)

private theorem hst_g11_4_33_5 : statsWU 251 77 39 = (333060, 48007700, 16636100, 8228160200) := groupStats_251_77_39
private theorem hst_g11_4_33_19 : statsWU 234 73 34 = (277900, 37421300, 13121010, 5984113800) := groupStats_234_73_34
private def ivs_g11_4_33 : List AQInterval := [⟨19, 247, 2, 4297900, 6806910, 380209817, 0, 0⟩, ⟨5, 267, 2, 6806911, 6950000, 0, 0, 0⟩]
private def mask_g11_4_33 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g11_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333060, 48007700, 16636100, 8228160200)
  | 19 => (277900, 37421300, 13121010, 5984113800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_33 : checkProfileCanon true 33 11 4 ivs_g11_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_33) (mask := mask_g11_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_5.symm | inr hi => subst hi; exact hpT_g11_4_19.symm)
    (by intro i hi; unfold mask_g11_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_33_5.symm | inr hi => subst hi; exact hst_g11_4_33_19.symm)
    (by decide +kernel)

private theorem hst_g11_4_34_5 : statsWU 250 77 39 = (331500, 47616140, 16556280, 8129878640) := groupStats_250_77_39
private def ivs_g11_4_34 : List AQInterval := [⟨5, 260, 2, 4428971, 6195088, 25720842751, 25105692688, 0⟩, ⟨5, 268, 2, 6195089, 6950000, 0, 0, 0⟩]
private def mask_g11_4_34 (i : Nat) : Bool := (i == 5)
private def pSt_g11_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331500, 47616140, 16556280, 8129878640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_34 : checkProfileCanon true 34 11 4 ivs_g11_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_34) (mask := mask_g11_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_5.symm)
    (by intro i hi; unfold mask_g11_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_34_5.symm)
    (by decide +kernel)

private theorem hst_g11_4_35_5 : statsWU 249 77 39 = (329940, 47226140, 16476460, 8032378640) := groupStats_249_77_39
private def ivs_g11_4_35 : List AQInterval := [⟨5, 262, 2, 4560042, 6378231, 13800500313, 13211122253, 0⟩, ⟨5, 270, 2, 6378232, 6950000, 0, 0, 0⟩]
private def mask_g11_4_35 (i : Nat) : Bool := (i == 5)
private def pSt_g11_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329940, 47226140, 16476460, 8032378640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_35 : checkProfileCanon true 35 11 4 ivs_g11_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_35) (mask := mask_g11_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_5.symm)
    (by intro i hi; unfold mask_g11_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_35_5.symm)
    (by decide +kernel)

private theorem hst_g11_4_36_5 : statsWU 248 77 39 = (328380, 46837700, 16396640, 7935657080) := groupStats_248_77_39
private def ivs_g11_4_36 : List AQInterval := [⟨5, 264, 2, 4691113, 6514934, 4767699332, 4080110789, 0⟩, ⟨5, 273, 2, 6514935, 6950000, 0, 0, 0⟩]
private def mask_g11_4_36 (i : Nat) : Bool := (i == 5)
private def pSt_g11_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328380, 46837700, 16396640, 7935657080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_36 : checkProfileCanon true 36 11 4 ivs_g11_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_36) (mask := mask_g11_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_5.symm)
    (by intro i hi; unfold mask_g11_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_36_5.symm)
    (by decide +kernel)

private theorem hst_g11_4_37_5 : statsWU 247 77 39 = (326820, 46450820, 16316820, 7839710840) := groupStats_247_77_39
private def ivs_g11_4_37 : List AQInterval := [⟨5, 266, 2, 4822184, 6563428, 0, 0, 0⟩, ⟨5, 222, 1, 6563429, 6950000, 85406648697, 85185293437, 0⟩]
private def mask_g11_4_37 (i : Nat) : Bool := (i == 5)
private def pSt_g11_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (326820, 46450820, 16316820, 7839710840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_37 : checkProfileCanon true 37 11 4 ivs_g11_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_37) (mask := mask_g11_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_5.symm)
    (by intro i hi; unfold mask_g11_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_37_5.symm)
    (by decide +kernel)

private theorem hst_g11_4_38_51 : statsWU 262 82 39 = (390720, 58934920, 20753720, 10551565640) := groupStats_262_82_39
private def ivs_g11_4_38 : List AQInterval := [⟨51, 275, 2, 4953255, 6585119, 38249415276, 36028073781, 0⟩, ⟨51, 276, 2, 6585120, 6950000, 0, 0, 0⟩]
private def mask_g11_4_38 (i : Nat) : Bool := (i == 51)
private def pSt_g11_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (390720, 58934920, 20753720, 10551565640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_38 : checkProfileCanon true 38 11 4 ivs_g11_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_38) (mask := mask_g11_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_38_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_39_51 : statsWU 261 82 39 = (388960, 58473800, 20657900, 10430752200) := groupStats_261_82_39
private def ivs_g11_4_39 : List AQInterval := [⟨51, 278, 2, 5084326, 6852468, 23845369888, 23157761791, 0⟩, ⟨51, 277, 2, 6852469, 6950000, 0, 0, 0⟩]
private def mask_g11_4_39 (i : Nat) : Bool := (i == 51)
private def pSt_g11_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (388960, 58473800, 20657900, 10430752200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_39 : checkProfileCanon true 39 11 4 ivs_g11_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_39) (mask := mask_g11_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_39_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_40_51 : statsWU 260 82 39 = (387200, 58014440, 20562080, 10310859240) := groupStats_260_82_39
private def ivs_g11_4_40 : List AQInterval := [⟨51, 278, 2, 5215397, 6950000, 3092427586, 2525233335, 0⟩]
private def mask_g11_4_40 (i : Nat) : Bool := (i == 51)
private def pSt_g11_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (387200, 58014440, 20562080, 10310859240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_40 : checkProfileCanon true 40 11 4 ivs_g11_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_40) (mask := mask_g11_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_40_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_41_51 : statsWU 259 82 39 = (385440, 57556840, 20466260, 10191883240) := groupStats_259_82_39
private def ivs_g11_4_41 : List AQInterval := [⟨51, 279, 2, 5346468, 6950000, 0, 0, 0⟩]
private def mask_g11_4_41 (i : Nat) : Bool := (i == 51)
private def pSt_g11_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (385440, 57556840, 20466260, 10191883240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_41 : checkProfileCanon true 41 11 4 ivs_g11_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_41) (mask := mask_g11_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_41_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_42_51 : statsWU 258 82 39 = (383680, 57101000, 20370440, 10073820680) := groupStats_258_82_39
private def ivs_g11_4_42 : List AQInterval := [⟨51, 281, 2, 5477539, 6950000, 0, 0, 0⟩]
private def mask_g11_4_42 (i : Nat) : Bool := (i == 51)
private def pSt_g11_4_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (383680, 57101000, 20370440, 10073820680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_42 : checkProfileCanon true 42 11 4 ivs_g11_4_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_42) (mask := mask_g11_4_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_42_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_43_51 : statsWU 257 82 39 = (381920, 56646920, 20274620, 9956668040) := groupStats_257_82_39
private def ivs_g11_4_43 : List AQInterval := [⟨51, 282, 2, 5608610, 6950000, 0, 0, 0⟩]
private def mask_g11_4_43 (i : Nat) : Bool := (i == 51)
private def pSt_g11_4_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (381920, 56646920, 20274620, 9956668040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_43 : checkProfileCanon true 43 11 4 ivs_g11_4_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_43) (mask := mask_g11_4_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_51.symm)
    (by intro i hi; unfold mask_g11_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_43_51.symm)
    (by decide +kernel)

private theorem hst_g11_4_44_36 : statsWU 261 89 43 = (449790, 68348434, 25885838, 12236457332) := groupStats_261_89_43
private def ivs_g11_4_44 : List AQInterval := [⟨36, 280, 2, 5739681, 6950000, 0, 0, 0⟩]
private def mask_g11_4_44 (i : Nat) : Bool := (i == 36)
private def pSt_g11_4_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (449790, 68348434, 25885838, 12236457332)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_44 : checkProfileCanon true 44 11 4 ivs_g11_4_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_44) (mask := mask_g11_4_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_36.symm)
    (by intro i hi; unfold mask_g11_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_44_36.symm)
    (by decide +kernel)

private theorem hst_g11_4_45_36 : statsWU 260 89 43 = (447722, 67808686, 25763540, 12095583104) := groupStats_260_89_43
private def ivs_g11_4_45 : List AQInterval := [⟨36, 281, 2, 5870752, 6950000, 0, 0, 0⟩]
private def mask_g11_4_45 (i : Nat) : Bool := (i == 36)
private def pSt_g11_4_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (447722, 67808686, 25763540, 12095583104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_45 : checkProfileCanon true 45 11 4 ivs_g11_4_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_45) (mask := mask_g11_4_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_36.symm)
    (by intro i hi; unfold mask_g11_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_45_36.symm)
    (by decide +kernel)

private theorem hst_g11_4_46_0 : statsWU 145 60 28 = (111012, 9636671, 4259810, 969871969) := groupStats_145_60_28
private def ivs_g11_4_46 : List AQInterval := [⟨0, 170, 1, 6001823, 6950000, 11452617848, 11297416988, 0⟩]
private def mask_g11_4_46 (i : Nat) : Bool := (i == 0)
private def pSt_g11_4_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (111012, 9636671, 4259810, 969871969)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_46 : checkProfileCanon true 46 11 4 ivs_g11_4_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_46) (mask := mask_g11_4_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_0.symm)
    (by intro i hi; unfold mask_g11_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_46_0.symm)
    (by decide +kernel)

private theorem hst_g11_4_47_0 : statsWU 144 60 28 = (110055, 9497906, 4221762, 949751044) := groupStats_144_60_28
private def ivs_g11_4_47 : List AQInterval := [⟨0, 169, 1, 6132894, 6950000, 5160438566, 5084332527, 0⟩]
private def mask_g11_4_47 (i : Nat) : Bool := (i == 0)
private def pSt_g11_4_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (110055, 9497906, 4221762, 949751044)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_47 : checkProfileCanon true 47 11 4 ivs_g11_4_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_47) (mask := mask_g11_4_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_0.symm)
    (by intro i hi; unfold mask_g11_4_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_47_0.symm)
    (by decide +kernel)

private theorem hst_g11_4_48_0 : statsWU 143 60 28 = (109098, 9360098, 4183714, 929906692) := groupStats_143_60_28
private def ivs_g11_4_48 : List AQInterval := [⟨0, 169, 1, 6263965, 6950000, 0, 0, 0⟩]
private def mask_g11_4_48 (i : Nat) : Bool := (i == 0)
private def pSt_g11_4_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (109098, 9360098, 4183714, 929906692)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_48 : checkProfileCanon true 48 11 4 ivs_g11_4_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_48) (mask := mask_g11_4_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_0.symm)
    (by intro i hi; unfold mask_g11_4_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_48_0.symm)
    (by decide +kernel)

private theorem hst_g11_4_49_0 : statsWU 142 60 28 = (108141, 9223247, 4145666, 910336999) := groupStats_142_60_28
private def ivs_g11_4_49 : List AQInterval := [⟨0, 169, 1, 6395036, 6950000, 0, 0, 0⟩]
private def mask_g11_4_49 (i : Nat) : Bool := (i == 0)
private def pSt_g11_4_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (108141, 9223247, 4145666, 910336999)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_49 : checkProfileCanon true 49 11 4 ivs_g11_4_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_49) (mask := mask_g11_4_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_0.symm)
    (by intro i hi; unfold mask_g11_4_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_49_0.symm)
    (by decide +kernel)

private theorem hst_g11_4_50_0 : statsWU 141 60 28 = (107184, 9087353, 4107618, 891040051) := groupStats_141_60_28
private def ivs_g11_4_50 : List AQInterval := [⟨0, 169, 1, 6526107, 6950000, 0, 0, 0⟩]
private def mask_g11_4_50 (i : Nat) : Bool := (i == 0)
private def pSt_g11_4_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (107184, 9087353, 4107618, 891040051)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_50 : checkProfileCanon true 50 11 4 ivs_g11_4_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_50) (mask := mask_g11_4_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_0.symm)
    (by intro i hi; unfold mask_g11_4_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_50_0.symm)
    (by decide +kernel)

theorem groupHi_11_4_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 11 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g11_4_7, hpr_g11_4_7⟩
  | 8 => exact ⟨ivs_g11_4_8, hpr_g11_4_8⟩
  | 9 => exact ⟨ivs_g11_4_9, hpr_g11_4_9⟩
  | 10 => exact ⟨ivs_g11_4_10, hpr_g11_4_10⟩
  | 11 => exact ⟨ivs_g11_4_11, hpr_g11_4_11⟩
  | 12 => exact ⟨ivs_g11_4_12, hpr_g11_4_12⟩
  | 13 => exact ⟨ivs_g11_4_13, hpr_g11_4_13⟩
  | 14 => exact ⟨ivs_g11_4_14, hpr_g11_4_14⟩
  | 15 => exact ⟨ivs_g11_4_15, hpr_g11_4_15⟩
  | 16 => exact ⟨ivs_g11_4_16, hpr_g11_4_16⟩
  | 17 => exact ⟨ivs_g11_4_17, hpr_g11_4_17⟩
  | 18 => exact ⟨ivs_g11_4_18, hpr_g11_4_18⟩
  | 19 => exact ⟨ivs_g11_4_19, hpr_g11_4_19⟩
  | 20 => exact ⟨ivs_g11_4_20, hpr_g11_4_20⟩
  | 21 => exact ⟨ivs_g11_4_21, hpr_g11_4_21⟩
  | 22 => exact ⟨ivs_g11_4_22, hpr_g11_4_22⟩
  | 23 => exact ⟨ivs_g11_4_23, hpr_g11_4_23⟩
  | 24 => exact ⟨ivs_g11_4_24, hpr_g11_4_24⟩
  | 25 => exact ⟨ivs_g11_4_25, hpr_g11_4_25⟩
  | 26 => exact ⟨ivs_g11_4_26, hpr_g11_4_26⟩
  | 27 => exact ⟨ivs_g11_4_27, hpr_g11_4_27⟩
  | 28 => exact ⟨ivs_g11_4_28, hpr_g11_4_28⟩
  | 29 => exact ⟨ivs_g11_4_29, hpr_g11_4_29⟩
  | 30 => exact ⟨ivs_g11_4_30, hpr_g11_4_30⟩
  | 31 => exact ⟨ivs_g11_4_31, hpr_g11_4_31⟩
  | 32 => exact ⟨ivs_g11_4_32, hpr_g11_4_32⟩
  | 33 => exact ⟨ivs_g11_4_33, hpr_g11_4_33⟩
  | 34 => exact ⟨ivs_g11_4_34, hpr_g11_4_34⟩
  | 35 => exact ⟨ivs_g11_4_35, hpr_g11_4_35⟩
  | 36 => exact ⟨ivs_g11_4_36, hpr_g11_4_36⟩
  | 37 => exact ⟨ivs_g11_4_37, hpr_g11_4_37⟩
  | 38 => exact ⟨ivs_g11_4_38, hpr_g11_4_38⟩
  | 39 => exact ⟨ivs_g11_4_39, hpr_g11_4_39⟩
  | 40 => exact ⟨ivs_g11_4_40, hpr_g11_4_40⟩
  | 41 => exact ⟨ivs_g11_4_41, hpr_g11_4_41⟩
  | 42 => exact ⟨ivs_g11_4_42, hpr_g11_4_42⟩
  | 43 => exact ⟨ivs_g11_4_43, hpr_g11_4_43⟩
  | 44 => exact ⟨ivs_g11_4_44, hpr_g11_4_44⟩
  | 45 => exact ⟨ivs_g11_4_45, hpr_g11_4_45⟩
  | 46 => exact ⟨ivs_g11_4_46, hpr_g11_4_46⟩
  | 47 => exact ⟨ivs_g11_4_47, hpr_g11_4_47⟩
  | 48 => exact ⟨ivs_g11_4_48, hpr_g11_4_48⟩
  | 49 => exact ⟨ivs_g11_4_49, hpr_g11_4_49⟩
  | 50 => exact ⟨ivs_g11_4_50, hpr_g11_4_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
