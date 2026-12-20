import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup4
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

private abbrev pB_g11_2_0 := baseRank_89_45
private abbrev pT_g11_2_0 := tailRank_89_45
private theorem hpT_g11_2_0 : buildWUTables 89 45 = (pB_g11_2_0, pT_g11_2_0) := rank_eq_89_45
private abbrev pB_g11_2_2 := baseRank_82_41
private abbrev pT_g11_2_2 := tailRank_82_41
private theorem hpT_g11_2_2 : buildWUTables 82 41 = (pB_g11_2_2, pT_g11_2_2) := rank_eq_82_41
private abbrev pB_g11_2_11 := baseRank_77_41
private abbrev pT_g11_2_11 := tailRank_77_41
private theorem hpT_g11_2_11 : buildWUTables 77 41 = (pB_g11_2_11, pT_g11_2_11) := rank_eq_77_41
private abbrev pB_g11_2_14 := baseRank_68_34
private abbrev pT_g11_2_14 := tailRank_68_34
private theorem hpT_g11_2_14 : buildWUTables 68 34 = (pB_g11_2_14, pT_g11_2_14) := rank_eq_68_34
private abbrev pB_g11_2_20 := baseRank_63_32
private abbrev pT_g11_2_20 := tailRank_63_32
private theorem hpT_g11_2_20 : buildWUTables 63 32 = (pB_g11_2_20, pT_g11_2_20) := rank_eq_63_32
private abbrev pB_g11_2_36 := baseRank_81_42
private abbrev pT_g11_2_36 := tailRank_81_42
private theorem hpT_g11_2_36 : buildWUTables 81 42 = (pB_g11_2_36, pT_g11_2_36) := rank_eq_81_42
private def pTbl_g11_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 36 => (pB_g11_2_36, pT_g11_2_36)
  | 0 => (pB_g11_2_0, pT_g11_2_0)
  | 2 => (pB_g11_2_2, pT_g11_2_2)
  | 11 => (pB_g11_2_11, pT_g11_2_11)
  | 14 => (pB_g11_2_14, pT_g11_2_14)
  | 20 => (pB_g11_2_20, pT_g11_2_20)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g11_2_9_2 : statsWU 291 82 41 = (442764, 73239663, 23614073, 14504323743) := groupStats_291_82_41
private def ivs_g11_2_9 : List AQInterval := [⟨2, 245, 3, 1153052, 2454526, 166693192936, 166193308004, 0⟩, ⟨2, 245, 3, 2454527, 3056917, 0, 0, 0⟩, ⟨2, 242, 2, 3056918, 5687209, 0, 0, 0⟩, ⟨2, 251, 2, 5687210, 6560000, 0, 0, 0⟩]
private def mask_g11_2_9 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (442764, 73239663, 23614073, 14504323743)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_9 : checkProfileCanon true 9 11 2 ivs_g11_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_9) (mask := mask_g11_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_9_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_10_2 : statsWU 290 82 41 = (441000, 72726339, 23517928, 14354946459) := groupStats_290_82_41
private def ivs_g11_2_10 : List AQInterval := [⟨2, 249, 3, 1284123, 2851174, 118952406039, 118463645841, 0⟩, ⟨2, 250, 3, 2851175, 3301480, 0, 0, 0⟩, ⟨2, 250, 2, 3301481, 6382629, 0, 0, 0⟩, ⟨2, 252, 2, 6382630, 6560000, 0, 0, 0⟩]
private def mask_g11_2_10 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (441000, 72726339, 23517928, 14354946459)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_10 : checkProfileCanon true 10 11 2 ivs_g11_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_10) (mask := mask_g11_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_10_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_11_2 : statsWU 289 82 41 = (439236, 72214779, 23421783, 14206594059) := groupStats_289_82_41
private def ivs_g11_2_11 : List AQInterval := [⟨2, 253, 3, 1415194, 3070209, 97784399478, 97295660718, 0⟩, ⟨2, 254, 3, 3070210, 3471021, 0, 0, 0⟩, ⟨2, 223, 1, 3471022, 6560000, 489081246570, 488880258174, 0⟩]
private def mask_g11_2_11 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (439236, 72214779, 23421783, 14206594059)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_11 : checkProfileCanon true 11 11 2 ivs_g11_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_11) (mask := mask_g11_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_11_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_12_2 : statsWU 288 82 41 = (437472, 71704983, 23325638, 14059263015) := groupStats_288_82_41
private def ivs_g11_2_12 : List AQInterval := [⟨2, 257, 3, 1546265, 3279633, 76635592936, 76146880775, 0⟩, ⟨2, 257, 3, 3279634, 3576799, 0, 0, 0⟩, ⟨2, 221, 1, 3576800, 6560000, 480863651058, 480665463894, 0⟩]
private def mask_g11_2_12 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437472, 71704983, 23325638, 14059263015)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_12 : checkProfileCanon true 12 11 2 ivs_g11_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_12) (mask := mask_g11_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_12_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_13_2 : statsWU 287 82 41 = (435708, 71196951, 23229493, 13912949799) := groupStats_287_82_41
private def ivs_g11_2_13 : List AQInterval := [⟨2, 259, 3, 1677336, 3416638, 52625999478, 52142863182, 0⟩, ⟨2, 260, 3, 3416639, 3671652, 0, 0, 0⟩, ⟨2, 221, 1, 3671653, 6560000, 465465253302, 465269867370, 0⟩]
private def mask_g11_2_13 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435708, 71196951, 23229493, 13912949799)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_13 : checkProfileCanon true 13 11 2 ivs_g11_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_13) (mask := mask_g11_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_13_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_14_2 : statsWU 286 82 41 = (433944, 70690683, 23133348, 13767650883) := groupStats_286_82_41
private def ivs_g11_2_14 : List AQInterval := [⟨2, 264, 3, 1808407, 3463844, 59480366978, 58983477808, 0⟩, ⟨2, 262, 3, 3463845, 3708367, 0, 0, 0⟩, ⟨2, 222, 1, 3708368, 6560000, 469574051058, 469377264510, 0⟩]
private def mask_g11_2_14 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433944, 70690683, 23133348, 13767650883)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_14 : checkProfileCanon true 14 11 2 ivs_g11_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_14) (mask := mask_g11_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_14_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_15_2 : statsWU 285 82 41 = (432180, 70186179, 23037203, 13623362739) := groupStats_285_82_41
private def ivs_g11_2_15 : List AQInterval := [⟨2, 262, 3, 1939478, 3651885, 0, 0, 0⟩, ⟨2, 264, 3, 3651886, 3733796, 0, 0, 0⟩, ⟨2, 262, 2, 3733797, 6407965, 152594432718, 152270890422, 0⟩, ⟨2, 259, 2, 6407966, 6560000, 0, 0, 0⟩]
private def mask_g11_2_15 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (432180, 70186179, 23037203, 13623362739)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_15 : checkProfileCanon true 15 11 2 ivs_g11_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_15) (mask := mask_g11_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_15_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_16_2 : statsWU 284 82 41 = (430416, 69683439, 22941058, 13480081839) := groupStats_284_82_41
private def ivs_g11_2_16 : List AQInterval := [⟨2, 267, 3, 2070549, 3776012, 0, 0, 0⟩, ⟨2, 268, 3, 3776013, 3808302, 0, 0, 0⟩, ⟨2, 256, 2, 3808303, 6463799, 0, 0, 0⟩, ⟨2, 258, 2, 6463800, 6560000, 0, 0, 0⟩]
private def mask_g11_2_16 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (430416, 69683439, 22941058, 13480081839)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_16 : checkProfileCanon true 16 11 2 ivs_g11_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_16) (mask := mask_g11_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_16_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_17_2 : statsWU 283 82 41 = (428652, 69182463, 22844913, 13337804655) := groupStats_283_82_41
private def ivs_g11_2_17 : List AQInterval := [⟨2, 271, 3, 2201620, 3765524, 0, 0, 0⟩, ⟨2, 262, 2, 3765525, 6315015, 152594432718, 152270890422, 0⟩, ⟨2, 260, 2, 6315016, 6560000, 0, 0, 0⟩]
private def mask_g11_2_17 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428652, 69182463, 22844913, 13337804655)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_17 : checkProfileCanon true 17 11 2 ivs_g11_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_17) (mask := mask_g11_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_17_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_18_2 : statsWU 282 82 41 = (426888, 68683251, 22748768, 13196527659) := groupStats_282_82_41
private def ivs_g11_2_18 : List AQInterval := [⟨2, 267, 3, 2332691, 3534334, 0, 0, 0⟩, ⟨2, 255, 2, 3534335, 5736903, 156226455021, 155911316421, 0⟩, ⟨2, 255, 2, 5736904, 6285235, 0, 0, 0⟩, ⟨2, 262, 2, 6285236, 6560000, 0, 0, 0⟩]
private def mask_g11_2_18 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (426888, 68683251, 22748768, 13196527659)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_18 : checkProfileCanon true 18 11 2 ivs_g11_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_18) (mask := mask_g11_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_18_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_19_0 : statsWU 286 89 45 = (501975, 82594380, 28986210, 16136195790) := groupStats_286_89_45
private def ivs_g11_2_19 : List AQInterval := [⟨0, 275, 3, 2463762, 4022034, 28229010696, 27673954674, 0⟩, ⟨0, 275, 3, 4022035, 4146744, 0, 0, 0⟩, ⟨0, 261, 2, 4146745, 6560000, 0, 0, 0⟩]
private def mask_g11_2_19 (i : Nat) : Bool := (i == 0)
private def pSt_g11_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501975, 82594380, 28986210, 16136195790)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_19 : checkProfileCanon true 19 11 2 ivs_g11_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_19) (mask := mask_g11_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_0.symm)
    (by intro i hi; unfold mask_g11_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_19_0.symm)
    (by decide +kernel)

private theorem hst_g11_2_20_0 : statsWU 285 89 45 = (499905, 82002360, 28863735, 15966878070) := groupStats_285_89_45
private def ivs_g11_2_20 : List AQInterval := [⟨0, 277, 3, 2594833, 4153596, 0, 0, 0⟩, ⟨0, 261, 2, 4153597, 6560000, 0, 0, 0⟩]
private def mask_g11_2_20 (i : Nat) : Bool := (i == 0)
private def pSt_g11_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499905, 82002360, 28863735, 15966878070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_20 : checkProfileCanon true 20 11 2 ivs_g11_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_20) (mask := mask_g11_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_0.symm)
    (by intro i hi; unfold mask_g11_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_20_0.symm)
    (by decide +kernel)

private theorem hst_g11_2_21_0 : statsWU 284 89 45 = (497835, 81412410, 28741260, 15798742320) := groupStats_284_89_45
private def ivs_g11_2_21 : List AQInterval := [⟨0, 281, 3, 2725904, 4148495, 0, 0, 0⟩, ⟨0, 265, 2, 4148496, 6378168, 169768737078, 169405095003, 0⟩, ⟨0, 262, 2, 6378169, 6560000, 0, 0, 0⟩]
private def mask_g11_2_21 (i : Nat) : Bool := (i == 0)
private def pSt_g11_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497835, 81412410, 28741260, 15798742320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_21 : checkProfileCanon true 21 11 2 ivs_g11_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_21) (mask := mask_g11_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_0.symm)
    (by intro i hi; unfold mask_g11_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_21_0.symm)
    (by decide +kernel)

private theorem hst_g11_2_22_0 : statsWU 283 89 45 = (495765, 80824530, 28618785, 15631784400) := groupStats_283_89_45
private theorem hst_g11_2_22_14 : statsWU 252 68 34 = (268275, 38238375, 11868465, 6549789575) := groupStats_252_68_34
private def ivs_g11_2_22 : List AQInterval := [⟨0, 276, 3, 2856975, 3688029, 0, 0, 0⟩, ⟨14, 237, 2, 3688030, 6560000, 0, 0, 0⟩]
private def mask_g11_2_22 (i : Nat) : Bool := (i == 0) || (((i == 14)))
private def pSt_g11_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495765, 80824530, 28618785, 15631784400)
  | 14 => (268275, 38238375, 11868465, 6549789575)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_22 : checkProfileCanon true 22 11 2 ivs_g11_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_22) (mask := mask_g11_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_0.symm | inr hi => subst hi; exact hpT_g11_2_14.symm)
    (by intro i hi; unfold mask_g11_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_22_0.symm | inr hi => subst hi; exact hst_g11_2_22_14.symm)
    (by decide +kernel)

private theorem hst_g11_2_23_20 : statsWU 232 63 32 = (212784, 27941408, 8715696, 4407700528) := groupStats_232_63_32
private def ivs_g11_2_23 : List AQInterval := [⟨20, 225, 2, 2988046, 5735310, 12889165261, 12714974762, 0⟩, ⟨20, 225, 2, 5735311, 5938212, 0, 0, 0⟩, ⟨20, 239, 2, 5938213, 6556211, 0, 0, 0⟩, ⟨20, 240, 2, 6556212, 6560000, 0, 0, 0⟩]
private def mask_g11_2_23 (i : Nat) : Bool := (i == 20)
private def pSt_g11_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (212784, 27941408, 8715696, 4407700528)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_23 : checkProfileCanon true 23 11 2 ivs_g11_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_23) (mask := mask_g11_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_20.symm)
    (by intro i hi; unfold mask_g11_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_23_20.symm)
    (by decide +kernel)

private theorem hst_g11_2_24_20 : statsWU 231 63 32 = (211728, 27696416, 8671520, 4350862384) := groupStats_231_63_32
private def ivs_g11_2_24 : List AQInterval := [⟨20, 226, 2, 3119117, 5879080, 0, 0, 0⟩, ⟨20, 227, 2, 5879081, 5935126, 0, 0, 0⟩, ⟨20, 197, 1, 5935127, 6560000, 85897417755, 85814409819, 0⟩]
private def mask_g11_2_24 (i : Nat) : Bool := (i == 20)
private def pSt_g11_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (211728, 27696416, 8671520, 4350862384)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_24 : checkProfileCanon true 24 11 2 ivs_g11_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_24) (mask := mask_g11_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_20.symm)
    (by intro i hi; unfold mask_g11_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_24_20.symm)
    (by decide +kernel)

private theorem hst_g11_2_25_20 : statsWU 230 63 32 = (210672, 27452480, 8627344, 4294513168) := groupStats_230_63_32
private def ivs_g11_2_25 : List AQInterval := [⟨20, 229, 2, 3250188, 5890166, 0, 0, 0⟩, ⟨20, 196, 1, 5890167, 6560000, 92655817755, 92571971355, 0⟩]
private def mask_g11_2_25 (i : Nat) : Bool := (i == 20)
private def pSt_g11_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (210672, 27452480, 8627344, 4294513168)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_25 : checkProfileCanon true 25 11 2 ivs_g11_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_25) (mask := mask_g11_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_20.symm)
    (by intro i hi; unfold mask_g11_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_25_20.symm)
    (by decide +kernel)

private theorem hst_g11_2_26_14 : statsWU 248 68 34 = (263375, 37010925, 11647125, 6242307225) := groupStats_248_68_34
private def ivs_g11_2_26 : List AQInterval := [⟨14, 240, 2, 3381259, 5614425, 67196266109, 66975974779, 0⟩, ⟨14, 240, 2, 5614426, 6521937, 0, 0, 0⟩, ⟨14, 241, 2, 6521938, 6560000, 0, 0, 0⟩]
private def mask_g11_2_26 (i : Nat) : Bool := (i == 14)
private def pSt_g11_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (263375, 37010925, 11647125, 6242307225)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_26 : checkProfileCanon true 26 11 2 ivs_g11_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_26) (mask := mask_g11_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_14.symm)
    (by intro i hi; unfold mask_g11_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_26_14.symm)
    (by decide +kernel)

private theorem hst_g11_2_27_14 : statsWU 247 68 34 = (262150, 36707125, 11591790, 6166964825) := groupStats_247_68_34
private def ivs_g11_2_27 : List AQInterval := [⟨14, 243, 2, 3512330, 5814436, 56815462886, 56595179893, 0⟩, ⟨14, 242, 2, 5814437, 6560000, 0, 0, 0⟩]
private def mask_g11_2_27 (i : Nat) : Bool := (i == 14)
private def pSt_g11_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (262150, 36707125, 11591790, 6166964825)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_27 : checkProfileCanon true 27 11 2 ivs_g11_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_27) (mask := mask_g11_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_14.symm)
    (by intro i hi; unfold mask_g11_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_27_14.symm)
    (by decide +kernel)

private theorem hst_g11_2_28_14 : statsWU 246 68 34 = (260925, 36404550, 11536455, 6092228800) := groupStats_246_68_34
private def ivs_g11_2_28 : List AQInterval := [⟨14, 245, 2, 3643401, 5986749, 45055462886, 44836638868, 0⟩, ⟨14, 244, 2, 5986750, 6560000, 0, 0, 0⟩]
private def mask_g11_2_28 (i : Nat) : Bool := (i == 14)
private def pSt_g11_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260925, 36404550, 11536455, 6092228800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_28 : checkProfileCanon true 28 11 2 ivs_g11_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_28) (mask := mask_g11_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_14.symm)
    (by intro i hi; unfold mask_g11_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_28_14.symm)
    (by decide +kernel)

private theorem hst_g11_2_29_14 : statsWU 245 68 34 = (259700, 36103200, 11481120, 6018096700) := groupStats_245_68_34
private def ivs_g11_2_29 : List AQInterval := [⟨14, 246, 2, 3774472, 6410308, 17420272573, 17208722786, 0⟩, ⟨14, 246, 2, 6410309, 6560000, 0, 0, 0⟩]
private def mask_g11_2_29 (i : Nat) : Bool := (i == 14)
private def pSt_g11_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259700, 36103200, 11481120, 6018096700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_29 : checkProfileCanon true 29 11 2 ivs_g11_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_29) (mask := mask_g11_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_14.symm)
    (by intro i hi; unfold mask_g11_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_29_14.symm)
    (by decide +kernel)

private theorem hst_g11_2_30_14 : statsWU 244 68 34 = (258475, 35803075, 11425785, 5944566075) := groupStats_244_68_34
private def ivs_g11_2_30 : List AQInterval := [⟨14, 246, 2, 3905543, 6491428, 2901879057, 2694704607, 0⟩, ⟨14, 247, 2, 6491429, 6560000, 0, 0, 0⟩]
private def mask_g11_2_30 (i : Nat) : Bool := (i == 14)
private def pSt_g11_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258475, 35803075, 11425785, 5944566075)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_30 : checkProfileCanon true 30 11 2 ivs_g11_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_30) (mask := mask_g11_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_14.symm)
    (by intro i hi; unfold mask_g11_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_30_14.symm)
    (by decide +kernel)

private theorem hst_g11_2_31_14 : statsWU 243 68 34 = (257250, 35504175, 11370450, 5871634475) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 68 34 = (41650, 1978375, 1631490, 101855075)) (by decide +kernel : tailPlate 68 34 = (1225, 55335)) (by decide +kernel)
private def ivs_g11_2_31 : List AQInterval := [⟨14, 249, 2, 4036614, 6560000, 0, 0, 0⟩]
private def mask_g11_2_31 (i : Nat) : Bool := (i == 14)
private def pSt_g11_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (257250, 35504175, 11370450, 5871634475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_31 : checkProfileCanon true 31 11 2 ivs_g11_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_31) (mask := mask_g11_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_31 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g11_2_14.symm)
    (by intro i hi; unfold mask_g11_2_31 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g11_2_31_14.symm)
    (by decide +kernel)

private theorem hst_g11_2_32_11 : statsWU 252 77 41 = (334620, 48400820, 16715920, 8327226440) := groupStats_252_77_41
private def ivs_g11_2_32 : List AQInterval := [⟨11, 255, 2, 4167685, 6004562, 27723342366, 27456758454, 0⟩, ⟨11, 257, 2, 6004563, 6457493, 0, 0, 0⟩, ⟨11, 259, 2, 6457494, 6560000, 0, 0, 0⟩]
private def mask_g11_2_32 (i : Nat) : Bool := (i == 11)
private def pSt_g11_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334620, 48400820, 16715920, 8327226440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_32 : checkProfileCanon true 32 11 2 ivs_g11_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_32) (mask := mask_g11_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_32_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_33_11 : statsWU 251 77 41 = (333060, 48007700, 16636100, 8228160200) := groupStats_251_77_41
private def ivs_g11_2_33 : List AQInterval := [⟨11, 258, 2, 4298756, 6231628, 19651338366, 19384768746, 0⟩, ⟨11, 260, 2, 6231629, 6560000, 0, 0, 0⟩]
private def mask_g11_2_33 (i : Nat) : Bool := (i == 11)
private def pSt_g11_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (333060, 48007700, 16636100, 8228160200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_33 : checkProfileCanon true 33 11 2 ivs_g11_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_33) (mask := mask_g11_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_33_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_34_11 : statsWU 250 77 41 = (331500, 47616140, 16556280, 8129878640) := groupStats_250_77_41
private def ivs_g11_2_34 : List AQInterval := [⟨11, 261, 2, 4429827, 6449687, 11577334374, 11310782619, 0⟩, ⟨11, 262, 2, 6449688, 6560000, 0, 0, 0⟩]
private def mask_g11_2_34 (i : Nat) : Bool := (i == 11)
private def pSt_g11_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (331500, 47616140, 16556280, 8129878640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_34 : checkProfileCanon true 34 11 2 ivs_g11_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_34) (mask := mask_g11_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_34_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_35_11 : statsWU 249 77 41 = (329940, 47226140, 16476460, 8032378640) := groupStats_249_77_41
private def ivs_g11_2_35 : List AQInterval := [⟨11, 262, 2, 4560898, 6560000, 0, 0, 0⟩]
private def mask_g11_2_35 (i : Nat) : Bool := (i == 11)
private def pSt_g11_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (329940, 47226140, 16476460, 8032378640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_35 : checkProfileCanon true 35 11 2 ivs_g11_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_35) (mask := mask_g11_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_35_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_36_36 : statsWU 267 81 42 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_42
private def ivs_g11_2_36 : List AQInterval := [⟨36, 271, 2, 4691969, 6560000, 89928639341, 89617949920, 0⟩]
private def mask_g11_2_36 (i : Nat) : Bool := (i == 36)
private def pSt_g11_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_36 : checkProfileCanon true 36 11 2 ivs_g11_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_36) (mask := mask_g11_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_36 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g11_2_36.symm)
    (by intro i hi; unfold mask_g11_2_36 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g11_2_36_36.symm)
    (by decide +kernel)

private theorem hst_g11_2_37_2 : statsWU 263 82 41 = (393372, 59533383, 20922013, 10697608215) := groupStats_263_82_41
private def ivs_g11_2_37 : List AQInterval := [⟨2, 275, 2, 4823040, 6387563, 96597610607, 96272237347, 0⟩, ⟨2, 272, 2, 6387564, 6560000, 0, 0, 0⟩]
private def mask_g11_2_37 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393372, 59533383, 20922013, 10697608215)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_37 : checkProfileCanon true 37 11 2 ivs_g11_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_37) (mask := mask_g11_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_37_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_38_2 : statsWU 262 82 41 = (391608, 59069451, 20825868, 10575594099) := groupStats_262_82_41
private def ivs_g11_2_38 : List AQInterval := [⟨2, 273, 2, 4954111, 6560000, 25903246082, 25600726921, 0⟩]
private def mask_g11_2_38 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391608, 59069451, 20825868, 10575594099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_38 : checkProfileCanon true 38 11 2 ivs_g11_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_38) (mask := mask_g11_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_38_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_39_2 : statsWU 261 82 41 = (389844, 58607283, 20729723, 10454506083) := groupStats_261_82_41
private def ivs_g11_2_39 : List AQInterval := [⟨2, 273, 2, 5085182, 6560000, 3784855021, 3488628707, 0⟩]
private def mask_g11_2_39 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389844, 58607283, 20729723, 10454506083)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_39 : checkProfileCanon true 39 11 2 ivs_g11_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_39) (mask := mask_g11_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_39_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_40_2 : statsWU 260 82 41 = (388080, 58146879, 20633578, 10334340639) := groupStats_260_82_41
private def ivs_g11_2_40 : List AQInterval := [⟨2, 272, 2, 5216253, 6560000, 0, 0, 0⟩]
private def mask_g11_2_40 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (388080, 58146879, 20633578, 10334340639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_40 : checkProfileCanon true 40 11 2 ivs_g11_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_40) (mask := mask_g11_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_40_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_41_2 : statsWU 259 82 41 = (386316, 57688239, 20537433, 10215094239) := groupStats_259_82_41
private def ivs_g11_2_41 : List AQInterval := [⟨2, 273, 2, 5347324, 6560000, 0, 0, 0⟩]
private def mask_g11_2_41 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386316, 57688239, 20537433, 10215094239)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_41 : checkProfileCanon true 41 11 2 ivs_g11_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_41) (mask := mask_g11_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_41_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_42_2 : statsWU 258 82 41 = (384552, 57231363, 20441288, 10096763355) := groupStats_258_82_41
private def ivs_g11_2_42 : List AQInterval := [⟨2, 274, 2, 5478395, 6560000, 0, 0, 0⟩]
private def mask_g11_2_42 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384552, 57231363, 20441288, 10096763355)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_42 : checkProfileCanon true 42 11 2 ivs_g11_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_42) (mask := mask_g11_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_42_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_43_2 : statsWU 257 82 41 = (382788, 56776251, 20345143, 9979344459) := groupStats_257_82_41
private def ivs_g11_2_43 : List AQInterval := [⟨2, 275, 2, 5609466, 6555332, 0, 0, 0⟩, ⟨2, 276, 2, 6555333, 6560000, 0, 0, 0⟩]
private def mask_g11_2_43 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (382788, 56776251, 20345143, 9979344459)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_43 : checkProfileCanon true 43 11 2 ivs_g11_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_43) (mask := mask_g11_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_43_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_44_2 : statsWU 256 82 41 = (381024, 56322903, 20248998, 9862834023) := groupStats_256_82_41
private def ivs_g11_2_44 : List AQInterval := [⟨2, 277, 2, 5740537, 6560000, 0, 0, 0⟩]
private def mask_g11_2_44 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (381024, 56322903, 20248998, 9862834023)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_44 : checkProfileCanon true 44 11 2 ivs_g11_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_44) (mask := mask_g11_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_44_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_45_2 : statsWU 255 82 41 = (379260, 55871319, 20152853, 9747228519) := groupStats_255_82_41
private def ivs_g11_2_45 : List AQInterval := [⟨2, 281, 2, 5871608, 6560000, 0, 0, 0⟩]
private def mask_g11_2_45 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (379260, 55871319, 20152853, 9747228519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_45 : checkProfileCanon true 45 11 2 ivs_g11_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_45) (mask := mask_g11_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_45_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_46_0 : statsWU 259 89 45 = (446085, 67336410, 25679385, 11967379320) := groupStats_259_89_45
private def ivs_g11_2_46 : List AQInterval := [⟨0, 278, 2, 6002679, 6560000, 0, 0, 0⟩]
private def mask_g11_2_46 (i : Nat) : Bool := (i == 0)
private def pSt_g11_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (446085, 67336410, 25679385, 11967379320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_46 : checkProfileCanon true 46 11 2 ivs_g11_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_46) (mask := mask_g11_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_0.symm)
    (by intro i hi; unfold mask_g11_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_46_0.symm)
    (by decide +kernel)

theorem groupHi_11_2_ok (d : Nat) (hd1 : 9 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 11 2 ivs = true := by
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
  | 9 => exact ⟨ivs_g11_2_9, hpr_g11_2_9⟩
  | 10 => exact ⟨ivs_g11_2_10, hpr_g11_2_10⟩
  | 11 => exact ⟨ivs_g11_2_11, hpr_g11_2_11⟩
  | 12 => exact ⟨ivs_g11_2_12, hpr_g11_2_12⟩
  | 13 => exact ⟨ivs_g11_2_13, hpr_g11_2_13⟩
  | 14 => exact ⟨ivs_g11_2_14, hpr_g11_2_14⟩
  | 15 => exact ⟨ivs_g11_2_15, hpr_g11_2_15⟩
  | 16 => exact ⟨ivs_g11_2_16, hpr_g11_2_16⟩
  | 17 => exact ⟨ivs_g11_2_17, hpr_g11_2_17⟩
  | 18 => exact ⟨ivs_g11_2_18, hpr_g11_2_18⟩
  | 19 => exact ⟨ivs_g11_2_19, hpr_g11_2_19⟩
  | 20 => exact ⟨ivs_g11_2_20, hpr_g11_2_20⟩
  | 21 => exact ⟨ivs_g11_2_21, hpr_g11_2_21⟩
  | 22 => exact ⟨ivs_g11_2_22, hpr_g11_2_22⟩
  | 23 => exact ⟨ivs_g11_2_23, hpr_g11_2_23⟩
  | 24 => exact ⟨ivs_g11_2_24, hpr_g11_2_24⟩
  | 25 => exact ⟨ivs_g11_2_25, hpr_g11_2_25⟩
  | 26 => exact ⟨ivs_g11_2_26, hpr_g11_2_26⟩
  | 27 => exact ⟨ivs_g11_2_27, hpr_g11_2_27⟩
  | 28 => exact ⟨ivs_g11_2_28, hpr_g11_2_28⟩
  | 29 => exact ⟨ivs_g11_2_29, hpr_g11_2_29⟩
  | 30 => exact ⟨ivs_g11_2_30, hpr_g11_2_30⟩
  | 31 => exact ⟨ivs_g11_2_31, hpr_g11_2_31⟩
  | 32 => exact ⟨ivs_g11_2_32, hpr_g11_2_32⟩
  | 33 => exact ⟨ivs_g11_2_33, hpr_g11_2_33⟩
  | 34 => exact ⟨ivs_g11_2_34, hpr_g11_2_34⟩
  | 35 => exact ⟨ivs_g11_2_35, hpr_g11_2_35⟩
  | 36 => exact ⟨ivs_g11_2_36, hpr_g11_2_36⟩
  | 37 => exact ⟨ivs_g11_2_37, hpr_g11_2_37⟩
  | 38 => exact ⟨ivs_g11_2_38, hpr_g11_2_38⟩
  | 39 => exact ⟨ivs_g11_2_39, hpr_g11_2_39⟩
  | 40 => exact ⟨ivs_g11_2_40, hpr_g11_2_40⟩
  | 41 => exact ⟨ivs_g11_2_41, hpr_g11_2_41⟩
  | 42 => exact ⟨ivs_g11_2_42, hpr_g11_2_42⟩
  | 43 => exact ⟨ivs_g11_2_43, hpr_g11_2_43⟩
  | 44 => exact ⟨ivs_g11_2_44, hpr_g11_2_44⟩
  | 45 => exact ⟨ivs_g11_2_45, hpr_g11_2_45⟩
  | 46 => exact ⟨ivs_g11_2_46, hpr_g11_2_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
