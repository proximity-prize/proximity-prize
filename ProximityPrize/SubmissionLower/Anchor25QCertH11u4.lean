import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup44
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

private abbrev pB_g11_4_0 := baseRank_89_43
private abbrev pT_g11_4_0 := tailRank_89_43
private theorem hpT_g11_4_0 : buildWUTables 89 43 = (pB_g11_4_0, pT_g11_4_0) := rank_eq_89_43
private abbrev pB_g11_4_2 := baseRank_82_39
private abbrev pT_g11_4_2 := tailRank_82_39
private theorem hpT_g11_4_2 : buildWUTables 82 39 = (pB_g11_4_2, pT_g11_4_2) := rank_eq_82_39
private abbrev pB_g11_4_11 := baseRank_77_39
private abbrev pT_g11_4_11 := tailRank_77_39
private theorem hpT_g11_4_11 : buildWUTables 77 39 = (pB_g11_4_11, pT_g11_4_11) := rank_eq_77_39
private abbrev pB_g11_4_14 := baseRank_68_32
private abbrev pT_g11_4_14 := tailRank_68_32
private theorem hpT_g11_4_14 : buildWUTables 68 32 = (pB_g11_4_14, pT_g11_4_14) := rank_eq_68_32
private abbrev pB_g11_4_20 := baseRank_63_30
private abbrev pT_g11_4_20 := tailRank_63_30
private theorem hpT_g11_4_20 : buildWUTables 63 30 = (pB_g11_4_20, pT_g11_4_20) := rank_eq_63_30
private def pTbl_g11_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g11_4_0, pT_g11_4_0)
  | 2 => (pB_g11_4_2, pT_g11_4_2)
  | 11 => (pB_g11_4_11, pT_g11_4_11)
  | 14 => (pB_g11_4_14, pT_g11_4_14)
  | 20 => (pB_g11_4_20, pT_g11_4_20)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g11_4_7_11 : statsWU 277 77 39 = (373620, 58735820, 18711420, 11068029440) := groupStats_277_77_39
private def ivs_g11_4_7 : List AQInterval := [⟨11, 235, 3, 890694, 2789149, 34377888100, 33512689863, 0⟩, ⟨11, 201, 1, 2789150, 6560000, 168731390920, 168647258869, 0⟩]
private def mask_g11_4_7 (i : Nat) : Bool := (i == 11)
private def pSt_g11_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (373620, 58735820, 18711420, 11068029440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_7 : checkProfileCanon true 7 11 4 ivs_g11_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_7) (mask := mask_g11_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_7_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_8_11 : statsWU 276 77 39 = (372060, 58303700, 18631600, 10948332200) := groupStats_276_77_39
private def ivs_g11_4_8 : List AQInterval := [⟨11, 238, 3, 1021765, 2934665, 24310988728, 23559667864, 0⟩, ⟨11, 202, 1, 2934666, 6560000, 166437430440, 166343493498, 0⟩]
private def mask_g11_4_8 (i : Nat) : Bool := (i == 11)
private def pSt_g11_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (372060, 58303700, 18631600, 10948332200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_8 : checkProfileCanon true 8 11 4 ivs_g11_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_8) (mask := mask_g11_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_8_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_9_2 : statsWU 291 82 39 = (441760, 73073000, 23532500, 14471386600) := groupStats_291_82_39
private def ivs_g11_4_9 : List AQInterval := [⟨2, 247, 3, 1152836, 2724181, 129307496643, 127919609398, 0⟩, ⟨2, 247, 2, 2724182, 5390349, 192134280707, 191632546786, 0⟩, ⟨2, 257, 2, 5390350, 6560000, 0, 0, 0⟩]
private def mask_g11_4_9 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (441760, 73073000, 23532500, 14471386600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_9 : checkProfileCanon true 9 11 4 ivs_g11_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_9) (mask := mask_g11_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_9_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_10_2 : statsWU 290 82 39 = (440000, 72560840, 23436680, 14322348040) := groupStats_290_82_39
private def ivs_g11_4_10 : List AQInterval := [⟨2, 252, 3, 1283907, 2963024, 112614605609, 111441266383, 0⟩, ⟨2, 251, 2, 2963025, 5774051, 162689447847, 162181089931, 0⟩, ⟨2, 261, 2, 5774052, 6560000, 0, 0, 0⟩]
private def mask_g11_4_10 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (440000, 72560840, 23436680, 14322348040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_10 : checkProfileCanon true 10 11 4 ivs_g11_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_10) (mask := mask_g11_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_10_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_11_2 : statsWU 289 82 39 = (438240, 72050440, 23340860, 14174332040) := groupStats_289_82_39
private def ivs_g11_4_11 : List AQInterval := [⟨2, 255, 3, 1414978, 3155300, 87106643060, 86097289613, 0⟩, ⟨2, 220, 1, 3155301, 6560000, 480810970140, 480528838770, 0⟩]
private def mask_g11_4_11 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (438240, 72050440, 23340860, 14174332040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_11 : checkProfileCanon true 11 11 4 ivs_g11_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_11) (mask := mask_g11_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_11_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_12_2 : statsWU 288 82 39 = (436480, 71541800, 23245040, 14027335080) := groupStats_288_82_39
private def ivs_g11_4_12 : List AQInterval := [⟨2, 258, 3, 1546049, 3321360, 65541586102, 64660851461, 0⟩, ⟨2, 220, 1, 3321361, 6560000, 466848387518, 466586013700, 0⟩]
private def mask_g11_4_12 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (436480, 71541800, 23245040, 14027335080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_12 : checkProfileCanon true 12 11 4 ivs_g11_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_12) (mask := mask_g11_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_12_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_13_2 : statsWU 287 82 39 = (434720, 71034920, 23149220, 13881353640) := groupStats_287_82_39
private def ivs_g11_4_13 : List AQInterval := [⟨2, 260, 3, 1677120, 3470410, 38698213179, 37920749383, 0⟩, ⟨2, 221, 1, 3470411, 6560000, 449736500017, 449473945188, 0⟩]
private def mask_g11_4_13 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (434720, 71034920, 23149220, 13881353640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_13 : checkProfileCanon true 13 11 4 ivs_g11_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_13) (mask := mask_g11_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_13_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_14_2 : statsWU 286 82 39 = (432960, 70529800, 23053400, 13736384200) := groupStats_286_82_39
private def ivs_g11_4_14 : List AQInterval := [⟨2, 263, 3, 1808191, 3605855, 21780585059, 21089139949, 0⟩, ⟨2, 222, 1, 3605856, 6560000, 447323496627, 447058631267, 0⟩]
private def mask_g11_4_14 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (432960, 70529800, 23053400, 13736384200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_14 : checkProfileCanon true 14 11 4 ivs_g11_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_14) (mask := mask_g11_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_14_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_15_2 : statsWU 285 82 39 = (431200, 70026440, 22957580, 13592423240) := groupStats_285_82_39
private def ivs_g11_4_15 : List AQInterval := [⟨2, 265, 3, 1939262, 3719137, 0, 0, 0⟩, ⟨2, 259, 2, 3719138, 6560000, 50979044574, 50533088099, 0⟩]
private def mask_g11_4_15 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431200, 70026440, 22957580, 13592423240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_15 : checkProfileCanon true 15 11 4 ivs_g11_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_15) (mask := mask_g11_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_15_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_16_2 : statsWU 284 82 39 = (429440, 69524840, 22861760, 13449467240) := groupStats_284_82_39
private def ivs_g11_4_16 : List AQInterval := [⟨2, 269, 3, 2070333, 3758603, 0, 0, 0⟩, ⟨2, 261, 2, 3758604, 6548491, 85963594932, 85436178322, 0⟩, ⟨2, 270, 2, 6548492, 6560000, 0, 0, 0⟩]
private def mask_g11_4_16 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429440, 69524840, 22861760, 13449467240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_16 : checkProfileCanon true 16 11 4 ivs_g11_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_16) (mask := mask_g11_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_16_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_17_2 : statsWU 283 82 39 = (427680, 69025000, 22765940, 13307512680) := groupStats_283_82_39
private def ivs_g11_4_17 : List AQInterval := [⟨2, 268, 3, 2201404, 3608120, 0, 0, 0⟩, ⟨2, 257, 2, 3608121, 6125560, 105190250172, 104597918637, 0⟩, ⟨2, 265, 2, 6125561, 6560000, 0, 0, 0⟩]
private def mask_g11_4_17 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (427680, 69025000, 22765940, 13307512680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_17 : checkProfileCanon true 17 11 4 ivs_g11_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_17) (mask := mask_g11_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_17_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_18_2 : statsWU 282 82 39 = (425920, 68526920, 22670120, 13166556040) := groupStats_282_82_39
private def ivs_g11_4_18 : List AQInterval := [⟨2, 263, 3, 2332475, 3300814, 0, 0, 0⟩, ⟨2, 248, 2, 3300815, 5092944, 162039790113, 160951665266, 0⟩, ⟨2, 259, 2, 5092945, 6560000, 0, 0, 0⟩]
private def mask_g11_4_18 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (425920, 68526920, 22670120, 13166556040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_18 : checkProfileCanon true 18 11 4 ivs_g11_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_18) (mask := mask_g11_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_18_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_19_0 : statsWU 286 89 43 = (501490, 82514234, 28943288, 16120574932) := groupStats_286_89_43
private def ivs_g11_4_19 : List AQInterval := [⟨0, 275, 3, 2463546, 4063598, 14792754246, 13979745332, 0⟩, ⟨0, 261, 2, 4063599, 6560000, 18283372950, 17803729327, 0⟩]
private def mask_g11_4_19 (i : Nat) : Bool := (i == 0)
private def pSt_g11_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501490, 82514234, 28943288, 16120574932)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_19 : checkProfileCanon true 19 11 4 ivs_g11_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_19) (mask := mask_g11_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_0.symm)
    (by intro i hi; unfold mask_g11_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_19_0.symm)
    (by decide +kernel)

private theorem hst_g11_4_20_0 : statsWU 285 89 43 = (499422, 81922786, 28820990, 15951420804) := groupStats_285_89_43
private def ivs_g11_4_20 : List AQInterval := [⟨0, 279, 3, 2594617, 4180823, 3364338693, 2559711408, 0⟩, ⟨0, 261, 2, 4180824, 6560000, 0, 0, 0⟩]
private def mask_g11_4_20 (i : Nat) : Bool := (i == 0)
private def pSt_g11_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499422, 81922786, 28820990, 15951420804)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_20 : checkProfileCanon true 20 11 4 ivs_g11_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_20) (mask := mask_g11_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_0.symm)
    (by intro i hi; unfold mask_g11_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_20_0.symm)
    (by decide +kernel)

private theorem hst_g11_4_21_0 : statsWU 284 89 43 = (497354, 81333406, 28698692, 15783447504) := groupStats_284_89_43
private def ivs_g11_4_21 : List AQInterval := [⟨0, 280, 3, 2725688, 4083245, 0, 0, 0⟩, ⟨0, 264, 2, 4083246, 6560000, 85954589204, 85299813337, 0⟩]
private def mask_g11_4_21 (i : Nat) : Bool := (i == 0)
private def pSt_g11_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497354, 81333406, 28698692, 15783447504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_21 : checkProfileCanon true 21 11 4 ivs_g11_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_21) (mask := mask_g11_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_0.symm)
    (by intro i hi; unfold mask_g11_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_21_0.symm)
    (by decide +kernel)

private theorem hst_g11_4_22_0 : statsWU 283 89 43 = (495286, 80746094, 28576394, 15616650896) := groupStats_283_89_43
private theorem hst_g11_4_22_11 : statsWU 262 77 39 = (350220, 52417820, 17514120, 9361732640) := groupStats_262_77_39
private def ivs_g11_4_22 : List AQInterval := [⟨0, 276, 3, 2856759, 3568614, 0, 0, 0⟩, ⟨11, 246, 2, 3568615, 5750058, 51845092843, 51223728443, 0⟩, ⟨11, 252, 2, 5750059, 6560000, 0, 0, 0⟩]
private def mask_g11_4_22 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495286, 80746094, 28576394, 15616650896)
  | 11 => (350220, 52417820, 17514120, 9361732640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_22 : checkProfileCanon true 22 11 4 ivs_g11_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_22) (mask := mask_g11_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_0.symm | inr hi => subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_22_0.symm | inr hi => subst hi; exact hst_g11_4_22_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_23_20 : statsWU 232 63 30 = (212381, 27888313, 8690509, 4399341719) := groupStats_232_63_30
private def ivs_g11_4_23 : List AQInterval := [⟨20, 225, 2, 2987830, 5821700, 4296388578, 4046359619, 0⟩, ⟨20, 196, 1, 5821701, 6560000, 0, 0, 0⟩]
private def mask_g11_4_23 (i : Nat) : Bool := (i == 20)
private def pSt_g11_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (212381, 27888313, 8690509, 4399341719)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_23 : checkProfileCanon true 23 11 4 ivs_g11_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_23) (mask := mask_g11_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_20.symm)
    (by intro i hi; unfold mask_g11_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_23_20.symm)
    (by decide +kernel)

private theorem hst_g11_4_24_20 : statsWU 231 63 30 = (211327, 27643785, 8646458, 4342611223) := groupStats_231_63_30
private def ivs_g11_4_24 : List AQInterval := [⟨20, 227, 2, 3118901, 5875855, 0, 0, 0⟩, ⟨20, 196, 1, 5875856, 6560000, 0, 0, 0⟩]
private def mask_g11_4_24 (i : Nat) : Bool := (i == 20)
private def pSt_g11_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (211327, 27643785, 8646458, 4342611223)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_24 : checkProfileCanon true 24 11 4 ivs_g11_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_24) (mask := mask_g11_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_20.symm)
    (by intro i hi; unfold mask_g11_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_24_20.symm)
    (by decide +kernel)

private theorem hst_g11_4_25_14 : statsWU 249 68 32 = (263736, 37193695, 11644358, 6297600133) := groupStats_249_68_32
private def ivs_g11_4_25 : List AQInterval := [⟨14, 238, 2, 3249972, 5841938, 50006365687, 49249227415, 0⟩, ⟨14, 243, 2, 5841939, 6560000, 0, 0, 0⟩]
private def mask_g11_4_25 (i : Nat) : Bool := (i == 14)
private def pSt_g11_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (263736, 37193695, 11644358, 6297600133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_25 : checkProfileCanon true 25 11 4 ivs_g11_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_25) (mask := mask_g11_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_14.symm)
    (by intro i hi; unfold mask_g11_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_25_14.symm)
    (by decide +kernel)

private theorem hst_g11_4_26_14 : statsWU 248 68 32 = (262515, 36889666, 11589292, 6221896912) := groupStats_248_68_32
private def ivs_g11_4_26 : List AQInterval := [⟨14, 240, 2, 3381043, 6062197, 34872978741, 34307407525, 0⟩, ⟨14, 245, 2, 6062198, 6560000, 0, 0, 0⟩]
private def mask_g11_4_26 (i : Nat) : Bool := (i == 14)
private def pSt_g11_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (262515, 36889666, 11589292, 6221896912)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_26 : checkProfileCanon true 26 11 4 ivs_g11_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_26) (mask := mask_g11_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_14.symm)
    (by intro i hi; unfold mask_g11_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_26_14.symm)
    (by decide +kernel)

private theorem hst_g11_4_27_14 : statsWU 247 68 32 = (261294, 36586858, 11534226, 6146800528) := groupStats_247_68_32
private def ivs_g11_4_27 : List AQInterval := [⟨14, 242, 2, 3512114, 6224723, 23559014130, 23112033508, 0⟩, ⟨14, 247, 2, 6224724, 6560000, 0, 0, 0⟩]
private def mask_g11_4_27 (i : Nat) : Bool := (i == 14)
private def pSt_g11_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261294, 36586858, 11534226, 6146800528)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_27 : checkProfileCanon true 27 11 4 ivs_g11_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_27) (mask := mask_g11_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_14.symm)
    (by intro i hi; unfold mask_g11_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_27_14.symm)
    (by decide +kernel)

private theorem hst_g11_4_28_14 : statsWU 246 68 32 = (260073, 36285271, 11479160, 6072308539) := groupStats_246_68_32
private def ivs_g11_4_28 : List AQInterval := [⟨14, 244, 2, 3643185, 6357019, 14204056036, 13838167292, 0⟩, ⟨14, 249, 2, 6357020, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_4_29 : List AQInterval := [⟨14, 246, 2, 3774256, 6469105, 5981585241, 5674977543, 0⟩, ⟨14, 250, 2, 6469106, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_4_30 : List AQInterval := [⟨14, 248, 2, 3905327, 6537032, 0, 0, 0⟩, ⟨14, 251, 2, 6537033, 6560000, 0, 0, 0⟩]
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

private theorem hst_g11_4_31_11 : statsWU 253 77 39 = (336180, 48795500, 16795740, 8427080480) := groupStats_253_77_39
private def ivs_g11_4_31 : List AQInterval := [⟨11, 254, 2, 4036398, 5772578, 45526133901, 44030522136, 0⟩, ⟨11, 258, 2, 5772579, 6560000, 0, 0, 0⟩]
private def mask_g11_4_31 (i : Nat) : Bool := (i == 11)
private def pSt_g11_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (336180, 48795500, 16795740, 8427080480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_31 : checkProfileCanon true 31 11 4 ivs_g11_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_31) (mask := mask_g11_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_31_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_32_11 : statsWU 252 77 39 = (334620, 48400820, 16715920, 8327226440) := groupStats_252_77_39
private def ivs_g11_4_32 : List AQInterval := [⟨11, 257, 2, 4167469, 6113974, 30183626961, 29636983999, 0⟩, ⟨11, 259, 2, 6113975, 6560000, 0, 0, 0⟩]
private def mask_g11_4_32 (i : Nat) : Bool := (i == 11)
private def pSt_g11_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334620, 48400820, 16715920, 8327226440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_32 : checkProfileCanon true 32 11 4 ivs_g11_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_32) (mask := mask_g11_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_32_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_33_11 : statsWU 251 77 39 = (333060, 48007700, 16636100, 8228160200) := groupStats_251_77_39
private def ivs_g11_4_33 : List AQInterval := [⟨11, 260, 2, 4298540, 6313077, 23404761855, 22743167132, 0⟩, ⟨11, 260, 2, 6313078, 6560000, 0, 0, 0⟩]
private def mask_g11_4_33 (i : Nat) : Bool := (i == 11)
private def pSt_g11_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (333060, 48007700, 16636100, 8228160200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_33 : checkProfileCanon true 33 11 4 ivs_g11_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_33) (mask := mask_g11_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_33_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_34_11 : statsWU 250 77 39 = (331500, 47616140, 16556280, 8129878640) := groupStats_250_77_39
private def ivs_g11_4_34 : List AQInterval := [⟨11, 262, 2, 4429611, 6486225, 13843627592, 13241204031, 0⟩, ⟨11, 261, 2, 6486226, 6560000, 0, 0, 0⟩]
private def mask_g11_4_34 (i : Nat) : Bool := (i == 11)
private def pSt_g11_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (331500, 47616140, 16556280, 8129878640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_34 : checkProfileCanon true 34 11 4 ivs_g11_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_34) (mask := mask_g11_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_34_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_35_11 : statsWU 249 77 39 = (329940, 47226140, 16476460, 8032378640) := groupStats_249_77_39
private def ivs_g11_4_35 : List AQInterval := [⟨11, 262, 2, 4560682, 6560000, 0, 0, 0⟩]
private def mask_g11_4_35 (i : Nat) : Bool := (i == 11)
private def pSt_g11_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (329940, 47226140, 16476460, 8032378640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_35 : checkProfileCanon true 35 11 4 ivs_g11_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_35) (mask := mask_g11_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_35_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_36_2 : statsWU 264 82 39 = (394240, 59862440, 20945360, 10795968040) := groupStats_264_82_39
private def ivs_g11_4_36 : List AQInterval := [⟨2, 273, 2, 4691753, 6470332, 77225418092, 76190223909, 0⟩, ⟨2, 269, 2, 6470333, 6560000, 0, 0, 0⟩]
private def mask_g11_4_36 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394240, 59862440, 20945360, 10795968040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_36 : checkProfileCanon true 36 11 4 ivs_g11_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_36) (mask := mask_g11_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_36_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_37_2 : statsWU 263 82 39 = (392480, 59397800, 20849540, 10673303080) := groupStats_263_82_39
private def ivs_g11_4_37 : List AQInterval := [⟨2, 272, 2, 4822824, 6560000, 35750243517, 35219256307, 0⟩]
private def mask_g11_4_37 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (392480, 59397800, 20849540, 10673303080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_37 : checkProfileCanon true 37 11 4 ivs_g11_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_37) (mask := mask_g11_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_37_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_38_2 : statsWU 262 82 39 = (390720, 58934920, 20753720, 10551565640) := groupStats_262_82_39
private def ivs_g11_4_38 : List AQInterval := [⟨2, 271, 2, 4953895, 6560000, 12268457831, 11820248889, 0⟩]
private def mask_g11_4_38 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (390720, 58934920, 20753720, 10551565640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_38 : checkProfileCanon true 38 11 4 ivs_g11_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_38) (mask := mask_g11_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_38_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_39_2 : statsWU 261 82 39 = (388960, 58473800, 20657900, 10430752200) := groupStats_261_82_39
private def ivs_g11_4_39 : List AQInterval := [⟨2, 271, 2, 5084966, 6560000, 0, 0, 0⟩]
private def mask_g11_4_39 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (388960, 58473800, 20657900, 10430752200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_39 : checkProfileCanon true 39 11 4 ivs_g11_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_39) (mask := mask_g11_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_39_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_40_2 : statsWU 260 82 39 = (387200, 58014440, 20562080, 10310859240) := groupStats_260_82_39
private def ivs_g11_4_40 : List AQInterval := [⟨2, 272, 2, 5216037, 6560000, 0, 0, 0⟩]
private def mask_g11_4_40 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (387200, 58014440, 20562080, 10310859240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_40 : checkProfileCanon true 40 11 4 ivs_g11_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_40) (mask := mask_g11_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_40_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_41_2 : statsWU 259 82 39 = (385440, 57556840, 20466260, 10191883240) := groupStats_259_82_39
private def ivs_g11_4_41 : List AQInterval := [⟨2, 273, 2, 5347108, 6560000, 0, 0, 0⟩]
private def mask_g11_4_41 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (385440, 57556840, 20466260, 10191883240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_41 : checkProfileCanon true 41 11 4 ivs_g11_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_41) (mask := mask_g11_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_41_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_42_2 : statsWU 258 82 39 = (383680, 57101000, 20370440, 10073820680) := groupStats_258_82_39
private def ivs_g11_4_42 : List AQInterval := [⟨2, 275, 2, 5478179, 6560000, 0, 0, 0⟩]
private def mask_g11_4_42 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (383680, 57101000, 20370440, 10073820680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_42 : checkProfileCanon true 42 11 4 ivs_g11_4_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_42) (mask := mask_g11_4_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_42_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_43_2 : statsWU 257 82 39 = (381920, 56646920, 20274620, 9956668040) := groupStats_257_82_39
private def ivs_g11_4_43 : List AQInterval := [⟨2, 276, 2, 5609250, 6560000, 0, 0, 0⟩]
private def mask_g11_4_43 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (381920, 56646920, 20274620, 9956668040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_43 : checkProfileCanon true 43 11 4 ivs_g11_4_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_43) (mask := mask_g11_4_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_43_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_44_2 : statsWU 256 82 39 = (380160, 56194600, 20178800, 9840421800) := groupStats_256_82_39
private def ivs_g11_4_44 : List AQInterval := [⟨2, 278, 2, 5740321, 6560000, 0, 0, 0⟩]
private def mask_g11_4_44 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (380160, 56194600, 20178800, 9840421800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_44 : checkProfileCanon true 44 11 4 ivs_g11_4_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_44) (mask := mask_g11_4_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_44_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_45_0 : statsWU 260 89 43 = (447722, 67808686, 25763540, 12095583104) := groupStats_260_89_43
private def ivs_g11_4_45 : List AQInterval := [⟨0, 277, 2, 5871392, 6560000, 0, 0, 0⟩]
private def mask_g11_4_45 (i : Nat) : Bool := (i == 0)
private def pSt_g11_4_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (447722, 67808686, 25763540, 12095583104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_45 : checkProfileCanon true 45 11 4 ivs_g11_4_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_45) (mask := mask_g11_4_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_0.symm)
    (by intro i hi; unfold mask_g11_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_45_0.symm)
    (by decide +kernel)

private theorem hst_g11_4_46_0 : statsWU 259 89 43 = (445654, 67271006, 25641242, 11955786304) := groupStats_259_89_43
private def ivs_g11_4_46 : List AQInterval := [⟨0, 278, 2, 6002463, 6560000, 0, 0, 0⟩]
private def mask_g11_4_46 (i : Nat) : Bool := (i == 0)
private def pSt_g11_4_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (445654, 67271006, 25641242, 11955786304)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_46 : checkProfileCanon true 46 11 4 ivs_g11_4_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_46) (mask := mask_g11_4_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_0.symm)
    (by intro i hi; unfold mask_g11_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_46_0.symm)
    (by decide +kernel)

theorem groupHi_11_4_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 46) :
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
  | _ + 47 => omega

end Koala7000.Anchor25QCert
