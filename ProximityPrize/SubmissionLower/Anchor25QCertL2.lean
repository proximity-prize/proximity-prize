import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private abbrev pB_g5_1_8 := baseRank_83_42
private abbrev pT_g5_1_8 := tailRank_83_42
private theorem hpT_g5_1_8 : buildWUTables 83 42 = (pB_g5_1_8, pT_g5_1_8) := rank_eq_83_42
private abbrev pB_g5_1_13 := baseRank_88_42
private abbrev pT_g5_1_13 := tailRank_88_42
private theorem hpT_g5_1_13 : buildWUTables 88 42 = (pB_g5_1_13, pT_g5_1_13) := rank_eq_88_42
private def pTbl_g5_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 8 => (pB_g5_1_8, pT_g5_1_8)
  | 13 => (pB_g5_1_13, pT_g5_1_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g5_1_4_8 : statsWU 280 83 42 = (432537, 69258595, 23318169, 13222217533) := groupStats_280_83_42
private def ivs_g5_1_4 : List AQInterval := [⟨8, 235, 7, 519079, 911725, 69210217658, 64907468869, 0⟩, ⟨8, 248, 7, 911726, 1303925, 918003752, 0, 0⟩, ⟨8, 244, 5, 1303926, 1789134, 117464293474, 116015433926, 0⟩, ⟨8, 185, 0, 1789135, 3930000, 0, 0, 0⟩]
private def mask_g5_1_4 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (432537, 69258595, 23318169, 13222217533)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_4 : checkProfileCanon false 4 5 1 ivs_g5_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_4) (mask := mask_g5_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_4_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_5_8 : statsWU 279 83 42 = (430731, 68752915, 23218538, 13080627133) := groupStats_279_83_42
private def ivs_g5_1_5 : List AQInterval := [⟨8, 245, 7, 650150, 1150803, 45580885540, 41871709811, 0⟩, ⟨8, 248, 6, 1150804, 1555991, 49789560615, 47329708014, 0⟩, ⟨8, 230, 3, 1555992, 2471474, 264365777428, 263075233678, 0⟩, ⟨8, 174, 0, 2471475, 3930000, 0, 0, 0⟩]
private def mask_g5_1_5 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (430731, 68752915, 23218538, 13080627133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_5 : checkProfileCanon false 5 5 1 ivs_g5_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_5) (mask := mask_g5_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_5_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_6_8 : statsWU 278 83 42 = (428925, 68249041, 23118907, 12940046287) := groupStats_278_83_42
private def ivs_g5_1_6 : List AQInterval := [⟨8, 251, 7, 781221, 1306727, 15788881762, 13722877823, 0⟩, ⟨8, 254, 6, 1306728, 1743608, 20400676370, 18668557318, 0⟩, ⟨8, 235, 3, 1743609, 2777403, 254198386566, 252835750387, 0⟩, ⟨8, 174, 0, 2777404, 3930000, 0, 0, 0⟩]
private def mask_g5_1_6 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (428925, 68249041, 23118907, 12940046287)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_6 : checkProfileCanon false 6 5 1 ivs_g5_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_6) (mask := mask_g5_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_6_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_7_8 : statsWU 277 83 42 = (427119, 67746973, 23019276, 12800471383) := groupStats_277_83_42
private def ivs_g5_1_7 : List AQInterval := [⟨8, 258, 7, 912292, 1414698, 2339600183, 969910345, 0⟩, ⟨8, 258, 6, 1414699, 1857078, 3300746495, 2105497708, 0⟩, ⟨8, 234, 3, 1857079, 2618653, 244417424125, 243488298995, 0⟩, ⟨8, 176, 0, 2618654, 3930000, 0, 0, 0⟩]
private def mask_g5_1_7 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (427119, 67746973, 23019276, 12800471383)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_7 : checkProfileCanon false 7 5 1 ivs_g5_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_7) (mask := mask_g5_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_7_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_8_8 : statsWU 276 83 42 = (425313, 67246711, 22919645, 12661898809) := groupStats_276_83_42
private def ivs_g5_1_8 : List AQInterval := [⟨8, 255, 7, 1043363, 1319369, 0, 0, 0⟩, ⟨8, 256, 6, 1319370, 1735512, 39333282403, 37522938194, 0⟩, ⟨8, 257, 5, 1735513, 2244591, 56585602599, 55366874468, 0⟩, ⟨8, 196, 0, 2244592, 3930000, 499867488436, 499855620510, 0⟩]
private def mask_g5_1_8 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (425313, 67246711, 22919645, 12661898809)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_8 : checkProfileCanon false 8 5 1 ivs_g5_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_8) (mask := mask_g5_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_8_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_9_8 : statsWU 275 83 42 = (423507, 66748255, 22820014, 12524324953) := groupStats_275_83_42
private def ivs_g5_1_9 : List AQInterval := [⟨8, 254, 6, 1174434, 1601994, 61634700093, 58741853357, 0⟩, ⟨8, 265, 6, 1601995, 2005944, 0, 0, 0⟩, ⟨8, 266, 5, 2005945, 2589661, 15685386684, 14289083346, 0⟩, ⟨8, 188, 0, 2589662, 3930000, 0, 0, 0⟩]
private def mask_g5_1_9 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (423507, 66748255, 22820014, 12524324953)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_9 : checkProfileCanon false 9 5 1 ivs_g5_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_9) (mask := mask_g5_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_9_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_10_8 : statsWU 274 83 42 = (421701, 66251605, 22720383, 12387746203) := groupStats_274_83_42
private def ivs_g5_1_10 : List AQInterval := [⟨8, 261, 6, 1305505, 1806778, 36676249034, 34938505868, 0⟩, ⟨8, 259, 5, 1806779, 2275589, 56885127562, 55233729818, 0⟩, ⟨8, 258, 4, 2275590, 2959736, 83575626808, 82586664616, 0⟩, ⟨8, 181, 0, 2959737, 3930000, 0, 0, 0⟩]
private def mask_g5_1_10 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (421701, 66251605, 22720383, 12387746203)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_10 : checkProfileCanon false 10 5 1 ivs_g5_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_10) (mask := mask_g5_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_10_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_11_8 : statsWU 273 83 42 = (419895, 65756761, 22620752, 12252158947) := groupStats_273_83_42
private def ivs_g5_1_11 : List AQInterval := [⟨8, 267, 6, 1436576, 1963118, 15880031430, 14680515296, 0⟩, ⟨8, 264, 5, 1963119, 2470829, 28083754663, 26793292064, 0⟩, ⟨8, 246, 3, 2470830, 3287299, 198653925590, 196174404415, 0⟩, ⟨8, 177, 0, 3287300, 3930000, 0, 0, 0⟩]
private def mask_g5_1_11 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (419895, 65756761, 22620752, 12252158947)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_11 : checkProfileCanon false 11 5 1 ivs_g5_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_11) (mask := mask_g5_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_11_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_12_8 : statsWU 272 83 42 = (418089, 65263723, 22521121, 12117559573) := groupStats_272_83_42
private def ivs_g5_1_12 : List AQInterval := [⟨8, 271, 6, 1567647, 2034654, 0, 0, 0⟩, ⟨8, 266, 5, 2034655, 2544965, 12435721225, 11455335913, 0⟩, ⟨8, 265, 4, 2544966, 3258459, 59941663169, 59017326055, 0⟩, ⟨8, 182, 0, 3258460, 3930000, 0, 0, 0⟩]
private def mask_g5_1_12 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (418089, 65263723, 22521121, 12117559573)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_12 : checkProfileCanon false 12 5 1 ivs_g5_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_12) (mask := mask_g5_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_12_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_13_8 : statsWU 271 83 42 = (416283, 64772491, 22421490, 11983944469) := groupStats_271_83_42
private def ivs_g5_1_13 : List AQInterval := [⟨8, 268, 6, 1698718, 1893847, 0, 0, 0⟩, ⟨8, 261, 5, 1893848, 2293587, 47386117470, 44940691003, 0⟩, ⟨8, 275, 5, 2293588, 2832784, 0, 0, 0⟩, ⟨8, 254, 3, 2832785, 3823625, 158635496033, 157848925394, 0⟩, ⟨8, 174, 0, 3823626, 3930000, 0, 0, 0⟩]
private def mask_g5_1_13 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (416283, 64772491, 22421490, 11983944469)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_13 : checkProfileCanon false 13 5 1 ivs_g5_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_13) (mask := mask_g5_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_13_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_14_8 : statsWU 270 83 42 = (414477, 64283065, 22321859, 11851310023) := groupStats_270_83_42
private def ivs_g5_1_14 : List AQInterval := [⟨8, 273, 6, 1829789, 1869925, 0, 0, 0⟩, ⟨8, 260, 5, 1869926, 2208406, 58017608643, 55930729926, 0⟩, ⟨8, 272, 5, 2208407, 2719812, 0, 0, 0⟩, ⟨8, 269, 4, 2719813, 3432732, 37309315076, 36391297806, 0⟩, ⟨8, 190, 0, 3432733, 3930000, 0, 0, 0⟩]
private def mask_g5_1_14 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (414477, 64283065, 22321859, 11851310023)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_14 : checkProfileCanon false 14 5 1 ivs_g5_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_14) (mask := mask_g5_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_14_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_15_8 : statsWU 269 83 42 = (412671, 63795445, 22222228, 11719652623) := groupStats_269_83_42
private def ivs_g5_1_15 : List AQInterval := [⟨8, 266, 5, 1960860, 2427637, 40144541004, 38844758258, 0⟩, ⟨8, 279, 5, 2427638, 2909497, 0, 0, 0⟩, ⟨8, 275, 4, 2909498, 3670792, 34151104276, 32684794880, 0⟩, ⟨8, 187, 0, 3670793, 3930000, 0, 0, 0⟩]
private def mask_g5_1_15 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (412671, 63795445, 22222228, 11719652623)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_15 : checkProfileCanon false 15 5 1 ivs_g5_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_15) (mask := mask_g5_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_15_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_16_8 : statsWU 268 83 42 = (410865, 63309631, 22122597, 11588968657) := groupStats_268_83_42
private def ivs_g5_1_16 : List AQInterval := [⟨8, 272, 5, 2091931, 2636615, 20777806547, 19770886910, 0⟩, ⟨8, 266, 4, 2636616, 3210344, 65262805269, 64098229739, 0⟩, ⟨8, 256, 3, 3210345, 3930000, 84322119835, 83753498695, 0⟩]
private def mask_g5_1_16 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (410865, 63309631, 22122597, 11588968657)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_16 : checkProfileCanon false 16 5 1 ivs_g5_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_16) (mask := mask_g5_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_16_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_17_8 : statsWU 267 83 42 = (409059, 62825623, 22022966, 11459254513) := groupStats_267_83_42
private def ivs_g5_1_17 : List AQInterval := [⟨8, 277, 5, 2223002, 2792946, 5046020612, 4011446383, 0⟩, ⟨8, 270, 4, 2792947, 3421256, 36533552654, 35569687663, 0⟩, ⟨8, 257, 3, 3421257, 3930000, 46869880566, 46323594255, 0⟩]
private def mask_g5_1_17 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (409059, 62825623, 22022966, 11459254513)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_17 : checkProfileCanon false 17 5 1 ivs_g5_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_17) (mask := mask_g5_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_17_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_18_8 : statsWU 266 83 42 = (407253, 62343421, 21923335, 11330506579) := groupStats_266_83_42
private def ivs_g5_1_18 : List AQInterval := [⟨8, 282, 5, 2354073, 2893294, 0, 0, 0⟩, ⟨8, 273, 4, 2893295, 3548896, 28135599402, 26758773728, 0⟩, ⟨8, 257, 3, 3548897, 3930000, 42085321233, 41678030704, 0⟩]
private def mask_g5_1_18 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (407253, 62343421, 21923335, 11330506579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_18 : checkProfileCanon false 18 5 1 ivs_g5_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_18) (mask := mask_g5_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_18_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_19_8 : statsWU 265 83 42 = (405447, 61863025, 21823704, 11202721243) := groupStats_265_83_42
private def ivs_g5_1_19 : List AQInterval := [⟨8, 281, 5, 2485144, 2815756, 0, 0, 0⟩, ⟨8, 270, 4, 2815757, 3369394, 41272819952, 40289962300, 0⟩, ⟨8, 259, 3, 3369395, 3930000, 104013148310, 102854767458, 0⟩]
private def mask_g5_1_19 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (405447, 61863025, 21823704, 11202721243)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_19 : checkProfileCanon false 19 5 1 ivs_g5_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_19) (mask := mask_g5_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_19_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_20_13 : statsWU 280 88 42 = (478977, 77252725, 27311579, 14782489303) := groupStats_280_88_42
private def ivs_g5_1_20 : List AQInterval := [⟨13, 300, 5, 2616215, 3199188, 5676798675, 4497789929, 0⟩, ⟨13, 292, 4, 3199189, 3843780, 122290379934, 120846222389, 0⟩, ⟨13, 272, 3, 3843781, 3930000, 177760158871, 176896215927, 0⟩]
private def mask_g5_1_20 (i : Nat) : Bool := (i == 13)
private def pSt_g5_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (478977, 77252725, 27311579, 14782489303)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_20 : checkProfileCanon false 20 5 1 ivs_g5_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_20) (mask := mask_g5_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_13.symm)
    (by intro i hi; unfold mask_g5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_20_13.symm)
    (by decide +kernel)

private theorem hst_g5_1_21_13 : statsWU 279 88 42 = (476956, 76686845, 27193458, 14624042903) := groupStats_279_88_42
private def ivs_g5_1_21 : List AQInterval := [⟨13, 305, 5, 2747286, 3292420, 0, 0, 0⟩, ⟨13, 293, 4, 3292421, 3930000, 42835743909, 41737672912, 0⟩]
private def mask_g5_1_21 (i : Nat) : Bool := (i == 13)
private def pSt_g5_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (476956, 76686845, 27193458, 14624042903)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_21 : checkProfileCanon false 21 5 1 ivs_g5_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_21) (mask := mask_g5_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_13.symm)
    (by intro i hi; unfold mask_g5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_21_13.symm)
    (by decide +kernel)

private theorem hst_g5_1_22_8 : statsWU 262 83 42 = (400029, 60432673, 21524811, 10825104703) := groupStats_262_83_42
private def ivs_g5_1_22 : List AQInterval := [⟨8, 272, 4, 2878357, 3363013, 47702150998, 46626846881, 0⟩, ⟨8, 284, 4, 3363014, 3930000, 0, 0, 0⟩]
private def mask_g5_1_22 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (400029, 60432673, 21524811, 10825104703)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_22 : checkProfileCanon false 22 5 1 ivs_g5_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_22) (mask := mask_g5_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_22_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_23_8 : statsWU 261 83 42 = (398223, 59959501, 21425180, 10701133639) := groupStats_261_83_42
private def ivs_g5_1_23 : List AQInterval := [⟨8, 278, 4, 3009428, 3612041, 37145641452, 35121632504, 0⟩, ⟨8, 260, 3, 3612042, 3930000, 72238620791, 71416654397, 0⟩]
private def mask_g5_1_23 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (398223, 59959501, 21425180, 10701133639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_23 : checkProfileCanon false 23 5 1 ivs_g5_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_23) (mask := mask_g5_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_23_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_24_8 : statsWU 260 83 42 = (396417, 59488135, 21325549, 10578107113) := groupStats_260_83_42
private def ivs_g5_1_24 : List AQInterval := [⟨8, 282, 4, 3140499, 3800454, 17187650180, 16379972742, 0⟩, ⟨8, 261, 3, 3800455, 3930000, 42487009802, 41776259345, 0⟩]
private def mask_g5_1_24 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (396417, 59488135, 21325549, 10578107113)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_24 : checkProfileCanon false 24 5 1 ivs_g5_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_24) (mask := mask_g5_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_24_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_25_8 : statsWU 259 83 42 = (394611, 59018575, 21225918, 10456021513) := groupStats_259_83_42
private def ivs_g5_1_25 : List AQInterval := [⟨8, 285, 4, 3271570, 3930000, 0, 0, 0⟩]
private def mask_g5_1_25 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (394611, 59018575, 21225918, 10456021513)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_25 : checkProfileCanon false 25 5 1 ivs_g5_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_25) (mask := mask_g5_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_25_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_26_8 : statsWU 258 83 42 = (392805, 58550821, 21126287, 10334873227) := groupStats_258_83_42
private def ivs_g5_1_26 : List AQInterval := [⟨8, 286, 4, 3402641, 3930000, 0, 0, 0⟩]
private def mask_g5_1_26 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (392805, 58550821, 21126287, 10334873227)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_26 : checkProfileCanon false 26 5 1 ivs_g5_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_26) (mask := mask_g5_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_26_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_27_8 : statsWU 257 83 42 = (390999, 58084873, 21026656, 10214658643) := groupStats_257_83_42
private def ivs_g5_1_27 : List AQInterval := [⟨8, 287, 4, 3533712, 3930000, 0, 0, 0⟩]
private def mask_g5_1_27 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (390999, 58084873, 21026656, 10214658643)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_27 : checkProfileCanon false 27 5 1 ivs_g5_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_27) (mask := mask_g5_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_27_8.symm)
    (by decide +kernel)

private theorem hst_g5_1_28_8 : statsWU 256 83 42 = (389193, 57620731, 20927025, 10095374149) := groupStats_256_83_42
private def ivs_g5_1_28 : List AQInterval := [⟨8, 288, 4, 3664783, 3930000, 0, 0, 0⟩]
private def mask_g5_1_28 (i : Nat) : Bool := (i == 8)
private def pSt_g5_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389193, 57620731, 20927025, 10095374149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_28 : checkProfileCanon false 28 5 1 ivs_g5_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_28) (mask := mask_g5_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_8.symm)
    (by intro i hi; unfold mask_g5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_28_8.symm)
    (by decide +kernel)

theorem groupLo_5_1_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 5 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g5_1_4, hpr_g5_1_4⟩
  | 5 => exact ⟨ivs_g5_1_5, hpr_g5_1_5⟩
  | 6 => exact ⟨ivs_g5_1_6, hpr_g5_1_6⟩
  | 7 => exact ⟨ivs_g5_1_7, hpr_g5_1_7⟩
  | 8 => exact ⟨ivs_g5_1_8, hpr_g5_1_8⟩
  | 9 => exact ⟨ivs_g5_1_9, hpr_g5_1_9⟩
  | 10 => exact ⟨ivs_g5_1_10, hpr_g5_1_10⟩
  | 11 => exact ⟨ivs_g5_1_11, hpr_g5_1_11⟩
  | 12 => exact ⟨ivs_g5_1_12, hpr_g5_1_12⟩
  | 13 => exact ⟨ivs_g5_1_13, hpr_g5_1_13⟩
  | 14 => exact ⟨ivs_g5_1_14, hpr_g5_1_14⟩
  | 15 => exact ⟨ivs_g5_1_15, hpr_g5_1_15⟩
  | 16 => exact ⟨ivs_g5_1_16, hpr_g5_1_16⟩
  | 17 => exact ⟨ivs_g5_1_17, hpr_g5_1_17⟩
  | 18 => exact ⟨ivs_g5_1_18, hpr_g5_1_18⟩
  | 19 => exact ⟨ivs_g5_1_19, hpr_g5_1_19⟩
  | 20 => exact ⟨ivs_g5_1_20, hpr_g5_1_20⟩
  | 21 => exact ⟨ivs_g5_1_21, hpr_g5_1_21⟩
  | 22 => exact ⟨ivs_g5_1_22, hpr_g5_1_22⟩
  | 23 => exact ⟨ivs_g5_1_23, hpr_g5_1_23⟩
  | 24 => exact ⟨ivs_g5_1_24, hpr_g5_1_24⟩
  | 25 => exact ⟨ivs_g5_1_25, hpr_g5_1_25⟩
  | 26 => exact ⟨ivs_g5_1_26, hpr_g5_1_26⟩
  | 27 => exact ⟨ivs_g5_1_27, hpr_g5_1_27⟩
  | 28 => exact ⟨ivs_g5_1_28, hpr_g5_1_28⟩
  | _ + 29 => omega

private abbrev pB_g6_1_0 := baseRank_52_24
private abbrev pT_g6_1_0 := tailRank_52_24
private theorem hpT_g6_1_0 : buildWUTables 52 24 = (pB_g6_1_0, pT_g6_1_0) := rank_eq_52_24
private abbrev pB_g6_1_8 := baseRank_82_42
private abbrev pT_g6_1_8 := tailRank_82_42
private theorem hpT_g6_1_8 : buildWUTables 82 42 = (pB_g6_1_8, pT_g6_1_8) := rank_eq_82_42
private abbrev pB_g6_1_13 := baseRank_87_42
private abbrev pT_g6_1_13 := tailRank_87_42
private theorem hpT_g6_1_13 : buildWUTables 87 42 = (pB_g6_1_13, pT_g6_1_13) := rank_eq_87_42
private def pTbl_g6_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g6_1_0, pT_g6_1_0)
  | 8 => (pB_g6_1_8, pT_g6_1_8)
  | 13 => (pB_g6_1_13, pT_g6_1_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_1_5_8 : statsWU 279 82 42 = (421596, 67196199, 22460333, 12778662519) := groupStats_279_82_42
private def ivs_g6_1_5 : List AQInterval := [⟨8, 245, 6, 647549, 1315568, 36279750028, 34824376508, 0⟩, ⟨8, 247, 5, 1315569, 1865488, 38910881392, 36967277906, 0⟩, ⟨8, 198, 0, 1865489, 3930000, 473205581531, 473136885241, 0⟩]
private def mask_g6_1_5 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (421596, 67196199, 22460333, 12778662519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_5 : checkProfileCanon false 5 6 1 ivs_g6_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_5) (mask := mask_g6_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_5_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_6_8 : statsWU 278 82 42 = (419832, 66704043, 22364188, 12641350995) := groupStats_278_82_42
private def ivs_g6_1_6 : List AQInterval := [⟨8, 250, 6, 778620, 1457654, 12794547797, 11608051698, 0⟩, ⟨8, 252, 5, 1457655, 2025912, 29525266311, 28151397137, 0⟩, ⟨8, 198, 0, 2025913, 3930000, 500091982446, 500014141557, 0⟩]
private def mask_g6_1_6 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (419832, 66704043, 22364188, 12641350995)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_6 : checkProfileCanon false 6 6 1 ivs_g6_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_6) (mask := mask_g6_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_6_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_7_8 : statsWU 277 82 42 = (418068, 66213651, 22268043, 12505022019) := groupStats_277_82_42
private def ivs_g6_1_7 : List AQInterval := [⟨8, 254, 6, 909691, 1507893, 0, 0, 0⟩, ⟨8, 253, 5, 1507894, 2072876, 10796983546, 9807319235, 0⟩, ⟨8, 228, 2, 2072877, 3892072, 291213166070, 290751424046, 0⟩, ⟨8, 174, 0, 3892073, 3930000, 0, 0, 0⟩]
private def mask_g6_1_7 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (418068, 66213651, 22268043, 12505022019)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_7 : checkProfileCanon false 7 6 1 ivs_g6_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_7) (mask := mask_g6_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_7_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_8_8 : statsWU 276 82 42 = (416304, 65725023, 22171898, 12369672063) := groupStats_276_82_42
private def ivs_g6_1_8 : List AQInterval := [⟨8, 251, 6, 1040762, 1423019, 0, 0, 0⟩, ⟨8, 251, 5, 1423020, 1953147, 32725120913, 31427425660, 0⟩, ⟨8, 252, 4, 1953148, 2606761, 80124491813, 78876804787, 0⟩, ⟨8, 187, 0, 2606762, 3930000, 0, 0, 0⟩]
private def mask_g6_1_8 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (416304, 65725023, 22171898, 12369672063)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_8 : checkProfileCanon false 8 6 1 ivs_g6_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_8) (mask := mask_g6_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_8_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_9_8 : statsWU 275 82 42 = (414540, 65238159, 22075753, 12235297599) := groupStats_275_82_42
private def ivs_g6_1_9 : List AQInterval := [⟨8, 244, 5, 1171833, 1575371, 80751176739, 77745083643, 0⟩, ⟨8, 256, 5, 1575372, 2129801, 12340593389, 11333701518, 0⟩, ⟨8, 256, 4, 2129802, 2836454, 40445880337, 39551118036, 0⟩, ⟨8, 185, 0, 2836455, 3930000, 0, 0, 0⟩]
private def mask_g6_1_9 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (414540, 65238159, 22075753, 12235297599)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_9 : checkProfileCanon false 9 6 1 ivs_g6_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_9) (mask := mask_g6_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_9_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_10_8 : statsWU 274 82 42 = (412776, 64753059, 21979608, 12101895099) := groupStats_274_82_42
private def ivs_g6_1_10 : List AQInterval := [⟨8, 253, 5, 1302904, 1886923, 60128218557, 58260429259, 0⟩, ⟨8, 265, 5, 1886924, 2395325, 0, 0, 0⟩, ⟨8, 246, 3, 2395326, 3243634, 158420601400, 157192717992, 0⟩, ⟨8, 178, 0, 3243635, 3930000, 0, 0, 0⟩]
private def mask_g6_1_10 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (412776, 64753059, 21979608, 12101895099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_10 : checkProfileCanon false 10 6 1 ivs_g6_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_10) (mask := mask_g6_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_10_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_11_8 : statsWU 273 82 42 = (411012, 64269723, 21883463, 11969461035) := groupStats_273_82_42
private def ivs_g6_1_11 : List AQInterval := [⟨8, 258, 5, 1433975, 2080648, 35483084281, 34162012086, 0⟩, ⟨8, 254, 4, 2080649, 2668614, 62288443951, 61152526334, 0⟩, ⟨8, 252, 3, 2668615, 3731063, 110606579326, 109996129774, 0⟩, ⟨8, 174, 0, 3731064, 3930000, 0, 0, 0⟩]
private def mask_g6_1_11 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (411012, 64269723, 21883463, 11969461035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_11 : checkProfileCanon false 11 6 1 ivs_g6_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_11) (mask := mask_g6_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_11_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_12_8 : statsWU 272 82 42 = (409248, 63788151, 21787318, 11837991879) := groupStats_272_82_42
private def ivs_g6_1_12 : List AQInterval := [⟨8, 263, 5, 1565046, 2240472, 17599195570, 16600710608, 0⟩, ⟨8, 259, 4, 2240473, 2897041, 47699454024, 46585143871, 0⟩, ⟨8, 231, 2, 2897042, 3930000, 218313882937, 217913932293, 0⟩]
private def mask_g6_1_12 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (409248, 63788151, 21787318, 11837991879)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_12 : checkProfileCanon false 12 6 1 ivs_g6_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_12) (mask := mask_g6_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_12_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_13_8 : statsWU 271 82 42 = (407484, 63308343, 21691173, 11707484103) := groupStats_271_82_42
private def ivs_g6_1_13 : List AQInterval := [⟨8, 267, 5, 1696117, 2364238, 0, 0, 0⟩, ⟨8, 262, 4, 2364239, 3044021, 28003126965, 27080605391, 0⟩, ⟨8, 232, 2, 3044022, 3930000, 219227939260, 218726202779, 0⟩]
private def mask_g6_1_13 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (407484, 63308343, 21691173, 11707484103)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_13 : checkProfileCanon false 13 6 1 ivs_g6_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_13) (mask := mask_g6_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_13_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_14_8 : statsWU 270 82 42 = (405720, 62830299, 21595028, 11577934179) := groupStats_270_82_42
private def ivs_g6_1_14 : List AQInterval := [⟨8, 268, 5, 1827188, 2329101, 0, 0, 0⟩, ⟨8, 261, 4, 2329102, 2951371, 41657749681, 40365331507, 0⟩, ⟨8, 256, 3, 2951372, 3854140, 100176988042, 99333075877, 0⟩, ⟨8, 181, 0, 3854141, 3930000, 0, 0, 0⟩]
private def mask_g6_1_14 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (405720, 62830299, 21595028, 11577934179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_14 : checkProfileCanon false 14 6 1 ivs_g6_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_14) (mask := mask_g6_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_14_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_15_8 : statsWU 269 82 42 = (403956, 62354019, 21498883, 11449338579) := groupStats_269_82_42
private def ivs_g6_1_15 : List AQInterval := [⟨8, 267, 5, 1958259, 2209492, 0, 0, 0⟩, ⟨8, 257, 4, 2209493, 2687207, 69059459207, 67507796746, 0⟩, ⟨8, 271, 4, 2687208, 3411868, 5147617631, 4326320316, 0⟩, ⟨8, 234, 2, 3411869, 3930000, 195534619658, 195067688601, 0⟩]
private def mask_g6_1_15 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (403956, 62354019, 21498883, 11449338579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_15 : checkProfileCanon false 15 6 1 ivs_g6_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_15) (mask := mask_g6_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_15_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_16_13 : statsWU 284 87 42 = (477687, 77894629, 26959151, 15102248569) := groupStats_284_87_42
private def ivs_g6_1_16 : List AQInterval := [⟨13, 289, 5, 2089330, 2746728, 4070322818, 2897112977, 0⟩, ⟨13, 282, 4, 2746729, 3408542, 77473489594, 76371096511, 0⟩, ⟨13, 269, 3, 3408543, 3930000, 117763504859, 117113528758, 0⟩]
private def mask_g6_1_16 (i : Nat) : Bool := (i == 13)
private def pSt_g6_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (477687, 77894629, 26959151, 15102248569)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_16 : checkProfileCanon false 16 6 1 ivs_g6_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_16) (mask := mask_g6_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_13.symm)
    (by intro i hi; unfold mask_g6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_16_13.symm)
    (by decide +kernel)

private theorem hst_g6_1_17_13 : statsWU 283 87 42 = (475709, 77332877, 26844814, 14942711001) := groupStats_283_87_42
private def ivs_g6_1_17 : List AQInterval := [⟨13, 293, 5, 2220401, 2768778, 0, 0, 0⟩, ⟨13, 283, 4, 2768779, 3411937, 98978367826, 96925479956, 0⟩, ⟨13, 270, 3, 3411938, 3930000, 150212254056, 149486528095, 0⟩]
private def mask_g6_1_17 (i : Nat) : Bool := (i == 13)
private def pSt_g6_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (475709, 77332877, 26844814, 14942711001)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_17 : checkProfileCanon false 17 6 1 ivs_g6_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_17) (mask := mask_g6_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_13.symm)
    (by intro i hi; unfold mask_g6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_17_13.symm)
    (by decide +kernel)

private theorem hst_g6_1_18_8 : statsWU 266 82 42 = (398664, 60935763, 21210448, 11069242443) := groupStats_266_82_42
private def ivs_g6_1_18 : List AQInterval := [⟨8, 264, 4, 2351472, 2929140, 55224829717, 53839781829, 0⟩, ⟨8, 277, 4, 2929141, 3580409, 0, 0, 0⟩, ⟨8, 258, 3, 3580410, 3930000, 0, 0, 0⟩]
private def mask_g6_1_18 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (398664, 60935763, 21210448, 11069242443)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_18 : checkProfileCanon false 18 6 1 ivs_g6_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_18) (mask := mask_g6_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_18_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_19_8 : statsWU 265 82 42 = (396900, 60466539, 21114303, 10944428859) := groupStats_265_82_42
private def ivs_g6_1_19 : List AQInterval := [⟨8, 269, 4, 2482543, 3152698, 37298131596, 36262733245, 0⟩, ⟨8, 257, 3, 3152699, 3742741, 99653252450, 96868983138, 0⟩, ⟨8, 258, 3, 3742742, 3930000, 0, 0, 0⟩]
private def mask_g6_1_19 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (396900, 60466539, 21114303, 10944428859)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_19 : checkProfileCanon false 19 6 1 ivs_g6_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_19) (mask := mask_g6_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_19_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_20_8 : statsWU 264 82 42 = (395136, 59999079, 21018158, 10820551959) := groupStats_264_82_42
private def ivs_g6_1_20 : List AQInterval := [⟨8, 273, 4, 2613614, 3333661, 19088555888, 18277340313, 0⟩, ⟨8, 259, 3, 3333662, 3930000, 44528436337, 43816334410, 0⟩]
private def mask_g6_1_20 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (395136, 59999079, 21018158, 10820551959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_20 : checkProfileCanon false 20 6 1 ivs_g6_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_20) (mask := mask_g6_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_20_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_21_8 : statsWU 263 82 42 = (393372, 59533383, 20922013, 10697608215) := groupStats_263_82_42
private def ivs_g6_1_21 : List AQInterval := [⟨8, 277, 4, 2744685, 3484985, 6263205015, 5071233149, 0⟩, ⟨8, 259, 3, 3484986, 3930000, 14470148349, 13928183381, 0⟩]
private def mask_g6_1_21 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (393372, 59533383, 20922013, 10697608215)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_21 : checkProfileCanon false 21 6 1 ivs_g6_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_21) (mask := mask_g6_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_21_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_22_8 : statsWU 262 82 42 = (391608, 59069451, 20825868, 10575594099) := groupStats_262_82_42
private def ivs_g6_1_22 : List AQInterval := [⟨8, 281, 4, 2875756, 3586978, 0, 0, 0⟩, ⟨8, 259, 3, 3586979, 3930000, 7385900081, 6943070279, 0⟩]
private def mask_g6_1_22 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391608, 59069451, 20825868, 10575594099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_22 : checkProfileCanon false 22 6 1 ivs_g6_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_22) (mask := mask_g6_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_22_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_23_8 : statsWU 261 82 42 = (389844, 58607283, 20729723, 10454506083) := groupStats_261_82_42
private def ivs_g6_1_23 : List AQInterval := [⟨8, 283, 4, 3006827, 3555426, 0, 0, 0⟩, ⟨8, 260, 3, 3555427, 3930000, 16247677332, 15703979645, 0⟩]
private def mask_g6_1_23 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389844, 58607283, 20729723, 10454506083)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_23 : checkProfileCanon false 23 6 1 ivs_g6_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_23) (mask := mask_g6_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_23_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_24_8 : statsWU 260 82 42 = (388080, 58146879, 20633578, 10334340639) := groupStats_260_82_42
private def ivs_g6_1_24 : List AQInterval := [⟨8, 279, 4, 3137898, 3420002, 0, 0, 0⟩, ⟨8, 260, 3, 3420003, 3873478, 71516399369, 70354658506, 0⟩, ⟨8, 260, 3, 3873479, 3930000, 9747060648, 9284201698, 0⟩]
private def mask_g6_1_24 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (388080, 58146879, 20633578, 10334340639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_24 : checkProfileCanon false 24 6 1 ivs_g6_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_24) (mask := mask_g6_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_24_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_25_13 : statsWU 275 87 42 = (459885, 72910069, 25930118, 13706453089) := groupStats_275_87_42
private def ivs_g6_1_25 : List AQInterval := [⟨13, 299, 4, 3268969, 3930000, 0, 0, 0⟩]
private def mask_g6_1_25 (i : Nat) : Bool := (i == 13)
private def pSt_g6_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (459885, 72910069, 25930118, 13706453089)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_25 : checkProfileCanon false 25 6 1 ivs_g6_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_25) (mask := mask_g6_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_13.symm)
    (by intro i hi; unfold mask_g6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_25_13.symm)
    (by decide +kernel)

private theorem hst_g6_1_26_13 : statsWU 274 87 42 = (457907, 72366119, 25815781, 13556866839) := groupStats_274_87_42
private def ivs_g6_1_26 : List AQInterval := [⟨13, 300, 4, 3400040, 3930000, 0, 0, 0⟩]
private def mask_g6_1_26 (i : Nat) : Bool := (i == 13)
private def pSt_g6_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (457907, 72366119, 25815781, 13556866839)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_26 : checkProfileCanon false 26 6 1 ivs_g6_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_26) (mask := mask_g6_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_13.symm)
    (by intro i hi; unfold mask_g6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_26_13.symm)
    (by decide +kernel)

private theorem hst_g6_1_27_0 : statsWU 153 52 24 = (92800, 8261375, 3105150, 867790925) := groupStats_153_52_24
private def ivs_g6_1_27 : List AQInterval := [⟨0, 169, 2, 3531111, 3930000, 6959672136, 6857306730, 0⟩]
private def mask_g6_1_27 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (92800, 8261375, 3105150, 867790925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_27 : checkProfileCanon false 27 6 1 ivs_g6_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_27) (mask := mask_g6_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_27_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_28_8 : statsWU 256 82 42 = (381024, 56322903, 20248998, 9862834023) := groupStats_256_82_42
private def ivs_g6_1_28 : List AQInterval := [⟨8, 263, 3, 3662182, 3930000, 61911476434, 60394998662, 0⟩]
private def mask_g6_1_28 (i : Nat) : Bool := (i == 8)
private def pSt_g6_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (381024, 56322903, 20248998, 9862834023)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_28 : checkProfileCanon false 28 6 1 ivs_g6_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_28) (mask := mask_g6_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_28_8.symm)
    (by decide +kernel)

theorem groupLo_6_1_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 6 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g6_1_5, hpr_g6_1_5⟩
  | 6 => exact ⟨ivs_g6_1_6, hpr_g6_1_6⟩
  | 7 => exact ⟨ivs_g6_1_7, hpr_g6_1_7⟩
  | 8 => exact ⟨ivs_g6_1_8, hpr_g6_1_8⟩
  | 9 => exact ⟨ivs_g6_1_9, hpr_g6_1_9⟩
  | 10 => exact ⟨ivs_g6_1_10, hpr_g6_1_10⟩
  | 11 => exact ⟨ivs_g6_1_11, hpr_g6_1_11⟩
  | 12 => exact ⟨ivs_g6_1_12, hpr_g6_1_12⟩
  | 13 => exact ⟨ivs_g6_1_13, hpr_g6_1_13⟩
  | 14 => exact ⟨ivs_g6_1_14, hpr_g6_1_14⟩
  | 15 => exact ⟨ivs_g6_1_15, hpr_g6_1_15⟩
  | 16 => exact ⟨ivs_g6_1_16, hpr_g6_1_16⟩
  | 17 => exact ⟨ivs_g6_1_17, hpr_g6_1_17⟩
  | 18 => exact ⟨ivs_g6_1_18, hpr_g6_1_18⟩
  | 19 => exact ⟨ivs_g6_1_19, hpr_g6_1_19⟩
  | 20 => exact ⟨ivs_g6_1_20, hpr_g6_1_20⟩
  | 21 => exact ⟨ivs_g6_1_21, hpr_g6_1_21⟩
  | 22 => exact ⟨ivs_g6_1_22, hpr_g6_1_22⟩
  | 23 => exact ⟨ivs_g6_1_23, hpr_g6_1_23⟩
  | 24 => exact ⟨ivs_g6_1_24, hpr_g6_1_24⟩
  | 25 => exact ⟨ivs_g6_1_25, hpr_g6_1_25⟩
  | 26 => exact ⟨ivs_g6_1_26, hpr_g6_1_26⟩
  | 27 => exact ⟨ivs_g6_1_27, hpr_g6_1_27⟩
  | 28 => exact ⟨ivs_g6_1_28, hpr_g6_1_28⟩
  | _ + 29 => omega

end Koala7000.Anchor25QCert
