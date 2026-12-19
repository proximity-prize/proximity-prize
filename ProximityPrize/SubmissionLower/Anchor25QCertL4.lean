import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup3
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

private abbrev pB_g9_1_2 := baseRank_62_30
private abbrev pT_g9_1_2 := tailRank_62_30
private theorem hpT_g9_1_2 : buildWUTables 62 30 = (pB_g9_1_2, pT_g9_1_2) := rank_eq_62_30
private abbrev pB_g9_1_8 := baseRank_79_42
private abbrev pT_g9_1_8 := tailRank_79_42
private theorem hpT_g9_1_8 : buildWUTables 79 42 = (pB_g9_1_8, pT_g9_1_8) := rank_eq_79_42
private abbrev pB_g9_1_13 := baseRank_84_42
private abbrev pT_g9_1_13 := tailRank_84_42
private theorem hpT_g9_1_13 : buildWUTables 84 42 = (pB_g9_1_13, pT_g9_1_13) := rank_eq_84_42
private def pTbl_g9_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (pB_g9_1_2, pT_g9_1_2)
  | 8 => (pB_g9_1_8, pT_g9_1_8)
  | 13 => (pB_g9_1_13, pT_g9_1_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_1_8_8 : statsWU 276 79 42 = (389500, 61219560, 20000620, 11506075180) := groupStats_276_79_42
private def ivs_g9_1_8 : List AQInterval := [⟨8, 247, 4, 1032959, 1930151, 0, 0, 0⟩, ⟨8, 242, 3, 1930152, 2873693, 52108379883, 51270199873, 0⟩, ⟨8, 197, 0, 2873694, 3930000, 434684536097, 434626851605, 0⟩]
private def mask_g9_1_8 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_8 : checkProfileCanon false 8 9 1 ivs_g9_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_8) (mask := mask_g9_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_8_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_9_8 : statsWU 275 79 42 = (387860, 60766920, 19914520, 11381146540) := groupStats_275_79_42
private def ivs_g9_1_9 : List AQInterval := [⟨8, 246, 4, 1164030, 1865991, 0, 0, 0⟩, ⟨8, 240, 3, 1865992, 2704937, 61682102766, 60630703119, 0⟩, ⟨8, 232, 2, 2704938, 3930000, 123272374830, 122874809667, 0⟩]
private def mask_g9_1_9 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_9 : checkProfileCanon false 9 9 1 ivs_g9_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_9) (mask := mask_g9_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_9_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_10_8 : statsWU 274 79 42 = (386220, 60315920, 19828420, 11257121540) := groupStats_274_79_42
private def ivs_g9_1_10 : List AQInterval := [⟨8, 244, 4, 1295101, 1794397, 0, 0, 0⟩, ⟨8, 237, 3, 1794398, 2469807, 70233705820, 68901101378, 0⟩, ⟨8, 253, 3, 2469808, 3571650, 1331870272, 732402811, 0⟩, ⟨8, 185, 0, 3571651, 3930000, 0, 0, 0⟩]
private def mask_g9_1_10 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (386220, 60315920, 19828420, 11257121540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_10 : checkProfileCanon false 10 9 1 ivs_g9_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_10) (mask := mask_g9_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_10_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_11_13 : statsWU 289 84 42 = (458552, 75605610, 25034772, 14886413638) := groupStats_289_84_42
private def ivs_g9_1_11 : List AQInterval := [⟨13, 269, 4, 1426172, 2481486, 2143728370, 1231162605, 0⟩, ⟨13, 263, 3, 2481487, 3447082, 119502154203, 118504225156, 0⟩, ⟨13, 207, 0, 3447083, 3930000, 1021134469014, 1021094677772, 0⟩]
private def mask_g9_1_11 (i : Nat) : Bool := (i == 13)
private def pSt_g9_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (458552, 75605610, 25034772, 14886413638)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_11 : checkProfileCanon false 11 9 1 ivs_g9_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_11) (mask := mask_g9_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_13.symm)
    (by intro i hi; unfold mask_g9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_11_13.symm)
    (by decide +kernel)

private theorem hst_g9_1_12_13 : statsWU 288 84 42 = (456703, 75071249, 24931529, 14731983309) := groupStats_288_84_42
private def ivs_g9_1_12 : List AQInterval := [⟨13, 272, 4, 1557243, 2479400, 0, 0, 0⟩, ⟨13, 263, 3, 2479401, 3396554, 139453745652, 137999889029, 0⟩, ⟨13, 231, 1, 3396555, 3930000, 727313561480, 726939618218, 0⟩]
private def mask_g9_1_12 (i : Nat) : Bool := (i == 13)
private def pSt_g9_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (456703, 75071249, 24931529, 14731983309)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_12 : checkProfileCanon false 12 9 1 ivs_g9_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_12) (mask := mask_g9_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_13.symm)
    (by intro i hi; unfold mask_g9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_12_13.symm)
    (by decide +kernel)

private theorem hst_g9_1_13_13 : statsWU 287 84 42 = (454854, 74538737, 24828286, 14578619853) := groupStats_287_84_42
private def ivs_g9_1_13 : List AQInterval := [⟨13, 270, 4, 1688314, 2420282, 0, 0, 0⟩, ⟨13, 261, 3, 2420283, 3245204, 152345466129, 151070343059, 0⟩, ⟨13, 249, 2, 3245205, 3930000, 380254630191, 379299279740, 0⟩]
private def mask_g9_1_13 (i : Nat) : Bool := (i == 13)
private def pSt_g9_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (454854, 74538737, 24828286, 14578619853)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_13 : checkProfileCanon false 13 9 1 ivs_g9_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_13) (mask := mask_g9_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_13.symm)
    (by intro i hi; unfold mask_g9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_13_13.symm)
    (by decide +kernel)

private theorem hst_g9_1_14_13 : statsWU 286 84 42 = (453005, 74008074, 24725043, 14426319572) := groupStats_286_84_42
private def ivs_g9_1_14 : List AQInterval := [⟨13, 268, 4, 1819385, 2350053, 0, 0, 0⟩, ⟨13, 258, 3, 2350054, 3025282, 164209780910, 162314619162, 0⟩, ⟨13, 271, 3, 3025283, 3930000, 0, 0, 0⟩]
private def mask_g9_1_14 (i : Nat) : Bool := (i == 13)
private def pSt_g9_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (453005, 74008074, 24725043, 14426319572)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_14 : checkProfileCanon false 14 9 1 ivs_g9_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_14) (mask := mask_g9_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_13.symm)
    (by intro i hi; unfold mask_g9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_14_13.symm)
    (by decide +kernel)

private theorem hst_g9_1_15_8 : statsWU 269 79 42 = (378020, 58085520, 19397920, 10650436340) := groupStats_269_79_42
private def ivs_g9_1_15 : List AQInterval := [⟨8, 245, 3, 1950456, 2768805, 69654445757, 68378168938, 0⟩, ⟨8, 259, 3, 2768806, 3761985, 0, 0, 0⟩, ⟨8, 237, 2, 3761986, 3930000, 64193458647, 63850218925, 0⟩]
private def mask_g9_1_15 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (378020, 58085520, 19397920, 10650436340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_15 : checkProfileCanon false 15 9 1 ivs_g9_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_15) (mask := mask_g9_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_15_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_16_8 : statsWU 268 79 42 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_42
private def ivs_g9_1_16 : List AQInterval := [⟨8, 250, 3, 2081527, 3052911, 56953368338, 55935369226, 0⟩, ⟨8, 264, 3, 3052912, 3930000, 0, 0, 0⟩]
private def mask_g9_1_16 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_16 : checkProfileCanon false 16 9 1 ivs_g9_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_16) (mask := mask_g9_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_16_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_17_8 : statsWU 267 79 42 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_42
private def ivs_g9_1_17 : List AQInterval := [⟨8, 254, 3, 2212598, 3266842, 45710756909, 44866973048, 0⟩, ⟨8, 265, 3, 3266843, 3930000, 0, 0, 0⟩]
private def mask_g9_1_17 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_17 : checkProfileCanon false 17 9 1 ivs_g9_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_17) (mask := mask_g9_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_17_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_18_8 : statsWU 266 79 42 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_42
private def ivs_g9_1_18 : List AQInterval := [⟨8, 257, 3, 2343669, 3440224, 32752769848, 31952621998, 0⟩, ⟨8, 265, 3, 3440225, 3930000, 0, 0, 0⟩]
private def mask_g9_1_18 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_18 : checkProfileCanon false 18 9 1 ivs_g9_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_18) (mask := mask_g9_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_18_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_19_8 : statsWU 265 79 42 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_42
private def ivs_g9_1_19 : List AQInterval := [⟨8, 260, 3, 2474740, 3596929, 21553067824, 20864962169, 0⟩, ⟨8, 266, 3, 3596930, 3930000, 0, 0, 0⟩]
private def mask_g9_1_19 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_19 : checkProfileCanon false 19 9 1 ivs_g9_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_19) (mask := mask_g9_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_19_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_20_8 : statsWU 264 79 42 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_42
private def ivs_g9_1_20 : List AQInterval := [⟨8, 262, 3, 2605811, 3735288, 6536083057, 5936593567, 0⟩, ⟨8, 243, 2, 3735289, 3930000, 112624163929, 106203809194, 0⟩]
private def mask_g9_1_20 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_20 : checkProfileCanon false 20 9 1 ivs_g9_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_20) (mask := mask_g9_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_20_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_21_8 : statsWU 263 79 42 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_42
private def ivs_g9_1_21 : List AQInterval := [⟨8, 265, 3, 2736882, 3845746, 0, 0, 0⟩, ⟨8, 242, 2, 3845747, 3930000, 99168346441, 97350514087, 0⟩]
private def mask_g9_1_21 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_21 : checkProfileCanon false 21 9 1 ivs_g9_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_21) (mask := mask_g9_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_21_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_22_8 : statsWU 262 79 42 = (366540, 55031840, 18795220, 9838111540) := groupStats_262_79_42
private def ivs_g9_1_22 : List AQInterval := [⟨8, 269, 3, 2867953, 3901434, 0, 0, 0⟩, ⟨8, 243, 2, 3901435, 3930000, 88475973725, 87555083719, 0⟩]
private def mask_g9_1_22 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (366540, 55031840, 18795220, 9838111540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_22 : checkProfileCanon false 22 9 1 ivs_g9_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_22) (mask := mask_g9_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_22_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_23_13 : statsWU 277 84 42 = (436364, 69315312, 23795856, 13102849748) := groupStats_277_84_42
private def ivs_g9_1_23 : List AQInterval := [⟨13, 274, 3, 2999024, 3930000, 13617883422, 12818418528, 0⟩]
private def mask_g9_1_23 (i : Nat) : Bool := (i == 13)
private def pSt_g9_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (436364, 69315312, 23795856, 13102849748)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_23 : checkProfileCanon false 23 9 1 ivs_g9_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_23) (mask := mask_g9_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_13.symm)
    (by intro i hi; unfold mask_g9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_23_13.symm)
    (by decide +kernel)

private theorem hst_g9_1_24_13 : statsWU 276 84 42 = (434515, 68803139, 23692613, 12960977827) := groupStats_276_84_42
private def ivs_g9_1_24 : List AQInterval := [⟨13, 274, 3, 3130095, 3930000, 0, 0, 0⟩]
private def mask_g9_1_24 (i : Nat) : Bool := (i == 13)
private def pSt_g9_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (434515, 68803139, 23692613, 12960977827)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_24 : checkProfileCanon false 24 9 1 ivs_g9_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_24) (mask := mask_g9_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_13.symm)
    (by intro i hi; unfold mask_g9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_24_13.symm)
    (by decide +kernel)

private theorem hst_g9_1_25_13 : statsWU 275 84 42 = (432666, 68292815, 23589370, 12820128403) := groupStats_275_84_42
private def ivs_g9_1_25 : List AQInterval := [⟨13, 275, 3, 3261166, 3930000, 0, 0, 0⟩]
private def mask_g9_1_25 (i : Nat) : Bool := (i == 13)
private def pSt_g9_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (432666, 68292815, 23589370, 12820128403)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_25 : checkProfileCanon false 25 9 1 ivs_g9_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_25) (mask := mask_g9_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_13.symm)
    (by intro i hi; unfold mask_g9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_25_13.symm)
    (by decide +kernel)

private theorem hst_g9_1_26_2 : statsWU 184 62 30 = (157542, 16848469, 6308500, 2126612059) := groupStats_184_62_30
private def ivs_g9_1_26 : List AQInterval := [⟨2, 192, 2, 3392237, 3930000, 16932600850, 16691862120, 0⟩]
private def mask_g9_1_26 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (157542, 16848469, 6308500, 2126612059)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_26 : checkProfileCanon false 26 9 1 ivs_g9_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_26) (mask := mask_g9_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_26_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_27_2 : statsWU 183 62 30 = (156519, 16660237, 6266402, 2091977371) := groupStats_183_62_30
private def ivs_g9_1_27 : List AQInterval := [⟨2, 192, 2, 3523308, 3930000, 0, 0, 0⟩]
private def mask_g9_1_27 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (156519, 16660237, 6266402, 2091977371)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_27 : checkProfileCanon false 27 9 1 ivs_g9_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_27) (mask := mask_g9_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_27_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_28_2 : statsWU 182 62 30 = (155496, 16473028, 6224304, 2057718124) := groupStats_182_62_30
private def ivs_g9_1_28 : List AQInterval := [⟨2, 192, 2, 3654379, 3930000, 0, 0, 0⟩]
private def mask_g9_1_28 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (155496, 16473028, 6224304, 2057718124)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_28 : checkProfileCanon false 28 9 1 ivs_g9_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_28) (mask := mask_g9_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_28_2.symm)
    (by decide +kernel)

theorem groupLo_9_1_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 9 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g9_1_8, hpr_g9_1_8⟩
  | 9 => exact ⟨ivs_g9_1_9, hpr_g9_1_9⟩
  | 10 => exact ⟨ivs_g9_1_10, hpr_g9_1_10⟩
  | 11 => exact ⟨ivs_g9_1_11, hpr_g9_1_11⟩
  | 12 => exact ⟨ivs_g9_1_12, hpr_g9_1_12⟩
  | 13 => exact ⟨ivs_g9_1_13, hpr_g9_1_13⟩
  | 14 => exact ⟨ivs_g9_1_14, hpr_g9_1_14⟩
  | 15 => exact ⟨ivs_g9_1_15, hpr_g9_1_15⟩
  | 16 => exact ⟨ivs_g9_1_16, hpr_g9_1_16⟩
  | 17 => exact ⟨ivs_g9_1_17, hpr_g9_1_17⟩
  | 18 => exact ⟨ivs_g9_1_18, hpr_g9_1_18⟩
  | 19 => exact ⟨ivs_g9_1_19, hpr_g9_1_19⟩
  | 20 => exact ⟨ivs_g9_1_20, hpr_g9_1_20⟩
  | 21 => exact ⟨ivs_g9_1_21, hpr_g9_1_21⟩
  | 22 => exact ⟨ivs_g9_1_22, hpr_g9_1_22⟩
  | 23 => exact ⟨ivs_g9_1_23, hpr_g9_1_23⟩
  | 24 => exact ⟨ivs_g9_1_24, hpr_g9_1_24⟩
  | 25 => exact ⟨ivs_g9_1_25, hpr_g9_1_25⟩
  | 26 => exact ⟨ivs_g9_1_26, hpr_g9_1_26⟩
  | 27 => exact ⟨ivs_g9_1_27, hpr_g9_1_27⟩
  | 28 => exact ⟨ivs_g9_1_28, hpr_g9_1_28⟩
  | _ + 29 => omega

private abbrev pB_g4_2_8 := baseRank_84_41
private abbrev pT_g4_2_8 := tailRank_84_41
private theorem hpT_g4_2_8 : buildWUTables 84 41 = (pB_g4_2_8, pT_g4_2_8) := rank_eq_84_41
private def pTbl_g4_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 8 => (pB_g4_2_8, pT_g4_2_8)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g4_2_2_8 : statsWU 282 84 41 = (445368, 71864870, 24291827, 13820184994) := groupStats_282_84_41
private def ivs_g4_2_2 : List AQInterval := [⟨8, 236, 10, 259538, 635456, 29977650016, 26882753678, 0⟩, ⟨8, 243, 9, 635457, 909947, 22141699944, 20293402370, 0⟩, ⟨8, 230, 5, 909948, 1354124, 221715686069, 220695970436, 0⟩, ⟨8, 181, 0, 1354125, 3930000, 0, 0, 0⟩]
private def mask_g4_2_2 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (445368, 71864870, 24291827, 13820184994)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_2 : checkProfileCanon false 2 4 2 ivs_g4_2_2 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_2) (mask := mask_g4_2_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_2_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_3_8 : statsWU 281 84 41 = (443520, 71343734, 24188668, 13673224642) := groupStats_281_84_41
private def ivs_g4_2_3 : List AQInterval := [⟨8, 245, 10, 390609, 757837, 0, 0, 0⟩, ⟨8, 250, 9, 757838, 1038635, 0, 0, 0⟩, ⟨8, 241, 6, 1038636, 1403168, 137296003014, 134160487453, 0⟩, ⟨8, 186, 0, 1403169, 3930000, 0, 0, 0⟩]
private def mask_g4_2_3 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (443520, 71343734, 24188668, 13673224642)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_3 : checkProfileCanon false 3 4 2 ivs_g4_2_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_3) (mask := mask_g4_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_3_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_4_8 : statsWU 280 84 41 = (441672, 70824446, 24085509, 13527304714) := groupStats_280_84_41
private def ivs_g4_2_4 : List AQInterval := [⟨8, 245, 9, 521680, 898722, 35050743826, 33258275946, 0⟩, ⟨8, 250, 8, 898723, 1197640, 25859053562, 24280501899, 0⟩, ⟨8, 247, 6, 1197641, 1575127, 119329787959, 116892581325, 0⟩, ⟨8, 186, 0, 1575128, 3930000, 0, 0, 0⟩]
private def mask_g4_2_4 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (441672, 70824446, 24085509, 13527304714)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_4 : checkProfileCanon false 4 4 2 ivs_g4_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_4) (mask := mask_g4_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_4_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_5_8 : statsWU 279 84 41 = (439824, 70307006, 23982350, 13382421514) := groupStats_279_84_41
private def ivs_g4_2_5 : List AQInterval := [⟨8, 253, 9, 652751, 1050331, 0, 0, 0⟩, ⟨8, 257, 8, 1050332, 1347667, 0, 0, 0⟩, ⟨8, 252, 6, 1347668, 1739498, 79533282430, 78365609839, 0⟩, ⟨8, 187, 0, 1739499, 3930000, 0, 0, 0⟩]
private def mask_g4_2_5 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (439824, 70307006, 23982350, 13382421514)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_5 : checkProfileCanon false 5 4 2 ivs_g4_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_5) (mask := mask_g4_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_5_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_6_8 : statsWU 278 84 41 = (437976, 69791414, 23879191, 13238571346) := groupStats_278_84_41
private def ivs_g4_2_6 : List AQInterval := [⟨8, 247, 8, 783822, 1047962, 64312271563, 61917210176, 0⟩, ⟨8, 258, 8, 1047963, 1348365, 5228549650, 3379510216, 0⟩, ⟨8, 262, 7, 1348366, 1717730, 3518529093, 2164579830, 0⟩, ⟨8, 198, 0, 1717731, 3930000, 489754684159, 489693392348, 0⟩]
private def mask_g4_2_6 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (437976, 69791414, 23879191, 13238571346)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_6 : checkProfileCanon false 6 4 2 ivs_g4_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_6) (mask := mask_g4_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_6_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_7_8 : statsWU 277 84 41 = (436128, 69277670, 23776032, 13095750514) := groupStats_277_84_41
private def ivs_g4_2_7 : List AQInterval := [⟨8, 259, 8, 914893, 1302279, 35426179564, 33822453626, 0⟩, ⟨8, 260, 7, 1302280, 1633033, 26840160643, 24870421317, 0⟩, ⟨8, 263, 6, 1633034, 2059285, 45006173671, 43405892299, 0⟩, ⟨8, 188, 0, 2059286, 3930000, 0, 0, 0⟩]
private def mask_g4_2_7 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (436128, 69277670, 23776032, 13095750514)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_7 : checkProfileCanon false 7 4 2 ivs_g4_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_7) (mask := mask_g4_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_7_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_8_8 : statsWU 276 84 41 = (434280, 68765774, 23672873, 12953955322) := groupStats_276_84_41
private def ivs_g4_2_8 : List AQInterval := [⟨8, 265, 8, 1045964, 1443132, 0, 0, 0⟩, ⟨8, 266, 7, 1443133, 1785021, 0, 0, 0⟩, ⟨8, 269, 6, 1785022, 2241544, 22076199123, 20543301921, 0⟩, ⟨8, 188, 0, 2241545, 3930000, 0, 0, 0⟩]
private def mask_g4_2_8 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (434280, 68765774, 23672873, 12953955322)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_8 : checkProfileCanon false 8 4 2 ivs_g4_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_8) (mask := mask_g4_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_8_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_9_8 : statsWU 275 84 41 = (432432, 68255726, 23569714, 12813182074) := groupStats_275_84_41
private def ivs_g4_2_9 : List AQInterval := [⟨8, 265, 8, 1177035, 1373419, 0, 0, 0⟩, ⟨8, 263, 7, 1373420, 1685808, 11615511205, 8872681747, 0⟩, ⟨8, 264, 6, 1685809, 2071141, 32069631159, 30244453361, 0⟩, ⟨8, 237, 3, 2071142, 2837771, 273838179255, 272770371906, 0⟩, ⟨8, 174, 0, 2837772, 3930000, 0, 0, 0⟩]
private def mask_g4_2_9 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (432432, 68255726, 23569714, 12813182074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_9 : checkProfileCanon false 9 4 2 ivs_g4_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_9) (mask := mask_g4_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_9_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_10_8 : statsWU 274 84 41 = (430584, 67747526, 23466555, 12673427074) := groupStats_274_84_41
private def ivs_g4_2_10 : List AQInterval := [⟨8, 265, 7, 1308106, 1662999, 43700621795, 41665910022, 0⟩, ⟨8, 263, 6, 1663000, 1996550, 56312876257, 54610275609, 0⟩, ⟨8, 277, 6, 1996551, 2454854, 1689057519, 479539693, 0⟩, ⟨8, 195, 0, 2454855, 3930000, 442458214513, 442558849979, 0⟩]
private def mask_g4_2_10 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (430584, 67747526, 23466555, 12673427074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_10 : checkProfileCanon false 10 4 2 ivs_g4_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_10) (mask := mask_g4_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_10_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_11_8 : statsWU 273 84 41 = (428736, 67241174, 23363396, 12534686626) := groupStats_273_84_41
private def ivs_g4_2_11 : List AQInterval := [⟨8, 272, 7, 1439177, 1838065, 15259173536, 13852617573, 0⟩, ⟨8, 271, 6, 1838066, 2233887, 37296992816, 35595060385, 0⟩, ⟨8, 270, 5, 2233888, 2764394, 44166658201, 42998000676, 0⟩, ⟨8, 188, 0, 2764395, 3930000, 0, 0, 0⟩]
private def mask_g4_2_11 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (428736, 67241174, 23363396, 12534686626)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_11 : checkProfileCanon false 11 4 2 ivs_g4_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_11) (mask := mask_g4_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_11_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_12_8 : statsWU 272 84 41 = (426888, 66736670, 23260237, 12396957034) := groupStats_272_84_41
private def ivs_g4_2_12 : List AQInterval := [⟨8, 277, 7, 1570248, 1909898, 0, 0, 0⟩, ⟨8, 273, 6, 1909899, 2307587, 8540460383, 7364999612, 0⟩, ⟨8, 273, 5, 2307588, 2842693, 53203960315, 51936976626, 0⟩, ⟨8, 193, 0, 2842694, 3930000, 395882926999, 396477765927, 0⟩]
private def mask_g4_2_12 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (426888, 66736670, 23260237, 12396957034)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_12 : checkProfileCanon false 12 4 2 ivs_g4_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_12) (mask := mask_g4_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_12_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_13_8 : statsWU 271 84 41 = (425040, 66234014, 23157078, 12260234602) := groupStats_271_84_41
private def ivs_g4_2_13 : List AQInterval := [⟨8, 277, 7, 1701319, 1761979, 0, 0, 0⟩, ⟨8, 266, 6, 1761980, 2009603, 57306908087, 53712780998, 0⟩, ⟨8, 277, 6, 2009604, 2403982, 2805984197, 1591860263, 0⟩, ⟨8, 276, 5, 2403983, 2952739, 36916470062, 34858106362, 0⟩, ⟨8, 195, 0, 2952740, 3930000, 484154529385, 484166628961, 0⟩]
private def mask_g4_2_13 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (425040, 66234014, 23157078, 12260234602)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_13 : checkProfileCanon false 13 4 2 ivs_g4_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_13) (mask := mask_g4_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_13_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_14_8 : statsWU 270 84 41 = (423192, 65733206, 23053919, 12124515634) := groupStats_270_84_41
private def ivs_g4_2_14 : List AQInterval := [⟨8, 272, 6, 1832390, 2188623, 40335750430, 38648031996, 0⟩, ⟨8, 284, 6, 2188624, 2566848, 0, 0, 0⟩, ⟨8, 281, 5, 2566849, 3141595, 8831109815, 7851608959, 0⟩, ⟨8, 194, 0, 3141596, 3930000, 489224375211, 489282774945, 0⟩]
private def mask_g4_2_14 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (423192, 65733206, 23053919, 12124515634)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_14 : checkProfileCanon false 14 4 2 ivs_g4_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_14) (mask := mask_g4_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_14_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_15_8 : statsWU 269 84 41 = (421344, 65234246, 22950760, 11989796434) := groupStats_269_84_41
private def ivs_g4_2_15 : List AQInterval := [⟨8, 278, 6, 1963461, 2371964, 13522641605, 12316087493, 0⟩, ⟨8, 274, 5, 2371965, 2826048, 50737905725, 49325505863, 0⟩, ⟨8, 269, 4, 2826049, 3463457, 73417413238, 72242434555, 0⟩, ⟨8, 188, 0, 3463458, 3930000, 0, 0, 0⟩]
private def mask_g4_2_15 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (421344, 65234246, 22950760, 11989796434)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_15 : checkProfileCanon false 15 4 2 ivs_g4_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_15) (mask := mask_g4_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_15_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_16_8 : statsWU 268 84 41 = (419496, 64737134, 22847601, 11856073306) := groupStats_268_84_41
private def ivs_g4_2_16 : List AQInterval := [⟨8, 284, 6, 2094532, 2513212, 0, 0, 0⟩, ⟨8, 279, 5, 2513213, 3007213, 31752544725, 30438411640, 0⟩, ⟨8, 274, 4, 3007214, 3709756, 49176756260, 48296577933, 0⟩, ⟨8, 185, 0, 3709757, 3930000, 0, 0, 0⟩]
private def mask_g4_2_16 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (419496, 64737134, 22847601, 11856073306)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_16 : checkProfileCanon false 16 4 2 ivs_g4_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_16) (mask := mask_g4_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_16_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_17_8 : statsWU 267 84 41 = (417648, 64241870, 22744442, 11723342554) := groupStats_267_84_41
private def ivs_g4_2_17 : List AQInterval := [⟨8, 287, 6, 2225603, 2512667, 0, 0, 0⟩, ⟨8, 279, 5, 2512668, 2980531, 36648386206, 35334344669, 0⟩, ⟨8, 273, 4, 2980532, 3618109, 65135987793, 64001625293, 0⟩, ⟨8, 195, 0, 3618110, 3930000, 483525805437, 483499582756, 0⟩]
private def mask_g4_2_17 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (417648, 64241870, 22744442, 11723342554)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_17 : checkProfileCanon false 17 4 2 ivs_g4_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_17) (mask := mask_g4_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_17_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_18_8 : statsWU 266 84 41 = (415800, 63748454, 22641283, 11591600482) := groupStats_266_84_41
private def ivs_g4_2_18 : List AQInterval := [⟨8, 289, 6, 2356674, 2381870, 0, 0, 0⟩, ⟨8, 271, 5, 2381871, 2633657, 53452394246, 52041945396, 0⟩, ⟨8, 283, 5, 2633658, 3122307, 18297614951, 16164538898, 0⟩, ⟨8, 277, 4, 3122308, 3807289, 48492035689, 47407007358, 0⟩, ⟨8, 194, 0, 3807290, 3930000, 479416512413, 479417841455, 0⟩]
private def mask_g4_2_18 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (415800, 63748454, 22641283, 11591600482)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_18 : checkProfileCanon false 18 4 2 ivs_g4_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_18) (mask := mask_g4_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_18_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_19_8 : statsWU 265 84 41 = (413952, 63256886, 22538124, 11460843394) := groupStats_265_84_41
private def ivs_g4_2_19 : List AQInterval := [⟨8, 277, 5, 2487745, 2869871, 33714563055, 32457730549, 0⟩, ⟨8, 291, 5, 2869872, 3383401, 0, 0, 0⟩, ⟨8, 279, 4, 3383402, 3930000, 0, 0, 0⟩]
private def mask_g4_2_19 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (413952, 63256886, 22538124, 11460843394)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_19 : checkProfileCanon false 19 4 2 ivs_g4_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_19) (mask := mask_g4_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_19_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_20_8 : statsWU 264 84 41 = (412104, 62767166, 22434965, 11331067594) := groupStats_264_84_41
private def ivs_g4_2_20 : List AQInterval := [⟨8, 283, 5, 2618816, 3074586, 18905565973, 17023843205, 0⟩, ⟨8, 274, 4, 3074587, 3624039, 53985370946, 52661235207, 0⟩, ⟨8, 259, 3, 3624040, 3930000, 96474353383, 95740140990, 0⟩]
private def mask_g4_2_20 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (412104, 62767166, 22434965, 11331067594)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_20 : checkProfileCanon false 20 4 2 ivs_g4_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_20) (mask := mask_g4_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_20_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_21_8 : statsWU 263 84 41 = (410256, 62279294, 22331806, 11202269386) := groupStats_263_84_41
private def ivs_g4_2_21 : List AQInterval := [⟨8, 290, 5, 2749887, 3255448, 19845168552, 18803945669, 0⟩, ⟨8, 280, 4, 3255449, 3896919, 41066418982, 39678157323, 0⟩, ⟨8, 259, 3, 3896920, 3930000, 103879703299, 97081623937, 0⟩]
private def mask_g4_2_21 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (410256, 62279294, 22331806, 11202269386)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_21 : checkProfileCanon false 21 4 2 ivs_g4_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_21) (mask := mask_g4_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_21_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_22_8 : statsWU 262 84 41 = (408408, 61793270, 22228647, 11074445074) := groupStats_262_84_41
private def ivs_g4_2_22 : List AQInterval := [⟨8, 294, 5, 2880958, 3392713, 0, 0, 0⟩, ⟨8, 280, 4, 3392714, 3930000, 0, 0, 0⟩]
private def mask_g4_2_22 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (408408, 61793270, 22228647, 11074445074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_22 : checkProfileCanon false 22 4 2 ivs_g4_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_22) (mask := mask_g4_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_22_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_23_8 : statsWU 261 84 41 = (406560, 61309094, 22125488, 10947590962) := groupStats_261_84_41
private def ivs_g4_2_23 : List AQInterval := [⟨8, 298, 5, 3012029, 3420027, 0, 0, 0⟩, ⟨8, 281, 4, 3420028, 3930000, 0, 0, 0⟩]
private def mask_g4_2_23 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (406560, 61309094, 22125488, 10947590962)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_23 : checkProfileCanon false 23 4 2 ivs_g4_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_23) (mask := mask_g4_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_23_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_24_8 : statsWU 260 84 41 = (404712, 60826766, 22022329, 10821703354) := groupStats_260_84_41
private def ivs_g4_2_24 : List AQInterval := [⟨8, 294, 5, 3143100, 3280780, 0, 0, 0⟩, ⟨8, 280, 4, 3280781, 3783900, 60301066320, 58784502089, 0⟩, ⟨8, 281, 4, 3783901, 3930000, 0, 0, 0⟩]
private def mask_g4_2_24 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (404712, 60826766, 22022329, 10821703354)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_24 : checkProfileCanon false 24 4 2 ivs_g4_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_24) (mask := mask_g4_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_24_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_25_8 : statsWU 259 84 41 = (402864, 60346286, 21919170, 10696778554) := groupStats_259_84_41
private def ivs_g4_2_25 : List AQInterval := [⟨8, 279, 4, 3274171, 3703656, 63498671707, 62030416921, 0⟩, ⟨8, 282, 4, 3703657, 3930000, 0, 0, 0⟩]
private def mask_g4_2_25 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (402864, 60346286, 21919170, 10696778554)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_25 : checkProfileCanon false 25 4 2 ivs_g4_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_25) (mask := mask_g4_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_25_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_26_8 : statsWU 258 84 41 = (401016, 59867654, 21816011, 10572812866) := groupStats_258_84_41
private def ivs_g4_2_26 : List AQInterval := [⟨8, 284, 4, 3405242, 3930000, 42377612318, 41320701093, 0⟩]
private def mask_g4_2_26 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (401016, 59867654, 21816011, 10572812866)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_26 : checkProfileCanon false 26 4 2 ivs_g4_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_26) (mask := mask_g4_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_26_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_27_8 : statsWU 257 84 41 = (399168, 59390870, 21712852, 10449802594) := groupStats_257_84_41
private def ivs_g4_2_27 : List AQInterval := [⟨8, 283, 4, 3536313, 3930000, 0, 0, 0⟩]
private def mask_g4_2_27 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (399168, 59390870, 21712852, 10449802594)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_27 : checkProfileCanon false 27 4 2 ivs_g4_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_27) (mask := mask_g4_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_27_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_28_8 : statsWU 256 84 41 = (397320, 58915934, 21609693, 10327744042) := groupStats_256_84_41
private def ivs_g4_2_28 : List AQInterval := [⟨8, 284, 4, 3667384, 3930000, 0, 0, 0⟩]
private def mask_g4_2_28 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (397320, 58915934, 21609693, 10327744042)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_28 : checkProfileCanon false 28 4 2 ivs_g4_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_28) (mask := mask_g4_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_28_8.symm)
    (by decide +kernel)

theorem groupLo_4_2_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 4 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact ⟨ivs_g4_2_2, hpr_g4_2_2⟩
  | 3 => exact ⟨ivs_g4_2_3, hpr_g4_2_3⟩
  | 4 => exact ⟨ivs_g4_2_4, hpr_g4_2_4⟩
  | 5 => exact ⟨ivs_g4_2_5, hpr_g4_2_5⟩
  | 6 => exact ⟨ivs_g4_2_6, hpr_g4_2_6⟩
  | 7 => exact ⟨ivs_g4_2_7, hpr_g4_2_7⟩
  | 8 => exact ⟨ivs_g4_2_8, hpr_g4_2_8⟩
  | 9 => exact ⟨ivs_g4_2_9, hpr_g4_2_9⟩
  | 10 => exact ⟨ivs_g4_2_10, hpr_g4_2_10⟩
  | 11 => exact ⟨ivs_g4_2_11, hpr_g4_2_11⟩
  | 12 => exact ⟨ivs_g4_2_12, hpr_g4_2_12⟩
  | 13 => exact ⟨ivs_g4_2_13, hpr_g4_2_13⟩
  | 14 => exact ⟨ivs_g4_2_14, hpr_g4_2_14⟩
  | 15 => exact ⟨ivs_g4_2_15, hpr_g4_2_15⟩
  | 16 => exact ⟨ivs_g4_2_16, hpr_g4_2_16⟩
  | 17 => exact ⟨ivs_g4_2_17, hpr_g4_2_17⟩
  | 18 => exact ⟨ivs_g4_2_18, hpr_g4_2_18⟩
  | 19 => exact ⟨ivs_g4_2_19, hpr_g4_2_19⟩
  | 20 => exact ⟨ivs_g4_2_20, hpr_g4_2_20⟩
  | 21 => exact ⟨ivs_g4_2_21, hpr_g4_2_21⟩
  | 22 => exact ⟨ivs_g4_2_22, hpr_g4_2_22⟩
  | 23 => exact ⟨ivs_g4_2_23, hpr_g4_2_23⟩
  | 24 => exact ⟨ivs_g4_2_24, hpr_g4_2_24⟩
  | 25 => exact ⟨ivs_g4_2_25, hpr_g4_2_25⟩
  | 26 => exact ⟨ivs_g4_2_26, hpr_g4_2_26⟩
  | 27 => exact ⟨ivs_g4_2_27, hpr_g4_2_27⟩
  | 28 => exact ⟨ivs_g4_2_28, hpr_g4_2_28⟩
  | _ + 29 => omega

end Koala7000.Anchor25QCert
