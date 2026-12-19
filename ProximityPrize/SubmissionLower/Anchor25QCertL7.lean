import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup9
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

private abbrev pB_g9_2_2 := baseRank_62_29
private abbrev pT_g9_2_2 := tailRank_62_29
private theorem hpT_g9_2_2 : buildWUTables 62 29 = (pB_g9_2_2, pT_g9_2_2) := rank_eq_62_29
private abbrev pB_g9_2_8 := baseRank_79_41
private abbrev pT_g9_2_8 := tailRank_79_41
private theorem hpT_g9_2_8 : buildWUTables 79 41 = (pB_g9_2_8, pT_g9_2_8) := rank_eq_79_41
private abbrev pB_g9_2_13 := baseRank_84_41
private abbrev pT_g9_2_13 := tailRank_84_41
private theorem hpT_g9_2_13 : buildWUTables 84 41 = (pB_g9_2_13, pT_g9_2_13) := rank_eq_84_41
private def pTbl_g9_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (pB_g9_2_2, pT_g9_2_2)
  | 8 => (pB_g9_2_8, pT_g9_2_8)
  | 13 => (pB_g9_2_13, pT_g9_2_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_2_7_8 : statsWU 277 79 41 = (391140, 61673840, 20086720, 11631910740) := groupStats_277_79_41
private def ivs_g9_2_7 : List AQInterval := [⟨8, 247, 4, 901888, 1977200, 638281033, 0, 0⟩, ⟨8, 243, 3, 1977201, 2985249, 40369897306, 39496500042, 0⟩, ⟨8, 187, 0, 2985250, 3930000, 0, 0, 0⟩]
private def mask_g9_2_7 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391140, 61673840, 20086720, 11631910740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_7 : checkProfileCanon false 7 9 2 ivs_g9_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_7) (mask := mask_g9_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_7_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_8_8 : statsWU 276 79 41 = (389500, 61219560, 20000620, 11506075180) := groupStats_276_79_41
private def ivs_g9_2_8 : List AQInterval := [⟨8, 247, 4, 1032959, 1930151, 0, 0, 0⟩, ⟨8, 242, 3, 1930152, 2873693, 52108379883, 51270199873, 0⟩, ⟨8, 197, 0, 2873694, 3930000, 434684536097, 434626851605, 0⟩]
private def mask_g9_2_8 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_8 : checkProfileCanon false 8 9 2 ivs_g9_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_8) (mask := mask_g9_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_8_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_9_8 : statsWU 275 79 41 = (387860, 60766920, 19914520, 11381146540) := groupStats_275_79_41
private def ivs_g9_2_9 : List AQInterval := [⟨8, 246, 4, 1164030, 1865991, 0, 0, 0⟩, ⟨8, 240, 3, 1865992, 2704937, 61682102766, 60630703119, 0⟩, ⟨8, 232, 2, 2704938, 3930000, 123272374830, 122874809667, 0⟩]
private def mask_g9_2_9 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_9 : checkProfileCanon false 9 9 2 ivs_g9_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_9) (mask := mask_g9_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_9_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_10_8 : statsWU 274 79 41 = (386220, 60315920, 19828420, 11257121540) := groupStats_274_79_41
private def ivs_g9_2_10 : List AQInterval := [⟨8, 244, 4, 1295101, 1794397, 0, 0, 0⟩, ⟨8, 237, 3, 1794398, 2469807, 70233705820, 68901101378, 0⟩, ⟨8, 253, 3, 2469808, 3571650, 1331870272, 732402811, 0⟩, ⟨8, 185, 0, 3571651, 3930000, 0, 0, 0⟩]
private def mask_g9_2_10 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (386220, 60315920, 19828420, 11257121540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_10 : checkProfileCanon false 10 9 2 ivs_g9_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_10) (mask := mask_g9_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_10_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_11_13 : statsWU 289 84 41 = (458304, 75564566, 25013940, 14878349794) := groupStats_289_84_41
private def ivs_g9_2_11 : List AQInterval := [⟨13, 269, 4, 1426172, 2471774, 0, 0, 0⟩, ⟨13, 263, 3, 2471775, 3438575, 123209208146, 122218437282, 0⟩, ⟨13, 207, 0, 3438576, 3930000, 1058651041172, 1058603904239, 0⟩]
private def mask_g9_2_11 (i : Nat) : Bool := (i == 13)
private def pSt_g9_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (458304, 75564566, 25013940, 14878349794)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_11 : checkProfileCanon false 11 9 2 ivs_g9_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_11) (mask := mask_g9_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_13.symm)
    (by intro i hi; unfold mask_g9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_11_13.symm)
    (by decide +kernel)

private theorem hst_g9_2_12_13 : statsWU 288 84 41 = (456456, 75030494, 24910781, 14724002986) := groupStats_288_84_41
private def ivs_g9_2_12 : List AQInterval := [⟨13, 271, 4, 1557243, 2457290, 0, 0, 0⟩, ⟨13, 262, 3, 2457291, 3368702, 120148814319, 119173641576, 0⟩, ⟨13, 246, 2, 3368703, 3930000, 274568422491, 274134690181, 0⟩]
private def mask_g9_2_12 (i : Nat) : Bool := (i == 13)
private def pSt_g9_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (456456, 75030494, 24910781, 14724002986)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_12 : checkProfileCanon false 12 9 2 ivs_g9_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_12) (mask := mask_g9_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_13.symm)
    (by intro i hi; unfold mask_g9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_12_13.symm)
    (by decide +kernel)

private theorem hst_g9_2_13_13 : statsWU 287 84 41 = (454608, 74498270, 24807622, 14570722474) := groupStats_287_84_41
private def ivs_g9_2_13 : List AQInterval := [⟨13, 270, 4, 1688314, 2394510, 0, 0, 0⟩, ⟨13, 260, 3, 2394511, 3200272, 142198946906, 140982436668, 0⟩, ⟨13, 270, 3, 3200273, 3930000, 0, 0, 0⟩]
private def mask_g9_2_13 (i : Nat) : Bool := (i == 13)
private def pSt_g9_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (454608, 74498270, 24807622, 14570722474)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_13 : checkProfileCanon false 13 9 2 ivs_g9_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_13) (mask := mask_g9_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_13.symm)
    (by intro i hi; unfold mask_g9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_13_13.symm)
    (by decide +kernel)

private theorem hst_g9_2_14_13 : statsWU 286 84 41 = (452760, 73967894, 24704463, 14418504562) := groupStats_286_84_41
private def ivs_g9_2_14 : List AQInterval := [⟨13, 268, 4, 1819385, 2327850, 0, 0, 0⟩, ⟨13, 258, 3, 2327851, 2988698, 183764319742, 182207255082, 0⟩, ⟨13, 271, 3, 2988699, 3930000, 0, 0, 0⟩]
private def mask_g9_2_14 (i : Nat) : Bool := (i == 13)
private def pSt_g9_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (452760, 73967894, 24704463, 14418504562)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_14 : checkProfileCanon false 14 9 2 ivs_g9_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_14) (mask := mask_g9_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_13.symm)
    (by intro i hi; unfold mask_g9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_14_13.symm)
    (by decide +kernel)

private theorem hst_g9_2_15_8 : statsWU 269 79 41 = (378020, 58085520, 19397920, 10650436340) := groupStats_269_79_41
private def ivs_g9_2_15 : List AQInterval := [⟨8, 245, 3, 1950456, 2768805, 69654445757, 68378168938, 0⟩, ⟨8, 259, 3, 2768806, 3761985, 0, 0, 0⟩, ⟨8, 237, 2, 3761986, 3930000, 64193458647, 63850218925, 0⟩]
private def mask_g9_2_15 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (378020, 58085520, 19397920, 10650436340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_15 : checkProfileCanon false 15 9 2 ivs_g9_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_15) (mask := mask_g9_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_15_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_16_8 : statsWU 268 79 41 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_41
private def ivs_g9_2_16 : List AQInterval := [⟨8, 250, 3, 2081527, 3052911, 56953368338, 55935369226, 0⟩, ⟨8, 264, 3, 3052912, 3930000, 0, 0, 0⟩]
private def mask_g9_2_16 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_16 : checkProfileCanon false 16 9 2 ivs_g9_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_16) (mask := mask_g9_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_16_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_17_8 : statsWU 267 79 41 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_41
private def ivs_g9_2_17 : List AQInterval := [⟨8, 254, 3, 2212598, 3266842, 45710756909, 44866973048, 0⟩, ⟨8, 265, 3, 3266843, 3930000, 0, 0, 0⟩]
private def mask_g9_2_17 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_17 : checkProfileCanon false 17 9 2 ivs_g9_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_17) (mask := mask_g9_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_17_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_18_8 : statsWU 266 79 41 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_41
private def ivs_g9_2_18 : List AQInterval := [⟨8, 257, 3, 2343669, 3440224, 32752769848, 31952621998, 0⟩, ⟨8, 265, 3, 3440225, 3930000, 0, 0, 0⟩]
private def mask_g9_2_18 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_18 : checkProfileCanon false 18 9 2 ivs_g9_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_18) (mask := mask_g9_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_18_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_19_8 : statsWU 265 79 41 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_41
private def ivs_g9_2_19 : List AQInterval := [⟨8, 260, 3, 2474740, 3596929, 21553067824, 20864962169, 0⟩, ⟨8, 266, 3, 3596930, 3930000, 0, 0, 0⟩]
private def mask_g9_2_19 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_19 : checkProfileCanon false 19 9 2 ivs_g9_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_19) (mask := mask_g9_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_19_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_20_8 : statsWU 264 79 41 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_41
private def ivs_g9_2_20 : List AQInterval := [⟨8, 262, 3, 2605811, 3735288, 6536083057, 5936593567, 0⟩, ⟨8, 243, 2, 3735289, 3930000, 112624163929, 106203809194, 0⟩]
private def mask_g9_2_20 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_20 : checkProfileCanon false 20 9 2 ivs_g9_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_20) (mask := mask_g9_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_20_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_21_8 : statsWU 263 79 41 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_41
private def ivs_g9_2_21 : List AQInterval := [⟨8, 265, 3, 2736882, 3845746, 0, 0, 0⟩, ⟨8, 242, 2, 3845747, 3930000, 99168346441, 97350514087, 0⟩]
private def mask_g9_2_21 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_21 : checkProfileCanon false 21 9 2 ivs_g9_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_21) (mask := mask_g9_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_21_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_22_8 : statsWU 262 79 41 = (366540, 55031840, 18795220, 9838111540) := groupStats_262_79_41
private def ivs_g9_2_22 : List AQInterval := [⟨8, 269, 3, 2867953, 3901434, 0, 0, 0⟩, ⟨8, 243, 2, 3901435, 3930000, 88475973725, 87555083719, 0⟩]
private def mask_g9_2_22 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (366540, 55031840, 18795220, 9838111540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_22 : checkProfileCanon false 22 9 2 ivs_g9_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_22) (mask := mask_g9_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_22_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_23_13 : statsWU 277 84 41 = (436128, 69277670, 23776032, 13095750514) := groupStats_277_84_41
private def ivs_g9_2_23 : List AQInterval := [⟨13, 274, 3, 2999024, 3930000, 9406943120, 8607896216, 0⟩]
private def mask_g9_2_23 (i : Nat) : Bool := (i == 13)
private def pSt_g9_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (436128, 69277670, 23776032, 13095750514)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_23 : checkProfileCanon false 23 9 2 ivs_g9_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_23) (mask := mask_g9_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_13.symm)
    (by intro i hi; unfold mask_g9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_23_13.symm)
    (by decide +kernel)

private theorem hst_g9_2_24_13 : statsWU 276 84 41 = (434280, 68765774, 23672873, 12953955322) := groupStats_276_84_41
private def ivs_g9_2_24 : List AQInterval := [⟨13, 275, 3, 3130095, 3930000, 0, 0, 0⟩]
private def mask_g9_2_24 (i : Nat) : Bool := (i == 13)
private def pSt_g9_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (434280, 68765774, 23672873, 12953955322)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_24 : checkProfileCanon false 24 9 2 ivs_g9_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_24) (mask := mask_g9_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_13.symm)
    (by intro i hi; unfold mask_g9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_24_13.symm)
    (by decide +kernel)

private theorem hst_g9_2_25_2 : statsWU 185 62 29 = (158100, 16987505, 6322235, 2155269605) := groupStats_185_62_29
private def ivs_g9_2_25 : List AQInterval := [⟨2, 193, 2, 3261166, 3899167, 38194169797, 37855246064, 0⟩, ⟨2, 191, 2, 3899168, 3930000, 0, 0, 0⟩]
private def mask_g9_2_25 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (158100, 16987505, 6322235, 2155269605)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_25 : checkProfileCanon false 25 9 2 ivs_g9_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_25) (mask := mask_g9_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_25_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_26_2 : statsWU 184 62 29 = (157080, 16798805, 6280320, 2120360105) := groupStats_184_62_29
private def ivs_g9_2_26 : List AQInterval := [⟨2, 192, 2, 3392237, 3930000, 9784293198, 9544264023, 0⟩]
private def mask_g9_2_26 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (157080, 16798805, 6280320, 2120360105)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_26 : checkProfileCanon false 26 9 2 ivs_g9_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_26) (mask := mask_g9_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_26_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_27_2 : statsWU 183 62 29 = (156060, 16611125, 6238405, 2085826985) := groupStats_183_62_29
private def ivs_g9_2_27 : List AQInterval := [⟨2, 192, 2, 3523308, 3930000, 0, 0, 0⟩]
private def mask_g9_2_27 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (156060, 16611125, 6238405, 2085826985)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_27 : checkProfileCanon false 27 9 2 ivs_g9_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_27) (mask := mask_g9_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_27_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_28_2 : statsWU 182 62 29 = (155040, 16424465, 6196490, 2051668205) := groupStats_182_62_29
private def ivs_g9_2_28 : List AQInterval := [⟨2, 192, 2, 3654379, 3930000, 0, 0, 0⟩]
private def mask_g9_2_28 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (155040, 16424465, 6196490, 2051668205)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_28 : checkProfileCanon false 28 9 2 ivs_g9_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_28) (mask := mask_g9_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_28_2.symm)
    (by decide +kernel)

theorem groupLo_9_2_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 9 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g9_2_7, hpr_g9_2_7⟩
  | 8 => exact ⟨ivs_g9_2_8, hpr_g9_2_8⟩
  | 9 => exact ⟨ivs_g9_2_9, hpr_g9_2_9⟩
  | 10 => exact ⟨ivs_g9_2_10, hpr_g9_2_10⟩
  | 11 => exact ⟨ivs_g9_2_11, hpr_g9_2_11⟩
  | 12 => exact ⟨ivs_g9_2_12, hpr_g9_2_12⟩
  | 13 => exact ⟨ivs_g9_2_13, hpr_g9_2_13⟩
  | 14 => exact ⟨ivs_g9_2_14, hpr_g9_2_14⟩
  | 15 => exact ⟨ivs_g9_2_15, hpr_g9_2_15⟩
  | 16 => exact ⟨ivs_g9_2_16, hpr_g9_2_16⟩
  | 17 => exact ⟨ivs_g9_2_17, hpr_g9_2_17⟩
  | 18 => exact ⟨ivs_g9_2_18, hpr_g9_2_18⟩
  | 19 => exact ⟨ivs_g9_2_19, hpr_g9_2_19⟩
  | 20 => exact ⟨ivs_g9_2_20, hpr_g9_2_20⟩
  | 21 => exact ⟨ivs_g9_2_21, hpr_g9_2_21⟩
  | 22 => exact ⟨ivs_g9_2_22, hpr_g9_2_22⟩
  | 23 => exact ⟨ivs_g9_2_23, hpr_g9_2_23⟩
  | 24 => exact ⟨ivs_g9_2_24, hpr_g9_2_24⟩
  | 25 => exact ⟨ivs_g9_2_25, hpr_g9_2_25⟩
  | 26 => exact ⟨ivs_g9_2_26, hpr_g9_2_26⟩
  | 27 => exact ⟨ivs_g9_2_27, hpr_g9_2_27⟩
  | 28 => exact ⟨ivs_g9_2_28, hpr_g9_2_28⟩
  | _ + 29 => omega

private abbrev pB_g6_3_0 := baseRank_52_22
private abbrev pT_g6_3_0 := tailRank_52_22
private theorem hpT_g6_3_0 : buildWUTables 52 22 = (pB_g6_3_0, pT_g6_3_0) := rank_eq_52_22
private abbrev pB_g6_3_8 := baseRank_82_40
private abbrev pT_g6_3_8 := tailRank_82_40
private theorem hpT_g6_3_8 : buildWUTables 82 40 = (pB_g6_3_8, pT_g6_3_8) := rank_eq_82_40
private abbrev pB_g6_3_13 := baseRank_87_40
private abbrev pT_g6_3_13 := tailRank_87_40
private theorem hpT_g6_3_13 : buildWUTables 87 40 = (pB_g6_3_13, pT_g6_3_13) := rank_eq_87_40
private def pTbl_g6_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g6_3_0, pT_g6_3_0)
  | 8 => (pB_g6_3_8, pT_g6_3_8)
  | 13 => (pB_g6_3_13, pT_g6_3_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_3_3_8 : statsWU 281 82 40 = (424883, 68147002, 22632861, 13048833922) := groupStats_281_82_40
private def ivs_g6_3_3 : List AQInterval := [⟨8, 233, 6, 385407, 949701, 85070575883, 82950042476, 0⟩, ⟨8, 245, 6, 949702, 1430503, 0, 0, 0⟩, ⟨8, 221, 2, 1430504, 3508906, 313041141164, 312561637445, 0⟩, ⟨8, 174, 0, 3508907, 3930000, 0, 0, 0⟩]
private def mask_g6_3_3 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (424883, 68147002, 22632861, 13048833922)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_3 : checkProfileCanon false 3 6 3 ivs_g6_3_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_3) (mask := mask_g6_3_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_3_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_4_8 : statsWU 280 82 40 = (423120, 67651599, 22536798, 12909625679) := groupStats_280_82_40
private def ivs_g6_3_4 : List AQInterval := [⟨8, 239, 6, 516478, 1155490, 54093240077, 52240805012, 0⟩, ⟨8, 241, 5, 1155491, 1658790, 48406496887, 47232329976, 0⟩, ⟨8, 200, 0, 1658791, 3930000, 511655477567, 511544692307, 0⟩]
private def mask_g6_3_4 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (423120, 67651599, 22536798, 12909625679)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_4 : checkProfileCanon false 4 6 3 ivs_g6_3_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_4) (mask := mask_g6_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_4_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_5_8 : statsWU 279 82 40 = (421357, 67157959, 22440735, 12771406479) := groupStats_279_82_40
private def ivs_g6_3_5 : List AQInterval := [⟨8, 245, 6, 647549, 1319060, 32236643308, 30782072539, 0⟩, ⟨8, 247, 5, 1319061, 1875463, 30706353297, 29540176255, 0⟩, ⟨8, 197, 0, 1875464, 3930000, 489667379952, 489621733698, 0⟩]
private def mask_g6_3_5 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (421357, 67157959, 22440735, 12771406479)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_5 : checkProfileCanon false 5 6 3 ivs_g6_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_5) (mask := mask_g6_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_5_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_6_8 : statsWU 278 82 40 = (419594, 66666082, 22344672, 12634172796) := groupStats_278_82_40
private def ivs_g6_3_6 : List AQInterval := [⟨8, 250, 6, 778620, 1457447, 9510669274, 8330054528, 0⟩, ⟨8, 252, 5, 1457448, 2027809, 25958191707, 24585564895, 0⟩, ⟨8, 198, 0, 2027810, 3930000, 495593165299, 495516550794, 0⟩]
private def mask_g6_3_6 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (419594, 66666082, 22344672, 12634172796)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_6 : checkProfileCanon false 6 6 3 ivs_g6_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_6) (mask := mask_g6_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_6_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_7_8 : statsWU 277 82 40 = (417831, 66175968, 22248609, 12497921104) := groupStats_277_82_40
private def ivs_g6_3_7 : List AQInterval := [⟨8, 253, 6, 909691, 1482167, 0, 0, 0⟩, ⟨8, 252, 5, 1482168, 2039771, 8541521451, 7557801299, 0⟩, ⟨8, 241, 3, 2039772, 3107336, 166355742214, 165727038038, 0⟩, ⟨8, 174, 0, 3107337, 3930000, 0, 0, 0⟩]
private def mask_g6_3_7 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (417831, 66175968, 22248609, 12497921104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_7 : checkProfileCanon false 7 6 3 ivs_g6_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_7) (mask := mask_g6_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_7_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_8_8 : statsWU 276 82 40 = (416068, 65687617, 22152546, 12362647877) := groupStats_276_82_40
private def ivs_g6_3_8 : List AQInterval := [⟨8, 250, 6, 1040762, 1396483, 0, 0, 0⟩, ⟨8, 250, 5, 1396484, 1921451, 30141628128, 28888343416, 0⟩, ⟨8, 251, 4, 1921452, 2557283, 81161082740, 79983313568, 0⟩, ⟨8, 190, 0, 2557284, 3930000, 0, 0, 0⟩]
private def mask_g6_3_8 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (416068, 65687617, 22152546, 12362647877)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_8 : checkProfileCanon false 8 6 3 ivs_g6_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_8) (mask := mask_g6_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_8_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_9_8 : statsWU 275 82 40 = (414305, 65201029, 22056483, 12228349589) := groupStats_275_82_40
private def ivs_g6_3_9 : List AQInterval := [⟨8, 246, 5, 1171833, 1631554, 80694254604, 77672685887, 0⟩, ⟨8, 258, 5, 1631555, 2187666, 10810516001, 9787905487, 0⟩, ⟨8, 258, 4, 2187667, 2927565, 35701625632, 34776419542, 0⟩, ⟨8, 182, 0, 2927566, 3930000, 0, 0, 0⟩]
private def mask_g6_3_9 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (414305, 65201029, 22056483, 12228349589)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_9 : checkProfileCanon false 9 6 3 ivs_g6_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_9) (mask := mask_g6_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_9_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_10_8 : statsWU 274 82 40 = (412542, 64716204, 21960420, 12095022714) := groupStats_274_82_40
private def ivs_g6_3_10 : List AQInterval := [⟨8, 253, 5, 1302904, 1898352, 55009638330, 53142865425, 0⟩, ⟨8, 265, 5, 1898353, 2387026, 0, 0, 0⟩, ⟨8, 245, 3, 2387027, 3221669, 144004058491, 143287215558, 0⟩, ⟨8, 179, 0, 3221670, 3930000, 0, 0, 0⟩]
private def mask_g6_3_10 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (412542, 64716204, 21960420, 12095022714)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_10 : checkProfileCanon false 10 6 3 ivs_g6_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_10) (mask := mask_g6_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_10_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_11_8 : statsWU 273 82 40 = (410779, 64233142, 21864357, 11962663726) := groupStats_273_82_40
private def ivs_g6_3_11 : List AQInterval := [⟨8, 258, 5, 1433975, 2084826, 31867786049, 30547431747, 0⟩, ⟨8, 254, 4, 2084827, 2675975, 56653146837, 55512378163, 0⟩, ⟨8, 232, 2, 2675976, 3930000, 256993053629, 256439498647, 0⟩]
private def mask_g6_3_11 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (410779, 64233142, 21864357, 11962663726)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_11 : checkProfileCanon false 11 6 3 ivs_g6_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_11) (mask := mask_g6_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_11_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_12_8 : statsWU 272 82 40 = (409016, 63751843, 21768294, 11831269099) := groupStats_272_82_40
private def ivs_g6_3_12 : List AQInterval := [⟨8, 263, 5, 1565046, 2240228, 14871940394, 13873996993, 0⟩, ⟨8, 259, 4, 2240229, 2899427, 44752075035, 43678501559, 0⟩, ⟨8, 231, 2, 2899428, 3930000, 216248000371, 215848684946, 0⟩]
private def mask_g6_3_12 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (409016, 63751843, 21768294, 11831269099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_12 : checkProfileCanon false 12 6 3 ivs_g6_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_12) (mask := mask_g6_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_12_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_13_8 : statsWU 271 82 40 = (407253, 63272307, 21672231, 11700835307) := groupStats_271_82_40
private def ivs_g6_3_13 : List AQInterval := [⟨8, 268, 5, 1696117, 2363303, 2139312672, 819532213, 0⟩, ⟨8, 262, 4, 2363304, 3044325, 25872903289, 24951215466, 0⟩, ⟨8, 232, 2, 3044326, 3930000, 217754819501, 217253256242, 0⟩]
private def mask_g6_3_13 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (407253, 63272307, 21672231, 11700835307)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_13 : checkProfileCanon false 13 6 3 ivs_g6_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_13) (mask := mask_g6_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_13_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_14_8 : statsWU 270 82 40 = (405490, 62794534, 21576168, 11571358824) := groupStats_270_82_40
private def ivs_g6_3_14 : List AQInterval := [⟨8, 268, 5, 1827188, 2299093, 0, 0, 0⟩, ⟨8, 260, 4, 2299094, 2908374, 40533655904, 39320888343, 0⟩, ⟨8, 255, 3, 2908375, 3760147, 108613837038, 107282411626, 0⟩, ⟨8, 184, 0, 3760148, 3930000, 0, 0, 0⟩]
private def mask_g6_3_14 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (405490, 62794534, 21576168, 11571358824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_14 : checkProfileCanon false 14 6 3 ivs_g6_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_14) (mask := mask_g6_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_14_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_15_8 : statsWU 269 82 40 = (403727, 62318524, 21480105, 11442836124) := groupStats_269_82_40
private def ivs_g6_3_15 : List AQInterval := [⟨8, 267, 5, 1958259, 2174780, 0, 0, 0⟩, ⟨8, 255, 4, 2174781, 2607559, 63631862235, 62271496399, 0⟩, ⟨8, 269, 4, 2607560, 3315688, 11961450260, 11156505436, 0⟩, ⟨8, 236, 2, 3315689, 3930000, 203320162999, 202844565225, 0⟩]
private def mask_g6_3_15 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (403727, 62318524, 21480105, 11442836124)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_15 : checkProfileCanon false 15 6 3 ivs_g6_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_15) (mask := mask_g6_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_15_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_16_13 : statsWU 284 87 40 = (475272, 77499184, 26754140, 15025756424) := groupStats_284_87_40
private def ivs_g6_3_16 : List AQInterval := [⟨13, 288, 5, 2089330, 2604922, 0, 0, 0⟩, ⟨13, 279, 4, 2604923, 3235311, 94011706935, 92874866215, 0⟩, ⟨13, 269, 3, 3235312, 3930000, 181849478510, 181106388272, 0⟩]
private def mask_g6_3_16 (i : Nat) : Bool := (i == 13)
private def pSt_g6_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (475272, 77499184, 26754140, 15025756424)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_16 : checkProfileCanon false 16 6 3 ivs_g6_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_16) (mask := mask_g6_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_13.symm)
    (by intro i hi; unfold mask_g6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_16_13.symm)
    (by decide +kernel)

private theorem hst_g6_3_17_13 : statsWU 283 87 40 = (473304, 76940272, 26640652, 14867025416) := groupStats_283_87_40
private def ivs_g6_3_17 : List AQInterval := [⟨13, 285, 5, 2220401, 2501580, 0, 0, 0⟩, ⟨13, 275, 4, 2501581, 3004210, 128463369037, 126973613170, 0⟩, ⟨13, 290, 4, 3004211, 3739340, 4971162499, 4015022687, 0⟩, ⟨13, 250, 2, 3739341, 3930000, 469441544035, 468882136583, 0⟩]
private def mask_g6_3_17 (i : Nat) : Bool := (i == 13)
private def pSt_g6_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (473304, 76940272, 26640652, 14867025416)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_17 : checkProfileCanon false 17 6 3 ivs_g6_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_17) (mask := mask_g6_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_13.symm)
    (by intro i hi; unfold mask_g6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_17_13.symm)
    (by decide +kernel)

private theorem hst_g6_3_18_8 : statsWU 266 82 40 = (398438, 60901072, 21191916, 11062955462) := groupStats_266_82_40
private def ivs_g6_3_18 : List AQInterval := [⟨8, 264, 4, 2351472, 2936059, 51448054648, 50063756727, 0⟩, ⟨8, 277, 4, 2936060, 3574036, 0, 0, 0⟩, ⟨8, 258, 3, 3574037, 3930000, 0, 0, 0⟩]
private def mask_g6_3_18 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (398438, 60901072, 21191916, 11062955462)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_18 : checkProfileCanon false 18 6 3 ivs_g6_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_18) (mask := mask_g6_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_18_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_19_8 : statsWU 265 82 40 = (396675, 60432114, 21095853, 10938212634) := groupStats_265_82_40
private def ivs_g6_3_19 : List AQInterval := [⟨8, 269, 4, 2482543, 3155754, 34478047718, 33443209364, 0⟩, ⟨8, 257, 3, 3155755, 3777453, 89874820397, 88785985871, 0⟩, ⟨8, 258, 3, 3777454, 3930000, 0, 0, 0⟩]
private def mask_g6_3_19 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (396675, 60432114, 21095853, 10938212634)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_19 : checkProfileCanon false 19 6 3 ivs_g6_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_19) (mask := mask_g6_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_19_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_20_8 : statsWU 264 82 40 = (394912, 59964919, 20999790, 10814405959) := groupStats_264_82_40
private def ivs_g6_3_20 : List AQInterval := [⟨8, 274, 4, 2613614, 3339902, 23676741161, 22221007098, 0⟩, ⟨8, 258, 3, 3339903, 3930000, 36296629383, 35591638110, 0⟩]
private def mask_g6_3_20 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (394912, 59964919, 20999790, 10814405959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_20 : checkProfileCanon false 20 6 3 ivs_g6_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_20) (mask := mask_g6_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_20_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_21_8 : statsWU 263 82 40 = (393149, 59499487, 20903727, 10691531911) := groupStats_263_82_40
private def ivs_g6_3_21 : List AQInterval := [⟨8, 277, 4, 2744685, 3490327, 3090990046, 2210625576, 0⟩, ⟨8, 259, 3, 3490328, 3930000, 12061230296, 11520098338, 0⟩]
private def mask_g6_3_21 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (393149, 59499487, 20903727, 10691531911)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_21 : checkProfileCanon false 21 6 3 ivs_g6_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_21) (mask := mask_g6_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_21_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_22_8 : statsWU 262 82 40 = (391386, 59035818, 20807664, 10569586964) := groupStats_262_82_40
private def ivs_g6_3_22 : List AQInterval := [⟨8, 281, 4, 2875756, 3574250, 0, 0, 0⟩, ⟨8, 259, 3, 3574251, 3930000, 6267929989, 5825322323, 0⟩]
private def mask_g6_3_22 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391386, 59035818, 20807664, 10569586964)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_22 : checkProfileCanon false 22 6 3 ivs_g6_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_22) (mask := mask_g6_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_22_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_23_8 : statsWU 261 82 40 = (389623, 58573912, 20711601, 10448567592) := groupStats_261_82_40
private def ivs_g6_3_23 : List AQInterval := [⟨8, 282, 4, 3006827, 3526095, 0, 0, 0⟩, ⟨8, 260, 3, 3526096, 3930000, 20881250022, 20255575843, 0⟩]
private def mask_g6_3_23 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389623, 58573912, 20711601, 10448567592)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_23 : checkProfileCanon false 23 6 3 ivs_g6_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_23) (mask := mask_g6_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_23_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_24_8 : statsWU 260 82 40 = (387860, 58113769, 20615538, 10328470269) := groupStats_260_82_40
private def ivs_g6_3_24 : List AQInterval := [⟨8, 279, 4, 3137898, 3391417, 0, 0, 0⟩, ⟨8, 258, 3, 3391418, 3640603, 87164585757, 76692591657, 0⟩, ⟨8, 260, 3, 3640604, 3930000, 9711085865, 9175869993, 0⟩]
private def mask_g6_3_24 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (387860, 58113769, 20615538, 10328470269)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_24 : checkProfileCanon false 24 6 3 ivs_g6_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_24) (mask := mask_g6_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_24_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_25_0 : statsWU 155 52 22 = (92690, 8344239, 3077998, 887430459) := groupStats_155_52_22
private def ivs_g6_3_25 : List AQInterval := [⟨0, 169, 2, 3268969, 3812798, 19219350514, 19066249937, 0⟩, ⟨0, 169, 2, 3812799, 3930000, 0, 0, 0⟩]
private def mask_g6_3_25 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (92690, 8344239, 3077998, 887430459)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_25 : checkProfileCanon false 25 6 3 ivs_g6_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_25) (mask := mask_g6_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_25_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_26_0 : statsWU 154 52 22 = (91977, 8233724, 3053641, 870300634) := groupStats_154_52_22
private def ivs_g6_3_26 : List AQInterval := [⟨0, 169, 2, 3400040, 3930000, 339100445, 234280445, 0⟩]
private def mask_g6_3_26 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (91977, 8233724, 3053641, 870300634)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_26 : checkProfileCanon false 26 6 3 ivs_g6_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_26) (mask := mask_g6_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_26_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_27_0 : statsWU 153 52 22 = (91264, 8123922, 3029284, 853391126) := groupStats_153_52_22
private def ivs_g6_3_27 : List AQInterval := [⟨0, 170, 2, 3531111, 3930000, 0, 0, 0⟩]
private def mask_g6_3_27 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (91264, 8123922, 3029284, 853391126)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_27 : checkProfileCanon false 27 6 3 ivs_g6_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_27) (mask := mask_g6_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_27_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_28_8 : statsWU 256 82 40 = (380808, 56290827, 20231286, 9857230947) := groupStats_256_82_40
private def ivs_g6_3_28 : List AQInterval := [⟨8, 263, 3, 3662182, 3930000, 57859834181, 56344161056, 0⟩]
private def mask_g6_3_28 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (380808, 56290827, 20231286, 9857230947)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_28 : checkProfileCanon false 28 6 3 ivs_g6_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_28) (mask := mask_g6_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_28_8.symm)
    (by decide +kernel)

theorem groupLo_6_3_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 6 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_g6_3_3, hpr_g6_3_3⟩
  | 4 => exact ⟨ivs_g6_3_4, hpr_g6_3_4⟩
  | 5 => exact ⟨ivs_g6_3_5, hpr_g6_3_5⟩
  | 6 => exact ⟨ivs_g6_3_6, hpr_g6_3_6⟩
  | 7 => exact ⟨ivs_g6_3_7, hpr_g6_3_7⟩
  | 8 => exact ⟨ivs_g6_3_8, hpr_g6_3_8⟩
  | 9 => exact ⟨ivs_g6_3_9, hpr_g6_3_9⟩
  | 10 => exact ⟨ivs_g6_3_10, hpr_g6_3_10⟩
  | 11 => exact ⟨ivs_g6_3_11, hpr_g6_3_11⟩
  | 12 => exact ⟨ivs_g6_3_12, hpr_g6_3_12⟩
  | 13 => exact ⟨ivs_g6_3_13, hpr_g6_3_13⟩
  | 14 => exact ⟨ivs_g6_3_14, hpr_g6_3_14⟩
  | 15 => exact ⟨ivs_g6_3_15, hpr_g6_3_15⟩
  | 16 => exact ⟨ivs_g6_3_16, hpr_g6_3_16⟩
  | 17 => exact ⟨ivs_g6_3_17, hpr_g6_3_17⟩
  | 18 => exact ⟨ivs_g6_3_18, hpr_g6_3_18⟩
  | 19 => exact ⟨ivs_g6_3_19, hpr_g6_3_19⟩
  | 20 => exact ⟨ivs_g6_3_20, hpr_g6_3_20⟩
  | 21 => exact ⟨ivs_g6_3_21, hpr_g6_3_21⟩
  | 22 => exact ⟨ivs_g6_3_22, hpr_g6_3_22⟩
  | 23 => exact ⟨ivs_g6_3_23, hpr_g6_3_23⟩
  | 24 => exact ⟨ivs_g6_3_24, hpr_g6_3_24⟩
  | 25 => exact ⟨ivs_g6_3_25, hpr_g6_3_25⟩
  | 26 => exact ⟨ivs_g6_3_26, hpr_g6_3_26⟩
  | 27 => exact ⟨ivs_g6_3_27, hpr_g6_3_27⟩
  | 28 => exact ⟨ivs_g6_3_28, hpr_g6_3_28⟩
  | _ + 29 => omega

end Koala7000.Anchor25QCert
