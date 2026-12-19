import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup7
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

private abbrev pB_g9_3_2 := baseRank_62_28
private abbrev pT_g9_3_2 := tailRank_62_28
private theorem hpT_g9_3_2 : buildWUTables 62 28 = (pB_g9_3_2, pT_g9_3_2) := rank_eq_62_28
private abbrev pB_g9_3_8 := baseRank_79_40
private abbrev pT_g9_3_8 := tailRank_79_40
private theorem hpT_g9_3_8 : buildWUTables 79 40 = (pB_g9_3_8, pT_g9_3_8) := rank_eq_79_40
private abbrev pB_g9_3_13 := baseRank_84_40
private abbrev pT_g9_3_13 := tailRank_84_40
private theorem hpT_g9_3_13 : buildWUTables 84 40 = (pB_g9_3_13, pT_g9_3_13) := rank_eq_84_40
private def pTbl_g9_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (pB_g9_3_2, pT_g9_3_2)
  | 8 => (pB_g9_3_8, pT_g9_3_8)
  | 13 => (pB_g9_3_13, pT_g9_3_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_3_6_8 : statsWU 278 79 40 = (392780, 62129760, 20172820, 11758656500) := groupStats_278_79_40
private def ivs_g9_3_6 : List AQInterval := [⟨8, 243, 4, 770817, 1897440, 6790456018, 6006850156, 0⟩, ⟨8, 242, 3, 1897441, 2913341, 52709756166, 51875649551, 0⟩, ⟨8, 183, 0, 2913342, 3930000, 0, 0, 0⟩]
private def mask_g9_3_6 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (392780, 62129760, 20172820, 11758656500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_6 : checkProfileCanon false 6 9 3 ivs_g9_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_6) (mask := mask_g9_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_6_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_7_8 : statsWU 277 79 40 = (391140, 61673840, 20086720, 11631910740) := groupStats_277_79_40
private def ivs_g9_3_7 : List AQInterval := [⟨8, 247, 4, 901888, 1977200, 638281033, 0, 0⟩, ⟨8, 243, 3, 1977201, 2985249, 40369897306, 39496500042, 0⟩, ⟨8, 187, 0, 2985250, 3930000, 0, 0, 0⟩]
private def mask_g9_3_7 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391140, 61673840, 20086720, 11631910740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_7 : checkProfileCanon false 7 9 3 ivs_g9_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_7) (mask := mask_g9_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_7_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_8_8 : statsWU 276 79 40 = (389500, 61219560, 20000620, 11506075180) := groupStats_276_79_40
private def ivs_g9_3_8 : List AQInterval := [⟨8, 247, 4, 1032959, 1930151, 0, 0, 0⟩, ⟨8, 242, 3, 1930152, 2873693, 52108379883, 51270199873, 0⟩, ⟨8, 197, 0, 2873694, 3930000, 434684536097, 434626851605, 0⟩]
private def mask_g9_3_8 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_8 : checkProfileCanon false 8 9 3 ivs_g9_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_8) (mask := mask_g9_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_8_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_9_8 : statsWU 275 79 40 = (387860, 60766920, 19914520, 11381146540) := groupStats_275_79_40
private def ivs_g9_3_9 : List AQInterval := [⟨8, 246, 4, 1164030, 1865991, 0, 0, 0⟩, ⟨8, 240, 3, 1865992, 2704937, 61682102766, 60630703119, 0⟩, ⟨8, 232, 2, 2704938, 3930000, 123272374830, 122874809667, 0⟩]
private def mask_g9_3_9 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_9 : checkProfileCanon false 9 9 3 ivs_g9_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_9) (mask := mask_g9_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_9_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_10_8 : statsWU 274 79 40 = (386220, 60315920, 19828420, 11257121540) := groupStats_274_79_40
private def ivs_g9_3_10 : List AQInterval := [⟨8, 244, 4, 1295101, 1794397, 0, 0, 0⟩, ⟨8, 237, 3, 1794398, 2469807, 70233705820, 68901101378, 0⟩, ⟨8, 253, 3, 2469808, 3571650, 1331870272, 732402811, 0⟩, ⟨8, 185, 0, 3571651, 3930000, 0, 0, 0⟩]
private def mask_g9_3_10 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (386220, 60315920, 19828420, 11257121540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_10 : checkProfileCanon false 10 9 3 ivs_g9_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_10) (mask := mask_g9_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_10_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_11_13 : statsWU 289 84 40 = (457560, 75441435, 24952190, 14854158345) := groupStats_289_84_40
private def ivs_g9_3_11 : List AQInterval := [⟨13, 270, 4, 1426172, 2442703, 0, 0, 0⟩, ⟨13, 262, 3, 2442704, 3399158, 103557243564, 102593459831, 0⟩, ⟨13, 209, 0, 3399159, 3930000, 1036039089024, 1035951490160, 0⟩]
private def mask_g9_3_11 (i : Nat) : Bool := (i == 13)
private def pSt_g9_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (457560, 75441435, 24952190, 14854158345)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_11 : checkProfileCanon false 11 9 3 ivs_g9_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_11) (mask := mask_g9_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_13.symm)
    (by intro i hi; unfold mask_g9_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_11_13.symm)
    (by decide +kernel)

private theorem hst_g9_3_12_13 : statsWU 288 84 40 = (455715, 74908230, 24849280, 14700062100) := groupStats_288_84_40
private def ivs_g9_3_12 : List AQInterval := [⟨13, 269, 4, 1557243, 2388840, 0, 0, 0⟩, ⟨13, 261, 3, 2388841, 3268414, 141585516304, 140451308842, 0⟩, ⟨13, 246, 2, 3268415, 3930000, 306508074150, 306061634110, 0⟩]
private def mask_g9_3_12 (i : Nat) : Bool := (i == 13)
private def pSt_g9_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (455715, 74908230, 24849280, 14700062100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_12 : checkProfileCanon false 12 9 3 ivs_g9_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_12) (mask := mask_g9_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_13.symm)
    (by intro i hi; unfold mask_g9_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_12_13.symm)
    (by decide +kernel)

private theorem hst_g9_3_13_13 : statsWU 287 84 40 = (453870, 74376870, 24746370, 14547030420) := groupStats_287_84_40
private def ivs_g9_3_13 : List AQInterval := [⟨13, 268, 4, 1688314, 2329418, 0, 0, 0⟩, ⟨13, 259, 3, 2329419, 3095334, 163956288463, 162384182039, 0⟩, ⟨13, 271, 3, 3095335, 3930000, 0, 0, 0⟩]
private def mask_g9_3_13 (i : Nat) : Bool := (i == 13)
private def pSt_g9_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (453870, 74376870, 24746370, 14547030420)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_13 : checkProfileCanon false 13 9 3 ivs_g9_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_13) (mask := mask_g9_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_13.symm)
    (by intro i hi; unfold mask_g9_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_13_13.symm)
    (by decide +kernel)

private theorem hst_g9_3_14_13 : statsWU 286 84 40 = (452025, 73847355, 24643460, 14395059615) := groupStats_286_84_40
private def ivs_g9_3_14 : List AQInterval := [⟨13, 266, 4, 1819385, 2259510, 0, 0, 0⟩, ⟨13, 255, 3, 2259511, 2816261, 166405801746, 165112461643, 0⟩, ⟨13, 270, 3, 2816262, 3847802, 47669960352, 46870668883, 0⟩, ⟨13, 212, 0, 3847803, 3930000, 1087893536367, 1087771604048, 0⟩]
private def mask_g9_3_14 (i : Nat) : Bool := (i == 13)
private def pSt_g9_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (452025, 73847355, 24643460, 14395059615)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_14 : checkProfileCanon false 14 9 3 ivs_g9_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_14) (mask := mask_g9_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_13.symm)
    (by intro i hi; unfold mask_g9_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_14_13.symm)
    (by decide +kernel)

private theorem hst_g9_3_15_8 : statsWU 269 79 40 = (378020, 58085520, 19397920, 10650436340) := groupStats_269_79_40
private def ivs_g9_3_15 : List AQInterval := [⟨8, 245, 3, 1950456, 2768805, 69654445757, 68378168938, 0⟩, ⟨8, 259, 3, 2768806, 3761985, 0, 0, 0⟩, ⟨8, 237, 2, 3761986, 3930000, 64193458647, 63850218925, 0⟩]
private def mask_g9_3_15 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (378020, 58085520, 19397920, 10650436340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_15 : checkProfileCanon false 15 9 3 ivs_g9_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_15) (mask := mask_g9_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_15_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_16_8 : statsWU 268 79 40 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_40
private def ivs_g9_3_16 : List AQInterval := [⟨8, 250, 3, 2081527, 3052911, 56953368338, 55935369226, 0⟩, ⟨8, 264, 3, 3052912, 3930000, 0, 0, 0⟩]
private def mask_g9_3_16 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_16 : checkProfileCanon false 16 9 3 ivs_g9_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_16) (mask := mask_g9_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_16_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_17_8 : statsWU 267 79 40 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_40
private def ivs_g9_3_17 : List AQInterval := [⟨8, 254, 3, 2212598, 3266842, 45710756909, 44866973048, 0⟩, ⟨8, 265, 3, 3266843, 3930000, 0, 0, 0⟩]
private def mask_g9_3_17 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_17 : checkProfileCanon false 17 9 3 ivs_g9_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_17) (mask := mask_g9_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_17_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_18_8 : statsWU 266 79 40 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_40
private def ivs_g9_3_18 : List AQInterval := [⟨8, 257, 3, 2343669, 3440224, 32752769848, 31952621998, 0⟩, ⟨8, 265, 3, 3440225, 3930000, 0, 0, 0⟩]
private def mask_g9_3_18 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_18 : checkProfileCanon false 18 9 3 ivs_g9_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_18) (mask := mask_g9_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_18_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_19_8 : statsWU 265 79 40 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_40
private def ivs_g9_3_19 : List AQInterval := [⟨8, 260, 3, 2474740, 3596929, 21553067824, 20864962169, 0⟩, ⟨8, 266, 3, 3596930, 3930000, 0, 0, 0⟩]
private def mask_g9_3_19 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_19 : checkProfileCanon false 19 9 3 ivs_g9_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_19) (mask := mask_g9_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_19_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_20_8 : statsWU 264 79 40 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_40
private def ivs_g9_3_20 : List AQInterval := [⟨8, 262, 3, 2605811, 3735288, 6536083057, 5936593567, 0⟩, ⟨8, 243, 2, 3735289, 3930000, 112624163929, 106203809194, 0⟩]
private def mask_g9_3_20 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_20 : checkProfileCanon false 20 9 3 ivs_g9_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_20) (mask := mask_g9_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_20_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_21_8 : statsWU 263 79 40 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_40
private def ivs_g9_3_21 : List AQInterval := [⟨8, 265, 3, 2736882, 3845746, 0, 0, 0⟩, ⟨8, 242, 2, 3845747, 3930000, 99168346441, 97350514087, 0⟩]
private def mask_g9_3_21 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_21 : checkProfileCanon false 21 9 3 ivs_g9_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_21) (mask := mask_g9_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_21_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_22_8 : statsWU 262 79 40 = (366540, 55031840, 18795220, 9838111540) := groupStats_262_79_40
private def ivs_g9_3_22 : List AQInterval := [⟨8, 269, 3, 2867953, 3901434, 0, 0, 0⟩, ⟨8, 243, 2, 3901435, 3930000, 88475973725, 87555083719, 0⟩]
private def mask_g9_3_22 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (366540, 55031840, 18795220, 9838111540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_22 : checkProfileCanon false 22 9 3 ivs_g9_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_22) (mask := mask_g9_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_22_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_23_13 : statsWU 277 84 40 = (435420, 69164745, 23717270, 13074452895) := groupStats_277_84_40
private def ivs_g9_3_23 : List AQInterval := [⟨13, 274, 3, 2999024, 3930000, 0, 0, 0⟩]
private def mask_g9_3_23 (i : Nat) : Bool := (i == 13)
private def pSt_g9_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (435420, 69164745, 23717270, 13074452895)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_23 : checkProfileCanon false 23 9 3 ivs_g9_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_23) (mask := mask_g9_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_13.symm)
    (by intro i hi; unfold mask_g9_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_23_13.symm)
    (by decide +kernel)

private theorem hst_g9_3_24_13 : statsWU 276 84 40 = (433575, 68653680, 23614360, 12932887890) := groupStats_276_84_40
private def ivs_g9_3_24 : List AQInterval := [⟨13, 275, 3, 3130095, 3930000, 0, 0, 0⟩]
private def mask_g9_3_24 (i : Nat) : Bool := (i == 13)
private def pSt_g9_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (433575, 68653680, 23614360, 12932887890)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_24 : checkProfileCanon false 24 9 3 ivs_g9_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_24) (mask := mask_g9_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_13.symm)
    (by intro i hi; unfold mask_g9_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_24_13.symm)
    (by decide +kernel)

private theorem hst_g9_3_25_2 : statsWU 185 62 28 = (157325, 16903810, 6275745, 2144678760) := groupStats_185_62_28
private def ivs_g9_3_25 : List AQInterval := [⟨2, 192, 2, 3261166, 3930000, 16569539263, 16317317761, 0⟩]
private def mask_g9_3_25 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (157325, 16903810, 6275745, 2144678760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_25 : checkProfileCanon false 25 9 3 ivs_g9_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_25) (mask := mask_g9_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_25_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_26_2 : statsWU 184 62 28 = (156310, 16716035, 6234130, 2109940385) := groupStats_184_62_28
private def ivs_g9_3_26 : List AQInterval := [⟨2, 192, 2, 3392237, 3930000, 0, 0, 0⟩]
private def mask_g9_3_26 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (156310, 16716035, 6234130, 2109940385)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_26 : checkProfileCanon false 26 9 3 ivs_g9_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_26) (mask := mask_g9_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_26_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_27_2 : statsWU 183 62 28 = (155295, 16529275, 6192515, 2075576545) := groupStats_183_62_28
private def ivs_g9_3_27 : List AQInterval := [⟨2, 192, 2, 3523308, 3930000, 0, 0, 0⟩]
private def mask_g9_3_27 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (155295, 16529275, 6192515, 2075576545)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_27 : checkProfileCanon false 27 9 3 ivs_g9_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_27) (mask := mask_g9_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_27_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_28_2 : statsWU 182 62 28 = (154280, 16343530, 6150900, 2041585210) := groupStats_182_62_28
private def ivs_g9_3_28 : List AQInterval := [⟨2, 193, 2, 3654379, 3930000, 0, 0, 0⟩]
private def mask_g9_3_28 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (154280, 16343530, 6150900, 2041585210)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_28 : checkProfileCanon false 28 9 3 ivs_g9_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_28) (mask := mask_g9_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_28_2.symm)
    (by decide +kernel)

theorem groupLo_9_3_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 9 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g9_3_6, hpr_g9_3_6⟩
  | 7 => exact ⟨ivs_g9_3_7, hpr_g9_3_7⟩
  | 8 => exact ⟨ivs_g9_3_8, hpr_g9_3_8⟩
  | 9 => exact ⟨ivs_g9_3_9, hpr_g9_3_9⟩
  | 10 => exact ⟨ivs_g9_3_10, hpr_g9_3_10⟩
  | 11 => exact ⟨ivs_g9_3_11, hpr_g9_3_11⟩
  | 12 => exact ⟨ivs_g9_3_12, hpr_g9_3_12⟩
  | 13 => exact ⟨ivs_g9_3_13, hpr_g9_3_13⟩
  | 14 => exact ⟨ivs_g9_3_14, hpr_g9_3_14⟩
  | 15 => exact ⟨ivs_g9_3_15, hpr_g9_3_15⟩
  | 16 => exact ⟨ivs_g9_3_16, hpr_g9_3_16⟩
  | 17 => exact ⟨ivs_g9_3_17, hpr_g9_3_17⟩
  | 18 => exact ⟨ivs_g9_3_18, hpr_g9_3_18⟩
  | 19 => exact ⟨ivs_g9_3_19, hpr_g9_3_19⟩
  | 20 => exact ⟨ivs_g9_3_20, hpr_g9_3_20⟩
  | 21 => exact ⟨ivs_g9_3_21, hpr_g9_3_21⟩
  | 22 => exact ⟨ivs_g9_3_22, hpr_g9_3_22⟩
  | 23 => exact ⟨ivs_g9_3_23, hpr_g9_3_23⟩
  | 24 => exact ⟨ivs_g9_3_24, hpr_g9_3_24⟩
  | 25 => exact ⟨ivs_g9_3_25, hpr_g9_3_25⟩
  | 26 => exact ⟨ivs_g9_3_26, hpr_g9_3_26⟩
  | 27 => exact ⟨ivs_g9_3_27, hpr_g9_3_27⟩
  | 28 => exact ⟨ivs_g9_3_28, hpr_g9_3_28⟩
  | _ + 29 => omega

end Koala7000.Anchor25QCert
