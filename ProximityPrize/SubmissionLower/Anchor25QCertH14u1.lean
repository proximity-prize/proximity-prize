import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup35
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

private abbrev pB_g14_1_5 := baseRank_74_42
private abbrev pT_g14_1_5 := tailRank_74_42
private theorem hpT_g14_1_5 : buildWUTables 74 42 = (pB_g14_1_5, pT_g14_1_5) := rank_eq_74_42
private abbrev pB_g14_1_14 := baseRank_65_35
private abbrev pT_g14_1_14 := tailRank_65_35
private theorem hpT_g14_1_14 : buildWUTables 65 35 = (pB_g14_1_14, pT_g14_1_14) := rank_eq_65_35
private abbrev pB_g14_1_36 := baseRank_86_46
private abbrev pT_g14_1_36 := tailRank_86_46
private theorem hpT_g14_1_36 : buildWUTables 86 46 = (pB_g14_1_36, pT_g14_1_36) := rank_eq_86_46
private abbrev pB_g14_1_42 := baseRank_89_46
private abbrev pT_g14_1_42 := tailRank_89_46
private theorem hpT_g14_1_42 : buildWUTables 89 46 = (pB_g14_1_42, pT_g14_1_42) := rank_eq_89_46
private abbrev pB_g14_1_49 := baseRank_104_53
private abbrev pT_g14_1_49 := tailRank_104_53
private theorem hpT_g14_1_49 : buildWUTables 104 53 = (pB_g14_1_49, pT_g14_1_49) := rank_eq_104_53
private abbrev pB_g14_1_51 := baseRank_79_42
private abbrev pT_g14_1_51 := tailRank_79_42
private theorem hpT_g14_1_51 : buildWUTables 79 42 = (pB_g14_1_51, pT_g14_1_51) := rank_eq_79_42
private abbrev pB_g14_1_55 := baseRank_57_30
private abbrev pT_g14_1_55 := tailRank_57_30
private theorem hpT_g14_1_55 : buildWUTables 57 30 = (pB_g14_1_55, pT_g14_1_55) := rank_eq_57_30
private abbrev pB_g14_1_61 := baseRank_108_54
private abbrev pT_g14_1_61 := tailRank_108_54
private theorem hpT_g14_1_61 : buildWUTables 108 54 = (pB_g14_1_61, pT_g14_1_61) := rank_eq_108_54
private def pTbl_g14_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g14_1_5, pT_g14_1_5)
  | 14 => (pB_g14_1_14, pT_g14_1_14)
  | 36 => (pB_g14_1_36, pT_g14_1_36)
  | 42 => (pB_g14_1_42, pT_g14_1_42)
  | 49 => (pB_g14_1_49, pT_g14_1_49)
  | 51 => (pB_g14_1_51, pT_g14_1_51)
  | 55 => (pB_g14_1_55, pT_g14_1_55)
  | 61 => (pB_g14_1_61, pT_g14_1_61)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g14_1_13_14 : statsWU 261 65 35 = (257499, 37683118, 10905653, 6668864686) := groupStats_261_65_35
private def ivs_g14_1_13 : List AQInterval := [⟨14, 234, 2, 1666190, 5008037, 1114862066, 751994943, 0⟩, ⟨14, 205, 1, 5008038, 6950000, 0, 0, 0⟩]
private def mask_g14_1_13 (i : Nat) : Bool := (i == 14)
private def pSt_g14_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (257499, 37683118, 10905653, 6668864686)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_13 : checkProfileCanon true 13 14 1 ivs_g14_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_13) (mask := mask_g14_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_14.symm)
    (by intro i hi; unfold mask_g14_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_13_14.symm)
    (by decide +kernel)

private theorem hst_g14_1_14_14 : statsWU 260 65 35 = (256377, 37390276, 10857220, 6592432924) := groupStats_260_65_35
private def ivs_g14_1_14 : List AQInterval := [⟨14, 236, 2, 1797261, 4917221, 159154315, 0, 0⟩, ⟨14, 205, 1, 4917222, 6950000, 0, 0, 0⟩]
private def mask_g14_1_14 (i : Nat) : Bool := (i == 14)
private def pSt_g14_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (256377, 37390276, 10857220, 6592432924)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_14 : checkProfileCanon true 14 14 1 ivs_g14_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_14) (mask := mask_g14_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_14.symm)
    (by intro i hi; unfold mask_g14_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_14_14.symm)
    (by decide +kernel)

private theorem hst_g14_1_15_14 : statsWU 259 65 35 = (255255, 37098556, 10808787, 6516585724) := groupStats_259_65_35
private def ivs_g14_1_15 : List AQInterval := [⟨14, 234, 2, 1928332, 4668563, 0, 0, 0⟩, ⟨14, 204, 1, 4668564, 6950000, 0, 0, 0⟩]
private def mask_g14_1_15 (i : Nat) : Bool := (i == 14)
private def pSt_g14_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (255255, 37098556, 10808787, 6516585724)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_15 : checkProfileCanon true 15 14 1 ivs_g14_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_15) (mask := mask_g14_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_14.symm)
    (by intro i hi; unfold mask_g14_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_15_14.symm)
    (by decide +kernel)

private theorem hst_g14_1_16_14 : statsWU 258 65 35 = (254133, 36807958, 10760354, 6441320842) := groupStats_258_65_35
private def ivs_g14_1_16 : List AQInterval := [⟨14, 230, 2, 2059403, 4300680, 0, 0, 0⟩, ⟨14, 202, 1, 4300681, 6950000, 0, 0, 0⟩]
private def mask_g14_1_16 (i : Nat) : Bool := (i == 14)
private def pSt_g14_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (254133, 36807958, 10760354, 6441320842)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_16 : checkProfileCanon true 16 14 1 ivs_g14_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_16) (mask := mask_g14_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_14.symm)
    (by intro i hi; unfold mask_g14_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_16_14.symm)
    (by decide +kernel)

private theorem hst_g14_1_17_5 : statsWU 267 74 42 = (333564, 50528087, 16054411, 9177234783) := groupStats_267_74_42
private def ivs_g14_1_17 : List AQInterval := [⟨5, 241, 2, 2190474, 4607094, 28060204395, 27409216825, 0⟩, ⟨5, 211, 1, 4607095, 6950000, 90396761457, 90244778525, 0⟩]
private def mask_g14_1_17 (i : Nat) : Bool := (i == 5)
private def pSt_g14_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333564, 50528087, 16054411, 9177234783)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_17 : checkProfileCanon true 17 14 1 ivs_g14_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_17) (mask := mask_g14_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_5.symm)
    (by intro i hi; unfold mask_g14_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_17_5.symm)
    (by decide +kernel)

private theorem hst_g14_1_18_5 : statsWU 266 74 42 = (332120, 50142539, 15983408, 9074293467) := groupStats_266_74_42
private def ivs_g14_1_18 : List AQInterval := [⟨5, 243, 2, 2321545, 4746747, 19756008039, 19170868309, 0⟩, ⟨5, 212, 1, 4746748, 6950000, 82236796627, 82082288196, 0⟩]
private def mask_g14_1_18 (i : Nat) : Bool := (i == 5)
private def pSt_g14_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332120, 50142539, 15983408, 9074293467)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_18 : checkProfileCanon true 18 14 1 ivs_g14_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_18) (mask := mask_g14_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_5.symm)
    (by intro i hi; unfold mask_g14_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_18_5.symm)
    (by decide +kernel)

private theorem hst_g14_1_19_5 : statsWU 265 74 42 = (330676, 49758435, 15912405, 8972121803) := groupStats_265_74_42
private def ivs_g14_1_19 : List AQInterval := [⟨5, 245, 2, 2452616, 4873314, 12155734218, 11626436032, 0⟩, ⟨5, 213, 1, 4873315, 6950000, 76350435980, 76192024085, 0⟩]
private def mask_g14_1_19 (i : Nat) : Bool := (i == 5)
private def pSt_g14_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (330676, 49758435, 15912405, 8972121803)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_19 : checkProfileCanon true 19 14 1 ivs_g14_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_19) (mask := mask_g14_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_5.symm)
    (by intro i hi; unfold mask_g14_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_19_5.symm)
    (by decide +kernel)

private theorem hst_g14_1_20_51 : statsWU 280 79 42 = (396060, 63046520, 20345020, 12014891740) := groupStats_280_79_42
private def ivs_g14_1_20 : List AQInterval := [⟨51, 253, 2, 2583687, 4503542, 80882490572, 79737863256, 0⟩, ⟨51, 276, 2, 4503543, 6547616, 0, 0, 0⟩, ⟨51, 233, 1, 6547617, 6950000, 0, 0, 0⟩]
private def mask_g14_1_20 (i : Nat) : Bool := (i == 51)
private def pSt_g14_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (396060, 63046520, 20345020, 12014891740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_20 : checkProfileCanon true 20 14 1 ivs_g14_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_20) (mask := mask_g14_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_51.symm)
    (by intro i hi; unfold mask_g14_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_20_51.symm)
    (by decide +kernel)

private theorem hst_g14_1_21_51 : statsWU 279 79 42 = (394420, 62587320, 20258920, 11886315740) := groupStats_279_79_42
private def ivs_g14_1_21 : List AQInterval := [⟨51, 256, 2, 2714758, 4780178, 66773393238, 65713456124, 0⟩, ⟨51, 229, 1, 4780179, 6950000, 206786636159, 206388828311, 0⟩]
private def mask_g14_1_21 (i : Nat) : Bool := (i == 51)
private def pSt_g14_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (394420, 62587320, 20258920, 11886315740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_21 : checkProfileCanon true 21 14 1 ivs_g14_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_21) (mask := mask_g14_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_51.symm)
    (by intro i hi; unfold mask_g14_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_21_51.symm)
    (by decide +kernel)

private theorem hst_g14_1_22_51 : statsWU 278 79 42 = (392780, 62129760, 20172820, 11758656500) := groupStats_278_79_42
private def ivs_g14_1_22 : List AQInterval := [⟨51, 258, 2, 2845829, 4991433, 52171080716, 51257229802, 0⟩, ⟨51, 228, 1, 4991434, 6950000, 188590080108, 188224092905, 0⟩]
private def mask_g14_1_22 (i : Nat) : Bool := (i == 51)
private def pSt_g14_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (392780, 62129760, 20172820, 11758656500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_22 : checkProfileCanon true 22 14 1 ivs_g14_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_22) (mask := mask_g14_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_51.symm)
    (by intro i hi; unfold mask_g14_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_22_51.symm)
    (by decide +kernel)

private theorem hst_g14_1_23_51 : statsWU 277 79 42 = (391140, 61673840, 20086720, 11631910740) := groupStats_277_79_42
private def ivs_g14_1_23 : List AQInterval := [⟨51, 260, 2, 2976900, 5171949, 39781466003, 38981772111, 0⟩, ⟨51, 228, 1, 5171950, 6950000, 174920199045, 174621428386, 0⟩]
private def mask_g14_1_23 (i : Nat) : Bool := (i == 51)
private def pSt_g14_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (391140, 61673840, 20086720, 11631910740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_23 : checkProfileCanon true 23 14 1 ivs_g14_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_23) (mask := mask_g14_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_51.symm)
    (by intro i hi; unfold mask_g14_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_23_51.symm)
    (by decide +kernel)

private theorem hst_g14_1_24_51 : statsWU 276 79 42 = (389500, 61219560, 20000620, 11506075180) := groupStats_276_79_42
private def ivs_g14_1_24 : List AQInterval := [⟨51, 262, 2, 3107971, 5332003, 28920345962, 28212603712, 0⟩, ⟨51, 228, 1, 5332004, 6950000, 169294968003, 168970934358, 0⟩]
private def mask_g14_1_24 (i : Nat) : Bool := (i == 51)
private def pSt_g14_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_24 : checkProfileCanon true 24 14 1 ivs_g14_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_24) (mask := mask_g14_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_51.symm)
    (by intro i hi; unfold mask_g14_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_24_51.symm)
    (by decide +kernel)

private theorem hst_g14_1_25_51 : statsWU 275 79 42 = (387860, 60766920, 19914520, 11381146540) := groupStats_275_79_42
private def ivs_g14_1_25 : List AQInterval := [⟨51, 264, 2, 3239042, 5476725, 19153861040, 18522004240, 0⟩, ⟨51, 228, 1, 5476726, 6950000, 173600020536, 173217584335, 0⟩]
private def mask_g14_1_25 (i : Nat) : Bool := (i == 51)
private def pSt_g14_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_25 : checkProfileCanon true 25 14 1 ivs_g14_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_25) (mask := mask_g14_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_51.symm)
    (by intro i hi; unfold mask_g14_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_25_51.symm)
    (by decide +kernel)

private theorem hst_g14_1_26_51 : statsWU 274 79 42 = (386220, 60315920, 19828420, 11257121540) := groupStats_274_79_42
private def ivs_g14_1_26 : List AQInterval := [⟨51, 266, 2, 3370113, 5608301, 10198718298, 9630746570, 0⟩, ⟨51, 229, 1, 5608302, 6950000, 152867779953, 152564559408, 0⟩]
private def mask_g14_1_26 (i : Nat) : Bool := (i == 51)
private def pSt_g14_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386220, 60315920, 19828420, 11257121540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_26 : checkProfileCanon true 26 14 1 ivs_g14_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_26) (mask := mask_g14_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_51.symm)
    (by intro i hi; unfold mask_g14_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_26_51.symm)
    (by decide +kernel)

private theorem hst_g14_1_27_51 : statsWU 273 79 42 = (384580, 59866560, 19742320, 11133996900) := groupStats_273_79_42
private def ivs_g14_1_27 : List AQInterval := [⟨51, 268, 2, 3501184, 5722839, 2265016763, 1626722223, 0⟩, ⟨51, 229, 1, 5722840, 6950000, 168800107586, 168323849275, 0⟩]
private def mask_g14_1_27 (i : Nat) : Bool := (i == 51)
private def pSt_g14_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (384580, 59866560, 19742320, 11133996900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_27 : checkProfileCanon true 27 14 1 ivs_g14_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_27) (mask := mask_g14_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_51.symm)
    (by intro i hi; unfold mask_g14_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_27_51.symm)
    (by decide +kernel)

private theorem hst_g14_1_28_51 : statsWU 272 79 42 = (382940, 59418840, 19656220, 11011769340) := groupStats_272_79_42
private def ivs_g14_1_28 : List AQInterval := [⟨51, 271, 2, 3632255, 5749246, 2807858533, 2246517331, 0⟩, ⟨51, 231, 1, 5749247, 6950000, 153461606317, 153117725073, 0⟩]
private def mask_g14_1_28 (i : Nat) : Bool := (i == 51)
private def pSt_g14_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (382940, 59418840, 19656220, 11011769340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_28 : checkProfileCanon true 28 14 1 ivs_g14_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_28) (mask := mask_g14_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_51.symm)
    (by intro i hi; unfold mask_g14_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_28_51.symm)
    (by decide +kernel)

private theorem hst_g14_1_29_51 : statsWU 271 79 42 = (381300, 58972760, 19570120, 10890435580) := groupStats_271_79_42
private def ivs_g14_1_29 : List AQInterval := [⟨51, 273, 2, 3763326, 5695929, 0, 0, 0⟩, ⟨51, 234, 1, 5695930, 6950000, 178535206257, 177789456201, 0⟩]
private def mask_g14_1_29 (i : Nat) : Bool := (i == 51)
private def pSt_g14_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (381300, 58972760, 19570120, 10890435580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_29 : checkProfileCanon true 29 14 1 ivs_g14_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_29) (mask := mask_g14_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_51.symm)
    (by intro i hi; unfold mask_g14_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_29_51.symm)
    (by decide +kernel)

private theorem hst_g14_1_30_36 : statsWU 275 86 46 = (451088, 71410812, 25164546, 13418142540) := groupStats_275_86_46
private def ivs_g14_1_30 : List AQInterval := [⟨36, 274, 2, 3894397, 5912817, 36270070792, 35412529586, 0⟩, ⟨36, 289, 2, 5912818, 6950000, 0, 0, 0⟩]
private def mask_g14_1_30 (i : Nat) : Bool := (i == 36)
private def pSt_g14_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (451088, 71410812, 25164546, 13418142540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_30 : checkProfileCanon true 30 14 1 ivs_g14_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_30) (mask := mask_g14_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_36.symm)
    (by intro i hi; unfold mask_g14_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_30_36.symm)
    (by decide +kernel)

private theorem hst_g14_1_31_36 : statsWU 274 86 46 = (449152, 70878412, 25053864, 13271732540) := groupStats_274_86_46
private def ivs_g14_1_31 : List AQInterval := [⟨36, 276, 2, 4025468, 6084096, 22402688778, 21650674835, 0⟩, ⟨36, 237, 1, 6084097, 6950000, 207319344385, 206510266222, 0⟩]
private def mask_g14_1_31 (i : Nat) : Bool := (i == 36)
private def pSt_g14_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (449152, 70878412, 25053864, 13271732540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_31 : checkProfileCanon true 31 14 1 ivs_g14_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_31) (mask := mask_g14_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_36.symm)
    (by intro i hi; unfold mask_g14_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_31_36.symm)
    (by decide +kernel)

private theorem hst_g14_1_32_36 : statsWU 273 86 46 = (447216, 70347948, 24943182, 13126385404) := groupStats_273_86_46
private def ivs_g14_1_32 : List AQInterval := [⟨36, 277, 2, 4156539, 6231956, 4973902147, 4308569472, 0⟩, ⟨36, 237, 1, 6231957, 6950000, 189164887584, 188464969625, 0⟩]
private def mask_g14_1_32 (i : Nat) : Bool := (i == 36)
private def pSt_g14_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (447216, 70347948, 24943182, 13126385404)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_32 : checkProfileCanon true 32 14 1 ivs_g14_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_32) (mask := mask_g14_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_36.symm)
    (by intro i hi; unfold mask_g14_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_32_36.symm)
    (by decide +kernel)

private theorem hst_g14_1_33_36 : statsWU 272 86 46 = (445280, 69819420, 24832500, 12982097260) := groupStats_272_86_46
private def ivs_g14_1_33 : List AQInterval := [⟨36, 280, 2, 4287610, 6343702, 113932070, 0, 0⟩, ⟨36, 238, 1, 6343703, 6950000, 166846632001, 166383731013, 0⟩]
private def mask_g14_1_33 (i : Nat) : Bool := (i == 36)
private def pSt_g14_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (445280, 69819420, 24832500, 12982097260)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_33 : checkProfileCanon true 33 14 1 ivs_g14_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_33) (mask := mask_g14_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_36.symm)
    (by intro i hi; unfold mask_g14_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_33_36.symm)
    (by decide +kernel)

private theorem hst_g14_1_34_36 : statsWU 271 86 46 = (443344, 69292828, 24721818, 12838864236) := groupStats_271_86_46
private def ivs_g14_1_34 : List AQInterval := [⟨36, 283, 2, 4418681, 6338448, 0, 0, 0⟩, ⟨36, 240, 1, 6338449, 6950000, 180922576719, 180387965070, 0⟩]
private def mask_g14_1_34 (i : Nat) : Bool := (i == 36)
private def pSt_g14_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (443344, 69292828, 24721818, 12838864236)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_34 : checkProfileCanon true 34 14 1 ivs_g14_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_34) (mask := mask_g14_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_36.symm)
    (by intro i hi; unfold mask_g14_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_34_36.symm)
    (by decide +kernel)

private theorem hst_g14_1_35_5 : statsWU 249 74 42 = (307572, 43809155, 14776357, 7439691243) := groupStats_249_74_42
private theorem hst_g14_1_35_36 : statsWU 270 86 46 = (441408, 68768172, 24611136, 12696682460) := groupStats_270_86_46
private def ivs_g14_1_35 : List AQInterval := [⟨36, 281, 2, 4549752, 6045236, 0, 0, 0⟩, ⟨5, 222, 1, 6045237, 6950000, 95103603944, 94712801084, 0⟩]
private def mask_g14_1_35 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g14_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (307572, 43809155, 14776357, 7439691243)
  | 36 => (441408, 68768172, 24611136, 12696682460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_35 : checkProfileCanon true 35 14 1 ivs_g14_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_35) (mask := mask_g14_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_1_5.symm | inr hi => subst hi; exact hpT_g14_1_36.symm)
    (by intro i hi; unfold mask_g14_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_1_35_5.symm | inr hi => subst hi; exact hst_g14_1_35_36.symm)
    (by decide +kernel)

private theorem hst_g14_1_36_36 : statsWU 269 86 46 = (439472, 68245452, 24500454, 12555548060) := groupStats_269_86_46
private theorem hst_g14_1_36_55 : statsWU 174 57 30 = (127455, 12841780, 4695970, 1531028030) := groupStats_174_57_30
private def ivs_g14_1_36 : List AQInterval := [⟨36, 279, 2, 4680823, 5403431, 0, 0, 0⟩, ⟨55, 178, 1, 5403432, 6950000, 4971111732, 4864084338, 0⟩]
private def mask_g14_1_36 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g14_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (439472, 68245452, 24500454, 12555548060)
  | 55 => (127455, 12841780, 4695970, 1531028030)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_36 : checkProfileCanon true 36 14 1 ivs_g14_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_36) (mask := mask_g14_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_1_36.symm | inr hi => subst hi; exact hpT_g14_1_55.symm)
    (by intro i hi; unfold mask_g14_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_1_36_36.symm | inr hi => subst hi; exact hst_g14_1_36_55.symm)
    (by decide +kernel)

private theorem hst_g14_1_37_42 : statsWU 318 89 46 = (568215, 102631980, 32905410, 22203216750) := groupStats_318_89_46
private def ivs_g14_1_37 : List AQInterval := [⟨42, 307, 2, 4811894, 6950000, 34322791007, 33089888954, 0⟩]
private def mask_g14_1_37 (i : Nat) : Bool := (i == 42)
private def pSt_g14_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (568215, 102631980, 32905410, 22203216750)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_37 : checkProfileCanon true 37 14 1 ivs_g14_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_37) (mask := mask_g14_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_42.symm)
    (by intro i hi; unfold mask_g14_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_37_42.symm)
    (by decide +kernel)

private theorem hst_g14_1_38_42 : statsWU 317 89 46 = (566145, 101973720, 32782935, 21993890070) := groupStats_317_89_46
private def ivs_g14_1_38 : List AQInterval := [⟨42, 308, 2, 4942965, 6950000, 22171894504, 21210118057, 0⟩]
private def mask_g14_1_38 (i : Nat) : Bool := (i == 42)
private def pSt_g14_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (566145, 101973720, 32782935, 21993890070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_38 : checkProfileCanon true 38 14 1 ivs_g14_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_38) (mask := mask_g14_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_42.symm)
    (by intro i hi; unfold mask_g14_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_38_42.symm)
    (by decide +kernel)

private theorem hst_g14_1_39_42 : statsWU 316 89 46 = (564075, 101317530, 32660460, 21785877840) := groupStats_316_89_46
private def ivs_g14_1_39 : List AQInterval := [⟨42, 308, 2, 5074036, 6950000, 29875442800, 28752963177, 0⟩]
private def mask_g14_1_39 (i : Nat) : Bool := (i == 42)
private def pSt_g14_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (564075, 101317530, 32660460, 21785877840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_39 : checkProfileCanon true 39 14 1 ivs_g14_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_39) (mask := mask_g14_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_42.symm)
    (by intro i hi; unfold mask_g14_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_39_42.symm)
    (by decide +kernel)

private theorem hst_g14_1_40_42 : statsWU 315 89 46 = (562005, 100663410, 32537985, 21579175920) := groupStats_315_89_46
private def ivs_g14_1_40 : List AQInterval := [⟨42, 310, 2, 5205107, 6950000, 2736287672, 1750634544, 0⟩]
private def mask_g14_1_40 (i : Nat) : Bool := (i == 42)
private def pSt_g14_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (562005, 100663410, 32537985, 21579175920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_40 : checkProfileCanon true 40 14 1 ivs_g14_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_40) (mask := mask_g14_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_42.symm)
    (by intro i hi; unfold mask_g14_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_40_42.symm)
    (by decide +kernel)

private theorem hst_g14_1_41_42 : statsWU 314 89 46 = (559935, 100011360, 32415510, 21373780170) := groupStats_314_89_46
private def ivs_g14_1_41 : List AQInterval := [⟨42, 311, 2, 5336178, 6950000, 0, 0, 0⟩]
private def mask_g14_1_41 (i : Nat) : Bool := (i == 42)
private def pSt_g14_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (559935, 100011360, 32415510, 21373780170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_41 : checkProfileCanon true 41 14 1 ivs_g14_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_41) (mask := mask_g14_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_42.symm)
    (by intro i hi; unfold mask_g14_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_41_42.symm)
    (by decide +kernel)

private theorem hst_g14_1_42_49 : statsWU 278 104 53 = (637643, 104553789, 42791034, 20030167199) := groupStats_278_104_53
private def ivs_g14_1_42 : List AQInterval := [⟨49, 296, 2, 5467249, 6950000, 48430086986, 46301197799, 0⟩]
private def mask_g14_1_42 (i : Nat) : Bool := (i == 49)
private def pSt_g14_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (637643, 104553789, 42791034, 20030167199)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_42 : checkProfileCanon true 42 14 1 ivs_g14_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_42) (mask := mask_g14_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_49.symm)
    (by intro i hi; unfold mask_g14_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_42_49.symm)
    (by decide +kernel)

private theorem hst_g14_1_43_49 : statsWU 277 104 53 = (634834, 103772887, 42596736, 19813076443) := groupStats_277_104_53
private def ivs_g14_1_43 : List AQInterval := [⟨49, 295, 2, 5598320, 6950000, 22237422366, 21005769420, 0⟩]
private def mask_g14_1_43 (i : Nat) : Bool := (i == 49)
private def pSt_g14_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (634834, 103772887, 42596736, 19813076443)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_43 : checkProfileCanon true 43 14 1 ivs_g14_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_43) (mask := mask_g14_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_49.symm)
    (by intro i hi; unfold mask_g14_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_43_49.symm)
    (by decide +kernel)

private theorem hst_g14_1_44_61 : statsWU 292 108 54 = (722975, 124312375, 50411295, 24997713675) := groupStats_292_108_54
private def ivs_g14_1_44 : List AQInterval := [⟨61, 308, 2, 5729391, 6950000, 77989604188, 76357638890, 0⟩]
private def mask_g14_1_44 (i : Nat) : Bool := (i == 61)
private def pSt_g14_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (722975, 124312375, 50411295, 24997713675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_44 : checkProfileCanon true 44 14 1 ivs_g14_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_44) (mask := mask_g14_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_61.symm)
    (by intro i hi; unfold mask_g14_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_44_61.symm)
    (by decide +kernel)

private theorem hst_g14_1_45_61 : statsWU 291 108 54 = (719950, 123429075, 50193990, 24739790075) := groupStats_291_108_54
private def ivs_g14_1_45 : List AQInterval := [⟨61, 307, 2, 5860462, 6950000, 48137607244, 46941846633, 0⟩]
private def mask_g14_1_45 (i : Nat) : Bool := (i == 61)
private def pSt_g14_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (719950, 123429075, 50193990, 24739790075)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_45 : checkProfileCanon true 45 14 1 ivs_g14_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_45) (mask := mask_g14_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_61.symm)
    (by intro i hi; unfold mask_g14_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_45_61.symm)
    (by decide +kernel)

private theorem hst_g14_1_46_61 : statsWU 290 108 54 = (716925, 122548800, 49976685, 24483630050) := groupStats_290_108_54
private def ivs_g14_1_46 : List AQInterval := [⟨61, 307, 2, 5991533, 6950000, 20251752177, 19329817591, 0⟩]
private def mask_g14_1_46 (i : Nat) : Bool := (i == 61)
private def pSt_g14_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (716925, 122548800, 49976685, 24483630050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_46 : checkProfileCanon true 46 14 1 ivs_g14_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_46) (mask := mask_g14_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_61.symm)
    (by intro i hi; unfold mask_g14_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_46_61.symm)
    (by decide +kernel)

private theorem hst_g14_1_47_61 : statsWU 289 108 54 = (713900, 121671550, 49759380, 24229227550) := groupStats_289_108_54
private def ivs_g14_1_47 : List AQInterval := [⟨61, 307, 2, 6122604, 6950000, 6566550876, 5748612855, 0⟩]
private def mask_g14_1_47 (i : Nat) : Bool := (i == 61)
private def pSt_g14_1_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (713900, 121671550, 49759380, 24229227550)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_47 : checkProfileCanon true 47 14 1 ivs_g14_1_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_47) (mask := mask_g14_1_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_61.symm)
    (by intro i hi; unfold mask_g14_1_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_47_61.symm)
    (by decide +kernel)

private theorem hst_g14_1_48_61 : statsWU 288 108 54 = (710875, 120797325, 49542075, 23976576525) := groupStats_288_108_54
private def ivs_g14_1_48 : List AQInterval := [⟨61, 308, 2, 6253675, 6950000, 0, 0, 0⟩]
private def mask_g14_1_48 (i : Nat) : Bool := (i == 61)
private def pSt_g14_1_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (710875, 120797325, 49542075, 23976576525)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_48 : checkProfileCanon true 48 14 1 ivs_g14_1_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_48) (mask := mask_g14_1_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_61.symm)
    (by intro i hi; unfold mask_g14_1_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_48_61.symm)
    (by decide +kernel)

private theorem hst_g14_1_49_55 : statsWU 161 57 30 = (116145, 10941700, 4268075, 1211656250) := groupStats_161_57_30
private def ivs_g14_1_49 : List AQInterval := [⟨55, 189, 1, 6384746, 6950000, 1547101912, 1454475776, 0⟩]
private def mask_g14_1_49 (i : Nat) : Bool := (i == 55)
private def pSt_g14_1_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (116145, 10941700, 4268075, 1211656250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_49 : checkProfileCanon true 49 14 1 ivs_g14_1_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_49) (mask := mask_g14_1_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_55.symm)
    (by intro i hi; unfold mask_g14_1_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_49_55.symm)
    (by decide +kernel)

private theorem hst_g14_1_50_55 : statsWU 160 57 30 = (115275, 10801630, 4235160, 1189104980) := groupStats_160_57_30
private def ivs_g14_1_50 : List AQInterval := [⟨55, 190, 1, 6515817, 6950000, 0, 0, 0⟩]
private def mask_g14_1_50 (i : Nat) : Bool := (i == 55)
private def pSt_g14_1_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (115275, 10801630, 4235160, 1189104980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_1_50 : checkProfileCanon true 50 14 1 ivs_g14_1_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_1) (ySt := yStLit) (pSt := pSt_g14_1_50) (mask := mask_g14_1_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_1_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_1_55.symm)
    (by intro i hi; unfold mask_g14_1_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_1_50_55.symm)
    (by decide +kernel)

theorem groupHi_14_1_ok (d : Nat) (hd1 : 13 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 14 1 ivs = true := by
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
  | 9 => omega
  | 10 => omega
  | 11 => omega
  | 12 => omega
  | 13 => exact ⟨ivs_g14_1_13, hpr_g14_1_13⟩
  | 14 => exact ⟨ivs_g14_1_14, hpr_g14_1_14⟩
  | 15 => exact ⟨ivs_g14_1_15, hpr_g14_1_15⟩
  | 16 => exact ⟨ivs_g14_1_16, hpr_g14_1_16⟩
  | 17 => exact ⟨ivs_g14_1_17, hpr_g14_1_17⟩
  | 18 => exact ⟨ivs_g14_1_18, hpr_g14_1_18⟩
  | 19 => exact ⟨ivs_g14_1_19, hpr_g14_1_19⟩
  | 20 => exact ⟨ivs_g14_1_20, hpr_g14_1_20⟩
  | 21 => exact ⟨ivs_g14_1_21, hpr_g14_1_21⟩
  | 22 => exact ⟨ivs_g14_1_22, hpr_g14_1_22⟩
  | 23 => exact ⟨ivs_g14_1_23, hpr_g14_1_23⟩
  | 24 => exact ⟨ivs_g14_1_24, hpr_g14_1_24⟩
  | 25 => exact ⟨ivs_g14_1_25, hpr_g14_1_25⟩
  | 26 => exact ⟨ivs_g14_1_26, hpr_g14_1_26⟩
  | 27 => exact ⟨ivs_g14_1_27, hpr_g14_1_27⟩
  | 28 => exact ⟨ivs_g14_1_28, hpr_g14_1_28⟩
  | 29 => exact ⟨ivs_g14_1_29, hpr_g14_1_29⟩
  | 30 => exact ⟨ivs_g14_1_30, hpr_g14_1_30⟩
  | 31 => exact ⟨ivs_g14_1_31, hpr_g14_1_31⟩
  | 32 => exact ⟨ivs_g14_1_32, hpr_g14_1_32⟩
  | 33 => exact ⟨ivs_g14_1_33, hpr_g14_1_33⟩
  | 34 => exact ⟨ivs_g14_1_34, hpr_g14_1_34⟩
  | 35 => exact ⟨ivs_g14_1_35, hpr_g14_1_35⟩
  | 36 => exact ⟨ivs_g14_1_36, hpr_g14_1_36⟩
  | 37 => exact ⟨ivs_g14_1_37, hpr_g14_1_37⟩
  | 38 => exact ⟨ivs_g14_1_38, hpr_g14_1_38⟩
  | 39 => exact ⟨ivs_g14_1_39, hpr_g14_1_39⟩
  | 40 => exact ⟨ivs_g14_1_40, hpr_g14_1_40⟩
  | 41 => exact ⟨ivs_g14_1_41, hpr_g14_1_41⟩
  | 42 => exact ⟨ivs_g14_1_42, hpr_g14_1_42⟩
  | 43 => exact ⟨ivs_g14_1_43, hpr_g14_1_43⟩
  | 44 => exact ⟨ivs_g14_1_44, hpr_g14_1_44⟩
  | 45 => exact ⟨ivs_g14_1_45, hpr_g14_1_45⟩
  | 46 => exact ⟨ivs_g14_1_46, hpr_g14_1_46⟩
  | 47 => exact ⟨ivs_g14_1_47, hpr_g14_1_47⟩
  | 48 => exact ⟨ivs_g14_1_48, hpr_g14_1_48⟩
  | 49 => exact ⟨ivs_g14_1_49, hpr_g14_1_49⟩
  | 50 => exact ⟨ivs_g14_1_50, hpr_g14_1_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
