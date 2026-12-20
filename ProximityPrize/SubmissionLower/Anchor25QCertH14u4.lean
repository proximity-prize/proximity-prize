import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup40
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

private abbrev pB_g14_4_5 := baseRank_74_39
private abbrev pT_g14_4_5 := tailRank_74_39
private theorem hpT_g14_4_5 : buildWUTables 74 39 = (pB_g14_4_5, pT_g14_4_5) := rank_eq_74_39
private abbrev pB_g14_4_14 := baseRank_65_32
private abbrev pT_g14_4_14 := tailRank_65_32
private theorem hpT_g14_4_14 : buildWUTables 65 32 = (pB_g14_4_14, pT_g14_4_14) := rank_eq_65_32
private abbrev pB_g14_4_36 := baseRank_86_43
private abbrev pT_g14_4_36 := tailRank_86_43
private theorem hpT_g14_4_36 : buildWUTables 86 43 = (pB_g14_4_36, pT_g14_4_36) := rank_eq_86_43
private abbrev pB_g14_4_42 := baseRank_89_43
private abbrev pT_g14_4_42 := tailRank_89_43
private theorem hpT_g14_4_42 : buildWUTables 89 43 = (pB_g14_4_42, pT_g14_4_42) := rank_eq_89_43
private abbrev pB_g14_4_49 := baseRank_104_50
private abbrev pT_g14_4_49 := tailRank_104_50
private theorem hpT_g14_4_49 : buildWUTables 104 50 = (pB_g14_4_49, pT_g14_4_49) := rank_eq_104_50
private abbrev pB_g14_4_51 := baseRank_79_39
private abbrev pT_g14_4_51 := tailRank_79_39
private theorem hpT_g14_4_51 : buildWUTables 79 39 = (pB_g14_4_51, pT_g14_4_51) := rank_eq_79_39
private abbrev pB_g14_4_55 := baseRank_57_27
private abbrev pT_g14_4_55 := tailRank_57_27
private theorem hpT_g14_4_55 : buildWUTables 57 27 = (pB_g14_4_55, pT_g14_4_55) := rank_eq_57_27
private abbrev pB_g14_4_61 := baseRank_108_51
private abbrev pT_g14_4_61 := tailRank_108_51
private theorem hpT_g14_4_61 : buildWUTables 108 51 = (pB_g14_4_61, pT_g14_4_61) := rank_eq_108_51
private def pTbl_g14_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g14_4_5, pT_g14_4_5)
  | 14 => (pB_g14_4_14, pT_g14_4_14)
  | 36 => (pB_g14_4_36, pT_g14_4_36)
  | 42 => (pB_g14_4_42, pT_g14_4_42)
  | 49 => (pB_g14_4_49, pT_g14_4_49)
  | 51 => (pB_g14_4_51, pT_g14_4_51)
  | 55 => (pB_g14_4_55, pT_g14_4_55)
  | 61 => (pB_g14_4_61, pT_g14_4_61)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g14_4_10_14 : statsWU 264 65 32 = (260865, 38568376, 11050952, 6901689784) := groupStats_264_65_32
private def ivs_g14_4_10 : List AQInterval := [⟨14, 227, 2, 1272977, 4893260, 6701412593, 6327658797, 0⟩, ⟨14, 205, 1, 4893261, 6950000, 0, 0, 0⟩]
private def mask_g14_4_10 (i : Nat) : Bool := (i == 14)
private def pSt_g14_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260865, 38568376, 11050952, 6901689784)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_10 : checkProfileCanon true 10 14 4 ivs_g14_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_10) (mask := mask_g14_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_14.symm)
    (by intro i hi; unfold mask_g14_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_10_14.symm)
    (by decide +kernel)

private theorem hst_g14_4_11_14 : statsWU 263 65 32 = (259743, 38272168, 11002519, 6823490872) := groupStats_263_65_32
private def ivs_g14_4_11 : List AQInterval := [⟨14, 229, 2, 1404048, 4980449, 2471679115, 2101589617, 0⟩, ⟨14, 205, 1, 4980450, 6950000, 0, 0, 0⟩]
private def mask_g14_4_11 (i : Nat) : Bool := (i == 14)
private def pSt_g14_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259743, 38272168, 11002519, 6823490872)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_11 : checkProfileCanon true 11 14 4 ivs_g14_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_11) (mask := mask_g14_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_14.symm)
    (by intro i hi; unfold mask_g14_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_11_14.symm)
    (by decide +kernel)

private theorem hst_g14_4_12_14 : statsWU 262 65 32 = (258621, 37977082, 10954086, 6745883254) := groupStats_262_65_32
private def ivs_g14_4_12 : List AQInterval := [⟨14, 231, 2, 1535119, 5020824, 0, 0, 0⟩, ⟨14, 206, 1, 5020825, 6950000, 0, 0, 0⟩]
private def mask_g14_4_12 (i : Nat) : Bool := (i == 14)
private def pSt_g14_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258621, 37977082, 10954086, 6745883254)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_12 : checkProfileCanon true 12 14 4 ivs_g14_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_12) (mask := mask_g14_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_14.symm)
    (by intro i hi; unfold mask_g14_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_12_14.symm)
    (by decide +kernel)

private theorem hst_g14_4_13_14 : statsWU 261 65 32 = (257499, 37683118, 10905653, 6668864686) := groupStats_261_65_32
private def ivs_g14_4_13 : List AQInterval := [⟨14, 234, 2, 1666190, 5008037, 1114862066, 751994943, 0⟩, ⟨14, 205, 1, 5008038, 6950000, 0, 0, 0⟩]
private def mask_g14_4_13 (i : Nat) : Bool := (i == 14)
private def pSt_g14_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (257499, 37683118, 10905653, 6668864686)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_13 : checkProfileCanon true 13 14 4 ivs_g14_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_13) (mask := mask_g14_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_14.symm)
    (by intro i hi; unfold mask_g14_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_13_14.symm)
    (by decide +kernel)

private theorem hst_g14_4_14_14 : statsWU 260 65 32 = (256377, 37390276, 10857220, 6592432924) := groupStats_260_65_32
private def ivs_g14_4_14 : List AQInterval := [⟨14, 236, 2, 1797261, 4917221, 159154315, 0, 0⟩, ⟨14, 205, 1, 4917222, 6950000, 0, 0, 0⟩]
private def mask_g14_4_14 (i : Nat) : Bool := (i == 14)
private def pSt_g14_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (256377, 37390276, 10857220, 6592432924)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_14 : checkProfileCanon true 14 14 4 ivs_g14_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_14) (mask := mask_g14_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_14.symm)
    (by intro i hi; unfold mask_g14_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_14_14.symm)
    (by decide +kernel)

private theorem hst_g14_4_15_14 : statsWU 259 65 32 = (255255, 37098556, 10808787, 6516585724) := groupStats_259_65_32
private def ivs_g14_4_15 : List AQInterval := [⟨14, 234, 2, 1928332, 4668563, 0, 0, 0⟩, ⟨14, 204, 1, 4668564, 6950000, 0, 0, 0⟩]
private def mask_g14_4_15 (i : Nat) : Bool := (i == 14)
private def pSt_g14_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (255255, 37098556, 10808787, 6516585724)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_15 : checkProfileCanon true 15 14 4 ivs_g14_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_15) (mask := mask_g14_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_14.symm)
    (by intro i hi; unfold mask_g14_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_15_14.symm)
    (by decide +kernel)

private theorem hst_g14_4_16_14 : statsWU 258 65 32 = (254133, 36807958, 10760354, 6441320842) := groupStats_258_65_32
private def ivs_g14_4_16 : List AQInterval := [⟨14, 230, 2, 2059403, 4300680, 0, 0, 0⟩, ⟨14, 202, 1, 4300681, 6950000, 0, 0, 0⟩]
private def mask_g14_4_16 (i : Nat) : Bool := (i == 14)
private def pSt_g14_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (254133, 36807958, 10760354, 6441320842)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_16 : checkProfileCanon true 16 14 4 ivs_g14_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_16) (mask := mask_g14_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_14.symm)
    (by intro i hi; unfold mask_g14_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_16_14.symm)
    (by decide +kernel)

private theorem hst_g14_4_17_5 : statsWU 267 74 39 = (333564, 50528087, 16054411, 9177234783) := groupStats_267_74_39
private def ivs_g14_4_17 : List AQInterval := [⟨5, 241, 2, 2190474, 4607094, 28060204395, 27409216825, 0⟩, ⟨5, 211, 1, 4607095, 6950000, 90396761457, 90244778525, 0⟩]
private def mask_g14_4_17 (i : Nat) : Bool := (i == 5)
private def pSt_g14_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333564, 50528087, 16054411, 9177234783)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_17 : checkProfileCanon true 17 14 4 ivs_g14_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_17) (mask := mask_g14_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_5.symm)
    (by intro i hi; unfold mask_g14_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_17_5.symm)
    (by decide +kernel)

private theorem hst_g14_4_18_5 : statsWU 266 74 39 = (332120, 50142539, 15983408, 9074293467) := groupStats_266_74_39
private def ivs_g14_4_18 : List AQInterval := [⟨5, 243, 2, 2321545, 4746747, 19756008039, 19170868309, 0⟩, ⟨5, 212, 1, 4746748, 6950000, 82236796627, 82082288196, 0⟩]
private def mask_g14_4_18 (i : Nat) : Bool := (i == 5)
private def pSt_g14_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332120, 50142539, 15983408, 9074293467)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_18 : checkProfileCanon true 18 14 4 ivs_g14_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_18) (mask := mask_g14_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_5.symm)
    (by intro i hi; unfold mask_g14_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_18_5.symm)
    (by decide +kernel)

private theorem hst_g14_4_19_5 : statsWU 265 74 39 = (330676, 49758435, 15912405, 8972121803) := groupStats_265_74_39
private def ivs_g14_4_19 : List AQInterval := [⟨5, 245, 2, 2452616, 4873314, 12155734218, 11626436032, 0⟩, ⟨5, 213, 1, 4873315, 6950000, 76350435980, 76192024085, 0⟩]
private def mask_g14_4_19 (i : Nat) : Bool := (i == 5)
private def pSt_g14_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (330676, 49758435, 15912405, 8972121803)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_19 : checkProfileCanon true 19 14 4 ivs_g14_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_19) (mask := mask_g14_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_5.symm)
    (by intro i hi; unfold mask_g14_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_19_5.symm)
    (by decide +kernel)

private theorem hst_g14_4_20_51 : statsWU 280 79 39 = (396060, 63046520, 20345020, 12014891740) := groupStats_280_79_39
private def ivs_g14_4_20 : List AQInterval := [⟨51, 253, 2, 2583687, 4503542, 80882490572, 79737863256, 0⟩, ⟨51, 276, 2, 4503543, 6547616, 0, 0, 0⟩, ⟨51, 233, 1, 6547617, 6950000, 0, 0, 0⟩]
private def mask_g14_4_20 (i : Nat) : Bool := (i == 51)
private def pSt_g14_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (396060, 63046520, 20345020, 12014891740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_20 : checkProfileCanon true 20 14 4 ivs_g14_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_20) (mask := mask_g14_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_51.symm)
    (by intro i hi; unfold mask_g14_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_20_51.symm)
    (by decide +kernel)

private theorem hst_g14_4_21_51 : statsWU 279 79 39 = (394420, 62587320, 20258920, 11886315740) := groupStats_279_79_39
private def ivs_g14_4_21 : List AQInterval := [⟨51, 256, 2, 2714758, 4780178, 66773393238, 65713456124, 0⟩, ⟨51, 229, 1, 4780179, 6950000, 206786636159, 206388828311, 0⟩]
private def mask_g14_4_21 (i : Nat) : Bool := (i == 51)
private def pSt_g14_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (394420, 62587320, 20258920, 11886315740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_21 : checkProfileCanon true 21 14 4 ivs_g14_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_21) (mask := mask_g14_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_51.symm)
    (by intro i hi; unfold mask_g14_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_21_51.symm)
    (by decide +kernel)

private theorem hst_g14_4_22_51 : statsWU 278 79 39 = (392780, 62129760, 20172820, 11758656500) := groupStats_278_79_39
private def ivs_g14_4_22 : List AQInterval := [⟨51, 258, 2, 2845829, 4991433, 52171080716, 51257229802, 0⟩, ⟨51, 228, 1, 4991434, 6950000, 188590080108, 188224092905, 0⟩]
private def mask_g14_4_22 (i : Nat) : Bool := (i == 51)
private def pSt_g14_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (392780, 62129760, 20172820, 11758656500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_22 : checkProfileCanon true 22 14 4 ivs_g14_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_22) (mask := mask_g14_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_51.symm)
    (by intro i hi; unfold mask_g14_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_22_51.symm)
    (by decide +kernel)

private theorem hst_g14_4_23_51 : statsWU 277 79 39 = (391140, 61673840, 20086720, 11631910740) := groupStats_277_79_39
private def ivs_g14_4_23 : List AQInterval := [⟨51, 260, 2, 2976900, 5171949, 39781466003, 38981772111, 0⟩, ⟨51, 228, 1, 5171950, 6950000, 174920199045, 174621428386, 0⟩]
private def mask_g14_4_23 (i : Nat) : Bool := (i == 51)
private def pSt_g14_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (391140, 61673840, 20086720, 11631910740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_23 : checkProfileCanon true 23 14 4 ivs_g14_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_23) (mask := mask_g14_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_51.symm)
    (by intro i hi; unfold mask_g14_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_23_51.symm)
    (by decide +kernel)

private theorem hst_g14_4_24_51 : statsWU 276 79 39 = (389500, 61219560, 20000620, 11506075180) := groupStats_276_79_39
private def ivs_g14_4_24 : List AQInterval := [⟨51, 262, 2, 3107971, 5332003, 28920345962, 28212603712, 0⟩, ⟨51, 228, 1, 5332004, 6950000, 169294968003, 168970934358, 0⟩]
private def mask_g14_4_24 (i : Nat) : Bool := (i == 51)
private def pSt_g14_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_24 : checkProfileCanon true 24 14 4 ivs_g14_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_24) (mask := mask_g14_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_51.symm)
    (by intro i hi; unfold mask_g14_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_24_51.symm)
    (by decide +kernel)

private theorem hst_g14_4_25_51 : statsWU 275 79 39 = (387860, 60766920, 19914520, 11381146540) := groupStats_275_79_39
private def ivs_g14_4_25 : List AQInterval := [⟨51, 264, 2, 3239042, 5476725, 19153861040, 18522004240, 0⟩, ⟨51, 228, 1, 5476726, 6950000, 173600020536, 173217584335, 0⟩]
private def mask_g14_4_25 (i : Nat) : Bool := (i == 51)
private def pSt_g14_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_25 : checkProfileCanon true 25 14 4 ivs_g14_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_25) (mask := mask_g14_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_51.symm)
    (by intro i hi; unfold mask_g14_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_25_51.symm)
    (by decide +kernel)

private theorem hst_g14_4_26_51 : statsWU 274 79 39 = (386220, 60315920, 19828420, 11257121540) := groupStats_274_79_39
private def ivs_g14_4_26 : List AQInterval := [⟨51, 266, 2, 3370113, 5608301, 10198718298, 9630746570, 0⟩, ⟨51, 229, 1, 5608302, 6950000, 152867779953, 152564559408, 0⟩]
private def mask_g14_4_26 (i : Nat) : Bool := (i == 51)
private def pSt_g14_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386220, 60315920, 19828420, 11257121540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_26 : checkProfileCanon true 26 14 4 ivs_g14_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_26) (mask := mask_g14_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_51.symm)
    (by intro i hi; unfold mask_g14_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_26_51.symm)
    (by decide +kernel)

private theorem hst_g14_4_27_51 : statsWU 273 79 39 = (384580, 59866560, 19742320, 11133996900) := groupStats_273_79_39
private def ivs_g14_4_27 : List AQInterval := [⟨51, 268, 2, 3501184, 5722839, 2265016763, 1626722223, 0⟩, ⟨51, 229, 1, 5722840, 6950000, 168800107586, 168323849275, 0⟩]
private def mask_g14_4_27 (i : Nat) : Bool := (i == 51)
private def pSt_g14_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (384580, 59866560, 19742320, 11133996900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_27 : checkProfileCanon true 27 14 4 ivs_g14_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_27) (mask := mask_g14_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_51.symm)
    (by intro i hi; unfold mask_g14_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_27_51.symm)
    (by decide +kernel)

private theorem hst_g14_4_28_51 : statsWU 272 79 39 = (382940, 59418840, 19656220, 11011769340) := groupStats_272_79_39
private def ivs_g14_4_28 : List AQInterval := [⟨51, 271, 2, 3632255, 5749246, 2807858533, 2246517331, 0⟩, ⟨51, 231, 1, 5749247, 6950000, 153461606317, 153117725073, 0⟩]
private def mask_g14_4_28 (i : Nat) : Bool := (i == 51)
private def pSt_g14_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (382940, 59418840, 19656220, 11011769340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_28 : checkProfileCanon true 28 14 4 ivs_g14_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_28) (mask := mask_g14_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_51.symm)
    (by intro i hi; unfold mask_g14_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_28_51.symm)
    (by decide +kernel)

private theorem hst_g14_4_29_51 : statsWU 271 79 39 = (381300, 58972760, 19570120, 10890435580) := groupStats_271_79_39
private def ivs_g14_4_29 : List AQInterval := [⟨51, 273, 2, 3763326, 5695929, 0, 0, 0⟩, ⟨51, 234, 1, 5695930, 6950000, 178535206257, 177789456201, 0⟩]
private def mask_g14_4_29 (i : Nat) : Bool := (i == 51)
private def pSt_g14_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (381300, 58972760, 19570120, 10890435580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_29 : checkProfileCanon true 29 14 4 ivs_g14_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_29) (mask := mask_g14_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_51.symm)
    (by intro i hi; unfold mask_g14_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_29_51.symm)
    (by decide +kernel)

private theorem hst_g14_4_30_36 : statsWU 275 86 43 = (451088, 71410812, 25164546, 13418142540) := groupStats_275_86_43
private def ivs_g14_4_30 : List AQInterval := [⟨36, 274, 2, 3894397, 5912817, 36270070792, 35412529586, 0⟩, ⟨36, 289, 2, 5912818, 6950000, 0, 0, 0⟩]
private def mask_g14_4_30 (i : Nat) : Bool := (i == 36)
private def pSt_g14_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (451088, 71410812, 25164546, 13418142540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_30 : checkProfileCanon true 30 14 4 ivs_g14_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_30) (mask := mask_g14_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_36.symm)
    (by intro i hi; unfold mask_g14_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_30_36.symm)
    (by decide +kernel)

private theorem hst_g14_4_31_36 : statsWU 274 86 43 = (449152, 70878412, 25053864, 13271732540) := groupStats_274_86_43
private def ivs_g14_4_31 : List AQInterval := [⟨36, 276, 2, 4025468, 6084096, 22402688778, 21650674835, 0⟩, ⟨36, 237, 1, 6084097, 6950000, 207319344385, 206510266222, 0⟩]
private def mask_g14_4_31 (i : Nat) : Bool := (i == 36)
private def pSt_g14_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (449152, 70878412, 25053864, 13271732540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_31 : checkProfileCanon true 31 14 4 ivs_g14_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_31) (mask := mask_g14_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_36.symm)
    (by intro i hi; unfold mask_g14_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_31_36.symm)
    (by decide +kernel)

private theorem hst_g14_4_32_36 : statsWU 273 86 43 = (447216, 70347948, 24943182, 13126385404) := groupStats_273_86_43
private def ivs_g14_4_32 : List AQInterval := [⟨36, 277, 2, 4156539, 6231956, 4973902147, 4308569472, 0⟩, ⟨36, 237, 1, 6231957, 6950000, 189164887584, 188464969625, 0⟩]
private def mask_g14_4_32 (i : Nat) : Bool := (i == 36)
private def pSt_g14_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (447216, 70347948, 24943182, 13126385404)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_32 : checkProfileCanon true 32 14 4 ivs_g14_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_32) (mask := mask_g14_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_36.symm)
    (by intro i hi; unfold mask_g14_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_32_36.symm)
    (by decide +kernel)

private theorem hst_g14_4_33_36 : statsWU 272 86 43 = (445280, 69819420, 24832500, 12982097260) := groupStats_272_86_43
private def ivs_g14_4_33 : List AQInterval := [⟨36, 280, 2, 4287610, 6343702, 113932070, 0, 0⟩, ⟨36, 238, 1, 6343703, 6950000, 166846632001, 166383731013, 0⟩]
private def mask_g14_4_33 (i : Nat) : Bool := (i == 36)
private def pSt_g14_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (445280, 69819420, 24832500, 12982097260)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_33 : checkProfileCanon true 33 14 4 ivs_g14_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_33) (mask := mask_g14_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_36.symm)
    (by intro i hi; unfold mask_g14_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_33_36.symm)
    (by decide +kernel)

private theorem hst_g14_4_34_36 : statsWU 271 86 43 = (443344, 69292828, 24721818, 12838864236) := groupStats_271_86_43
private def ivs_g14_4_34 : List AQInterval := [⟨36, 283, 2, 4418681, 6338448, 0, 0, 0⟩, ⟨36, 240, 1, 6338449, 6950000, 180922576719, 180387965070, 0⟩]
private def mask_g14_4_34 (i : Nat) : Bool := (i == 36)
private def pSt_g14_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (443344, 69292828, 24721818, 12838864236)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_34 : checkProfileCanon true 34 14 4 ivs_g14_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_34) (mask := mask_g14_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_36.symm)
    (by intro i hi; unfold mask_g14_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_34_36.symm)
    (by decide +kernel)

private theorem hst_g14_4_35_5 : statsWU 249 74 39 = (307572, 43809155, 14776357, 7439691243) := groupStats_249_74_39
private theorem hst_g14_4_35_36 : statsWU 270 86 43 = (441408, 68768172, 24611136, 12696682460) := groupStats_270_86_43
private def ivs_g14_4_35 : List AQInterval := [⟨36, 281, 2, 4549752, 6045236, 0, 0, 0⟩, ⟨5, 222, 1, 6045237, 6950000, 95103603944, 94712801084, 0⟩]
private def mask_g14_4_35 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g14_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (307572, 43809155, 14776357, 7439691243)
  | 36 => (441408, 68768172, 24611136, 12696682460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_35 : checkProfileCanon true 35 14 4 ivs_g14_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_35) (mask := mask_g14_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_4_5.symm | inr hi => subst hi; exact hpT_g14_4_36.symm)
    (by intro i hi; unfold mask_g14_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_4_35_5.symm | inr hi => subst hi; exact hst_g14_4_35_36.symm)
    (by decide +kernel)

private theorem hst_g14_4_36_36 : statsWU 269 86 43 = (439472, 68245452, 24500454, 12555548060) := groupStats_269_86_43
private theorem hst_g14_4_36_55 : statsWU 174 57 27 = (127162, 12812114, 4679416, 1527500324) := groupStats_174_57_27
private def ivs_g14_4_36 : List AQInterval := [⟨36, 279, 2, 4680823, 5403431, 0, 0, 0⟩, ⟨55, 178, 1, 5403432, 6950000, 3808903542, 3702118039, 0⟩]
private def mask_g14_4_36 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g14_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (439472, 68245452, 24500454, 12555548060)
  | 55 => (127162, 12812114, 4679416, 1527500324)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_36 : checkProfileCanon true 36 14 4 ivs_g14_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_36) (mask := mask_g14_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_4_36.symm | inr hi => subst hi; exact hpT_g14_4_55.symm)
    (by intro i hi; unfold mask_g14_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_4_36_36.symm | inr hi => subst hi; exact hst_g14_4_36_55.symm)
    (by decide +kernel)

private theorem hst_g14_4_37_42 : statsWU 318 89 43 = (567666, 102532474, 32856824, 22181734036) := groupStats_318_89_43
private def ivs_g14_4_37 : List AQInterval := [⟨42, 307, 2, 4811894, 6950000, 28863837231, 27958105289, 0⟩]
private def mask_g14_4_37 (i : Nat) : Bool := (i == 42)
private def pSt_g14_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (567666, 102532474, 32856824, 22181734036)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_37 : checkProfileCanon true 37 14 4 ivs_g14_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_37) (mask := mask_g14_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_42.symm)
    (by intro i hi; unfold mask_g14_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_37_42.symm)
    (by decide +kernel)

private theorem hst_g14_4_38_42 : statsWU 317 89 43 = (565598, 101874850, 32734526, 21972609604) := groupStats_317_89_43
private def ivs_g14_4_38 : List AQInterval := [⟨42, 307, 2, 4942965, 6950000, 28715341155, 27766423608, 0⟩]
private def mask_g14_4_38 (i : Nat) : Bool := (i == 42)
private def pSt_g14_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (565598, 101874850, 32734526, 21972609604)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_38 : checkProfileCanon true 38 14 4 ivs_g14_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_38) (mask := mask_g14_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_42.symm)
    (by intro i hi; unfold mask_g14_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_38_42.symm)
    (by decide +kernel)

private theorem hst_g14_4_39_42 : statsWU 316 89 43 = (563530, 101219294, 32612228, 21764798352) := groupStats_316_89_43
private def ivs_g14_4_39 : List AQInterval := [⟨42, 308, 2, 5074036, 6950000, 25117358887, 23995871681, 0⟩]
private def mask_g14_4_39 (i : Nat) : Bool := (i == 42)
private def pSt_g14_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (563530, 101219294, 32612228, 21764798352)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_39 : checkProfileCanon true 39 14 4 ivs_g14_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_39) (mask := mask_g14_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_42.symm)
    (by intro i hi; unfold mask_g14_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_39_42.symm)
    (by decide +kernel)

private theorem hst_g14_4_40_42 : statsWU 315 89 43 = (561462, 100565806, 32489930, 21558296144) := groupStats_315_89_43
private def ivs_g14_4_40 : List AQInterval := [⟨42, 310, 2, 5205107, 6950000, 0, 0, 0⟩]
private def mask_g14_4_40 (i : Nat) : Bool := (i == 42)
private def pSt_g14_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (561462, 100565806, 32489930, 21558296144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_40 : checkProfileCanon true 40 14 4 ivs_g14_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_40) (mask := mask_g14_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_42.symm)
    (by intro i hi; unfold mask_g14_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_40_42.symm)
    (by decide +kernel)

private theorem hst_g14_4_41_42 : statsWU 314 89 43 = (559394, 99914386, 32367632, 21353098844) := groupStats_314_89_43
private def ivs_g14_4_41 : List AQInterval := [⟨42, 311, 2, 5336178, 6950000, 0, 0, 0⟩]
private def mask_g14_4_41 (i : Nat) : Bool := (i == 42)
private def pSt_g14_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (559394, 99914386, 32367632, 21353098844)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_41 : checkProfileCanon true 41 14 4 ivs_g14_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_41) (mask := mask_g14_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_42.symm)
    (by intro i hi; unfold mask_g14_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_41_42.symm)
    (by decide +kernel)

private theorem hst_g14_4_42_49 : statsWU 278 104 50 = (636735, 104403970, 42697285, 20001548050) := groupStats_278_104_50
private def ivs_g14_4_42 : List AQInterval := [⟨49, 295, 2, 5467249, 6950000, 54012797214, 51914466387, 0⟩]
private def mask_g14_4_42 (i : Nat) : Bool := (i == 49)
private def pSt_g14_4_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (636735, 104403970, 42697285, 20001548050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_42 : checkProfileCanon true 42 14 4 ivs_g14_4_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_42) (mask := mask_g14_4_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_49.symm)
    (by intro i hi; unfold mask_g14_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_42_49.symm)
    (by decide +kernel)

private theorem hst_g14_4_43_61 : statsWU 293 108 51 = (723840, 124823946, 50398452, 25182018862) := groupStats_293_108_51
private def ivs_g14_4_43 : List AQInterval := [⟨61, 310, 2, 5598320, 6950000, 103977369885, 101594441494, 0⟩]
private def mask_g14_4_43 (i : Nat) : Bool := (i == 61)
private def pSt_g14_4_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (723840, 124823946, 50398452, 25182018862)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_43 : checkProfileCanon true 43 14 4 ivs_g14_4_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_43) (mask := mask_g14_4_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_61.symm)
    (by intro i hi; unfold mask_g14_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_43_61.symm)
    (by decide +kernel)

private theorem hst_g14_4_44_61 : statsWU 292 108 51 = (720824, 123940258, 50182106, 24923098278) := groupStats_292_108_51
private def ivs_g14_4_44 : List AQInterval := [⟨61, 307, 2, 5729391, 6950000, 66543105577, 64938364990, 0⟩]
private def mask_g14_4_44 (i : Nat) : Bool := (i == 61)
private def pSt_g14_4_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (720824, 123940258, 50182106, 24923098278)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_44 : checkProfileCanon true 44 14 4 ivs_g14_4_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_44) (mask := mask_g14_4_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_61.symm)
    (by intro i hi; unfold mask_g14_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_44_61.symm)
    (by decide +kernel)

private theorem hst_g14_4_45_61 : statsWU 291 108 51 = (717808, 123059586, 49965760, 24665942054) := groupStats_291_108_51
private def ivs_g14_4_45 : List AQInterval := [⟨61, 307, 2, 5860462, 6950000, 31692858513, 30500524193, 0⟩]
private def mask_g14_4_45 (i : Nat) : Bool := (i == 61)
private def pSt_g14_4_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (717808, 123059586, 49965760, 24665942054)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_45 : checkProfileCanon true 45 14 4 ivs_g14_4_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_45) (mask := mask_g14_4_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_61.symm)
    (by intro i hi; unfold mask_g14_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_45_61.symm)
    (by decide +kernel)

private theorem hst_g14_4_46_61 : statsWU 290 108 51 = (714792, 122181930, 49749414, 24410544158) := groupStats_290_108_51
private def ivs_g14_4_46 : List AQInterval := [⟨61, 307, 2, 5991533, 6950000, 7603182760, 6683883740, 0⟩]
private def mask_g14_4_46 (i : Nat) : Bool := (i == 61)
private def pSt_g14_4_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (714792, 122181930, 49749414, 24410544158)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_46 : checkProfileCanon true 46 14 4 ivs_g14_4_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_46) (mask := mask_g14_4_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_61.symm)
    (by intro i hi; unfold mask_g14_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_46_61.symm)
    (by decide +kernel)

private theorem hst_g14_4_47_61 : statsWU 289 108 51 = (711776, 121307290, 49533068, 24156898558) := groupStats_289_108_51
private def ivs_g14_4_47 : List AQInterval := [⟨61, 307, 2, 6122604, 6950000, 0, 0, 0⟩]
private def mask_g14_4_47 (i : Nat) : Bool := (i == 61)
private def pSt_g14_4_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (711776, 121307290, 49533068, 24156898558)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_47 : checkProfileCanon true 47 14 4 ivs_g14_4_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_47) (mask := mask_g14_4_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_61.symm)
    (by intro i hi; unfold mask_g14_4_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_47_61.symm)
    (by decide +kernel)

private theorem hst_g14_4_48_61 : statsWU 288 108 51 = (708760, 120435666, 49316722, 23904999222) := groupStats_288_108_51
private def ivs_g14_4_48 : List AQInterval := [⟨61, 308, 2, 6253675, 6950000, 0, 0, 0⟩]
private def mask_g14_4_48 (i : Nat) : Bool := (i == 61)
private def pSt_g14_4_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (708760, 120435666, 49316722, 23904999222)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_48 : checkProfileCanon true 48 14 4 ivs_g14_4_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_48) (mask := mask_g14_4_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_61.symm)
    (by intro i hi; unfold mask_g14_4_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_48_61.symm)
    (by decide +kernel)

private theorem hst_g14_4_49_55 : statsWU 161 57 27 = (115878, 10916402, 4252990, 1208862732) := groupStats_161_57_27
private def ivs_g14_4_49 : List AQInterval := [⟨55, 189, 1, 6384746, 6950000, 708184473, 615733276, 0⟩]
private def mask_g14_4_49 (i : Nat) : Bool := (i == 55)
private def pSt_g14_4_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (115878, 10916402, 4252990, 1208862732)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_49 : checkProfileCanon true 49 14 4 ivs_g14_4_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_49) (mask := mask_g14_4_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_55.symm)
    (by intro i hi; unfold mask_g14_4_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_49_55.symm)
    (by decide +kernel)

private theorem hst_g14_4_50_55 : statsWU 160 57 27 = (115010, 10776654, 4220188, 1186363304) := groupStats_160_57_27
private def ivs_g14_4_50 : List AQInterval := [⟨55, 191, 1, 6515817, 6950000, 0, 0, 0⟩]
private def mask_g14_4_50 (i : Nat) : Bool := (i == 55)
private def pSt_g14_4_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (115010, 10776654, 4220188, 1186363304)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_4_50 : checkProfileCanon true 50 14 4 ivs_g14_4_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_4) (ySt := yStLit) (pSt := pSt_g14_4_50) (mask := mask_g14_4_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_4_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_4_55.symm)
    (by intro i hi; unfold mask_g14_4_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_4_50_55.symm)
    (by decide +kernel)

theorem groupHi_14_4_ok (d : Nat) (hd1 : 10 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 14 4 ivs = true := by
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
  | 10 => exact ⟨ivs_g14_4_10, hpr_g14_4_10⟩
  | 11 => exact ⟨ivs_g14_4_11, hpr_g14_4_11⟩
  | 12 => exact ⟨ivs_g14_4_12, hpr_g14_4_12⟩
  | 13 => exact ⟨ivs_g14_4_13, hpr_g14_4_13⟩
  | 14 => exact ⟨ivs_g14_4_14, hpr_g14_4_14⟩
  | 15 => exact ⟨ivs_g14_4_15, hpr_g14_4_15⟩
  | 16 => exact ⟨ivs_g14_4_16, hpr_g14_4_16⟩
  | 17 => exact ⟨ivs_g14_4_17, hpr_g14_4_17⟩
  | 18 => exact ⟨ivs_g14_4_18, hpr_g14_4_18⟩
  | 19 => exact ⟨ivs_g14_4_19, hpr_g14_4_19⟩
  | 20 => exact ⟨ivs_g14_4_20, hpr_g14_4_20⟩
  | 21 => exact ⟨ivs_g14_4_21, hpr_g14_4_21⟩
  | 22 => exact ⟨ivs_g14_4_22, hpr_g14_4_22⟩
  | 23 => exact ⟨ivs_g14_4_23, hpr_g14_4_23⟩
  | 24 => exact ⟨ivs_g14_4_24, hpr_g14_4_24⟩
  | 25 => exact ⟨ivs_g14_4_25, hpr_g14_4_25⟩
  | 26 => exact ⟨ivs_g14_4_26, hpr_g14_4_26⟩
  | 27 => exact ⟨ivs_g14_4_27, hpr_g14_4_27⟩
  | 28 => exact ⟨ivs_g14_4_28, hpr_g14_4_28⟩
  | 29 => exact ⟨ivs_g14_4_29, hpr_g14_4_29⟩
  | 30 => exact ⟨ivs_g14_4_30, hpr_g14_4_30⟩
  | 31 => exact ⟨ivs_g14_4_31, hpr_g14_4_31⟩
  | 32 => exact ⟨ivs_g14_4_32, hpr_g14_4_32⟩
  | 33 => exact ⟨ivs_g14_4_33, hpr_g14_4_33⟩
  | 34 => exact ⟨ivs_g14_4_34, hpr_g14_4_34⟩
  | 35 => exact ⟨ivs_g14_4_35, hpr_g14_4_35⟩
  | 36 => exact ⟨ivs_g14_4_36, hpr_g14_4_36⟩
  | 37 => exact ⟨ivs_g14_4_37, hpr_g14_4_37⟩
  | 38 => exact ⟨ivs_g14_4_38, hpr_g14_4_38⟩
  | 39 => exact ⟨ivs_g14_4_39, hpr_g14_4_39⟩
  | 40 => exact ⟨ivs_g14_4_40, hpr_g14_4_40⟩
  | 41 => exact ⟨ivs_g14_4_41, hpr_g14_4_41⟩
  | 42 => exact ⟨ivs_g14_4_42, hpr_g14_4_42⟩
  | 43 => exact ⟨ivs_g14_4_43, hpr_g14_4_43⟩
  | 44 => exact ⟨ivs_g14_4_44, hpr_g14_4_44⟩
  | 45 => exact ⟨ivs_g14_4_45, hpr_g14_4_45⟩
  | 46 => exact ⟨ivs_g14_4_46, hpr_g14_4_46⟩
  | 47 => exact ⟨ivs_g14_4_47, hpr_g14_4_47⟩
  | 48 => exact ⟨ivs_g14_4_48, hpr_g14_4_48⟩
  | 49 => exact ⟨ivs_g14_4_49, hpr_g14_4_49⟩
  | 50 => exact ⟨ivs_g14_4_50, hpr_g14_4_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
