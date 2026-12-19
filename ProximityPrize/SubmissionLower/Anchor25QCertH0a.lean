import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup7
import ProximityPrize.SubmissionLower.AnchorRankGroup8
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

private abbrev pB_g2_1_a_0 := baseRank_56_24
private abbrev pT_g2_1_a_0 := tailRank_56_24
private theorem hpT_g2_1_a_0 : buildWUTables 56 24 = (pB_g2_1_a_0, pT_g2_1_a_0) := rank_eq_56_24
private abbrev pB_g2_1_a_1 := baseRank_66_27
private abbrev pT_g2_1_a_1 := tailRank_66_27
private theorem hpT_g2_1_a_1 : buildWUTables 66 27 = (pB_g2_1_a_1, pT_g2_1_a_1) := rank_eq_66_27
private abbrev pB_g2_1_a_8 := baseRank_86_42
private abbrev pT_g2_1_a_8 := tailRank_86_42
private theorem hpT_g2_1_a_8 : buildWUTables 86 42 = (pB_g2_1_a_8, pT_g2_1_a_8) := rank_eq_86_42
private abbrev pB_g2_1_a_18 := baseRank_118_47
private abbrev pT_g2_1_a_18 := tailRank_118_47
private theorem hpT_g2_1_a_18 : buildWUTables 118 47 = (pB_g2_1_a_18, pT_g2_1_a_18) := rank_eq_118_47
private abbrev pB_g2_1_a_19 := baseRank_206_91
private abbrev pT_g2_1_a_19 := tailRank_206_91
private theorem hpT_g2_1_a_19 : buildWUTables 206 91 = (pB_g2_1_a_19, pT_g2_1_a_19) := rank_eq_206_91
private abbrev pB_g2_1_a_23 := baseRank_108_50
private abbrev pT_g2_1_a_23 := tailRank_108_50
private theorem hpT_g2_1_a_23 : buildWUTables 108 50 = (pB_g2_1_a_23, pT_g2_1_a_23) := rank_eq_108_50
private abbrev pB_g2_1_a_27 := baseRank_278_133
private abbrev pT_g2_1_a_27 := tailRank_278_133
private theorem hpT_g2_1_a_27 : buildWUTables 278 133 = (pB_g2_1_a_27, pT_g2_1_a_27) := rank_eq_278_133
private abbrev pB_g2_1_a_32 := baseRank_296_136
private abbrev pT_g2_1_a_32 := tailRank_296_136
private theorem hpT_g2_1_a_32 : buildWUTables 296 136 = (pB_g2_1_a_32, pT_g2_1_a_32) := rank_eq_296_136
private def pTbl_g2_1_a (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g2_1_a_0, pT_g2_1_a_0)
  | 1 => (pB_g2_1_a_1, pT_g2_1_a_1)
  | 8 => (pB_g2_1_a_8, pT_g2_1_a_8)
  | 18 => (pB_g2_1_a_18, pT_g2_1_a_18)
  | 19 => (pB_g2_1_a_19, pT_g2_1_a_19)
  | 23 => (pB_g2_1_a_23, pT_g2_1_a_23)
  | 27 => (pB_g2_1_a_27, pT_g2_1_a_27)
  | 32 => (pB_g2_1_a_32, pT_g2_1_a_32)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g2_1_a_1_1 : statsWU 264 66 27 = (259840, 38475080, 11012512, 6888278600) := groupStats_264_66_27
private theorem hst_g2_1_a_1_18 : statsWU 443 118 47 = (1330560, 332892576, 100521992, 100135563552) := groupStats_443_118_47
private theorem hst_g2_1_a_1_23 : statsWU 368 108 50 = (947835, 199230905, 66392905, 49954329745) := groupStats_368_108_50
private def ivs_g2_1_a_1 : List AQInterval := [⟨18, 355, 27, 134795, 285724, 457320692443, 442252373510, 0⟩, ⟨23, 308, 25, 285725, 465042, 47500034205, 37699243271, 0⟩, ⟨1, 181, 0, 465043, 4490000, 0, 0, 1⟩]
private def mask_g2_1_a_1 (i : Nat) : Bool := (i == 1) || ((i == 18) || ((i == 23)))
private def pSt_g2_1_a_1 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (259840, 38475080, 11012512, 6888278600)
  | 18 => (1330560, 332892576, 100521992, 100135563552)
  | 23 => (947835, 199230905, 66392905, 49954329745)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_a_1 : checkProfileCanon true 1 2 1 ivs_g2_1_a_1 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a) (ySt := yStLit) (pSt := pSt_g2_1_a_1) (mask := mask_g2_1_a_1) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_a_1 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g2_1_a_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g2_1_a_18.symm | inr hi => subst hi; exact hpT_g2_1_a_23.symm)
    (by intro i hi; unfold mask_g2_1_a_1 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g2_1_a_1_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g2_1_a_1_18.symm | inr hi => subst hi; exact hst_g2_1_a_1_23.symm)
    (by decide +kernel)

private theorem hst_g2_1_a_2_1 : statsWU 263 66 27 = (258720, 38179400, 10964086, 6810219080) := groupStats_263_66_27
private theorem hst_g2_1_a_2_18 : statsWU 442 118 47 = (1327104, 331361568, 100255296, 99457327008) := groupStats_442_118_47
private theorem hst_g2_1_a_2_23 : statsWU 367 108 50 = (944826, 198123593, 66177294, 49546838929) := groupStats_367_108_50
private def ivs_g2_1_a_2 : List AQInterval := [⟨18, 369, 26, 265866, 390327, 168453591163, 154099995043, 0⟩, ⟨23, 311, 22, 390328, 563701, 0, 0, 1⟩, ⟨23, 331, 20, 563702, 828116, 12041609953, 4443861815, 0⟩, ⟨1, 181, 0, 828117, 4490000, 0, 0, 0⟩]
private def mask_g2_1_a_2 (i : Nat) : Bool := (i == 1) || ((i == 18) || ((i == 23)))
private def pSt_g2_1_a_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (258720, 38179400, 10964086, 6810219080)
  | 18 => (1327104, 331361568, 100255296, 99457327008)
  | 23 => (944826, 198123593, 66177294, 49546838929)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_a_2 : checkProfileCanon true 2 2 1 ivs_g2_1_a_2 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a) (ySt := yStLit) (pSt := pSt_g2_1_a_2) (mask := mask_g2_1_a_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_a_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g2_1_a_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g2_1_a_18.symm | inr hi => subst hi; exact hpT_g2_1_a_23.symm)
    (by intro i hi; unfold mask_g2_1_a_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g2_1_a_2_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g2_1_a_2_18.symm | inr hi => subst hi; exact hst_g2_1_a_2_23.symm)
    (by decide +kernel)

private theorem hst_g2_1_a_3_0 : statsWU 177 56 24 = (123750, 12625525, 4442300, 1528932625) := groupStats_177_56_24
private theorem hst_g2_1_a_3_8 : statsWU 281 86 42 = (462465, 74607150, 25808084, 14311729560) := groupStats_281_86_42
private theorem hst_g2_1_a_3_19 : statsWU 741 206 91 = (6819408, 2868043972, 910269206, 1444471205332) := groupStats_741_206_91
private theorem hst_g2_1_a_3_23 : statsWU 366 108 50 = (941817, 197019290, 65961683, 49141559728) := groupStats_366_108_50
private def ivs_g2_1_a_3 : List AQInterval := [⟨19, 656, 43, 396937, 490589, 0, 0, 1⟩, ⟨23, 322, 20, 490590, 702496, 0, 0, 1⟩, ⟨8, 259, 14, 702497, 994344, 4225633907, 1671638626, 0⟩, ⟨0, 117, 0, 994345, 4490000, 0, 0, 0⟩]
private def mask_g2_1_a_3 (i : Nat) : Bool := (i == 0) || ((i == 8) || ((i == 19) || ((i == 23))))
private def pSt_g2_1_a_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (123750, 12625525, 4442300, 1528932625)
  | 8 => (462465, 74607150, 25808084, 14311729560)
  | 19 => (6819408, 2868043972, 910269206, 1444471205332)
  | 23 => (941817, 197019290, 65961683, 49141559728)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_a_3 : checkProfileCanon true 3 2 1 ivs_g2_1_a_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a) (ySt := yStLit) (pSt := pSt_g2_1_a_3) (mask := mask_g2_1_a_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_a_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g2_1_a_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g2_1_a_8.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g2_1_a_19.symm | inr hi => subst hi; exact hpT_g2_1_a_23.symm)
    (by intro i hi; unfold mask_g2_1_a_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g2_1_a_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g2_1_a_3_8.symm | inr hi => cases hi with | inl h => subst h; exact hst_g2_1_a_3_19.symm | inr hi => subst hi; exact hst_g2_1_a_3_23.symm)
    (by decide +kernel)

private theorem hst_g2_1_a_4_0 : statsWU 176 56 24 = (122925, 12479500, 4411900, 1503086200) := groupStats_176_56_24
private theorem hst_g2_1_a_4_8 : statsWU 280 86 42 = (460530, 74063415, 25697488, 14158940025) := groupStats_280_86_42
private theorem hst_g2_1_a_4_23 : statsWU 365 108 50 = (938808, 195917996, 65746072, 48738486124) := groupStats_365_108_50
private theorem hst_g2_1_a_4_27 : statsWU 1000 278 133 = (16864168, 9572132081, 3055905644, 6504926110269) := groupStats_1000_278_133
private theorem hst_g2_1_a_4_32 : statsWU 1052 296 136 = (19961585, 11935880866, 3841737012, 8536473009890) := groupStats_1052_296_136
private def ivs_g2_1_a_4 : List AQInterval := [⟨32, 937, 56, 528008, 573714, 0, 0, 1⟩, ⟨27, 895, 53, 573715, 652507, 0, 0, 2⟩, ⟨23, 332, 18, 652508, 895514, 0, 0, 2⟩, ⟨8, 221, 6, 895515, 1306504, 282605091923, 281656831539, 0⟩, ⟨0, 107, 0, 1306505, 4490000, 0, 0, 0⟩]
private def mask_g2_1_a_4 (i : Nat) : Bool := (i == 0) || ((i == 8) || ((i == 23) || ((i == 27) || ((i == 32)))))
private def pSt_g2_1_a_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (122925, 12479500, 4411900, 1503086200)
  | 8 => (460530, 74063415, 25697488, 14158940025)
  | 23 => (938808, 195917996, 65746072, 48738486124)
  | 27 => (16864168, 9572132081, 3055905644, 6504926110269)
  | 32 => (19961585, 11935880866, 3841737012, 8536473009890)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_a_4 : checkProfileCanon true 4 2 1 ivs_g2_1_a_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a) (ySt := yStLit) (pSt := pSt_g2_1_a_4) (mask := mask_g2_1_a_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_a_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g2_1_a_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g2_1_a_8.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g2_1_a_23.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g2_1_a_27.symm | inr hi => subst hi; exact hpT_g2_1_a_32.symm)
    (by intro i hi; unfold mask_g2_1_a_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g2_1_a_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g2_1_a_4_8.symm | inr hi => cases hi with | inl h => subst h; exact hst_g2_1_a_4_23.symm | inr hi => cases hi with | inl h => subst h; exact hst_g2_1_a_4_27.symm | inr hi => subst hi; exact hst_g2_1_a_4_32.symm)
    (by decide +kernel)

theorem groupHi_2_1_a_ok (d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ 4) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 2 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => exact ⟨ivs_g2_1_a_1, hpr_g2_1_a_1⟩
  | 2 => exact ⟨ivs_g2_1_a_2, hpr_g2_1_a_2⟩
  | 3 => exact ⟨ivs_g2_1_a_3, hpr_g2_1_a_3⟩
  | 4 => exact ⟨ivs_g2_1_a_4, hpr_g2_1_a_4⟩
  | _ + 5 => omega

end Koala7000.Anchor25QCert
