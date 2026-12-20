import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup38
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

private abbrev pB_g8_3_0 := baseRank_63_29
private abbrev pT_g8_3_0 := tailRank_63_29
private theorem hpT_g8_3_0 : buildWUTables 63 29 = (pB_g8_3_0, pT_g8_3_0) := rank_eq_63_29
private abbrev pB_g8_3_5 := baseRank_80_40
private abbrev pT_g8_3_5 := tailRank_80_40
private theorem hpT_g8_3_5 : buildWUTables 80 40 = (pB_g8_3_5, pT_g8_3_5) := rank_eq_80_40
private abbrev pB_g8_3_6 := baseRank_69_35
private abbrev pT_g8_3_6 := tailRank_69_35
private theorem hpT_g8_3_6 : buildWUTables 69 35 = (pB_g8_3_6, pT_g8_3_6) := rank_eq_69_35
private abbrev pB_g8_3_13 := baseRank_72_33
private abbrev pT_g8_3_13 := tailRank_72_33
private theorem hpT_g8_3_13 : buildWUTables 72 33 = (pB_g8_3_13, pT_g8_3_13) := rank_eq_72_33
private abbrev pB_g8_3_14 := baseRank_71_33
private abbrev pT_g8_3_14 := tailRank_71_33
private theorem hpT_g8_3_14 : buildWUTables 71 33 = (pB_g8_3_14, pT_g8_3_14) := rank_eq_71_33
private abbrev pB_g8_3_19 := baseRank_76_35
private abbrev pT_g8_3_19 := tailRank_76_35
private theorem hpT_g8_3_19 : buildWUTables 76 35 = (pB_g8_3_19, pT_g8_3_19) := rank_eq_76_35
private abbrev pB_g8_3_20 := baseRank_75_35
private abbrev pT_g8_3_20 := tailRank_75_35
private theorem hpT_g8_3_20 : buildWUTables 75 35 = (pB_g8_3_20, pT_g8_3_20) := rank_eq_75_35
private abbrev pB_g8_3_36 := baseRank_92_44
private abbrev pT_g8_3_36 := tailRank_92_44
private theorem hpT_g8_3_36 : buildWUTables 92 44 = (pB_g8_3_36, pT_g8_3_36) := rank_eq_92_44
private abbrev pB_g8_3_42 := baseRank_95_44
private abbrev pT_g8_3_42 := tailRank_95_44
private theorem hpT_g8_3_42 : buildWUTables 95 44 = (pB_g8_3_42, pT_g8_3_42) := rank_eq_95_44
private abbrev pB_g8_3_44 := baseRank_104_48
private abbrev pT_g8_3_44 := tailRank_104_48
private theorem hpT_g8_3_44 : buildWUTables 104 48 = (pB_g8_3_44, pT_g8_3_44) := rank_eq_104_48
private abbrev pB_g8_3_51 := baseRank_85_40
private abbrev pT_g8_3_51 := tailRank_85_40
private theorem hpT_g8_3_51 : buildWUTables 85 40 = (pB_g8_3_51, pT_g8_3_51) := rank_eq_85_40
private abbrev pB_g8_3_56 := baseRank_50_22
private abbrev pT_g8_3_56 := tailRank_50_22
private theorem hpT_g8_3_56 : buildWUTables 50 22 = (pB_g8_3_56, pT_g8_3_56) := rank_eq_50_22
private abbrev pB_g8_3_58 := baseRank_83_39
private abbrev pT_g8_3_58 := tailRank_83_39
private theorem hpT_g8_3_58 : buildWUTables 83 39 = (pB_g8_3_58, pT_g8_3_58) := rank_eq_83_39
private abbrev pB_g8_3_80 := baseRank_73_37
private abbrev pT_g8_3_80 := tailRank_73_37
private theorem hpT_g8_3_80 : buildWUTables 73 37 = (pB_g8_3_80, pT_g8_3_80) := rank_eq_73_37
private abbrev pB_g8_3_81 := baseRank_79_40
private abbrev pT_g8_3_81 := tailRank_79_40
private theorem hpT_g8_3_81 : buildWUTables 79 40 = (pB_g8_3_81, pT_g8_3_81) := rank_eq_79_40
private def pTbl_g8_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g8_3_0, pT_g8_3_0)
  | 5 => (pB_g8_3_5, pT_g8_3_5)
  | 6 => (pB_g8_3_6, pT_g8_3_6)
  | 13 => (pB_g8_3_13, pT_g8_3_13)
  | 14 => (pB_g8_3_14, pT_g8_3_14)
  | 19 => (pB_g8_3_19, pT_g8_3_19)
  | 20 => (pB_g8_3_20, pT_g8_3_20)
  | 36 => (pB_g8_3_36, pT_g8_3_36)
  | 42 => (pB_g8_3_42, pT_g8_3_42)
  | 44 => (pB_g8_3_44, pT_g8_3_44)
  | 51 => (pB_g8_3_51, pT_g8_3_51)
  | 56 => (pB_g8_3_56, pT_g8_3_56)
  | 58 => (pB_g8_3_58, pT_g8_3_58)
  | 80 => (pB_g8_3_80, pT_g8_3_80)
  | 81 => (pB_g8_3_81, pT_g8_3_81)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_3_5_14 : statsWU 269 71 33 = (310947, 47193887, 14338854, 8622320525) := groupStats_269_71_33
private def ivs_g8_3_5 : List AQInterval := [⟨14, 227, 4, 638202, 2547499, 24317580683, 23250060943, 0⟩, ⟨14, 212, 2, 2547500, 6950000, 0, 0, 0⟩]
private def mask_g8_3_5 (i : Nat) : Bool := (i == 14)
private def pSt_g8_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (310947, 47193887, 14338854, 8622320525)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_5 : checkProfileCanon true 5 8 3 ivs_g8_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_5) (mask := mask_g8_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_14.symm)
    (by intro i hi; unfold mask_g8_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_5_14.symm)
    (by decide +kernel)

private theorem hst_g8_3_6_14 : statsWU 268 71 33 = (309621, 46837193, 14276447, 8526369839) := groupStats_268_71_33
private def ivs_g8_3_6 : List AQInterval := [⟨14, 229, 4, 769273, 2664211, 6108380085, 5359981081, 0⟩, ⟨14, 214, 2, 2664212, 6950000, 0, 0, 0⟩]
private def mask_g8_3_6 (i : Nat) : Bool := (i == 14)
private def pSt_g8_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (309621, 46837193, 14276447, 8526369839)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_6 : checkProfileCanon true 6 8 3 ivs_g8_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_6) (mask := mask_g8_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_14.symm)
    (by intro i hi; unfold mask_g8_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_6_14.symm)
    (by decide +kernel)

private theorem hst_g8_3_7_14 : statsWU 267 71 33 = (308295, 46481825, 14214040, 8431131215) := groupStats_267_71_33
private def ivs_g8_3_7 : List AQInterval := [⟨14, 234, 4, 900344, 2748604, 3795805857, 3059720675, 0⟩, ⟨14, 215, 2, 2748605, 6950000, 0, 0, 0⟩]
private def mask_g8_3_7 (i : Nat) : Bool := (i == 14)
private def pSt_g8_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (308295, 46481825, 14214040, 8431131215)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_7 : checkProfileCanon true 7 8 3 ivs_g8_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_7) (mask := mask_g8_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_14.symm)
    (by intro i hi; unfold mask_g8_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_7_14.symm)
    (by decide +kernel)

private theorem hst_g8_3_8_14 : statsWU 266 71 33 = (306969, 46127783, 14151633, 8336602001) := groupStats_266_71_33
private def ivs_g8_3_8 : List AQInterval := [⟨14, 238, 4, 1031415, 2727246, 367447593, 0, 0⟩, ⟨14, 216, 2, 2727247, 6950000, 0, 0, 0⟩]
private def mask_g8_3_8 (i : Nat) : Bool := (i == 14)
private def pSt_g8_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (306969, 46127783, 14151633, 8336602001)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_8 : checkProfileCanon true 8 8 3 ivs_g8_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_8) (mask := mask_g8_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_14.symm)
    (by intro i hi; unfold mask_g8_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_8_14.symm)
    (by decide +kernel)

private theorem hst_g8_3_9_14 : statsWU 265 71 33 = (305643, 45775067, 14089226, 8242779545) := groupStats_265_71_33
private def ivs_g8_3_9 : List AQInterval := [⟨14, 230, 4, 1162486, 2090565, 0, 0, 0⟩, ⟨14, 234, 3, 2090566, 4525671, 18500091403, 17906787101, 0⟩, ⟨14, 228, 2, 4525672, 6950000, 0, 0, 0⟩]
private def mask_g8_3_9 (i : Nat) : Bool := (i == 14)
private def pSt_g8_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (305643, 45775067, 14089226, 8242779545)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_9 : checkProfileCanon true 9 8 3 ivs_g8_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_9) (mask := mask_g8_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_14.symm)
    (by intro i hi; unfold mask_g8_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_9_14.symm)
    (by decide +kernel)

private theorem hst_g8_3_10_5 : statsWU 274 80 40 = (395035, 61785155, 20533620, 11536576925) := groupStats_274_80_40
private def ivs_g8_3_10 : List AQInterval := [⟨5, 244, 4, 1293557, 2465421, 35216235956, 33465251495, 0⟩, ⟨5, 224, 2, 2465422, 4618935, 210543234657, 209978014252, 0⟩, ⟨5, 237, 2, 4618936, 6950000, 0, 0, 0⟩]
private def mask_g8_3_10 (i : Nat) : Bool := (i == 5)
private def pSt_g8_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (395035, 61785155, 20533620, 11536576925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_10 : checkProfileCanon true 10 8 3 ivs_g8_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_10) (mask := mask_g8_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_5.symm)
    (by intro i hi; unfold mask_g8_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_10_5.symm)
    (by decide +kernel)

private theorem hst_g8_3_11_5 : statsWU 273 80 40 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_40
private def ivs_g8_3_11 : List AQInterval := [⟨5, 248, 4, 1424628, 2621575, 17978520836, 16720850725, 0⟩, ⟨5, 227, 2, 2621576, 4845959, 206567264202, 205824126627, 0⟩, ⟨5, 240, 2, 4845960, 6950000, 0, 0, 0⟩]
private def mask_g8_3_11 (i : Nat) : Bool := (i == 5)
private def pSt_g8_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_11 : checkProfileCanon true 11 8 3 ivs_g8_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_11) (mask := mask_g8_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_5.symm)
    (by intro i hi; unfold mask_g8_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_11_5.symm)
    (by decide +kernel)

private theorem hst_g8_3_12_5 : statsWU 272 80 40 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_40
private def ivs_g8_3_12 : List AQInterval := [⟨5, 252, 4, 1555699, 2742151, 4843272286, 3883283122, 0⟩, ⟨5, 227, 2, 2742152, 4897406, 183880660036, 183338145398, 0⟩, ⟨5, 240, 2, 4897407, 6950000, 0, 0, 0⟩]
private def mask_g8_3_12 (i : Nat) : Bool := (i == 5)
private def pSt_g8_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_12 : checkProfileCanon true 12 8 3 ivs_g8_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_12) (mask := mask_g8_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_5.symm)
    (by intro i hi; unfold mask_g8_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_12_5.symm)
    (by decide +kernel)

private theorem hst_g8_3_13_51 : statsWU 287 85 40 = (463013, 75983168, 25523525, 14867762350) := groupStats_287_85_40
private def ivs_g8_3_13 : List AQInterval := [⟨51, 263, 4, 1686770, 2711957, 53782478626, 51399689538, 0⟩, ⟨51, 262, 3, 2711958, 4309875, 74696456460, 73336832495, 0⟩, ⟨51, 247, 2, 4309876, 6950000, 0, 0, 0⟩]
private def mask_g8_3_13 (i : Nat) : Bool := (i == 51)
private def pSt_g8_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (463013, 75983168, 25523525, 14867762350)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_13 : checkProfileCanon true 13 8 3 ivs_g8_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_13) (mask := mask_g8_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_51.symm)
    (by intro i hi; unfold mask_g8_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_13_51.symm)
    (by decide +kernel)

private theorem hst_g8_3_14_51 : statsWU 286 85 40 = (461127, 75441886, 25417130, 14712414416) := groupStats_286_85_40
private def ivs_g8_3_14 : List AQInterval := [⟨51, 267, 4, 1817841, 2909884, 27830486355, 26263026032, 0⟩, ⟨51, 267, 3, 2909885, 4602800, 56828362011, 55817766453, 0⟩, ⟨51, 249, 2, 4602801, 6950000, 0, 0, 0⟩]
private def mask_g8_3_14 (i : Nat) : Bool := (i == 51)
private def pSt_g8_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (461127, 75441886, 25417130, 14712414416)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_14 : checkProfileCanon true 14 8 3 ivs_g8_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_14) (mask := mask_g8_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_51.symm)
    (by intro i hi; unfold mask_g8_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_14_51.symm)
    (by decide +kernel)

private theorem hst_g8_3_15_51 : statsWU 285 85 40 = (459241, 74902490, 25310735, 14558147160) := groupStats_285_85_40
private def ivs_g8_3_15 : List AQInterval := [⟨51, 271, 4, 1948912, 3054851, 10148493385, 9012067421, 0⟩, ⟨51, 270, 3, 3054852, 4782881, 39121532742, 38208139641, 0⟩, ⟨51, 250, 2, 4782882, 6950000, 0, 0, 0⟩]
private def mask_g8_3_15 (i : Nat) : Bool := (i == 51)
private def pSt_g8_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (459241, 74902490, 25310735, 14558147160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_15 : checkProfileCanon true 15 8 3 ivs_g8_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_15) (mask := mask_g8_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_51.symm)
    (by intro i hi; unfold mask_g8_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_15_51.symm)
    (by decide +kernel)

private theorem hst_g8_3_16_51 : statsWU 284 85 40 = (457355, 74364980, 25204340, 14404956810) := groupStats_284_85_40
private def ivs_g8_3_16 : List AQInterval := [⟨51, 275, 4, 2079983, 3124062, 0, 0, 0⟩, ⟨51, 271, 3, 3124063, 4824846, 31357297774, 30428828171, 0⟩, ⟨51, 251, 2, 4824847, 6950000, 0, 0, 0⟩]
private def mask_g8_3_16 (i : Nat) : Bool := (i == 51)
private def pSt_g8_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (457355, 74364980, 25204340, 14404956810)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_16 : checkProfileCanon true 16 8 3 ivs_g8_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_16) (mask := mask_g8_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_51.symm)
    (by intro i hi; unfold mask_g8_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_16_51.symm)
    (by decide +kernel)

private theorem hst_g8_3_17_5 : statsWU 267 80 40 = (383268, 58596298, 19907960, 10672349610) := groupStats_267_80_40
private theorem hst_g8_3_17_51 : statsWU 283 85 40 = (455469, 73829356, 25097945, 14252839594) := groupStats_283_85_40
private theorem hst_g8_3_17_56 : statsWU 163 50 22 = (92713, 8677003, 2980294, 966617067) := groupStats_163_50_22
private def ivs_g8_3_17 : List AQInterval := [⟨51, 272, 4, 2211054, 2599542, 0, 0, 0⟩, ⟨5, 245, 3, 2599543, 3664670, 74726466100, 72744694518, 0⟩, ⟨56, 148, 1, 3664671, 6557970, 38612163206, 38540873069, 0⟩, ⟨5, 259, 2, 6557971, 6950000, 0, 0, 0⟩]
private def mask_g8_3_17 (i : Nat) : Bool := (i == 5) || ((i == 51) || ((i == 56)))
private def pSt_g8_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (383268, 58596298, 19907960, 10672349610)
  | 51 => (455469, 73829356, 25097945, 14252839594)
  | 56 => (92713, 8677003, 2980294, 966617067)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_17 : checkProfileCanon true 17 8 3 ivs_g8_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_17) (mask := mask_g8_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_51.symm | inr hi => subst hi; exact hpT_g8_3_56.symm)
    (by intro i hi; unfold mask_g8_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_17_51.symm | inr hi => subst hi; exact hst_g8_3_17_56.symm)
    (by decide +kernel)

private theorem hst_g8_3_18_36 : statsWU 287 92 44 = (533610, 88439610, 31799010, 17360032620) := groupStats_287_92_44
private def ivs_g8_3_18 : List AQInterval := [⟨36, 282, 4, 2342125, 3298866, 25055245898, 23707321039, 0⟩, ⟨36, 277, 3, 3298867, 4961898, 62817391828, 61631460349, 0⟩, ⟨36, 256, 2, 4961899, 6950000, 0, 0, 0⟩]
private def mask_g8_3_18 (i : Nat) : Bool := (i == 36)
private def pSt_g8_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (533610, 88439610, 31799010, 17360032620)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_18 : checkProfileCanon true 18 8 3 ivs_g8_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_18) (mask := mask_g8_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_36.symm)
    (by intro i hi; unfold mask_g8_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_18_36.symm)
    (by decide +kernel)

private theorem hst_g8_3_19_36 : statsWU 286 92 44 = (531405, 87806775, 31664250, 17178408975) := groupStats_286_92_44
private def ivs_g8_3_19 : List AQInterval := [⟨36, 286, 4, 2473196, 3446702, 1618585925, 285676137, 0⟩, ⟨36, 280, 3, 3446703, 5153496, 38165288371, 37100031018, 0⟩, ⟨36, 258, 2, 5153497, 6950000, 0, 0, 0⟩]
private def mask_g8_3_19 (i : Nat) : Bool := (i == 36)
private def pSt_g8_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (531405, 87806775, 31664250, 17178408975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_19 : checkProfileCanon true 19 8 3 ivs_g8_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_19) (mask := mask_g8_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_36.symm)
    (by intro i hi; unfold mask_g8_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_19_36.symm)
    (by decide +kernel)

private theorem hst_g8_3_20_6 : statsWU 249 69 35 = (271530, 38357130, 12180630, 6497680560) := groupStats_249_69_35
private theorem hst_g8_3_20_56 : statsWU 160 50 22 = (90712, 8352841, 2914330, 914101489) := groupStats_160_50_22
private def ivs_g8_3_20 : List AQInterval := [⟨6, 241, 3, 2604267, 4081361, 4410626438, 3900836591, 0⟩, ⟨56, 150, 1, 4081362, 6950000, 26686017868, 26618191223, 0⟩]
private def mask_g8_3_20 (i : Nat) : Bool := (i == 6) || ((i == 56))
private def pSt_g8_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (271530, 38357130, 12180630, 6497680560)
  | 56 => (90712, 8352841, 2914330, 914101489)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_20 : checkProfileCanon true 20 8 3 ivs_g8_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_20) (mask := mask_g8_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_6.symm | inr hi => subst hi; exact hpT_g8_3_56.symm)
    (by intro i hi; unfold mask_g8_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_20_6.symm | inr hi => subst hi; exact hst_g8_3_20_56.symm)
    (by decide +kernel)

private theorem hst_g8_3_21_5 : statsWU 263 80 40 = (376544, 56811076, 19550440, 10198364764) := groupStats_263_80_40
private theorem hst_g8_3_21_80 : statsWU 248 73 37 = (298775, 42336066, 14161232, 7158145652) := groupStats_248_73_37
private def ivs_g8_3_21 : List AQInterval := [⟨80, 244, 3, 2735338, 4325615, 17302841594, 16463116591, 0⟩, ⟨5, 246, 2, 4325616, 6950000, 0, 0, 0⟩]
private def mask_g8_3_21 (i : Nat) : Bool := (i == 5) || ((i == 80))
private def pSt_g8_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (376544, 56811076, 19550440, 10198364764)
  | 80 => (298775, 42336066, 14161232, 7158145652)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_21 : checkProfileCanon true 21 8 3 ivs_g8_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_21) (mask := mask_g8_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => subst hi; exact hpT_g8_3_80.symm)
    (by intro i hi; unfold mask_g8_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_21_5.symm | inr hi => subst hi; exact hst_g8_3_21_80.symm)
    (by decide +kernel)

private theorem hst_g8_3_22_5 : statsWU 262 80 40 = (374863, 56368973, 19461060, 10082091675) := groupStats_262_80_40
private theorem hst_g8_3_22_42 : statsWU 333 95 44 = (670410, 127084620, 41322660, 28807883130) := groupStats_333_95_44
private def ivs_g8_3_22 : List AQInterval := [⟨42, 328, 4, 2866409, 4376654, 18150676959, 16487912447, 0⟩, ⟨5, 247, 2, 4376655, 6950000, 0, 0, 0⟩]
private def mask_g8_3_22 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g8_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (374863, 56368973, 19461060, 10082091675)
  | 42 => (670410, 127084620, 41322660, 28807883130)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_22 : checkProfileCanon true 22 8 3 ivs_g8_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_22) (mask := mask_g8_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => subst hi; exact hpT_g8_3_42.symm)
    (by intro i hi; unfold mask_g8_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_22_5.symm | inr hi => subst hi; exact hst_g8_3_22_42.symm)
    (by decide +kernel)

private theorem hst_g8_3_23_5 : statsWU 261 80 40 = (373182, 55928551, 19371680, 9966701111) := groupStats_261_80_40
private theorem hst_g8_3_23_44 : statsWU 332 104 48 = (784833, 150030650, 52825136, 34028584394) := groupStats_332_104_48
private def ivs_g8_3_23 : List AQInterval := [⟨44, 329, 4, 2997480, 4470647, 89123648346, 82225565510, 0⟩, ⟨5, 247, 2, 4470648, 6950000, 0, 0, 0⟩]
private def mask_g8_3_23 (i : Nat) : Bool := (i == 5) || ((i == 44))
private def pSt_g8_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (373182, 55928551, 19371680, 9966701111)
  | 44 => (784833, 150030650, 52825136, 34028584394)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_23 : checkProfileCanon true 23 8 3 ivs_g8_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_23) (mask := mask_g8_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => subst hi; exact hpT_g8_3_44.symm)
    (by intro i hi; unfold mask_g8_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_23_5.symm | inr hi => subst hi; exact hst_g8_3_23_44.symm)
    (by decide +kernel)

private theorem hst_g8_3_24_5 : statsWU 260 80 40 = (371501, 55489810, 19282300, 9852189710) := groupStats_260_80_40
private theorem hst_g8_3_24_19 : statsWU 243 76 35 = (311472, 43569162, 15300768, 7235528958) := groupStats_243_76_35
private def ivs_g8_3_24 : List AQInterval := [⟨19, 249, 3, 3128551, 4634614, 5289692805, 4661652863, 0⟩, ⟨5, 248, 2, 4634615, 6950000, 0, 0, 0⟩]
private def mask_g8_3_24 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g8_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371501, 55489810, 19282300, 9852189710)
  | 19 => (311472, 43569162, 15300768, 7235528958)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_24 : checkProfileCanon true 24 8 3 ivs_g8_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_24) (mask := mask_g8_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => subst hi; exact hpT_g8_3_19.symm)
    (by intro i hi; unfold mask_g8_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_24_5.symm | inr hi => subst hi; exact hst_g8_3_24_19.symm)
    (by decide +kernel)

private theorem hst_g8_3_25_5 : statsWU 259 80 40 = (369820, 55052750, 19192920, 9738554110) := groupStats_259_80_40
private theorem hst_g8_3_25_81 : statsWU 244 79 40 = (337020, 47548520, 17245420, 7940295340) := groupStats_244_79_40
private def ivs_g8_3_25 : List AQInterval := [⟨81, 255, 3, 3259622, 4956410, 0, 0, 0⟩, ⟨5, 248, 2, 4956411, 6950000, 0, 0, 0⟩]
private def mask_g8_3_25 (i : Nat) : Bool := (i == 5) || ((i == 81))
private def pSt_g8_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369820, 55052750, 19192920, 9738554110)
  | 81 => (337020, 47548520, 17245420, 7940295340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_25 : checkProfileCanon true 25 8 3 ivs_g8_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_25) (mask := mask_g8_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => subst hi; exact hpT_g8_3_81.symm)
    (by intro i hi; unfold mask_g8_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_25_5.symm | inr hi => subst hi; exact hst_g8_3_25_81.symm)
    (by decide +kernel)

private theorem hst_g8_3_26_5 : statsWU 258 80 40 = (368139, 54617371, 19103540, 9625790949) := groupStats_258_80_40
private def ivs_g8_3_26 : List AQInterval := [⟨5, 266, 3, 3390693, 4542033, 5971387458, 5241685233, 0⟩, ⟨5, 249, 2, 4542034, 6950000, 16030281576, 15580852645, 0⟩]
private def mask_g8_3_26 (i : Nat) : Bool := (i == 5)
private def pSt_g8_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (368139, 54617371, 19103540, 9625790949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_26 : checkProfileCanon true 26 8 3 ivs_g8_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_26) (mask := mask_g8_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_5.symm)
    (by intro i hi; unfold mask_g8_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_26_5.symm)
    (by decide +kernel)

private theorem hst_g8_3_27_5 : statsWU 257 80 40 = (366458, 54183673, 19014160, 9513896865) := groupStats_257_80_40
private def ivs_g8_3_27 : List AQInterval := [⟨5, 269, 3, 3521764, 4586711, 0, 0, 0⟩, ⟨5, 250, 2, 4586712, 6950000, 22840614373, 22385490361, 0⟩]
private def mask_g8_3_27 (i : Nat) : Bool := (i == 5)
private def pSt_g8_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (366458, 54183673, 19014160, 9513896865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_27 : checkProfileCanon true 27 8 3 ivs_g8_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_27) (mask := mask_g8_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_5.symm)
    (by intro i hi; unfold mask_g8_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_27_5.symm)
    (by decide +kernel)

private theorem hst_g8_3_28_5 : statsWU 256 80 40 = (364777, 53751656, 18924780, 9402868496) := groupStats_256_80_40
private theorem hst_g8_3_28_51 : statsWU 272 85 40 = (434723, 68061968, 23927600, 12649298270) := groupStats_272_85_40
private def ivs_g8_3_28 : List AQInterval := [⟨5, 270, 3, 3652835, 3678024, 0, 0, 0⟩, ⟨51, 280, 3, 3678025, 4681993, 35475486309, 34014211587, 0⟩, ⟨5, 250, 2, 4681994, 6950000, 7377211046, 6956188681, 0⟩]
private def mask_g8_3_28 (i : Nat) : Bool := (i == 5) || ((i == 51))
private def pSt_g8_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (364777, 53751656, 18924780, 9402868496)
  | 51 => (434723, 68061968, 23927600, 12649298270)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_28 : checkProfileCanon true 28 8 3 ivs_g8_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_28) (mask := mask_g8_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => subst hi; exact hpT_g8_3_51.symm)
    (by intro i hi; unfold mask_g8_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_28_5.symm | inr hi => subst hi; exact hst_g8_3_28_51.symm)
    (by decide +kernel)

private theorem hst_g8_3_29_51 : statsWU 271 85 40 = (432837, 67548976, 23821205, 12509764446) := groupStats_271_85_40
private def ivs_g8_3_29 : List AQInterval := [⟨51, 284, 3, 3783906, 4912968, 17652569039, 16783102350, 0⟩, ⟨51, 261, 2, 4912969, 6950000, 11229648033, 10752716038, 0⟩]
private def mask_g8_3_29 (i : Nat) : Bool := (i == 51)
private def pSt_g8_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (432837, 67548976, 23821205, 12509764446)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_29 : checkProfileCanon true 29 8 3 ivs_g8_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_29) (mask := mask_g8_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_51.symm)
    (by intro i hi; unfold mask_g8_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_29_51.symm)
    (by decide +kernel)

private theorem hst_g8_3_30_51 : statsWU 270 85 40 = (430951, 67037870, 23714810, 12371254720) := groupStats_270_85_40
private def ivs_g8_3_30 : List AQInterval := [⟨51, 287, 3, 3914977, 5079291, 532936746, 0, 0⟩, ⟨51, 262, 2, 5079292, 6950000, 0, 0, 0⟩]
private def mask_g8_3_30 (i : Nat) : Bool := (i == 51)
private def pSt_g8_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (430951, 67037870, 23714810, 12371254720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_30 : checkProfileCanon true 30 8 3 ivs_g8_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_30) (mask := mask_g8_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_51.symm)
    (by intro i hi; unfold mask_g8_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_30_51.symm)
    (by decide +kernel)

private theorem hst_g8_3_31_51 : statsWU 269 85 40 = (429065, 66528650, 23608415, 12233765320) := groupStats_269_85_40
private def ivs_g8_3_31 : List AQInterval := [⟨51, 290, 3, 4046048, 5083494, 0, 0, 0⟩, ⟨51, 262, 2, 5083495, 6950000, 0, 0, 0⟩]
private def mask_g8_3_31 (i : Nat) : Bool := (i == 51)
private def pSt_g8_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (429065, 66528650, 23608415, 12233765320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_31 : checkProfileCanon true 31 8 3 ivs_g8_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_31) (mask := mask_g8_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_51.symm)
    (by intro i hi; unfold mask_g8_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_31_51.symm)
    (by decide +kernel)

private theorem hst_g8_3_32_36 : statsWU 273 92 44 = (502740, 79780575, 29912370, 14930671665) := groupStats_273_92_44
private def ivs_g8_3_32 : List AQInterval := [⟨36, 299, 3, 4177119, 5647437, 3721988255, 2722133232, 0⟩, ⟨36, 265, 2, 5647438, 6950000, 0, 0, 0⟩]
private def mask_g8_3_32 (i : Nat) : Bool := (i == 36)
private def pSt_g8_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (502740, 79780575, 29912370, 14930671665)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_32 : checkProfileCanon true 32 8 3 ivs_g8_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_32) (mask := mask_g8_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_36.symm)
    (by intro i hi; unfold mask_g8_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_32_36.symm)
    (by decide +kernel)

private theorem hst_g8_3_33_36 : statsWU 272 92 44 = (500535, 79178610, 29777610, 14766335220) := groupStats_272_92_44
private def ivs_g8_3_33 : List AQInterval := [⟨36, 303, 3, 4308190, 5732294, 3289196962, 2280772463, 0⟩, ⟨36, 265, 2, 5732295, 6950000, 0, 0, 0⟩]
private def mask_g8_3_33 (i : Nat) : Bool := (i == 36)
private def pSt_g8_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (500535, 79178610, 29777610, 14766335220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_33 : checkProfileCanon true 33 8 3 ivs_g8_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_33) (mask := mask_g8_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_36.symm)
    (by intro i hi; unfold mask_g8_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_33_36.symm)
    (by decide +kernel)

private theorem hst_g8_3_34_36 : statsWU 271 92 44 = (498330, 78578850, 29642850, 14603200500) := groupStats_271_92_44
private def ivs_g8_3_34 : List AQInterval := [⟨36, 306, 3, 4439261, 5726646, 0, 0, 0⟩, ⟨36, 266, 2, 5726647, 6950000, 0, 0, 0⟩]
private def mask_g8_3_34 (i : Nat) : Bool := (i == 36)
private def pSt_g8_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (498330, 78578850, 29642850, 14603200500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_34 : checkProfileCanon true 34 8 3 ivs_g8_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_34) (mask := mask_g8_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_36.symm)
    (by intro i hi; unfold mask_g8_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_34_36.symm)
    (by decide +kernel)

private theorem hst_g8_3_35_36 : statsWU 270 92 44 = (496125, 77981295, 29508090, 14441263095) := groupStats_270_92_44
private def ivs_g8_3_35 : List AQInterval := [⟨36, 300, 3, 4570332, 5250403, 0, 0, 0⟩, ⟨36, 267, 2, 5250404, 6950000, 33822383324, 33210591066, 0⟩]
private def mask_g8_3_35 (i : Nat) : Bool := (i == 36)
private def pSt_g8_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (496125, 77981295, 29508090, 14441263095)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_35 : checkProfileCanon true 35 8 3 ivs_g8_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_35) (mask := mask_g8_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_36.symm)
    (by intro i hi; unfold mask_g8_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_35_36.symm)
    (by decide +kernel)

private theorem hst_g8_3_36_13 : statsWU 181 72 33 = (198560, 21387700, 9156710, 2679109900) := groupStats_181_72_33
private def ivs_g8_3_36 : List AQInterval := [⟨13, 212, 2, 4701403, 6950000, 0, 0, 0⟩]
private def mask_g8_3_36 (i : Nat) : Bool := (i == 13)
private def pSt_g8_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (198560, 21387700, 9156710, 2679109900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_36 : checkProfileCanon true 36 8 3 ivs_g8_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_36) (mask := mask_g8_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_13.symm)
    (by intro i hi; unfold mask_g8_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_36_13.symm)
    (by decide +kernel)

private theorem hst_g8_3_37_5 : statsWU 247 80 40 = (349648, 49939148, 18120360, 8442015620) := groupStats_247_80_40
private theorem hst_g8_3_37_13 : statsWU 180 72 33 = (197200, 21141540, 9091855, 2634554940) := groupStats_180_72_33
private def ivs_g8_3_37 : List AQInterval := [⟨13, 217, 2, 4832474, 6928498, 0, 0, 0⟩, ⟨5, 263, 2, 6928499, 6950000, 0, 0, 0⟩]
private def mask_g8_3_37 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g8_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (349648, 49939148, 18120360, 8442015620)
  | 13 => (197200, 21141540, 9091855, 2634554940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_37 : checkProfileCanon true 37 8 3 ivs_g8_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_37) (mask := mask_g8_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => subst hi; exact hpT_g8_3_13.symm)
    (by intro i hi; unfold mask_g8_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_37_5.symm | inr hi => subst hi; exact hst_g8_3_37_13.symm)
    (by decide +kernel)

private theorem hst_g8_3_38_20 : statsWU 185 75 35 = (219186, 24201480, 10535460, 3102007110) := groupStats_185_75_35
private def ivs_g8_3_38 : List AQInterval := [⟨20, 215, 2, 4963545, 6950000, 0, 0, 0⟩]
private def mask_g8_3_38 (i : Nat) : Bool := (i == 20)
private def pSt_g8_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (219186, 24201480, 10535460, 3102007110)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_38 : checkProfileCanon true 38 8 3 ivs_g8_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_38) (mask := mask_g8_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_20.symm)
    (by intro i hi; unfold mask_g8_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_38_20.symm)
    (by decide +kernel)

private theorem hst_g8_3_39_20 : statsWU 184 75 35 = (217710, 23928420, 10462050, 3051491010) := groupStats_184_75_35
private def ivs_g8_3_39 : List AQInterval := [⟨20, 219, 2, 5094616, 6950000, 0, 0, 0⟩]
private def mask_g8_3_39 (i : Nat) : Bool := (i == 20)
private def pSt_g8_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (217710, 23928420, 10462050, 3051491010)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_39 : checkProfileCanon true 39 8 3 ivs_g8_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_39) (mask := mask_g8_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_20.symm)
    (by intro i hi; unfold mask_g8_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_39_20.symm)
    (by decide +kernel)

private theorem hst_g8_3_40_5 : statsWU 244 80 40 = (344605, 48698570, 17852220, 8136830070) := groupStats_244_80_40
private theorem hst_g8_3_40_58 : statsWU 234 83 39 = (348300, 47706600, 18640140, 7673465100) := groupStats_234_83_39
private def ivs_g8_3_40 : List AQInterval := [⟨58, 257, 2, 5225687, 6498232, 61817600932, 60606307323, 0⟩, ⟨5, 258, 2, 6498233, 6950000, 0, 0, 0⟩]
private def mask_g8_3_40 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g8_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (344605, 48698570, 17852220, 8136830070)
  | 58 => (348300, 47706600, 18640140, 7673465100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_40 : checkProfileCanon true 40 8 3 ivs_g8_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_40) (mask := mask_g8_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => subst hi; exact hpT_g8_3_58.symm)
    (by intro i hi; unfold mask_g8_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_40_5.symm | inr hi => subst hi; exact hst_g8_3_40_58.symm)
    (by decide +kernel)

private theorem hst_g8_3_41_5 : statsWU 243 80 40 = (342924, 48288406, 17762840, 8036750054) := groupStats_243_80_40
private theorem hst_g8_3_41_58 : statsWU 233 83 39 = (346500, 47285400, 18541000, 7574904300) := groupStats_233_83_39
private def ivs_g8_3_41 : List AQInterval := [⟨58, 261, 2, 5356758, 6820711, 52342324313, 51426461732, 0⟩, ⟨5, 262, 2, 6820712, 6950000, 0, 0, 0⟩]
private def mask_g8_3_41 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g8_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342924, 48288406, 17762840, 8036750054)
  | 58 => (346500, 47285400, 18541000, 7574904300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_41 : checkProfileCanon true 41 8 3 ivs_g8_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_41) (mask := mask_g8_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_5.symm | inr hi => subst hi; exact hpT_g8_3_58.symm)
    (by intro i hi; unfold mask_g8_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_41_5.symm | inr hi => subst hi; exact hst_g8_3_41_58.symm)
    (by decide +kernel)

private theorem hst_g8_3_42_58 : statsWU 232 83 39 = (344700, 46866000, 18441860, 7477184100) := groupStats_232_83_39
private def ivs_g8_3_42 : List AQInterval := [⟨58, 261, 2, 5487829, 6950000, 19677848445, 19136525337, 0⟩]
private def mask_g8_3_42 (i : Nat) : Bool := (i == 58)
private def pSt_g8_3_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 58 => (344700, 46866000, 18441860, 7477184100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_42 : checkProfileCanon true 42 8 3 ivs_g8_3_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_42) (mask := mask_g8_3_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_58.symm)
    (by intro i hi; unfold mask_g8_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_42_58.symm)
    (by decide +kernel)

private theorem hst_g8_3_43_58 : statsWU 231 83 39 = (342900, 46448400, 18342720, 7380300900) := groupStats_231_83_39
private def ivs_g8_3_43 : List AQInterval := [⟨58, 260, 2, 5618900, 6950000, 0, 0, 0⟩]
private def mask_g8_3_43 (i : Nat) : Bool := (i == 58)
private def pSt_g8_3_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 58 => (342900, 46448400, 18342720, 7380300900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_43 : checkProfileCanon true 43 8 3 ivs_g8_3_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_43) (mask := mask_g8_3_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_58.symm)
    (by intro i hi; unfold mask_g8_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_43_58.symm)
    (by decide +kernel)

private theorem hst_g8_3_44_0 : statsWU 147 63 29 = (122325, 10824625, 4917520, 1106970725) := groupStats_147_63_29
private def ivs_g8_3_44 : List AQInterval := [⟨0, 163, 1, 5749971, 6950000, 31409416606, 31242511556, 0⟩]
private def mask_g8_3_44 (i : Nat) : Bool := (i == 0)
private def pSt_g8_3_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (122325, 10824625, 4917520, 1106970725)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_44 : checkProfileCanon true 44 8 3 ivs_g8_3_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_44) (mask := mask_g8_3_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_0.symm)
    (by intro i hi; unfold mask_g8_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_44_0.symm)
    (by decide +kernel)

private theorem hst_g8_3_45_0 : statsWU 146 63 29 = (121275, 10670275, 4873715, 1084281275) := groupStats_146_63_29
private def ivs_g8_3_45 : List AQInterval := [⟨0, 160, 1, 5881042, 6950000, 25362218990, 25368422463, 0⟩]
private def mask_g8_3_45 (i : Nat) : Bool := (i == 0)
private def pSt_g8_3_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (121275, 10670275, 4873715, 1084281275)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_45 : checkProfileCanon true 45 8 3 ivs_g8_3_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_45) (mask := mask_g8_3_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_0.symm)
    (by intro i hi; unfold mask_g8_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_45_0.symm)
    (by decide +kernel)

private theorem hst_g8_3_46_0 : statsWU 145 63 29 = (120225, 10516975, 4829910, 1061899475) := groupStats_145_63_29
private def ivs_g8_3_46 : List AQInterval := [⟨0, 159, 1, 6012113, 6950000, 17555087317, 17630956186, 0⟩]
private def mask_g8_3_46 (i : Nat) : Bool := (i == 0)
private def pSt_g8_3_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (120225, 10516975, 4829910, 1061899475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_46 : checkProfileCanon true 46 8 3 ivs_g8_3_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_46) (mask := mask_g8_3_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_0.symm)
    (by intro i hi; unfold mask_g8_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_46_0.symm)
    (by decide +kernel)

private theorem hst_g8_3_47_0 : statsWU 144 63 29 = (119175, 10364725, 4786105, 1039823225) := groupStats_144_63_29
private def ivs_g8_3_47 : List AQInterval := [⟨0, 159, 1, 6143184, 6950000, 5995097946, 5989136847, 0⟩]
private def mask_g8_3_47 (i : Nat) : Bool := (i == 0)
private def pSt_g8_3_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (119175, 10364725, 4786105, 1039823225)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_47 : checkProfileCanon true 47 8 3 ivs_g8_3_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_47) (mask := mask_g8_3_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_0.symm)
    (by intro i hi; unfold mask_g8_3_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_47_0.symm)
    (by decide +kernel)

private theorem hst_g8_3_48_0 : statsWU 143 63 29 = (118125, 10213525, 4742300, 1018050425) := groupStats_143_63_29
private def ivs_g8_3_48 : List AQInterval := [⟨0, 159, 1, 6274255, 6950000, 0, 0, 0⟩]
private def mask_g8_3_48 (i : Nat) : Bool := (i == 0)
private def pSt_g8_3_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (118125, 10213525, 4742300, 1018050425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_48 : checkProfileCanon true 48 8 3 ivs_g8_3_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_48) (mask := mask_g8_3_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_0.symm)
    (by intro i hi; unfold mask_g8_3_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_48_0.symm)
    (by decide +kernel)

private theorem hst_g8_3_49_0 : statsWU 142 63 29 = (117075, 10063375, 4698495, 996578975) := groupStats_142_63_29
private def ivs_g8_3_49 : List AQInterval := [⟨0, 159, 1, 6405326, 6950000, 0, 0, 0⟩]
private def mask_g8_3_49 (i : Nat) : Bool := (i == 0)
private def pSt_g8_3_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (117075, 10063375, 4698495, 996578975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_49 : checkProfileCanon true 49 8 3 ivs_g8_3_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_49) (mask := mask_g8_3_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_0.symm)
    (by intro i hi; unfold mask_g8_3_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_49_0.symm)
    (by decide +kernel)

private theorem hst_g8_3_50_0 : statsWU 141 63 29 = (116025, 9914275, 4654690, 975406775) := groupStats_141_63_29
private def ivs_g8_3_50 : List AQInterval := [⟨0, 159, 1, 6536397, 6950000, 0, 0, 0⟩]
private def mask_g8_3_50 (i : Nat) : Bool := (i == 0)
private def pSt_g8_3_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (116025, 9914275, 4654690, 975406775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_50 : checkProfileCanon true 50 8 3 ivs_g8_3_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_50) (mask := mask_g8_3_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_0.symm)
    (by intro i hi; unfold mask_g8_3_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_50_0.symm)
    (by decide +kernel)

theorem groupHi_8_3_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 8 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g8_3_5, hpr_g8_3_5⟩
  | 6 => exact ⟨ivs_g8_3_6, hpr_g8_3_6⟩
  | 7 => exact ⟨ivs_g8_3_7, hpr_g8_3_7⟩
  | 8 => exact ⟨ivs_g8_3_8, hpr_g8_3_8⟩
  | 9 => exact ⟨ivs_g8_3_9, hpr_g8_3_9⟩
  | 10 => exact ⟨ivs_g8_3_10, hpr_g8_3_10⟩
  | 11 => exact ⟨ivs_g8_3_11, hpr_g8_3_11⟩
  | 12 => exact ⟨ivs_g8_3_12, hpr_g8_3_12⟩
  | 13 => exact ⟨ivs_g8_3_13, hpr_g8_3_13⟩
  | 14 => exact ⟨ivs_g8_3_14, hpr_g8_3_14⟩
  | 15 => exact ⟨ivs_g8_3_15, hpr_g8_3_15⟩
  | 16 => exact ⟨ivs_g8_3_16, hpr_g8_3_16⟩
  | 17 => exact ⟨ivs_g8_3_17, hpr_g8_3_17⟩
  | 18 => exact ⟨ivs_g8_3_18, hpr_g8_3_18⟩
  | 19 => exact ⟨ivs_g8_3_19, hpr_g8_3_19⟩
  | 20 => exact ⟨ivs_g8_3_20, hpr_g8_3_20⟩
  | 21 => exact ⟨ivs_g8_3_21, hpr_g8_3_21⟩
  | 22 => exact ⟨ivs_g8_3_22, hpr_g8_3_22⟩
  | 23 => exact ⟨ivs_g8_3_23, hpr_g8_3_23⟩
  | 24 => exact ⟨ivs_g8_3_24, hpr_g8_3_24⟩
  | 25 => exact ⟨ivs_g8_3_25, hpr_g8_3_25⟩
  | 26 => exact ⟨ivs_g8_3_26, hpr_g8_3_26⟩
  | 27 => exact ⟨ivs_g8_3_27, hpr_g8_3_27⟩
  | 28 => exact ⟨ivs_g8_3_28, hpr_g8_3_28⟩
  | 29 => exact ⟨ivs_g8_3_29, hpr_g8_3_29⟩
  | 30 => exact ⟨ivs_g8_3_30, hpr_g8_3_30⟩
  | 31 => exact ⟨ivs_g8_3_31, hpr_g8_3_31⟩
  | 32 => exact ⟨ivs_g8_3_32, hpr_g8_3_32⟩
  | 33 => exact ⟨ivs_g8_3_33, hpr_g8_3_33⟩
  | 34 => exact ⟨ivs_g8_3_34, hpr_g8_3_34⟩
  | 35 => exact ⟨ivs_g8_3_35, hpr_g8_3_35⟩
  | 36 => exact ⟨ivs_g8_3_36, hpr_g8_3_36⟩
  | 37 => exact ⟨ivs_g8_3_37, hpr_g8_3_37⟩
  | 38 => exact ⟨ivs_g8_3_38, hpr_g8_3_38⟩
  | 39 => exact ⟨ivs_g8_3_39, hpr_g8_3_39⟩
  | 40 => exact ⟨ivs_g8_3_40, hpr_g8_3_40⟩
  | 41 => exact ⟨ivs_g8_3_41, hpr_g8_3_41⟩
  | 42 => exact ⟨ivs_g8_3_42, hpr_g8_3_42⟩
  | 43 => exact ⟨ivs_g8_3_43, hpr_g8_3_43⟩
  | 44 => exact ⟨ivs_g8_3_44, hpr_g8_3_44⟩
  | 45 => exact ⟨ivs_g8_3_45, hpr_g8_3_45⟩
  | 46 => exact ⟨ivs_g8_3_46, hpr_g8_3_46⟩
  | 47 => exact ⟨ivs_g8_3_47, hpr_g8_3_47⟩
  | 48 => exact ⟨ivs_g8_3_48, hpr_g8_3_48⟩
  | 49 => exact ⟨ivs_g8_3_49, hpr_g8_3_49⟩
  | 50 => exact ⟨ivs_g8_3_50, hpr_g8_3_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
