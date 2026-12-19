import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup30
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

private abbrev pB_g10_1_2 := baseRank_61_30
private abbrev pT_g10_1_2 := tailRank_61_30
private theorem hpT_g10_1_2 : buildWUTables 61 30 = (pB_g10_1_2, pT_g10_1_2) := rank_eq_61_30
private abbrev pB_g10_1_8 := baseRank_78_42
private abbrev pT_g10_1_8 := tailRank_78_42
private theorem hpT_g10_1_8 : buildWUTables 78 42 = (pB_g10_1_8, pT_g10_1_8) := rank_eq_78_42
private abbrev pB_g10_1_9 := baseRank_94_48
private abbrev pT_g10_1_9 := tailRank_94_48
private theorem hpT_g10_1_9 : buildWUTables 94 48 = (pB_g10_1_9, pT_g10_1_9) := rank_eq_94_48
private abbrev pB_g10_1_12 := baseRank_90_46
private abbrev pT_g10_1_12 := tailRank_90_46
private theorem hpT_g10_1_12 : buildWUTables 90 46 = (pB_g10_1_12, pT_g10_1_12) := rank_eq_90_46
private abbrev pB_g10_1_13 := baseRank_83_42
private abbrev pT_g10_1_13 := tailRank_83_42
private theorem hpT_g10_1_13 : buildWUTables 83 42 = (pB_g10_1_13, pT_g10_1_13) := rank_eq_83_42
private abbrev pB_g10_1_16 := baseRank_98_52
private abbrev pT_g10_1_16 := tailRank_98_52
private theorem hpT_g10_1_16 : buildWUTables 98 52 = (pB_g10_1_16, pT_g10_1_16) := rank_eq_98_52
private def pTbl_g10_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (pB_g10_1_2, pT_g10_1_2)
  | 8 => (pB_g10_1_8, pT_g10_1_8)
  | 9 => (pB_g10_1_9, pT_g10_1_9)
  | 12 => (pB_g10_1_12, pT_g10_1_12)
  | 13 => (pB_g10_1_13, pT_g10_1_13)
  | 16 => (pB_g10_1_16, pT_g10_1_16)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_1_9_13 : statsWU 291 83 42 = (452403, 74940271, 24414110, 14847375529) := groupStats_291_83_42
private def ivs_g10_1_9 : List AQInterval := [⟨13, 252, 4, 1153547, 1784635, 0, 0, 0⟩, ⟨13, 250, 3, 1784636, 3308201, 160940602317, 159215516408, 0⟩, ⟨13, 191, 0, 3308202, 4490000, 608785519601, 609629229776, 0⟩]
private def mask_g10_1_9 (i : Nat) : Bool := (i == 13)
private def pSt_g10_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (452403, 74940271, 24414110, 14847375529)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_9 : checkProfileCanon true 9 10 1 ivs_g10_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_9) (mask := mask_g10_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_13.symm)
    (by intro i hi; unfold mask_g10_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_9_13.symm)
    (by decide +kernel)

private theorem hst_g10_1_10_8 : statsWU 274 78 42 = (377600, 58881200, 19147440, 10984393200) := groupStats_274_78_42
private def ivs_g10_1_10 : List AQInterval := [⟨8, 237, 3, 1284618, 2912745, 69019480493, 67294392687, 0⟩, ⟨8, 203, 1, 2912746, 4490000, 244562820688, 244410364654, 0⟩]
private def mask_g10_1_10 (i : Nat) : Bool := (i == 8)
private def pSt_g10_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (377600, 58881200, 19147440, 10984393200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_10 : checkProfileCanon true 10 10 1 ivs_g10_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_10) (mask := mask_g10_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_8.symm)
    (by intro i hi; unfold mask_g10_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_10_8.symm)
    (by decide +kernel)

private theorem hst_g10_1_11_8 : statsWU 273 78 42 = (376000, 58442800, 19064500, 10864271600) := groupStats_273_78_42
private def ivs_g10_1_11 : List AQInterval := [⟨8, 241, 3, 1415689, 3159032, 54259730787, 53387688874, 0⟩, ⟨8, 202, 1, 3159033, 4490000, 225498251620, 225389139543, 0⟩]
private def mask_g10_1_11 (i : Nat) : Bool := (i == 8)
private def pSt_g10_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376000, 58442800, 19064500, 10864271600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_11 : checkProfileCanon true 11 10 1 ivs_g10_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_11) (mask := mask_g10_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_8.symm)
    (by intro i hi; unfold mask_g10_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_11_8.symm)
    (by decide +kernel)

private theorem hst_g10_1_12_8 : statsWU 272 78 42 = (374400, 58006000, 18981560, 10745025200) := groupStats_272_78_42
private def ivs_g10_1_12 : List AQInterval := [⟨8, 244, 3, 1546760, 3347705, 40028325408, 39266390274, 0⟩, ⟨8, 190, 0, 3347706, 4490000, 422811581930, 423200656911, 0⟩]
private def mask_g10_1_12 (i : Nat) : Bool := (i == 8)
private def pSt_g10_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374400, 58006000, 18981560, 10745025200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_12 : checkProfileCanon true 12 10 1 ivs_g10_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_12) (mask := mask_g10_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_8.symm)
    (by intro i hi; unfold mask_g10_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_12_8.symm)
    (by decide +kernel)

private theorem hst_g10_1_13_8 : statsWU 271 78 42 = (372800, 57570800, 18898620, 10626650800) := groupStats_271_78_42
private def ivs_g10_1_13 : List AQInterval := [⟨8, 247, 3, 1677831, 3515789, 27698166810, 27025364130, 0⟩, ⟨8, 190, 0, 3515790, 4490000, 412303173369, 412265344319, 0⟩]
private def mask_g10_1_13 (i : Nat) : Bool := (i == 8)
private def pSt_g10_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (372800, 57570800, 18898620, 10626650800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_13 : checkProfileCanon true 13 10 1 ivs_g10_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_13) (mask := mask_g10_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_8.symm)
    (by intro i hi; unfold mask_g10_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_13_8.symm)
    (by decide +kernel)

private theorem hst_g10_1_14_8 : statsWU 270 78 42 = (371200, 57137200, 18815680, 10509145200) := groupStats_270_78_42
private def ivs_g10_1_14 : List AQInterval := [⟨8, 250, 3, 1808902, 3663609, 17154859993, 16359564779, 0⟩, ⟨8, 191, 0, 3663610, 4490000, 414420823394, 414388650947, 0⟩]
private def mask_g10_1_14 (i : Nat) : Bool := (i == 8)
private def pSt_g10_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (371200, 57137200, 18815680, 10509145200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_14 : checkProfileCanon true 14 10 1 ivs_g10_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_14) (mask := mask_g10_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_8.symm)
    (by intro i hi; unfold mask_g10_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_14_8.symm)
    (by decide +kernel)

private theorem hst_g10_1_15_8 : statsWU 269 78 42 = (369600, 56705200, 18732740, 10392505200) := groupStats_269_78_42
private def ivs_g10_1_15 : List AQInterval := [⟨8, 252, 3, 1939973, 3792506, 3645642196, 2962142648, 0⟩, ⟨8, 204, 1, 3792507, 4490000, 204944747603, 204867267576, 0⟩]
private def mask_g10_1_15 (i : Nat) : Bool := (i == 8)
private def pSt_g10_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (369600, 56705200, 18732740, 10392505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_15 : checkProfileCanon true 15 10 1 ivs_g10_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_15) (mask := mask_g10_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_8.symm)
    (by intro i hi; unfold mask_g10_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_15_8.symm)
    (by decide +kernel)

private theorem hst_g10_1_16_8 : statsWU 268 78 42 = (368000, 56274800, 18649800, 10276727600) := groupStats_268_78_42
private def ivs_g10_1_16 : List AQInterval := [⟨8, 256, 3, 2071044, 3886447, 1443988097, 851406123, 0⟩, ⟨8, 206, 1, 3886448, 4490000, 195061775270, 194931575183, 0⟩]
private def mask_g10_1_16 (i : Nat) : Bool := (i == 8)
private def pSt_g10_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (368000, 56274800, 18649800, 10276727600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_16 : checkProfileCanon true 16 10 1 ivs_g10_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_16) (mask := mask_g10_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_8.symm)
    (by intro i hi; unfold mask_g10_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_16_8.symm)
    (by decide +kernel)

private theorem hst_g10_1_17_8 : statsWU 267 78 42 = (366400, 55846000, 18566860, 10161809200) := groupStats_267_78_42
private def ivs_g10_1_17 : List AQInterval := [⟨8, 259, 3, 2202115, 3872771, 0, 0, 0⟩, ⟨8, 209, 1, 3872772, 4490000, 221235175815, 221022518586, 0⟩]
private def mask_g10_1_17 (i : Nat) : Bool := (i == 8)
private def pSt_g10_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (366400, 55846000, 18566860, 10161809200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_17 : checkProfileCanon true 17 10 1 ivs_g10_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_17) (mask := mask_g10_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_8.symm)
    (by intro i hi; unfold mask_g10_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_17_8.symm)
    (by decide +kernel)

private theorem hst_g10_1_18_8 : statsWU 266 78 42 = (364800, 55418800, 18483920, 10047746800) := groupStats_266_78_42
private def ivs_g10_1_18 : List AQInterval := [⟨8, 256, 3, 2333186, 3656210, 0, 0, 0⟩, ⟨8, 226, 2, 3656211, 4490000, 0, 0, 0⟩]
private def mask_g10_1_18 (i : Nat) : Bool := (i == 8)
private def pSt_g10_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (364800, 55418800, 18483920, 10047746800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_18 : checkProfileCanon true 18 10 1 ivs_g10_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_18) (mask := mask_g10_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_8.symm)
    (by intro i hi; unfold mask_g10_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_18_8.symm)
    (by decide +kernel)

private theorem hst_g10_1_19_8 : statsWU 265 78 42 = (363200, 54993200, 18400980, 9934537200) := groupStats_265_78_42
private def ivs_g10_1_19 : List AQInterval := [⟨8, 253, 3, 2464257, 3244953, 0, 0, 0⟩, ⟨8, 228, 2, 3244954, 4490000, 66389797486, 65896463481, 0⟩]
private def mask_g10_1_19 (i : Nat) : Bool := (i == 8)
private def pSt_g10_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (363200, 54993200, 18400980, 9934537200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_19 : checkProfileCanon true 19 10 1 ivs_g10_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_19) (mask := mask_g10_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_8.symm)
    (by intro i hi; unfold mask_g10_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_19_8.symm)
    (by decide +kernel)

private theorem hst_g10_1_20_13 : statsWU 280 83 42 = (432537, 69258595, 23318169, 13222217533) := groupStats_280_83_42
private def ivs_g10_1_20 : List AQInterval := [⟨13, 275, 3, 2595328, 4360421, 15311551707, 14609029605, 0⟩, ⟨13, 225, 1, 4360422, 4490000, 536793600391, 536498037359, 0⟩]
private def mask_g10_1_20 (i : Nat) : Bool := (i == 13)
private def pSt_g10_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (432537, 69258595, 23318169, 13222217533)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_20 : checkProfileCanon true 20 10 1 ivs_g10_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_20) (mask := mask_g10_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_13.symm)
    (by intro i hi; unfold mask_g10_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_20_13.symm)
    (by decide +kernel)

private theorem hst_g10_1_21_13 : statsWU 279 83 42 = (430731, 68752915, 23218538, 13080627133) := groupStats_279_83_42
private def ivs_g10_1_21 : List AQInterval := [⟨13, 278, 3, 2726399, 4459850, 0, 0, 0⟩, ⟨13, 228, 1, 4459851, 4490000, 546920587942, 546486558417, 0⟩]
private def mask_g10_1_21 (i : Nat) : Bool := (i == 13)
private def pSt_g10_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (430731, 68752915, 23218538, 13080627133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_21 : checkProfileCanon true 21 10 1 ivs_g10_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_21) (mask := mask_g10_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_13.symm)
    (by intro i hi; unfold mask_g10_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_21_13.symm)
    (by decide +kernel)

private theorem hst_g10_1_22_13 : statsWU 278 83 42 = (428925, 68249041, 23118907, 12940046287) := groupStats_278_83_42
private def ivs_g10_1_22 : List AQInterval := [⟨13, 282, 3, 2857470, 4463677, 0, 0, 0⟩, ⟨13, 242, 2, 4463678, 4490000, 29493159069, 29231986247, 0⟩]
private def mask_g10_1_22 (i : Nat) : Bool := (i == 13)
private def pSt_g10_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (428925, 68249041, 23118907, 12940046287)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_22 : checkProfileCanon true 22 10 1 ivs_g10_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_22) (mask := mask_g10_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_13.symm)
    (by intro i hi; unfold mask_g10_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_22_13.symm)
    (by decide +kernel)

private theorem hst_g10_1_23_2 : statsWU 187 61 30 = (156240, 16909136, 6163792, 2165828640) := groupStats_187_61_30
private def ivs_g10_1_23 : List AQInterval := [⟨2, 190, 2, 2988541, 3823082, 31370929977, 30802077737, 0⟩, ⟨2, 194, 2, 3823083, 4490000, 0, 0, 0⟩]
private def mask_g10_1_23 (i : Nat) : Bool := (i == 2)
private def pSt_g10_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (156240, 16909136, 6163792, 2165828640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_23 : checkProfileCanon true 23 10 1 ivs_g10_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_23) (mask := mask_g10_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_2.symm)
    (by intro i hi; unfold mask_g10_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_23_2.symm)
    (by decide +kernel)

private theorem hst_g10_1_24_2 : statsWU 186 61 30 = (155248, 16723632, 6123616, 2131139392) := groupStats_186_61_30
private def ivs_g10_1_24 : List AQInterval := [⟨2, 193, 2, 3119612, 4248291, 10431616781, 10242920133, 0⟩, ⟨2, 196, 2, 4248292, 4490000, 0, 0, 0⟩]
private def mask_g10_1_24 (i : Nat) : Bool := (i == 2)
private def pSt_g10_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (155248, 16723632, 6123616, 2131139392)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_24 : checkProfileCanon true 24 10 1 ivs_g10_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_24) (mask := mask_g10_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_2.symm)
    (by intro i hi; unfold mask_g10_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_24_2.symm)
    (by decide +kernel)

private theorem hst_g10_1_25_2 : statsWU 185 61 30 = (154256, 16539120, 6083440, 2096820160) := groupStats_185_61_30
private def ivs_g10_1_25 : List AQInterval := [⟨2, 195, 2, 3250683, 4395310, 0, 0, 0⟩, ⟨2, 198, 2, 4395311, 4490000, 0, 0, 0⟩]
private def mask_g10_1_25 (i : Nat) : Bool := (i == 2)
private def pSt_g10_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (154256, 16539120, 6083440, 2096820160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_25 : checkProfileCanon true 25 10 1 ivs_g10_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_25) (mask := mask_g10_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_2.symm)
    (by intro i hi; unfold mask_g10_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_25_2.symm)
    (by decide +kernel)

private theorem hst_g10_1_26_12 : statsWU 279 90 46 = (497260, 80183175, 29008635, 15305289855) := groupStats_279_90_46
private def ivs_g10_1_26 : List AQInterval := [⟨12, 283, 3, 3381754, 4490000, 0, 0, 0⟩]
private def mask_g10_1_26 (i : Nat) : Bool := (i == 12)
private def pSt_g10_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (497260, 80183175, 29008635, 15305289855)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_26 : checkProfileCanon true 26 10 1 ivs_g10_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_26) (mask := mask_g10_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_12.symm)
    (by intro i hi; unfold mask_g10_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_26_12.symm)
    (by decide +kernel)

private theorem hst_g10_1_27_12 : statsWU 278 90 46 = (495144, 79592811, 28882020, 15140578299) := groupStats_278_90_46
private def ivs_g10_1_27 : List AQInterval := [⟨12, 286, 3, 3512825, 4490000, 0, 0, 0⟩]
private def mask_g10_1_27 (i : Nat) : Bool := (i == 12)
private def pSt_g10_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (495144, 79592811, 28882020, 15140578299)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_27 : checkProfileCanon true 27 10 1 ivs_g10_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_27) (mask := mask_g10_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_12.symm)
    (by intro i hi; unfold mask_g10_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_27_12.symm)
    (by decide +kernel)

private theorem hst_g10_1_28_9 : statsWU 274 94 48 = (525312, 83870400, 31949472, 15766653888) := groupStats_274_94_48
private def ivs_g10_1_28 : List AQInterval := [⟨9, 282, 3, 3643896, 4490000, 0, 0, 0⟩]
private def mask_g10_1_28 (i : Nat) : Bool := (i == 9)
private def pSt_g10_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (525312, 83870400, 31949472, 15766653888)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_28 : checkProfileCanon true 28 10 1 ivs_g10_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_28) (mask := mask_g10_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_9.symm)
    (by intro i hi; unfold mask_g10_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_28_9.symm)
    (by decide +kernel)

private theorem hst_g10_1_29_9 : statsWU 273 94 48 = (523008, 83239104, 31805464, 15593678784) := groupStats_273_94_48
private def ivs_g10_1_29 : List AQInterval := [⟨9, 289, 3, 3774967, 4362681, 0, 0, 0⟩, ⟨9, 253, 2, 4362682, 4490000, 232714468178, 231132613646, 0⟩]
private def mask_g10_1_29 (i : Nat) : Bool := (i == 9)
private def pSt_g10_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (523008, 83239104, 31805464, 15593678784)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_29 : checkProfileCanon true 29 10 1 ivs_g10_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_29) (mask := mask_g10_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_9.symm)
    (by intro i hi; unfold mask_g10_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_29_9.symm)
    (by decide +kernel)

private theorem hst_g10_1_30_16 : statsWU 320 98 52 = (680000, 124939375, 43274350, 27289239375) := groupStats_320_98_52
private def ivs_g10_1_30 : List AQInterval := [⟨16, 315, 3, 3906038, 4490000, 0, 0, 0⟩]
private def mask_g10_1_30 (i : Nat) : Bool := (i == 16)
private def pSt_g10_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (680000, 124939375, 43274350, 27289239375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_30 : checkProfileCanon true 30 10 1 ivs_g10_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_30) (mask := mask_g10_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_16.symm)
    (by intro i hi; unfold mask_g10_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_30_16.symm)
    (by decide +kernel)

private theorem hst_g10_1_31_16 : statsWU 319 98 52 = (677500, 124139375, 43111425, 27033239375) := groupStats_319_98_52
private def ivs_g10_1_31 : List AQInterval := [⟨16, 316, 3, 4037109, 4490000, 0, 0, 0⟩]
private def mask_g10_1_31 (i : Nat) : Bool := (i == 16)
private def pSt_g10_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (677500, 124139375, 43111425, 27033239375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_31 : checkProfileCanon true 31 10 1 ivs_g10_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_31) (mask := mask_g10_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_16.symm)
    (by intro i hi; unfold mask_g10_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_31_16.symm)
    (by decide +kernel)

private theorem hst_g10_1_32_16 : statsWU 318 98 52 = (675000, 123341875, 42948500, 26778836875) := groupStats_318_98_52
private def ivs_g10_1_32 : List AQInterval := [⟨16, 317, 3, 4168180, 4490000, 0, 0, 0⟩]
private def mask_g10_1_32 (i : Nat) : Bool := (i == 16)
private def pSt_g10_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (675000, 123341875, 42948500, 26778836875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_32 : checkProfileCanon true 32 10 1 ivs_g10_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_32) (mask := mask_g10_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_16.symm)
    (by intro i hi; unfold mask_g10_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_32_16.symm)
    (by decide +kernel)

theorem groupHi_10_1_ok (d : Nat) (hd1 : 9 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 10 1 ivs = true := by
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
  | 9 => exact ⟨ivs_g10_1_9, hpr_g10_1_9⟩
  | 10 => exact ⟨ivs_g10_1_10, hpr_g10_1_10⟩
  | 11 => exact ⟨ivs_g10_1_11, hpr_g10_1_11⟩
  | 12 => exact ⟨ivs_g10_1_12, hpr_g10_1_12⟩
  | 13 => exact ⟨ivs_g10_1_13, hpr_g10_1_13⟩
  | 14 => exact ⟨ivs_g10_1_14, hpr_g10_1_14⟩
  | 15 => exact ⟨ivs_g10_1_15, hpr_g10_1_15⟩
  | 16 => exact ⟨ivs_g10_1_16, hpr_g10_1_16⟩
  | 17 => exact ⟨ivs_g10_1_17, hpr_g10_1_17⟩
  | 18 => exact ⟨ivs_g10_1_18, hpr_g10_1_18⟩
  | 19 => exact ⟨ivs_g10_1_19, hpr_g10_1_19⟩
  | 20 => exact ⟨ivs_g10_1_20, hpr_g10_1_20⟩
  | 21 => exact ⟨ivs_g10_1_21, hpr_g10_1_21⟩
  | 22 => exact ⟨ivs_g10_1_22, hpr_g10_1_22⟩
  | 23 => exact ⟨ivs_g10_1_23, hpr_g10_1_23⟩
  | 24 => exact ⟨ivs_g10_1_24, hpr_g10_1_24⟩
  | 25 => exact ⟨ivs_g10_1_25, hpr_g10_1_25⟩
  | 26 => exact ⟨ivs_g10_1_26, hpr_g10_1_26⟩
  | 27 => exact ⟨ivs_g10_1_27, hpr_g10_1_27⟩
  | 28 => exact ⟨ivs_g10_1_28, hpr_g10_1_28⟩
  | 29 => exact ⟨ivs_g10_1_29, hpr_g10_1_29⟩
  | 30 => exact ⟨ivs_g10_1_30, hpr_g10_1_30⟩
  | 31 => exact ⟨ivs_g10_1_31, hpr_g10_1_31⟩
  | 32 => exact ⟨ivs_g10_1_32, hpr_g10_1_32⟩
  | _ + 33 => omega

private abbrev pB_g10_2_2 := baseRank_61_29
private abbrev pT_g10_2_2 := tailRank_61_29
private theorem hpT_g10_2_2 : buildWUTables 61 29 = (pB_g10_2_2, pT_g10_2_2) := rank_eq_61_29
private abbrev pB_g10_2_8 := baseRank_78_41
private abbrev pT_g10_2_8 := tailRank_78_41
private theorem hpT_g10_2_8 : buildWUTables 78 41 = (pB_g10_2_8, pT_g10_2_8) := rank_eq_78_41
private abbrev pB_g10_2_9 := baseRank_94_47
private abbrev pT_g10_2_9 := tailRank_94_47
private theorem hpT_g10_2_9 : buildWUTables 94 47 = (pB_g10_2_9, pT_g10_2_9) := rank_eq_94_47
private abbrev pB_g10_2_12 := baseRank_90_45
private abbrev pT_g10_2_12 := tailRank_90_45
private theorem hpT_g10_2_12 : buildWUTables 90 45 = (pB_g10_2_12, pT_g10_2_12) := rank_eq_90_45
private abbrev pB_g10_2_13 := baseRank_83_41
private abbrev pT_g10_2_13 := tailRank_83_41
private theorem hpT_g10_2_13 : buildWUTables 83 41 = (pB_g10_2_13, pT_g10_2_13) := rank_eq_83_41
private abbrev pB_g10_2_16 := baseRank_98_51
private abbrev pT_g10_2_16 := tailRank_98_51
private theorem hpT_g10_2_16 : buildWUTables 98 51 = (pB_g10_2_16, pT_g10_2_16) := rank_eq_98_51
private def pTbl_g10_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (pB_g10_2_2, pT_g10_2_2)
  | 8 => (pB_g10_2_8, pT_g10_2_8)
  | 9 => (pB_g10_2_9, pT_g10_2_9)
  | 12 => (pB_g10_2_12, pT_g10_2_12)
  | 13 => (pB_g10_2_13, pT_g10_2_13)
  | 16 => (pB_g10_2_16, pT_g10_2_16)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_2_8_13 : statsWU 292 83 41 = (454209, 75467623, 24513741, 15001362313) := groupStats_292_83_41
private def ivs_g10_2_8 : List AQInterval := [⟨13, 253, 4, 1022476, 2031654, 0, 0, 0⟩, ⟨13, 256, 3, 2031655, 3829447, 82438344687, 81581615472, 0⟩, ⟨13, 186, 0, 3829448, 4490000, 0, 0, 0⟩]
private def mask_g10_2_8 (i : Nat) : Bool := (i == 13)
private def pSt_g10_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (454209, 75467623, 24513741, 15001362313)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_8 : checkProfileCanon true 8 10 2 ivs_g10_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_8) (mask := mask_g10_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_13.symm)
    (by intro i hi; unfold mask_g10_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_8_13.symm)
    (by decide +kernel)

private theorem hst_g10_2_9_13 : statsWU 291 83 41 = (452403, 74940271, 24414110, 14847375529) := groupStats_291_83_41
private def ivs_g10_2_9 : List AQInterval := [⟨13, 252, 4, 1153547, 1784635, 0, 0, 0⟩, ⟨13, 250, 3, 1784636, 3308201, 160940602317, 159215516408, 0⟩, ⟨13, 191, 0, 3308202, 4490000, 608785519601, 609629229776, 0⟩]
private def mask_g10_2_9 (i : Nat) : Bool := (i == 13)
private def pSt_g10_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (452403, 74940271, 24414110, 14847375529)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_9 : checkProfileCanon true 9 10 2 ivs_g10_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_9) (mask := mask_g10_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_13.symm)
    (by intro i hi; unfold mask_g10_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_9_13.symm)
    (by decide +kernel)

private theorem hst_g10_2_10_8 : statsWU 274 78 41 = (377600, 58881200, 19147440, 10984393200) := groupStats_274_78_41
private def ivs_g10_2_10 : List AQInterval := [⟨8, 237, 3, 1284618, 2912745, 69019480493, 67294392687, 0⟩, ⟨8, 203, 1, 2912746, 4490000, 244562820688, 244410364654, 0⟩]
private def mask_g10_2_10 (i : Nat) : Bool := (i == 8)
private def pSt_g10_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (377600, 58881200, 19147440, 10984393200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_10 : checkProfileCanon true 10 10 2 ivs_g10_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_10) (mask := mask_g10_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_8.symm)
    (by intro i hi; unfold mask_g10_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_10_8.symm)
    (by decide +kernel)

private theorem hst_g10_2_11_8 : statsWU 273 78 41 = (376000, 58442800, 19064500, 10864271600) := groupStats_273_78_41
private def ivs_g10_2_11 : List AQInterval := [⟨8, 241, 3, 1415689, 3159032, 54259730787, 53387688874, 0⟩, ⟨8, 202, 1, 3159033, 4490000, 225498251620, 225389139543, 0⟩]
private def mask_g10_2_11 (i : Nat) : Bool := (i == 8)
private def pSt_g10_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376000, 58442800, 19064500, 10864271600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_11 : checkProfileCanon true 11 10 2 ivs_g10_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_11) (mask := mask_g10_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_8.symm)
    (by intro i hi; unfold mask_g10_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_11_8.symm)
    (by decide +kernel)

private theorem hst_g10_2_12_8 : statsWU 272 78 41 = (374400, 58006000, 18981560, 10745025200) := groupStats_272_78_41
private def ivs_g10_2_12 : List AQInterval := [⟨8, 244, 3, 1546760, 3347705, 40028325408, 39266390274, 0⟩, ⟨8, 190, 0, 3347706, 4490000, 422811581930, 423200656911, 0⟩]
private def mask_g10_2_12 (i : Nat) : Bool := (i == 8)
private def pSt_g10_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374400, 58006000, 18981560, 10745025200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_12 : checkProfileCanon true 12 10 2 ivs_g10_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_12) (mask := mask_g10_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_8.symm)
    (by intro i hi; unfold mask_g10_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_12_8.symm)
    (by decide +kernel)

private theorem hst_g10_2_13_8 : statsWU 271 78 41 = (372800, 57570800, 18898620, 10626650800) := groupStats_271_78_41
private def ivs_g10_2_13 : List AQInterval := [⟨8, 247, 3, 1677831, 3515789, 27698166810, 27025364130, 0⟩, ⟨8, 190, 0, 3515790, 4490000, 412303173369, 412265344319, 0⟩]
private def mask_g10_2_13 (i : Nat) : Bool := (i == 8)
private def pSt_g10_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (372800, 57570800, 18898620, 10626650800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_13 : checkProfileCanon true 13 10 2 ivs_g10_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_13) (mask := mask_g10_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_8.symm)
    (by intro i hi; unfold mask_g10_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_13_8.symm)
    (by decide +kernel)

private theorem hst_g10_2_14_8 : statsWU 270 78 41 = (371200, 57137200, 18815680, 10509145200) := groupStats_270_78_41
private def ivs_g10_2_14 : List AQInterval := [⟨8, 250, 3, 1808902, 3663609, 17154859993, 16359564779, 0⟩, ⟨8, 191, 0, 3663610, 4490000, 414420823394, 414388650947, 0⟩]
private def mask_g10_2_14 (i : Nat) : Bool := (i == 8)
private def pSt_g10_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (371200, 57137200, 18815680, 10509145200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_14 : checkProfileCanon true 14 10 2 ivs_g10_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_14) (mask := mask_g10_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_8.symm)
    (by intro i hi; unfold mask_g10_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_14_8.symm)
    (by decide +kernel)

private theorem hst_g10_2_15_8 : statsWU 269 78 41 = (369600, 56705200, 18732740, 10392505200) := groupStats_269_78_41
private def ivs_g10_2_15 : List AQInterval := [⟨8, 252, 3, 1939973, 3792506, 3645642196, 2962142648, 0⟩, ⟨8, 204, 1, 3792507, 4490000, 204944747603, 204867267576, 0⟩]
private def mask_g10_2_15 (i : Nat) : Bool := (i == 8)
private def pSt_g10_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (369600, 56705200, 18732740, 10392505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_15 : checkProfileCanon true 15 10 2 ivs_g10_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_15) (mask := mask_g10_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_8.symm)
    (by intro i hi; unfold mask_g10_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_15_8.symm)
    (by decide +kernel)

private theorem hst_g10_2_16_8 : statsWU 268 78 41 = (368000, 56274800, 18649800, 10276727600) := groupStats_268_78_41
private def ivs_g10_2_16 : List AQInterval := [⟨8, 256, 3, 2071044, 3886447, 1443988097, 851406123, 0⟩, ⟨8, 206, 1, 3886448, 4490000, 195061775270, 194931575183, 0⟩]
private def mask_g10_2_16 (i : Nat) : Bool := (i == 8)
private def pSt_g10_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (368000, 56274800, 18649800, 10276727600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_16 : checkProfileCanon true 16 10 2 ivs_g10_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_16) (mask := mask_g10_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_8.symm)
    (by intro i hi; unfold mask_g10_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_16_8.symm)
    (by decide +kernel)

private theorem hst_g10_2_17_8 : statsWU 267 78 41 = (366400, 55846000, 18566860, 10161809200) := groupStats_267_78_41
private def ivs_g10_2_17 : List AQInterval := [⟨8, 259, 3, 2202115, 3872771, 0, 0, 0⟩, ⟨8, 209, 1, 3872772, 4490000, 221235175815, 221022518586, 0⟩]
private def mask_g10_2_17 (i : Nat) : Bool := (i == 8)
private def pSt_g10_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (366400, 55846000, 18566860, 10161809200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_17 : checkProfileCanon true 17 10 2 ivs_g10_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_17) (mask := mask_g10_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_8.symm)
    (by intro i hi; unfold mask_g10_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_17_8.symm)
    (by decide +kernel)

private theorem hst_g10_2_18_8 : statsWU 266 78 41 = (364800, 55418800, 18483920, 10047746800) := groupStats_266_78_41
private def ivs_g10_2_18 : List AQInterval := [⟨8, 256, 3, 2333186, 3656210, 0, 0, 0⟩, ⟨8, 226, 2, 3656211, 4490000, 0, 0, 0⟩]
private def mask_g10_2_18 (i : Nat) : Bool := (i == 8)
private def pSt_g10_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (364800, 55418800, 18483920, 10047746800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_18 : checkProfileCanon true 18 10 2 ivs_g10_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_18) (mask := mask_g10_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_8.symm)
    (by intro i hi; unfold mask_g10_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_18_8.symm)
    (by decide +kernel)

private theorem hst_g10_2_19_8 : statsWU 265 78 41 = (363200, 54993200, 18400980, 9934537200) := groupStats_265_78_41
private def ivs_g10_2_19 : List AQInterval := [⟨8, 253, 3, 2464257, 3244953, 0, 0, 0⟩, ⟨8, 228, 2, 3244954, 4490000, 66389797486, 65896463481, 0⟩]
private def mask_g10_2_19 (i : Nat) : Bool := (i == 8)
private def pSt_g10_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (363200, 54993200, 18400980, 9934537200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_19 : checkProfileCanon true 19 10 2 ivs_g10_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_19) (mask := mask_g10_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_8.symm)
    (by intro i hi; unfold mask_g10_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_19_8.symm)
    (by decide +kernel)

private theorem hst_g10_2_20_13 : statsWU 280 83 41 = (432537, 69258595, 23318169, 13222217533) := groupStats_280_83_41
private def ivs_g10_2_20 : List AQInterval := [⟨13, 275, 3, 2595328, 4360421, 15311551707, 14609029605, 0⟩, ⟨13, 225, 1, 4360422, 4490000, 536793600391, 536498037359, 0⟩]
private def mask_g10_2_20 (i : Nat) : Bool := (i == 13)
private def pSt_g10_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (432537, 69258595, 23318169, 13222217533)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_20 : checkProfileCanon true 20 10 2 ivs_g10_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_20) (mask := mask_g10_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_13.symm)
    (by intro i hi; unfold mask_g10_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_20_13.symm)
    (by decide +kernel)

private theorem hst_g10_2_21_13 : statsWU 279 83 41 = (430731, 68752915, 23218538, 13080627133) := groupStats_279_83_41
private def ivs_g10_2_21 : List AQInterval := [⟨13, 278, 3, 2726399, 4459850, 0, 0, 0⟩, ⟨13, 228, 1, 4459851, 4490000, 546920587942, 546486558417, 0⟩]
private def mask_g10_2_21 (i : Nat) : Bool := (i == 13)
private def pSt_g10_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (430731, 68752915, 23218538, 13080627133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_21 : checkProfileCanon true 21 10 2 ivs_g10_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_21) (mask := mask_g10_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_13.symm)
    (by intro i hi; unfold mask_g10_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_21_13.symm)
    (by decide +kernel)

private theorem hst_g10_2_22_13 : statsWU 278 83 41 = (428925, 68249041, 23118907, 12940046287) := groupStats_278_83_41
private def ivs_g10_2_22 : List AQInterval := [⟨13, 282, 3, 2857470, 4463677, 0, 0, 0⟩, ⟨13, 242, 2, 4463678, 4490000, 29493159069, 29231986247, 0⟩]
private def mask_g10_2_22 (i : Nat) : Bool := (i == 13)
private def pSt_g10_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (428925, 68249041, 23118907, 12940046287)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_22 : checkProfileCanon true 22 10 2 ivs_g10_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_22) (mask := mask_g10_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_13.symm)
    (by intro i hi; unfold mask_g10_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_22_13.symm)
    (by decide +kernel)

private theorem hst_g10_2_23_2 : statsWU 187 61 29 = (155925, 16874880, 6144735, 2161452150) := groupStats_187_61_29
private def ivs_g10_2_23 : List AQInterval := [⟨2, 190, 2, 2988541, 3983957, 20246638610, 19678890738, 0⟩, ⟨2, 195, 2, 3983958, 4490000, 0, 0, 0⟩]
private def mask_g10_2_23 (i : Nat) : Bool := (i == 2)
private def pSt_g10_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (155925, 16874880, 6144735, 2161452150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_23 : checkProfileCanon true 23 10 2 ivs_g10_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_23) (mask := mask_g10_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_2.symm)
    (by intro i hi; unfold mask_g10_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_23_2.symm)
    (by decide +kernel)

private theorem hst_g10_2_24_2 : statsWU 186 61 29 = (154935, 16689750, 6104680, 2126832840) := groupStats_186_61_29
private def ivs_g10_2_24 : List AQInterval := [⟨2, 193, 2, 3119612, 4248484, 6684350534, 6496025858, 0⟩, ⟨2, 196, 2, 4248485, 4490000, 0, 0, 0⟩]
private def mask_g10_2_24 (i : Nat) : Bool := (i == 2)
private def pSt_g10_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (154935, 16689750, 6104680, 2126832840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_24 : checkProfileCanon true 24 10 2 ivs_g10_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_24) (mask := mask_g10_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_2.symm)
    (by intro i hi; unfold mask_g10_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_24_2.symm)
    (by decide +kernel)

private theorem hst_g10_2_25_12 : statsWU 280 90 45 = (499376, 80775655, 29135250, 15471184255) := groupStats_280_90_45
private def ivs_g10_2_25 : List AQInterval := [⟨12, 281, 3, 3250683, 4490000, 0, 0, 0⟩]
private def mask_g10_2_25 (i : Nat) : Bool := (i == 12)
private def pSt_g10_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (499376, 80775655, 29135250, 15471184255)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_25 : checkProfileCanon true 25 10 2 ivs_g10_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_25) (mask := mask_g10_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_12.symm)
    (by intro i hi; unfold mask_g10_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_25_12.symm)
    (by decide +kernel)

private theorem hst_g10_2_26_12 : statsWU 279 90 45 = (497260, 80183175, 29008635, 15305289855) := groupStats_279_90_45
private def ivs_g10_2_26 : List AQInterval := [⟨12, 283, 3, 3381754, 4490000, 0, 0, 0⟩]
private def mask_g10_2_26 (i : Nat) : Bool := (i == 12)
private def pSt_g10_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (497260, 80183175, 29008635, 15305289855)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_26 : checkProfileCanon true 26 10 2 ivs_g10_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_26) (mask := mask_g10_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_12.symm)
    (by intro i hi; unfold mask_g10_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_26_12.symm)
    (by decide +kernel)

private theorem hst_g10_2_27_12 : statsWU 278 90 45 = (495144, 79592811, 28882020, 15140578299) := groupStats_278_90_45
private def ivs_g10_2_27 : List AQInterval := [⟨12, 286, 3, 3512825, 4490000, 0, 0, 0⟩]
private def mask_g10_2_27 (i : Nat) : Bool := (i == 12)
private def pSt_g10_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (495144, 79592811, 28882020, 15140578299)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_27 : checkProfileCanon true 27 10 2 ivs_g10_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_27) (mask := mask_g10_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_12.symm)
    (by intro i hi; unfold mask_g10_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_27_12.symm)
    (by decide +kernel)

private theorem hst_g10_2_28_9 : statsWU 274 94 47 = (525312, 83870400, 31949472, 15766653888) := groupStats_274_94_47
private def ivs_g10_2_28 : List AQInterval := [⟨9, 282, 3, 3643896, 4490000, 0, 0, 0⟩]
private def mask_g10_2_28 (i : Nat) : Bool := (i == 9)
private def pSt_g10_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (525312, 83870400, 31949472, 15766653888)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_28 : checkProfileCanon true 28 10 2 ivs_g10_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_28) (mask := mask_g10_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_9.symm)
    (by intro i hi; unfold mask_g10_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_28_9.symm)
    (by decide +kernel)

private theorem hst_g10_2_29_9 : statsWU 273 94 47 = (523008, 83239104, 31805464, 15593678784) := groupStats_273_94_47
private def ivs_g10_2_29 : List AQInterval := [⟨9, 289, 3, 3774967, 4362681, 0, 0, 0⟩, ⟨9, 253, 2, 4362682, 4490000, 232714468178, 231132613646, 0⟩]
private def mask_g10_2_29 (i : Nat) : Bool := (i == 9)
private def pSt_g10_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (523008, 83239104, 31805464, 15593678784)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_29 : checkProfileCanon true 29 10 2 ivs_g10_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_29) (mask := mask_g10_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_9.symm)
    (by intro i hi; unfold mask_g10_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_29_9.symm)
    (by decide +kernel)

private theorem hst_g10_2_30_16 : statsWU 320 98 51 = (680000, 124939375, 43274350, 27289239375) := groupStats_320_98_51
private def ivs_g10_2_30 : List AQInterval := [⟨16, 315, 3, 3906038, 4490000, 0, 0, 0⟩]
private def mask_g10_2_30 (i : Nat) : Bool := (i == 16)
private def pSt_g10_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (680000, 124939375, 43274350, 27289239375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_30 : checkProfileCanon true 30 10 2 ivs_g10_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_30) (mask := mask_g10_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_16.symm)
    (by intro i hi; unfold mask_g10_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_30_16.symm)
    (by decide +kernel)

private theorem hst_g10_2_31_16 : statsWU 319 98 51 = (677500, 124139375, 43111425, 27033239375) := groupStats_319_98_51
private def ivs_g10_2_31 : List AQInterval := [⟨16, 316, 3, 4037109, 4490000, 0, 0, 0⟩]
private def mask_g10_2_31 (i : Nat) : Bool := (i == 16)
private def pSt_g10_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (677500, 124139375, 43111425, 27033239375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_31 : checkProfileCanon true 31 10 2 ivs_g10_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_31) (mask := mask_g10_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_16.symm)
    (by intro i hi; unfold mask_g10_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_31_16.symm)
    (by decide +kernel)

private theorem hst_g10_2_32_16 : statsWU 318 98 51 = (675000, 123341875, 42948500, 26778836875) := groupStats_318_98_51
private def ivs_g10_2_32 : List AQInterval := [⟨16, 317, 3, 4168180, 4490000, 0, 0, 0⟩]
private def mask_g10_2_32 (i : Nat) : Bool := (i == 16)
private def pSt_g10_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (675000, 123341875, 42948500, 26778836875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_32 : checkProfileCanon true 32 10 2 ivs_g10_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_32) (mask := mask_g10_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_16.symm)
    (by intro i hi; unfold mask_g10_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_32_16.symm)
    (by decide +kernel)

theorem groupHi_10_2_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 10 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g10_2_8, hpr_g10_2_8⟩
  | 9 => exact ⟨ivs_g10_2_9, hpr_g10_2_9⟩
  | 10 => exact ⟨ivs_g10_2_10, hpr_g10_2_10⟩
  | 11 => exact ⟨ivs_g10_2_11, hpr_g10_2_11⟩
  | 12 => exact ⟨ivs_g10_2_12, hpr_g10_2_12⟩
  | 13 => exact ⟨ivs_g10_2_13, hpr_g10_2_13⟩
  | 14 => exact ⟨ivs_g10_2_14, hpr_g10_2_14⟩
  | 15 => exact ⟨ivs_g10_2_15, hpr_g10_2_15⟩
  | 16 => exact ⟨ivs_g10_2_16, hpr_g10_2_16⟩
  | 17 => exact ⟨ivs_g10_2_17, hpr_g10_2_17⟩
  | 18 => exact ⟨ivs_g10_2_18, hpr_g10_2_18⟩
  | 19 => exact ⟨ivs_g10_2_19, hpr_g10_2_19⟩
  | 20 => exact ⟨ivs_g10_2_20, hpr_g10_2_20⟩
  | 21 => exact ⟨ivs_g10_2_21, hpr_g10_2_21⟩
  | 22 => exact ⟨ivs_g10_2_22, hpr_g10_2_22⟩
  | 23 => exact ⟨ivs_g10_2_23, hpr_g10_2_23⟩
  | 24 => exact ⟨ivs_g10_2_24, hpr_g10_2_24⟩
  | 25 => exact ⟨ivs_g10_2_25, hpr_g10_2_25⟩
  | 26 => exact ⟨ivs_g10_2_26, hpr_g10_2_26⟩
  | 27 => exact ⟨ivs_g10_2_27, hpr_g10_2_27⟩
  | 28 => exact ⟨ivs_g10_2_28, hpr_g10_2_28⟩
  | 29 => exact ⟨ivs_g10_2_29, hpr_g10_2_29⟩
  | 30 => exact ⟨ivs_g10_2_30, hpr_g10_2_30⟩
  | 31 => exact ⟨ivs_g10_2_31, hpr_g10_2_31⟩
  | 32 => exact ⟨ivs_g10_2_32, hpr_g10_2_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
