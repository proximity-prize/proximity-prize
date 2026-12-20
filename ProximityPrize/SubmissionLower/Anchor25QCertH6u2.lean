import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup39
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

private abbrev pB_g6_2_0 := baseRank_94_45
private abbrev pT_g6_2_0 := tailRank_94_45
private theorem hpT_g6_2_0 : buildWUTables 94 45 = (pB_g6_2_0, pT_g6_2_0) := rank_eq_94_45
private abbrev pB_g6_2_1 := baseRank_65_29
private abbrev pT_g6_2_1 := tailRank_65_29
private theorem hpT_g6_2_1 : buildWUTables 65 29 = (pB_g6_2_1, pT_g6_2_1) := rank_eq_65_29
private abbrev pB_g6_2_2 := baseRank_87_41
private abbrev pT_g6_2_2 := tailRank_87_41
private theorem hpT_g6_2_2 : buildWUTables 87 41 = (pB_g6_2_2, pT_g6_2_2) := rank_eq_87_41
private abbrev pB_g6_2_11 := baseRank_82_41
private abbrev pT_g6_2_11 := tailRank_82_41
private theorem hpT_g6_2_11 : buildWUTables 82 41 = (pB_g6_2_11, pT_g6_2_11) := rank_eq_82_41
private def pTbl_g6_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g6_2_0, pT_g6_2_0)
  | 1 => (pB_g6_2_1, pT_g6_2_1)
  | 2 => (pB_g6_2_2, pT_g6_2_2)
  | 11 => (pB_g6_2_11, pT_g6_2_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_2_4_2 : statsWU 296 87 41 = (500409, 84617813, 28244503, 17070970063) := groupStats_296_87_41
private def ivs_g6_2_4 : List AQInterval := [⟨2, 255, 7, 514231, 1328609, 2642897948, 1052339157, 0⟩, ⟨2, 242, 4, 1328610, 2334775, 301854744281, 300046246017, 0⟩, ⟨2, 273, 3, 2334776, 6560000, 0, 0, 0⟩]
private def mask_g6_2_4 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (500409, 84617813, 28244503, 17070970063)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_4 : checkProfileCanon true 4 6 2 ivs_g6_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_4) (mask := mask_g6_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_4_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_5_2 : statsWU 295 87 41 = (498435, 84033509, 28130508, 16898016079) := groupStats_295_87_41
private def ivs_g6_2_5 : List AQInterval := [⟨2, 251, 7, 645302, 1053381, 0, 0, 0⟩, ⟨2, 257, 6, 1053382, 1820865, 29223792696, 27841832598, 0⟩, ⟨2, 225, 2, 1820866, 6560000, 0, 0, 0⟩]
private def mask_g6_2_5 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (498435, 84033509, 28130508, 16898016079)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_5 : checkProfileCanon true 5 6 2 ivs_g6_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_5) (mask := mask_g6_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_5_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_6_2 : statsWU 294 87 41 = (496461, 83451179, 28016513, 16726228729) := groupStats_294_87_41
private def ivs_g6_2_6 : List AQInterval := [⟨2, 257, 7, 776373, 930551, 0, 0, 0⟩, ⟨2, 254, 6, 930552, 1624354, 90361799102, 88426975401, 0⟩, ⟨2, 250, 4, 1624355, 2695229, 242848565507, 241371621943, 0⟩, ⟨2, 276, 3, 2695230, 6560000, 0, 0, 0⟩]
private def mask_g6_2_6 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (496461, 83451179, 28016513, 16726228729)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_6 : checkProfileCanon true 6 6 2 ivs_g6_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_6) (mask := mask_g6_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_6_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_7_2 : statsWU 293 87 41 = (494487, 82870823, 27902518, 16555604065) := groupStats_293_87_41
private def ivs_g6_2_7 : List AQInterval := [⟨2, 259, 6, 907444, 1679276, 94609099373, 92742607324, 0⟩, ⟨2, 267, 5, 1679277, 2687770, 38922599023, 37578709472, 0⟩, ⟨2, 278, 3, 2687771, 6560000, 0, 0, 0⟩]
private def mask_g6_2_7 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (494487, 82870823, 27902518, 16555604065)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_7 : checkProfileCanon true 7 6 2 ivs_g6_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_7) (mask := mask_g6_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_7_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_8_2 : statsWU 292 87 41 = (492513, 82292441, 27788523, 16386138139) := groupStats_292_87_41
private def ivs_g6_2_8 : List AQInterval := [⟨2, 265, 6, 1038515, 1864906, 47191524692, 45623508400, 0⟩, ⟨2, 256, 4, 1864907, 2931822, 206273497767, 203992529630, 0⟩, ⟨2, 279, 3, 2931823, 6560000, 0, 0, 0⟩]
private def mask_g6_2_8 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (492513, 82292441, 27788523, 16386138139)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_8 : checkProfileCanon true 8 6 2 ivs_g6_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_8) (mask := mask_g6_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_8_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_9_2 : statsWU 291 87 41 = (490539, 81716033, 27674528, 16217827003) := groupStats_291_87_41
private def ivs_g6_2_9 : List AQInterval := [⟨2, 270, 6, 1169586, 2000790, 6517868118, 5134352292, 0⟩, ⟨2, 259, 4, 2000791, 3099829, 154765961520, 153595093264, 0⟩, ⟨2, 281, 3, 3099830, 6560000, 0, 0, 0⟩]
private def mask_g6_2_9 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (490539, 81716033, 27674528, 16217827003)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_9 : checkProfileCanon true 9 6 2 ivs_g6_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_9) (mask := mask_g6_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_9_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_10_2 : statsWU 290 87 41 = (488565, 81141599, 27560533, 16050666709) := groupStats_290_87_41
private def ivs_g6_2_10 : List AQInterval := [⟨2, 267, 6, 1300657, 1728438, 0, 0, 0⟩, ⟨2, 268, 5, 1728439, 2611115, 54845812559, 53449442981, 0⟩, ⟨2, 234, 2, 2611116, 6560000, 52493589473, 52155122757, 0⟩]
private def mask_g6_2_10 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (488565, 81141599, 27560533, 16050666709)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_10 : checkProfileCanon true 10 6 2 ivs_g6_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_10) (mask := mask_g6_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_10_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_11_0 : statsWU 294 94 45 = (570400, 96811025, 34737130, 19463990925) := groupStats_294_94_45
private def ivs_g6_2_11 : List AQInterval := [⟨0, 278, 6, 1431728, 2100752, 28995267925, 27360302799, 0⟩, ⟨0, 283, 5, 2100753, 3082649, 23747110990, 22411601037, 0⟩, ⟨0, 236, 2, 3082650, 6560000, 0, 0, 0⟩]
private def mask_g6_2_11 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (570400, 96811025, 34737130, 19463990925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_11 : checkProfileCanon true 11 6 2 ivs_g6_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_11) (mask := mask_g6_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_11_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_12_11 : statsWU 272 82 41 = (409248, 63788151, 21787318, 11837991879) := groupStats_272_82_41
private def ivs_g6_2_12 : List AQInterval := [⟨11, 257, 5, 1562799, 2429154, 19669693124, 17501011918, 0⟩, ⟨11, 239, 3, 2429155, 3801729, 126204327694, 125321288359, 0⟩, ⟨11, 278, 3, 3801730, 6560000, 0, 0, 0⟩]
private def mask_g6_2_12 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (409248, 63788151, 21787318, 11837991879)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_12 : checkProfileCanon true 12 6 2 ivs_g6_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_12) (mask := mask_g6_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_12_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_13_11 : statsWU 271 82 41 = (407484, 63308343, 21691173, 11707484103) := groupStats_271_82_41
private def ivs_g6_2_13 : List AQInterval := [⟨11, 262, 5, 1693870, 2557427, 4831220936, 3831624525, 0⟩, ⟨11, 242, 3, 2557428, 3965510, 118851131268, 118015305239, 0⟩, ⟨11, 279, 3, 3965511, 6560000, 0, 0, 0⟩]
private def mask_g6_2_13 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (407484, 63308343, 21691173, 11707484103)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_13 : checkProfileCanon true 13 6 2 ivs_g6_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_13) (mask := mask_g6_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_13_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_14_2 : statsWU 286 87 41 = (480669, 78863603, 27104553, 15393454993) := groupStats_286_87_41
private def ivs_g6_2_14 : List AQInterval := [⟨2, 274, 5, 1824941, 2585154, 66368671993, 64747500445, 0⟩, ⟨2, 276, 4, 2585155, 3810614, 59758478476, 58673700537, 0⟩, ⟨2, 289, 3, 3810615, 6560000, 0, 0, 0⟩]
private def mask_g6_2_14 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (480669, 78863603, 27104553, 15393454993)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_14 : checkProfileCanon true 14 6 2 ivs_g6_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_14) (mask := mask_g6_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_14_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_15_2 : statsWU 285 87 41 = (478695, 78299039, 26990558, 15231989689) := groupStats_285_87_41
private def ivs_g6_2_15 : List AQInterval := [⟨2, 280, 5, 1956012, 2786462, 30445586445, 29275113066, 0⟩, ⟨2, 282, 4, 2786463, 4070437, 28510439163, 27400102022, 0⟩, ⟨2, 290, 3, 4070438, 6560000, 0, 0, 0⟩]
private def mask_g6_2_15 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (478695, 78299039, 26990558, 15231989689)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_15 : checkProfileCanon true 15 6 2 ivs_g6_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_15) (mask := mask_g6_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_15_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_16_2 : statsWU 284 87 41 = (476721, 77736449, 26876563, 15071651539) := groupStats_284_87_41
private def ivs_g6_2_16 : List AQInterval := [⟨2, 284, 5, 2087083, 2896655, 0, 0, 0⟩, ⟨2, 285, 4, 2896656, 4178934, 15565811519, 14654354855, 0⟩, ⟨2, 292, 3, 4178935, 6560000, 0, 0, 0⟩]
private def mask_g6_2_16 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (476721, 77736449, 26876563, 15071651539)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_16 : checkProfileCanon true 16 6 2 ivs_g6_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_16) (mask := mask_g6_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_16_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_17_0 : statsWU 288 94 45 = (556600, 92788325, 33875320, 18291333625) := groupStats_288_94_45
private def ivs_g6_2_17 : List AQInterval := [⟨0, 291, 5, 2218154, 3040017, 45419532107, 43337748689, 0⟩, ⟨0, 292, 4, 3040018, 4376974, 27517975171, 26462236983, 0⟩, ⟨0, 294, 3, 4376975, 6560000, 0, 0, 0⟩]
private def mask_g6_2_17 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (556600, 92788325, 33875320, 18291333625)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_17 : checkProfileCanon true 17 6 2 ivs_g6_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_17) (mask := mask_g6_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_17_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_18_0 : statsWU 287 94 45 = (554300, 92125925, 33731685, 18100562425) := groupStats_287_94_45
private def ivs_g6_2_18 : List AQInterval := [⟨0, 296, 5, 2349225, 3205067, 4091965810, 2717853247, 0⟩, ⟨0, 268, 3, 3205068, 4589059, 235615714717, 234452599557, 0⟩, ⟨0, 295, 3, 4589060, 6560000, 0, 0, 0⟩]
private def mask_g6_2_18 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (554300, 92125925, 33731685, 18100562425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_18 : checkProfileCanon true 18 6 2 ivs_g6_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_18) (mask := mask_g6_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_18_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_19_0 : statsWU 286 94 45 = (552000, 91465825, 33588050, 17911113725) := groupStats_286_94_45
private def ivs_g6_2_19 : List AQInterval := [⟨0, 294, 5, 2480296, 2813062, 0, 0, 0⟩, ⟨0, 283, 4, 2813063, 3831366, 104308396175, 102776086284, 0⟩, ⟨0, 253, 2, 3831367, 6560000, 257920844232, 257443617136, 0⟩]
private def mask_g6_2_19 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (552000, 91465825, 33588050, 17911113725)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_19 : checkProfileCanon true 19 6 2 ivs_g6_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_19) (mask := mask_g6_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_19_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_20_0 : statsWU 285 94 45 = (549700, 90808025, 33444415, 17722982925) := groupStats_285_94_45
private theorem hst_g6_2_20_11 : statsWU 264 82 41 = (395136, 59999079, 21018158, 10820551959) := groupStats_264_82_41
private def ivs_g6_2_20 : List AQInterval := [⟨0, 299, 5, 2611367, 2661553, 0, 0, 0⟩, ⟨11, 266, 4, 2661554, 3488242, 28160060627, 25457831565, 0⟩, ⟨11, 264, 3, 3488243, 5239545, 44407937495, 43697808938, 0⟩, ⟨11, 288, 3, 5239546, 6560000, 0, 0, 0⟩]
private def mask_g6_2_20 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g6_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (549700, 90808025, 33444415, 17722982925)
  | 11 => (395136, 59999079, 21018158, 10820551959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_20 : checkProfileCanon true 20 6 2 ivs_g6_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_20) (mask := mask_g6_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_20_0.symm | inr hi => subst hi; exact hst_g6_2_20_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_21_11 : statsWU 263 82 41 = (393372, 59533383, 20922013, 10697608215) := groupStats_263_82_41
private def ivs_g6_2_21 : List AQInterval := [⟨11, 271, 4, 2742438, 3670215, 16382885593, 15570020053, 0⟩, ⟨11, 268, 3, 3670216, 5484008, 27181415186, 26535991854, 0⟩, ⟨11, 289, 3, 5484009, 6560000, 0, 0, 0⟩]
private def mask_g6_2_21 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (393372, 59533383, 20922013, 10697608215)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_21 : checkProfileCanon true 21 6 2 ivs_g6_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_21) (mask := mask_g6_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_21_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_22_11 : statsWU 262 82 41 = (391608, 59069451, 20825868, 10575594099) := groupStats_262_82_41
private def ivs_g6_2_22 : List AQInterval := [⟨11, 275, 4, 2873509, 3829990, 0, 0, 0⟩, ⟨11, 236, 2, 3829991, 5684748, 154084494174, 153443706418, 0⟩, ⟨11, 289, 3, 5684749, 6560000, 0, 0, 0⟩]
private def mask_g6_2_22 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (391608, 59069451, 20825868, 10575594099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_22 : checkProfileCanon true 22 6 2 ivs_g6_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_22) (mask := mask_g6_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_22_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_23_2 : statsWU 277 87 41 = (462903, 73853591, 26078598, 13980513169) := groupStats_277_87_41
private def ivs_g6_2_23 : List AQInterval := [⟨2, 286, 4, 3004580, 3802444, 62551276186, 60209873338, 0⟩, ⟨2, 280, 3, 3802445, 5417460, 105404656148, 104381889067, 0⟩, ⟨2, 298, 3, 5417461, 6560000, 0, 0, 0⟩]
private def mask_g6_2_23 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (462903, 73853591, 26078598, 13980513169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_23 : checkProfileCanon true 23 6 2 ivs_g6_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_23) (mask := mask_g6_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_23_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_24_2 : statsWU 276 87 41 = (460929, 73306793, 25964603, 13829050123) := groupStats_276_87_41
private def ivs_g6_2_24 : List AQInterval := [⟨2, 291, 4, 3135651, 4072450, 15970002458, 14989377120, 0⟩, ⟨2, 286, 3, 4072451, 5841631, 43340357894, 42483707627, 0⟩, ⟨2, 299, 3, 5841632, 6560000, 0, 0, 0⟩]
private def mask_g6_2_24 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (460929, 73306793, 25964603, 13829050123)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_24 : checkProfileCanon true 24 6 2 ivs_g6_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_24) (mask := mask_g6_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_24_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_25_2 : statsWU 275 87 41 = (458955, 72761969, 25850608, 13678678699) := groupStats_275_87_41
private def ivs_g6_2_25 : List AQInterval := [⟨2, 296, 4, 3266722, 4211034, 5155497289, 4200941532, 0⟩, ⟨2, 289, 3, 4211035, 6001437, 26543151294, 25784338754, 0⟩, ⟨2, 300, 3, 6001438, 6560000, 0, 0, 0⟩]
private def mask_g6_2_25 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458955, 72761969, 25850608, 13678678699)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_25 : checkProfileCanon true 25 6 2 ivs_g6_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_25) (mask := mask_g6_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_25_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_26_2 : statsWU 274 87 41 = (456981, 72219119, 25736613, 13529394949) := groupStats_274_87_41
private def ivs_g6_2_26 : List AQInterval := [⟨2, 299, 4, 3397793, 4179530, 0, 0, 0⟩, ⟨2, 288, 3, 4179531, 5882220, 42512795630, 41762038068, 0⟩, ⟨2, 300, 3, 5882221, 6560000, 0, 0, 0⟩]
private def mask_g6_2_26 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456981, 72219119, 25736613, 13529394949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_26 : checkProfileCanon true 26 6 2 ivs_g6_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_26) (mask := mask_g6_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_26_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_27_0 : statsWU 278 94 45 = (533600, 86267825, 32438970, 16442582125) := groupStats_278_94_45
private def ivs_g6_2_27 : List AQInterval := [⟨0, 310, 4, 3528864, 4696523, 0, 0, 0⟩, ⟨0, 302, 3, 4696524, 6560000, 0, 0, 0⟩]
private def mask_g6_2_27 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (533600, 86267825, 32438970, 16442582125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_27 : checkProfileCanon true 27 6 2 ivs_g6_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_27) (mask := mask_g6_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_27_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_28_0 : statsWU 277 94 45 = (531300, 85628425, 32295335, 16264828925) := groupStats_277_94_45
private def ivs_g6_2_28 : List AQInterval := [⟨0, 314, 4, 3659935, 4705367, 0, 0, 0⟩, ⟨0, 302, 3, 4705368, 6560000, 0, 0, 0⟩]
private def mask_g6_2_28 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (531300, 85628425, 32295335, 16264828925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_28 : checkProfileCanon true 28 6 2 ivs_g6_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_28) (mask := mask_g6_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_28_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_29_0 : statsWU 276 94 45 = (529000, 84991325, 32151700, 16088352225) := groupStats_276_94_45
private def ivs_g6_2_29 : List AQInterval := [⟨0, 309, 4, 3791006, 4268632, 0, 0, 0⟩, ⟨0, 294, 3, 4268633, 5934855, 103293191751, 102274678425, 0⟩, ⟨0, 303, 3, 5934856, 6560000, 0, 0, 0⟩]
private def mask_g6_2_29 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529000, 84991325, 32151700, 16088352225)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_29 : checkProfileCanon true 29 6 2 ivs_g6_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_29) (mask := mask_g6_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_29_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_30_0 : statsWU 275 94 45 = (526700, 84356525, 32008065, 15913147425) := groupStats_275_94_45
private def ivs_g6_2_30 : List AQInterval := [⟨0, 312, 4, 3922077, 4049495, 0, 0, 0⟩, ⟨0, 283, 3, 4049496, 5191756, 138308796513, 137075414137, 0⟩, ⟨0, 303, 3, 5191757, 6560000, 0, 0, 0⟩]
private def mask_g6_2_30 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (526700, 84356525, 32008065, 15913147425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_30 : checkProfileCanon true 30 6 2 ivs_g6_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_30) (mask := mask_g6_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_30_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_31_1 : statsWU 179 65 29 = (163725, 17209070, 6822365, 2121059780) := groupStats_179_65_29
private def ivs_g6_2_31 : List AQInterval := [⟨1, 194, 2, 4053148, 4920492, 47265457196, 46690246223, 0⟩, ⟨1, 212, 2, 4920493, 6560000, 0, 0, 0⟩]
private def mask_g6_2_31 (i : Nat) : Bool := (i == 1)
private def pSt_g6_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163725, 17209070, 6822365, 2121059780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_31 : checkProfileCanon true 31 6 2 ivs_g6_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_31) (mask := mask_g6_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_1.symm)
    (by intro i hi; unfold mask_g6_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_31_1.symm)
    (by decide +kernel)

private theorem hst_g6_2_32_1 : statsWU 178 65 29 = (162615, 17010380, 6774690, 2085494270) := groupStats_178_65_29
private def ivs_g6_2_32 : List AQInterval := [⟨1, 200, 2, 4184219, 5443283, 37078052789, 36634944665, 0⟩, ⟨1, 213, 2, 5443284, 6560000, 0, 0, 0⟩]
private def mask_g6_2_32 (i : Nat) : Bool := (i == 1)
private def pSt_g6_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162615, 17010380, 6774690, 2085494270)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_32 : checkProfileCanon true 32 6 2 ivs_g6_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_32) (mask := mask_g6_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_1.symm)
    (by intro i hi; unfold mask_g6_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_32_1.symm)
    (by decide +kernel)

private theorem hst_g6_2_33_2 : statsWU 267 87 41 = (443163, 68474441, 24938648, 12514531939) := groupStats_267_87_41
private def ivs_g6_2_33 : List AQInterval := [⟨2, 285, 3, 4315290, 5336844, 70499846307, 69450464257, 0⟩, ⟨2, 305, 3, 5336845, 6560000, 0, 0, 0⟩]
private def mask_g6_2_33 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (443163, 68474441, 24938648, 12514531939)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_33 : checkProfileCanon true 33 6 2 ivs_g6_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_33) (mask := mask_g6_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_33_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_34_2 : statsWU 266 87 41 = (441189, 67947383, 24824653, 12373807453) := groupStats_266_87_41
private def ivs_g6_2_34 : List AQInterval := [⟨2, 292, 3, 4446361, 5704451, 60258135112, 59382630659, 0⟩, ⟨2, 306, 3, 5704452, 6560000, 0, 0, 0⟩]
private def mask_g6_2_34 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (441189, 67947383, 24824653, 12373807453)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_34 : checkProfileCanon true 34 6 2 ivs_g6_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_34) (mask := mask_g6_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_34_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_35_2 : statsWU 265 87 41 = (439215, 67422299, 24710658, 12234135109) := groupStats_265_87_41
private def ivs_g6_2_35 : List AQInterval := [⟨2, 296, 3, 4577432, 5929495, 37802858135, 36959469661, 0⟩, ⟨2, 307, 3, 5929496, 6560000, 0, 0, 0⟩]
private def mask_g6_2_35 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (439215, 67422299, 24710658, 12234135109)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_35 : checkProfileCanon true 35 6 2 ivs_g6_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_35) (mask := mask_g6_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_35_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_36_2 : statsWU 264 87 41 = (437241, 66899189, 24596663, 12095510959) := groupStats_264_87_41
private def ivs_g6_2_36 : List AQInterval := [⟨2, 299, 3, 4708503, 6107590, 12364320937, 11670883612, 0⟩, ⟨2, 308, 3, 6107591, 6560000, 0, 0, 0⟩]
private def mask_g6_2_36 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437241, 66899189, 24596663, 12095510959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_36 : checkProfileCanon true 36 6 2 ivs_g6_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_36) (mask := mask_g6_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_36_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_37_2 : statsWU 263 87 41 = (435267, 66378053, 24482668, 11957931055) := groupStats_263_87_41
private def ivs_g6_2_37 : List AQInterval := [⟨2, 303, 3, 4839574, 6266195, 5600682789, 4883826642, 0⟩, ⟨2, 310, 3, 6266196, 6560000, 0, 0, 0⟩]
private def mask_g6_2_37 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435267, 66378053, 24482668, 11957931055)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_37 : checkProfileCanon true 37 6 2 ivs_g6_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_37) (mask := mask_g6_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_37_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_38_2 : statsWU 262 87 41 = (433293, 65858891, 24368673, 11821391449) := groupStats_262_87_41
private def ivs_g6_2_38 : List AQInterval := [⟨2, 307, 3, 4970645, 6393709, 3355533604, 2646307079, 0⟩, ⟨2, 311, 3, 6393710, 6560000, 0, 0, 0⟩]
private def mask_g6_2_38 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433293, 65858891, 24368673, 11821391449)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_38 : checkProfileCanon true 38 6 2 ivs_g6_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_38) (mask := mask_g6_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_38_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_39_2 : statsWU 261 87 41 = (431319, 65341703, 24254678, 11685888193) := groupStats_261_87_41
private def ivs_g6_2_39 : List AQInterval := [⟨2, 310, 3, 5101716, 6451869, 0, 0, 0⟩, ⟨2, 313, 3, 6451870, 6560000, 0, 0, 0⟩]
private def mask_g6_2_39 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431319, 65341703, 24254678, 11685888193)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_39 : checkProfileCanon true 39 6 2 ivs_g6_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_39) (mask := mask_g6_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_39_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_40_2 : statsWU 260 87 41 = (429345, 64826489, 24140683, 11551417339) := groupStats_260_87_41
private def ivs_g6_2_40 : List AQInterval := [⟨2, 312, 3, 5232787, 6417730, 0, 0, 0⟩, ⟨2, 268, 2, 6417731, 6560000, 0, 0, 0⟩]
private def mask_g6_2_40 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429345, 64826489, 24140683, 11551417339)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_40 : checkProfileCanon true 40 6 2 ivs_g6_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_40) (mask := mask_g6_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_40_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_41_2 : statsWU 259 87 41 = (427371, 64313249, 24026688, 11417974939) := groupStats_259_87_41
private def ivs_g6_2_41 : List AQInterval := [⟨2, 308, 3, 5363858, 6091762, 0, 0, 0⟩, ⟨2, 265, 2, 6091763, 6560000, 0, 0, 0⟩]
private def mask_g6_2_41 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (427371, 64313249, 24026688, 11417974939)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_41 : checkProfileCanon true 41 6 2 ivs_g6_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_41) (mask := mask_g6_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_41_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_42_1 : statsWU 168 65 29 = (151515, 15084530, 6297940, 1751267720) := groupStats_168_65_29
private def ivs_g6_2_42 : List AQInterval := [⟨1, 215, 2, 5494929, 5940730, 0, 0, 0⟩, ⟨1, 174, 1, 5940731, 6560000, 79764387955, 79610138133, 0⟩]
private def mask_g6_2_42 (i : Nat) : Bool := (i == 1)
private def pSt_g6_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (151515, 15084530, 6297940, 1751267720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_42 : checkProfileCanon true 42 6 2 ivs_g6_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_42) (mask := mask_g6_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_1.symm)
    (by intro i hi; unfold mask_g6_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_42_1.symm)
    (by decide +kernel)

private theorem hst_g6_2_43_0 : statsWU 262 94 45 = (496800, 76313425, 30140810, 13749134925) := groupStats_262_94_45
private def ivs_g6_2_43 : List AQInterval := [⟨0, 316, 3, 5626000, 6560000, 0, 0, 0⟩]
private def mask_g6_2_43 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496800, 76313425, 30140810, 13749134925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_43 : checkProfileCanon true 43 6 2 ivs_g6_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_43) (mask := mask_g6_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_43_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_44_0 : statsWU 261 94 45 = (494500, 75710825, 29997175, 13591253725) := groupStats_261_94_45
private def ivs_g6_2_44 : List AQInterval := [⟨0, 320, 3, 5757071, 6545476, 0, 0, 0⟩, ⟨0, 274, 2, 6545477, 6560000, 0, 0, 0⟩]
private def mask_g6_2_44 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494500, 75710825, 29997175, 13591253725)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_44 : checkProfileCanon true 44 6 2 ivs_g6_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_44) (mask := mask_g6_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_44_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_45_0 : statsWU 260 94 45 = (492200, 75110525, 29853540, 13434575425) := groupStats_260_94_45
private def ivs_g6_2_45 : List AQInterval := [⟨0, 270, 2, 5888142, 6560000, 155700021272, 154816032538, 0⟩]
private def mask_g6_2_45 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (492200, 75110525, 29853540, 13434575425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_45 : checkProfileCanon true 45 6 2 ivs_g6_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_45) (mask := mask_g6_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_45_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_46_0 : statsWU 259 94 45 = (489900, 74512525, 29709905, 13279095425) := groupStats_259_94_45
private def ivs_g6_2_46 : List AQInterval := [⟨0, 269, 2, 6019213, 6560000, 158758159302, 157686537283, 0⟩]
private def mask_g6_2_46 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (489900, 74512525, 29709905, 13279095425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_46 : checkProfileCanon true 46 6 2 ivs_g6_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_46) (mask := mask_g6_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_46_0.symm)
    (by decide +kernel)

theorem groupHi_6_2_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 6 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g6_2_4, hpr_g6_2_4⟩
  | 5 => exact ⟨ivs_g6_2_5, hpr_g6_2_5⟩
  | 6 => exact ⟨ivs_g6_2_6, hpr_g6_2_6⟩
  | 7 => exact ⟨ivs_g6_2_7, hpr_g6_2_7⟩
  | 8 => exact ⟨ivs_g6_2_8, hpr_g6_2_8⟩
  | 9 => exact ⟨ivs_g6_2_9, hpr_g6_2_9⟩
  | 10 => exact ⟨ivs_g6_2_10, hpr_g6_2_10⟩
  | 11 => exact ⟨ivs_g6_2_11, hpr_g6_2_11⟩
  | 12 => exact ⟨ivs_g6_2_12, hpr_g6_2_12⟩
  | 13 => exact ⟨ivs_g6_2_13, hpr_g6_2_13⟩
  | 14 => exact ⟨ivs_g6_2_14, hpr_g6_2_14⟩
  | 15 => exact ⟨ivs_g6_2_15, hpr_g6_2_15⟩
  | 16 => exact ⟨ivs_g6_2_16, hpr_g6_2_16⟩
  | 17 => exact ⟨ivs_g6_2_17, hpr_g6_2_17⟩
  | 18 => exact ⟨ivs_g6_2_18, hpr_g6_2_18⟩
  | 19 => exact ⟨ivs_g6_2_19, hpr_g6_2_19⟩
  | 20 => exact ⟨ivs_g6_2_20, hpr_g6_2_20⟩
  | 21 => exact ⟨ivs_g6_2_21, hpr_g6_2_21⟩
  | 22 => exact ⟨ivs_g6_2_22, hpr_g6_2_22⟩
  | 23 => exact ⟨ivs_g6_2_23, hpr_g6_2_23⟩
  | 24 => exact ⟨ivs_g6_2_24, hpr_g6_2_24⟩
  | 25 => exact ⟨ivs_g6_2_25, hpr_g6_2_25⟩
  | 26 => exact ⟨ivs_g6_2_26, hpr_g6_2_26⟩
  | 27 => exact ⟨ivs_g6_2_27, hpr_g6_2_27⟩
  | 28 => exact ⟨ivs_g6_2_28, hpr_g6_2_28⟩
  | 29 => exact ⟨ivs_g6_2_29, hpr_g6_2_29⟩
  | 30 => exact ⟨ivs_g6_2_30, hpr_g6_2_30⟩
  | 31 => exact ⟨ivs_g6_2_31, hpr_g6_2_31⟩
  | 32 => exact ⟨ivs_g6_2_32, hpr_g6_2_32⟩
  | 33 => exact ⟨ivs_g6_2_33, hpr_g6_2_33⟩
  | 34 => exact ⟨ivs_g6_2_34, hpr_g6_2_34⟩
  | 35 => exact ⟨ivs_g6_2_35, hpr_g6_2_35⟩
  | 36 => exact ⟨ivs_g6_2_36, hpr_g6_2_36⟩
  | 37 => exact ⟨ivs_g6_2_37, hpr_g6_2_37⟩
  | 38 => exact ⟨ivs_g6_2_38, hpr_g6_2_38⟩
  | 39 => exact ⟨ivs_g6_2_39, hpr_g6_2_39⟩
  | 40 => exact ⟨ivs_g6_2_40, hpr_g6_2_40⟩
  | 41 => exact ⟨ivs_g6_2_41, hpr_g6_2_41⟩
  | 42 => exact ⟨ivs_g6_2_42, hpr_g6_2_42⟩
  | 43 => exact ⟨ivs_g6_2_43, hpr_g6_2_43⟩
  | 44 => exact ⟨ivs_g6_2_44, hpr_g6_2_44⟩
  | 45 => exact ⟨ivs_g6_2_45, hpr_g6_2_45⟩
  | 46 => exact ⟨ivs_g6_2_46, hpr_g6_2_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
