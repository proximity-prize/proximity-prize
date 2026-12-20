import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup19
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

private abbrev pB_g6_1_0 := baseRank_94_46
private abbrev pT_g6_1_0 := tailRank_94_46
private theorem hpT_g6_1_0 : buildWUTables 94 46 = (pB_g6_1_0, pT_g6_1_0) := rank_eq_94_46
private abbrev pB_g6_1_1 := baseRank_65_30
private abbrev pT_g6_1_1 := tailRank_65_30
private theorem hpT_g6_1_1 : buildWUTables 65 30 = (pB_g6_1_1, pT_g6_1_1) := rank_eq_65_30
private abbrev pB_g6_1_2 := baseRank_87_42
private abbrev pT_g6_1_2 := tailRank_87_42
private theorem hpT_g6_1_2 : buildWUTables 87 42 = (pB_g6_1_2, pT_g6_1_2) := rank_eq_87_42
private abbrev pB_g6_1_11 := baseRank_82_42
private abbrev pT_g6_1_11 := tailRank_82_42
private theorem hpT_g6_1_11 : buildWUTables 82 42 = (pB_g6_1_11, pT_g6_1_11) := rank_eq_82_42
private abbrev pB_g6_1_32 := baseRank_93_46
private abbrev pT_g6_1_32 := tailRank_93_46
private theorem hpT_g6_1_32 : buildWUTables 93 46 = (pB_g6_1_32, pT_g6_1_32) := rank_eq_93_46
private def pTbl_g6_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 32 => (pB_g6_1_32, pT_g6_1_32)
  | 0 => (pB_g6_1_0, pT_g6_1_0)
  | 1 => (pB_g6_1_1, pT_g6_1_1)
  | 2 => (pB_g6_1_2, pT_g6_1_2)
  | 11 => (pB_g6_1_11, pT_g6_1_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_1_5_2 : statsWU 295 87 42 = (499445, 84204449, 28216858, 16932313949) := groupStats_295_87_42
private def ivs_g6_1_5 : List AQInterval := [⟨2, 258, 7, 645383, 1349892, 0, 0, 0⟩, ⟨2, 252, 5, 1349893, 2185324, 81809421630, 81093259038, 0⟩, ⟨2, 255, 5, 2185325, 2349477, 0, 0, 0⟩, ⟨2, 274, 3, 2349478, 6560000, 0, 0, 0⟩]
private def mask_g6_1_5 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (499445, 84204449, 28216858, 16932313949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_5 : checkProfileCanon true 5 6 1 ivs_g6_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_5) (mask := mask_g6_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_5_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_6_2 : statsWU 294 87 42 = (497467, 83620939, 28102521, 16760178499) := groupStats_294_87_42
private def ivs_g6_1_6 : List AQInterval := [⟨2, 257, 7, 776454, 1017451, 0, 0, 0⟩, ⟨2, 256, 6, 1017452, 1676616, 109133618692, 108174699731, 0⟩, ⟨2, 255, 6, 1676617, 1773948, 0, 0, 0⟩, ⟨2, 240, 3, 1773949, 3300744, 387064526246, 386590225582, 0⟩, ⟨2, 240, 3, 3300745, 4152483, 0, 0, 0⟩, ⟨2, 275, 3, 4152484, 6560000, 0, 0, 0⟩]
private def mask_g6_1_6 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (497467, 83620939, 28102521, 16760178499)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_6 : checkProfileCanon true 6 6 1 ivs_g6_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_6) (mask := mask_g6_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_6_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_7_2 : statsWU 293 87 42 = (495489, 83039407, 27988184, 16589208091) := groupStats_293_87_42
private def ivs_g6_1_7 : List AQInterval := [⟨2, 262, 7, 907525, 1000288, 0, 0, 0⟩, ⟨2, 257, 6, 1000289, 1638258, 110112805554, 109148549325, 0⟩, ⟨2, 257, 6, 1638259, 1796801, 0, 0, 0⟩, ⟨2, 267, 5, 1796802, 2737748, 0, 0, 0⟩, ⟨2, 277, 3, 2737749, 6560000, 0, 0, 0⟩]
private def mask_g6_1_7 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (495489, 83039407, 27988184, 16589208091)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_7 : checkProfileCanon true 7 6 1 ivs_g6_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_7) (mask := mask_g6_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_7_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_8_2 : statsWU 292 87 42 = (493511, 82459853, 27873847, 16419398769) := groupStats_292_87_42
private def ivs_g6_1_8 : List AQInterval := [⟨2, 260, 6, 1038596, 1198645, 113757566370, 112777301910, 0⟩, ⟨2, 261, 6, 1198646, 1870711, 0, 0, 0⟩, ⟨2, 263, 6, 1870712, 1926177, 0, 0, 0⟩, ⟨2, 272, 5, 1926178, 2880918, 0, 0, 0⟩, ⟨2, 279, 3, 2880919, 6560000, 0, 0, 0⟩]
private def mask_g6_1_8 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (493511, 82459853, 27873847, 16419398769)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_8 : checkProfileCanon true 8 6 1 ivs_g6_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_8) (mask := mask_g6_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_8_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_9_2 : statsWU 291 87 42 = (491533, 81882277, 27759510, 16250746577) := groupStats_291_87_42
private def ivs_g6_1_9 : List AQInterval := [⟨2, 266, 6, 1169667, 1431723, 69450366370, 68475598772, 0⟩, ⟨2, 269, 6, 1431724, 2031404, 0, 0, 0⟩, ⟨2, 258, 4, 2031405, 3098232, 129812981792, 129233848117, 0⟩, ⟨2, 258, 4, 3098233, 3208604, 0, 0, 0⟩, ⟨2, 280, 3, 3208605, 6558737, 0, 0, 0⟩, ⟨2, 281, 3, 6558738, 6560000, 0, 0, 0⟩]
private def mask_g6_1_9 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (491533, 81882277, 27759510, 16250746577)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_9 : checkProfileCanon true 9 6 1 ivs_g6_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_9) (mask := mask_g6_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_9_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_10_2 : statsWU 290 87 42 = (489555, 81306679, 27645173, 16083247559) := groupStats_290_87_42
private def ivs_g6_1_10 : List AQInterval := [⟨2, 273, 6, 1300738, 2021965, 0, 0, 0⟩, ⟨2, 277, 5, 2021966, 2987938, 0, 0, 0⟩, ⟨2, 278, 5, 2987939, 3019780, 0, 0, 0⟩, ⟨2, 232, 2, 3019781, 6560000, 0, 0, 0⟩]
private def mask_g6_1_10 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (489555, 81306679, 27645173, 16083247559)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_10 : checkProfileCanon true 10 6 1 ivs_g6_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_10) (mask := mask_g6_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_10_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_11_2 : statsWU 289 87 42 = (487577, 80733059, 27530836, 15916897759) := groupStats_289_87_42
private theorem hst_g6_1_11_11 : statsWU 273 82 42 = (411012, 64269723, 21883463, 11969461035) := groupStats_273_82_42
private def ivs_g6_1_11 : List AQInterval := [⟨2, 272, 6, 1431809, 1589026, 0, 0, 0⟩, ⟨11, 254, 5, 1589027, 2308251, 40544301219, 39861836781, 0⟩, ⟨11, 255, 5, 2308252, 2497803, 0, 0, 0⟩, ⟨11, 224, 2, 2497804, 4892048, 239655394824, 239367568236, 0⟩, ⟨11, 222, 2, 4892049, 6410424, 0, 0, 0⟩, ⟨11, 224, 2, 6410425, 6560000, 0, 0, 0⟩]
private def mask_g6_1_11 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (487577, 80733059, 27530836, 15916897759)
  | 11 => (411012, 64269723, 21883463, 11969461035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_11 : checkProfileCanon true 11 6 1 ivs_g6_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_11) (mask := mask_g6_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_11_2.symm | inr hi => subst hi; exact hst_g6_1_11_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_12_0 : statsWU 293 94 46 = (568841, 96260794, 34662406, 19290370176) := groupStats_293_94_46
private def ivs_g6_1_12 : List AQInterval := [⟨0, 282, 6, 1562880, 2181925, 0, 0, 0⟩, ⟨0, 285, 5, 2181926, 3154415, 0, 0, 0⟩, ⟨0, 287, 5, 3154416, 3219154, 0, 0, 0⟩, ⟨0, 237, 2, 3219155, 6560000, 0, 0, 0⟩]
private def mask_g6_1_12 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (568841, 96260794, 34662406, 19290370176)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_12 : checkProfileCanon true 12 6 1 ivs_g6_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_12) (mask := mask_g6_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_12_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_13_11 : statsWU 271 82 42 = (407484, 63308343, 21691173, 11707484103) := groupStats_271_82_42
private def ivs_g6_1_13 : List AQInterval := [⟨11, 260, 5, 1693951, 2524183, 0, 0, 0⟩, ⟨11, 262, 5, 2524184, 2581028, 0, 0, 0⟩, ⟨11, 242, 3, 2581029, 4024561, 102719095272, 102339528336, 0⟩, ⟨11, 242, 3, 4024562, 4312742, 0, 0, 0⟩, ⟨11, 279, 3, 4312743, 6560000, 0, 0, 0⟩]
private def mask_g6_1_13 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (407484, 63308343, 21691173, 11707484103)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_13 : checkProfileCanon true 13 6 1 ivs_g6_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_13) (mask := mask_g6_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_13_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_14_2 : statsWU 286 87 42 = (481643, 79024067, 27187825, 15424704107) := groupStats_286_87_42
private theorem hst_g6_1_14_11 : statsWU 270 82 42 = (405720, 62830299, 21595028, 11577934179) := groupStats_270_82_42
private def ivs_g6_1_14 : List AQInterval := [⟨11, 262, 5, 1825022, 2041953, 0, 0, 0⟩, ⟨2, 279, 5, 2041954, 2835103, 42628432041, 41841863484, 0⟩, ⟨2, 279, 5, 2835104, 2910329, 0, 0, 0⟩, ⟨11, 229, 2, 2910330, 5221562, 220975390776, 220689665112, 0⟩, ⟨11, 228, 2, 5221563, 6560000, 0, 0, 0⟩]
private def mask_g6_1_14 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (481643, 79024067, 27187825, 15424704107)
  | 11 => (405720, 62830299, 21595028, 11577934179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_14 : checkProfileCanon true 14 6 1 ivs_g6_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_14) (mask := mask_g6_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_14_2.symm | inr hi => subst hi; exact hst_g6_1_14_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_15_2 : statsWU 285 87 42 = (479665, 78458359, 27073488, 15262911619) := groupStats_285_87_42
private def ivs_g6_1_15 : List AQInterval := [⟨2, 275, 5, 1956093, 2026697, 81502021049, 80706265912, 0⟩, ⟨2, 280, 5, 2026698, 2794420, 44250821049, 43459687389, 0⟩, ⟨2, 278, 5, 2794421, 2828281, 0, 0, 0⟩, ⟨2, 280, 4, 2828282, 4042628, 0, 0, 0⟩, ⟨2, 290, 3, 4042629, 6560000, 0, 0, 0⟩]
private def mask_g6_1_15 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (479665, 78458359, 27073488, 15262911619)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_15 : checkProfileCanon true 15 6 1 ivs_g6_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_15) (mask := mask_g6_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_15_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_16_2 : statsWU 284 87 42 = (477687, 77894629, 26959151, 15102248569) := groupStats_284_87_42
private def ivs_g6_1_16 : List AQInterval := [⟨2, 281, 5, 2087164, 2862910, 0, 0, 0⟩, ⟨2, 283, 5, 2862911, 2924155, 0, 0, 0⟩, ⟨2, 284, 4, 2924156, 4179419, 0, 0, 0⟩, ⟨2, 285, 4, 4179420, 4220204, 0, 0, 0⟩, ⟨2, 291, 3, 4220205, 6560000, 0, 0, 0⟩]
private def mask_g6_1_16 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (477687, 77894629, 26959151, 15102248569)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_16 : checkProfileCanon true 16 6 1 ivs_g6_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_16) (mask := mask_g6_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_16_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_17_2 : statsWU 283 87 42 = (475709, 77332877, 26844814, 14942711001) := groupStats_283_87_42
private def ivs_g6_1_17 : List AQInterval := [⟨2, 285, 5, 2218235, 2841831, 0, 0, 0⟩, ⟨2, 282, 4, 2841832, 4029784, 26817710046, 26222871051, 0⟩, ⟨2, 283, 4, 4029785, 4107070, 0, 0, 0⟩, ⟨2, 242, 2, 4107071, 6560000, 0, 0, 0⟩]
private def mask_g6_1_17 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (475709, 77332877, 26844814, 14942711001)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_17 : checkProfileCanon true 17 6 1 ivs_g6_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_17) (mask := mask_g6_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_17_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_18_0 : statsWU 287 94 46 = (555023, 92246665, 33798922, 18124225399) := groupStats_287_94_46
private def ivs_g6_1_18 : List AQInterval := [⟨0, 296, 5, 2349306, 3171184, 27143284521, 26220671607, 0⟩, ⟨0, 296, 5, 3171185, 3243870, 0, 0, 0⟩, ⟨0, 268, 3, 3243871, 4576206, 248949155875, 248424352841, 0⟩, ⟨0, 268, 3, 4576207, 4879854, 0, 0, 0⟩, ⟨0, 295, 3, 4879855, 6560000, 0, 0, 0⟩]
private def mask_g6_1_18 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (555023, 92246665, 33798922, 18124225399)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_18 : checkProfileCanon true 18 6 1 ivs_g6_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_18) (mask := mask_g6_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_18_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_19_0 : statsWU 286 94 46 = (552720, 91585704, 33655008, 17934529592) := groupStats_286_94_46
private def ivs_g6_1_19 : List AQInterval := [⟨0, 297, 5, 2480377, 3138234, 0, 0, 0⟩, ⟨0, 293, 4, 3138235, 4403841, 0, 0, 0⟩, ⟨0, 295, 4, 4403842, 4484360, 0, 0, 0⟩, ⟨0, 296, 3, 4484361, 6560000, 0, 0, 0⟩]
private def mask_g6_1_19 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (552720, 91585704, 33655008, 17934529592)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_19 : checkProfileCanon true 19 6 1 ivs_g6_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_19) (mask := mask_g6_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_19_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_20_0 : statsWU 285 94 46 = (550417, 90927046, 33511094, 17746153404) := groupStats_285_94_46
private theorem hst_g6_1_20_11 : statsWU 264 82 42 = (395136, 59999079, 21018158, 10820551959) := groupStats_264_82_42
private def ivs_g6_1_20 : List AQInterval := [⟨0, 299, 5, 2611448, 2685675, 0, 0, 0⟩, ⟨11, 266, 4, 2685676, 3435910, 35190668757, 34655179674, 0⟩, ⟨11, 268, 4, 3435911, 3703866, 0, 0, 0⟩, ⟨11, 238, 2, 3703867, 5958507, 165567394824, 165294274704, 0⟩, ⟨11, 236, 2, 5958508, 6560000, 0, 0, 0⟩]
private def mask_g6_1_20 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g6_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (550417, 90927046, 33511094, 17746153404)
  | 11 => (395136, 59999079, 21018158, 10820551959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_20 : checkProfileCanon true 20 6 1 ivs_g6_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_20) (mask := mask_g6_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_20_0.symm | inr hi => subst hi; exact hst_g6_1_20_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_21_11 : statsWU 263 82 42 = (393372, 59533383, 20922013, 10697608215) := groupStats_263_82_42
private def ivs_g6_1_21 : List AQInterval := [⟨11, 270, 4, 2742519, 3619636, 17550668757, 17018681214, 0⟩, ⟨11, 271, 4, 3619637, 3759345, 0, 0, 0⟩, ⟨11, 268, 3, 3759346, 5580127, 0, 0, 0⟩, ⟨11, 289, 3, 5580128, 6560000, 0, 0, 0⟩]
private def mask_g6_1_21 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (393372, 59533383, 20922013, 10697608215)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_21 : checkProfileCanon true 21 6 1 ivs_g6_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_21) (mask := mask_g6_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_21_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_22_11 : statsWU 262 82 42 = (391608, 59069451, 20825868, 10575594099) := groupStats_262_82_42
private def ivs_g6_1_22 : List AQInterval := [⟨11, 274, 4, 2873590, 3790136, 0, 0, 0⟩, ⟨11, 275, 4, 3790137, 3825168, 0, 0, 0⟩, ⟨11, 236, 2, 3825169, 5512291, 176151394824, 175876173780, 0⟩, ⟨11, 236, 2, 5512292, 6518779, 0, 0, 0⟩, ⟨11, 237, 2, 6518780, 6560000, 0, 0, 0⟩]
private def mask_g6_1_22 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (391608, 59069451, 20825868, 10575594099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_22 : checkProfileCanon true 22 6 1 ivs_g6_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_22) (mask := mask_g6_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_22_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_23_1 : statsWU 187 65 30 = (173538, 18940938, 7262060, 2433233400) := groupStats_187_65_30
private theorem hst_g6_1_23_11 : statsWU 261 82 42 = (389844, 58607283, 20729723, 10454506083) := groupStats_261_82_42
private def ivs_g6_1_23 : List AQInterval := [⟨11, 275, 4, 3004661, 3222379, 0, 0, 0⟩, ⟨1, 208, 3, 3222380, 3769569, 0, 0, 0⟩, ⟨1, 194, 2, 3769570, 5277210, 55618901030, 55493309683, 0⟩, ⟨1, 208, 2, 5277211, 6560000, 0, 0, 0⟩]
private def mask_g6_1_23 (i : Nat) : Bool := (i == 1) || (((i == 11)))
private def pSt_g6_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (173538, 18940938, 7262060, 2433233400)
  | 11 => (389844, 58607283, 20729723, 10454506083)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_23 : checkProfileCanon true 23 6 1 ivs_g6_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_23) (mask := mask_g6_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_1.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_23_1.symm | inr hi => subst hi; exact hst_g6_1_23_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_24_2 : statsWU 276 87 42 = (461863, 73455997, 26044455, 13857129217) := groupStats_276_87_42
private def ivs_g6_1_24 : List AQInterval := [⟨2, 291, 4, 3135732, 3994221, 51915230030, 51285511012, 0⟩, ⟨2, 291, 4, 3994222, 4146391, 0, 0, 0⟩, ⟨2, 285, 3, 4146392, 5885473, 0, 0, 0⟩, ⟨2, 298, 3, 5885474, 6560000, 0, 0, 0⟩]
private def mask_g6_1_24 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (461863, 73455997, 26044455, 13857129217)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_24 : checkProfileCanon true 24 6 1 ivs_g6_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_24) (mask := mask_g6_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_24_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_25_2 : statsWU 275 87 42 = (459885, 72910069, 25930118, 13706453089) := groupStats_275_87_42
private def ivs_g6_1_25 : List AQInterval := [⟨2, 295, 4, 3266803, 4170373, 20267230030, 19641437342, 0⟩, ⟨2, 295, 4, 4170374, 4234193, 0, 0, 0⟩, ⟨2, 290, 3, 4234194, 5994242, 63080472474, 62625018591, 0⟩, ⟨2, 289, 3, 5994243, 6071977, 0, 0, 0⟩, ⟨2, 299, 3, 6071978, 6560000, 0, 0, 0⟩]
private def mask_g6_1_25 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (459885, 72910069, 25930118, 13706453089)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_25 : checkProfileCanon true 25 6 1 ivs_g6_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_25) (mask := mask_g6_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_25_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_26_2 : statsWU 274 87 42 = (457907, 72366119, 25815781, 13556866839) := groupStats_274_87_42
private def ivs_g6_1_26 : List AQInterval := [⟨2, 298, 4, 3397874, 4250096, 0, 0, 0⟩, ⟨2, 290, 3, 4250097, 5960875, 63070872474, 62615419782, 0⟩, ⟨2, 290, 3, 5960876, 6093806, 0, 0, 0⟩, ⟨2, 300, 3, 6093807, 6560000, 0, 0, 0⟩]
private def mask_g6_1_26 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (457907, 72366119, 25815781, 13556866839)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_26 : checkProfileCanon true 26 6 1 ivs_g6_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_26) (mask := mask_g6_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_26_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_27_0 : statsWU 278 94 46 = (534296, 86380924, 32503696, 16464082516) := groupStats_278_94_46
private def ivs_g6_1_27 : List AQInterval := [⟨0, 309, 4, 3528945, 4691768, 0, 0, 0⟩, ⟨0, 310, 4, 4691769, 4723620, 0, 0, 0⟩, ⟨0, 301, 3, 4723621, 6560000, 0, 0, 0⟩]
private def mask_g6_1_27 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (534296, 86380924, 32503696, 16464082516)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_27 : checkProfileCanon true 27 6 1 ivs_g6_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_27) (mask := mask_g6_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_27_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_28_0 : statsWU 277 94 46 = (531993, 85740690, 32359782, 16286097464) := groupStats_277_94_46
private def ivs_g6_1_28 : List AQInterval := [⟨0, 314, 4, 3660016, 4756569, 0, 0, 0⟩, ⟨0, 302, 3, 4756570, 6560000, 0, 0, 0⟩]
private def mask_g6_1_28 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (531993, 85740690, 32359782, 16286097464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_28 : checkProfileCanon true 28 6 1 ivs_g6_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_28) (mask := mask_g6_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_28_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_29_0 : statsWU 276 94 46 = (529690, 85102759, 32215868, 16109390577) := groupStats_276_94_46
private def ivs_g6_1_29 : List AQInterval := [⟨0, 310, 4, 3791087, 4510793, 0, 0, 0⟩, ⟨0, 297, 3, 4510794, 6301131, 0, 0, 0⟩, ⟨0, 300, 3, 6301132, 6460506, 0, 0, 0⟩, ⟨0, 302, 3, 6460507, 6560000, 0, 0, 0⟩]
private def mask_g6_1_29 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529690, 85102759, 32215868, 16109390577)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_29 : checkProfileCanon true 29 6 1 ivs_g6_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_29) (mask := mask_g6_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_29_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_30_0 : statsWU 275 94 46 = (527387, 84467131, 32071954, 15933957249) := groupStats_275_94_46
private def ivs_g6_1_30 : List AQInterval := [⟨0, 311, 4, 3922158, 4095975, 0, 0, 0⟩, ⟨0, 286, 3, 4095976, 5232253, 200347486416, 199801137795, 0⟩, ⟨0, 288, 3, 5232254, 5750643, 0, 0, 0⟩, ⟨0, 303, 3, 5750644, 6560000, 0, 0, 0⟩]
private def mask_g6_1_30 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (527387, 84467131, 32071954, 15933957249)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_30 : checkProfileCanon true 30 6 1 ivs_g6_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_30) (mask := mask_g6_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_30_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_31_11 : statsWU 253 82 42 = (375732, 54973443, 19960563, 9518718195) := groupStats_253_82_42
private def ivs_g6_1_31 : List AQInterval := [⟨11, 272, 3, 4053229, 5145672, 41121022573, 40724821337, 0⟩, ⟨11, 273, 3, 5145673, 5439382, 0, 0, 0⟩, ⟨11, 244, 2, 5439383, 6560000, 0, 0, 0⟩]
private def mask_g6_1_31 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (375732, 54973443, 19960563, 9518718195)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_31 : checkProfileCanon true 31 6 1 ivs_g6_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_31) (mask := mask_g6_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_31_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_32_1 : statsWU 178 65 30 = (163494, 17102886, 6829610, 2096802924) := groupStats_178_65_30
private def ivs_g6_1_32 : List AQInterval := [⟨1, 198, 2, 4184300, 5252079, 47807695886, 47681031448, 0⟩, ⟨1, 198, 2, 5252080, 5597674, 0, 0, 0⟩, ⟨1, 212, 2, 5597675, 6560000, 0, 0, 0⟩]
private def mask_g6_1_32 (i : Nat) : Bool := (i == 1)
private def pSt_g6_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163494, 17102886, 6829610, 2096802924)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_32 : checkProfileCanon true 32 6 1 ivs_g6_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_32) (mask := mask_g6_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_1.symm)
    (by intro i hi; unfold mask_g6_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_32_1.symm)
    (by decide +kernel)

private theorem hst_g6_1_33_1 : statsWU 177 65 30 = (162378, 16904238, 6781560, 2061443580) := groupStats_177_65_30
private def ivs_g6_1_33 : List AQInterval := [⟨1, 201, 2, 4315371, 5631756, 24604498454, 24481732159, 0⟩, ⟨1, 202, 2, 5631757, 5880389, 0, 0, 0⟩, ⟨1, 212, 2, 5880390, 6560000, 0, 0, 0⟩]
private def mask_g6_1_33 (i : Nat) : Bool := (i == 1)
private def pSt_g6_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162378, 16904238, 6781560, 2061443580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_33 : checkProfileCanon true 33 6 1 ivs_g6_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_33) (mask := mask_g6_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_1.symm)
    (by intro i hi; unfold mask_g6_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_33_1.symm)
    (by decide +kernel)

private theorem hst_g6_1_34_2 : statsWU 266 87 42 = (442083, 68085727, 24901085, 12398937727) := groupStats_266_87_42
private def ivs_g6_1_34 : List AQInterval := [⟨2, 291, 3, 4446442, 5531559, 101496445748, 101025615658, 0⟩, ⟨2, 291, 3, 5531560, 5839302, 0, 0, 0⟩, ⟨2, 306, 3, 5839303, 6560000, 0, 0, 0⟩]
private def mask_g6_1_34 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (442083, 68085727, 24901085, 12398937727)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_34 : checkProfileCanon true 34 6 1 ivs_g6_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_34) (mask := mask_g6_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_34_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_35_2 : statsWU 265 87 42 = (440105, 67559579, 24786748, 12258982359) := groupStats_265_87_42
private def ivs_g6_1_35 : List AQInterval := [⟨2, 296, 3, 4577513, 5793405, 83106032453, 82632205807, 0⟩, ⟨2, 295, 3, 5793406, 6012450, 0, 0, 0⟩, ⟨2, 307, 3, 6012451, 6560000, 0, 0, 0⟩]
private def mask_g6_1_35 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (440105, 67559579, 24786748, 12258982359)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_35 : checkProfileCanon true 35 6 1 ivs_g6_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_35) (mask := mask_g6_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_35_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_36_2 : statsWU 264 87 42 = (438127, 67035409, 24672411, 12120077309) := groupStats_264_87_42
private def ivs_g6_1_36 : List AQInterval := [⟨2, 298, 3, 4708584, 6066860, 18862859091, 18407577903, 0⟩, ⟨2, 299, 3, 6066861, 6171631, 0, 0, 0⟩, ⟨2, 308, 3, 6171632, 6560000, 0, 0, 0⟩]
private def mask_g6_1_36 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (438127, 67035409, 24672411, 12120077309)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_36 : checkProfileCanon true 36 6 1 ivs_g6_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_36) (mask := mask_g6_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_36_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_37_2 : statsWU 263 87 42 = (436149, 66513217, 24558074, 11982218621) := groupStats_263_87_42
private def ivs_g6_1_37 : List AQInterval := [⟨2, 301, 3, 4839655, 6219915, 0, 0, 0⟩, ⟨2, 302, 3, 6219916, 6270146, 0, 0, 0⟩, ⟨2, 309, 3, 6270147, 6560000, 0, 0, 0⟩]
private def mask_g6_1_37 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (436149, 66513217, 24558074, 11982218621)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_37 : checkProfileCanon true 37 6 1 ivs_g6_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_37) (mask := mask_g6_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_37_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_38_2 : statsWU 262 87 42 = (434171, 65993003, 24443737, 11845402339) := groupStats_262_87_42
private def ivs_g6_1_38 : List AQInterval := [⟨2, 305, 3, 4970726, 6353483, 0, 0, 0⟩, ⟨2, 306, 3, 6353484, 6398408, 0, 0, 0⟩, ⟨2, 310, 3, 6398409, 6560000, 0, 0, 0⟩]
private def mask_g6_1_38 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (434171, 65993003, 24443737, 11845402339)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_38 : checkProfileCanon true 38 6 1 ivs_g6_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_38) (mask := mask_g6_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_38_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_39_2 : statsWU 261 87 42 = (432193, 65474767, 24329400, 11709624507) := groupStats_261_87_42
private def ivs_g6_1_39 : List AQInterval := [⟨2, 309, 3, 5101797, 6460770, 0, 0, 0⟩, ⟨2, 312, 3, 6460771, 6560000, 0, 0, 0⟩]
private def mask_g6_1_39 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (432193, 65474767, 24329400, 11709624507)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_39 : checkProfileCanon true 39 6 1 ivs_g6_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_39) (mask := mask_g6_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_39_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_40_2 : statsWU 260 87 42 = (430215, 64958509, 24215063, 11574881169) := groupStats_260_87_42
private def ivs_g6_1_40 : List AQInterval := [⟨2, 312, 3, 5232868, 6491634, 0, 0, 0⟩, ⟨2, 315, 3, 6491635, 6560000, 0, 0, 0⟩]
private def mask_g6_1_40 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (430215, 64958509, 24215063, 11574881169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_40 : checkProfileCanon true 40 6 1 ivs_g6_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_40) (mask := mask_g6_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_40_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_41_2 : statsWU 259 87 42 = (428237, 64444229, 24100726, 11441168369) := groupStats_259_87_42
private def ivs_g6_1_41 : List AQInterval := [⟨2, 313, 3, 5363939, 6359244, 0, 0, 0⟩, ⟨2, 268, 2, 6359245, 6560000, 81570522312, 81291360249, 0⟩]
private def mask_g6_1_41 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428237, 64444229, 24100726, 11441168369)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_41 : checkProfileCanon true 41 6 1 ivs_g6_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_41) (mask := mask_g6_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_41_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_42_2 : statsWU 258 87 42 = (426259, 63931927, 23986389, 11308482151) := groupStats_258_87_42
private theorem hst_g6_1_42_32 : statsWU 292 93 46 = (556104, 93696568, 33537696, 18706698608) := groupStats_292_93_46
private def ivs_g6_1_42 : List AQInterval := [⟨2, 310, 3, 5495010, 5680072, 0, 0, 0⟩, ⟨32, 323, 3, 5680073, 6560000, 0, 0, 0⟩]
private def mask_g6_1_42 (i : Nat) : Bool := (i == 2) || (((i == 32)))
private def pSt_g6_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (426259, 63931927, 23986389, 11308482151)
  | 32 => (556104, 93696568, 33537696, 18706698608)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_42 : checkProfileCanon true 42 6 1 ivs_g6_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_42) (mask := mask_g6_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_32.symm)
    (by intro i hi; unfold mask_g6_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_42_2.symm | inr hi => subst hi; exact hst_g6_1_42_32.symm)
    (by decide +kernel)

private theorem hst_g6_1_43_0 : statsWU 262 94 46 = (497448, 76413540, 30201072, 13767122124) := groupStats_262_94_46
private def ivs_g6_1_43 : List AQInterval := [⟨0, 315, 3, 5626081, 6560000, 0, 0, 0⟩]
private def mask_g6_1_43 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497448, 76413540, 30201072, 13767122124)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_43 : checkProfileCanon true 43 6 1 ivs_g6_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_43) (mask := mask_g6_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_43_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_44_0 : statsWU 261 94 46 = (495145, 75810154, 30057158, 13609034992) := groupStats_261_94_46
private def ivs_g6_1_44 : List AQInterval := [⟨0, 318, 3, 5757152, 6560000, 0, 0, 0⟩]
private def mask_g6_1_44 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495145, 75810154, 30057158, 13609034992)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_44 : checkProfileCanon true 44 6 1 ivs_g6_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_44) (mask := mask_g6_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_44_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_45_0 : statsWU 260 94 46 = (492842, 75209071, 29913244, 13452152329) := groupStats_260_94_46
private def ivs_g6_1_45 : List AQInterval := [⟨0, 270, 2, 5888223, 6560000, 205880793888, 205535225238, 0⟩]
private def mask_g6_1_45 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (492842, 75209071, 29913244, 13452152329)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_45 : checkProfileCanon true 45 6 1 ivs_g6_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_45) (mask := mask_g6_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_45_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_46_0 : statsWU 259 94 46 = (490539, 74610291, 29769330, 13296469529) := groupStats_259_94_46
private def ivs_g6_1_46 : List AQInterval := [⟨0, 270, 2, 6019294, 6560000, 172888804256, 172551444772, 0⟩]
private def mask_g6_1_46 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (490539, 74610291, 29769330, 13296469529)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_46 : checkProfileCanon true 46 6 1 ivs_g6_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_46) (mask := mask_g6_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_46_0.symm)
    (by decide +kernel)

theorem groupHi_6_1_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 6 1 ivs = true := by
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
  | 29 => exact ⟨ivs_g6_1_29, hpr_g6_1_29⟩
  | 30 => exact ⟨ivs_g6_1_30, hpr_g6_1_30⟩
  | 31 => exact ⟨ivs_g6_1_31, hpr_g6_1_31⟩
  | 32 => exact ⟨ivs_g6_1_32, hpr_g6_1_32⟩
  | 33 => exact ⟨ivs_g6_1_33, hpr_g6_1_33⟩
  | 34 => exact ⟨ivs_g6_1_34, hpr_g6_1_34⟩
  | 35 => exact ⟨ivs_g6_1_35, hpr_g6_1_35⟩
  | 36 => exact ⟨ivs_g6_1_36, hpr_g6_1_36⟩
  | 37 => exact ⟨ivs_g6_1_37, hpr_g6_1_37⟩
  | 38 => exact ⟨ivs_g6_1_38, hpr_g6_1_38⟩
  | 39 => exact ⟨ivs_g6_1_39, hpr_g6_1_39⟩
  | 40 => exact ⟨ivs_g6_1_40, hpr_g6_1_40⟩
  | 41 => exact ⟨ivs_g6_1_41, hpr_g6_1_41⟩
  | 42 => exact ⟨ivs_g6_1_42, hpr_g6_1_42⟩
  | 43 => exact ⟨ivs_g6_1_43, hpr_g6_1_43⟩
  | 44 => exact ⟨ivs_g6_1_44, hpr_g6_1_44⟩
  | 45 => exact ⟨ivs_g6_1_45, hpr_g6_1_45⟩
  | 46 => exact ⟨ivs_g6_1_46, hpr_g6_1_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
