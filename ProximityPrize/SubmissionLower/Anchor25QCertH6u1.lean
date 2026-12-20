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
private def pTbl_g6_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g6_1_0, pT_g6_1_0)
  | 1 => (pB_g6_1_1, pT_g6_1_1)
  | 2 => (pB_g6_1_2, pT_g6_1_2)
  | 11 => (pB_g6_1_11, pT_g6_1_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_1_5_2 : statsWU 295 87 42 = (499445, 84204449, 28216858, 16932313949) := groupStats_295_87_42
private def ivs_g6_1_5 : List AQInterval := [⟨2, 259, 7, 645302, 1356468, 0, 0, 0⟩, ⟨2, 255, 5, 1356469, 2253067, 131011424888, 129419689635, 0⟩, ⟨2, 274, 3, 2253068, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_6 : List AQInterval := [⟨2, 257, 7, 776373, 1025518, 0, 0, 0⟩, ⟨2, 255, 6, 1025519, 1729667, 51302973891, 49612896433, 0⟩, ⟨2, 240, 3, 1729668, 3256358, 407910361896, 407085870677, 0⟩, ⟨2, 275, 3, 3256359, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_7 : List AQInterval := [⟨2, 262, 7, 907444, 1004894, 0, 0, 0⟩, ⟨2, 257, 6, 1004895, 1679917, 91007840650, 87385815336, 0⟩, ⟨2, 267, 5, 1679918, 2683752, 60186774300, 58839791630, 0⟩, ⟨2, 277, 3, 2683753, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_8 : List AQInterval := [⟨2, 263, 6, 1038515, 1830428, 62350650075, 60598181820, 0⟩, ⟨2, 272, 5, 1830429, 2857462, 26692283634, 25558028331, 0⟩, ⟨2, 279, 3, 2857463, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_9 : List AQInterval := [⟨2, 269, 6, 1169586, 1986856, 24680352872, 22367290969, 0⟩, ⟨2, 258, 4, 1986857, 3053389, 168035764957, 166884127788, 0⟩, ⟨2, 280, 3, 3053390, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_10 : List AQInterval := [⟨2, 274, 6, 1300657, 2034730, 0, 0, 0⟩, ⟨2, 278, 5, 2034731, 3021288, 0, 0, 0⟩, ⟨2, 232, 2, 3021289, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_11 : List AQInterval := [⟨2, 272, 6, 1431728, 1602445, 0, 0, 0⟩, ⟨11, 255, 5, 1602446, 2458096, 14670397541, 13681222179, 0⟩, ⟨11, 222, 2, 2458097, 4729728, 234207079346, 233799702978, 0⟩, ⟨11, 276, 3, 4729729, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_12 : List AQInterval := [⟨0, 284, 6, 1562799, 2224187, 997026398, 0, 0⟩, ⟨0, 287, 5, 2224188, 3220196, 1897071445, 573912825, 0⟩, ⟨0, 237, 2, 3220197, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_13 : List AQInterval := [⟨11, 262, 5, 1693870, 2557427, 4831220936, 3831624525, 0⟩, ⟨11, 242, 3, 2557428, 3965510, 118851131268, 118015305239, 0⟩, ⟨11, 279, 3, 3965511, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_14 : List AQInterval := [⟨11, 262, 5, 1824941, 2077708, 0, 0, 0⟩, ⟨2, 279, 5, 2077709, 2912364, 0, 0, 0⟩, ⟨11, 228, 2, 2912365, 5284693, 198813243286, 198408426279, 0⟩, ⟨11, 281, 3, 5284694, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_15 : List AQInterval := [⟨2, 278, 5, 1956012, 2754694, 38314017993, 37144746225, 0⟩, ⟨2, 280, 4, 2754695, 4016053, 23964949293, 22890222390, 0⟩, ⟨2, 290, 3, 4016054, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_16 : List AQInterval := [⟨2, 283, 5, 2087083, 2922762, 2915996865, 1026870302, 0⟩, ⟨2, 285, 4, 2922763, 4217356, 4168371217, 3258100147, 0⟩, ⟨2, 291, 3, 4217357, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_17 : List AQInterval := [⟨2, 285, 5, 2218154, 2859569, 0, 0, 0⟩, ⟨2, 283, 4, 2859570, 4068725, 29743160792, 28840294122, 0⟩, ⟨2, 242, 2, 4068726, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_18 : List AQInterval := [⟨0, 296, 5, 2349225, 3204576, 18085332221, 16709482890, 0⟩, ⟨0, 268, 3, 3204577, 4580154, 248295538417, 247131297807, 0⟩, ⟨0, 295, 3, 4580155, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_19 : List AQInterval := [⟨0, 298, 5, 2480296, 3166739, 0, 0, 0⟩, ⟨0, 295, 4, 3166740, 4471529, 12788180508, 11467969400, 0⟩, ⟨0, 296, 3, 4471530, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_20 : List AQInterval := [⟨0, 299, 5, 2611367, 2704399, 0, 0, 0⟩, ⟨11, 268, 4, 2704400, 3659613, 11721005712, 10927798972, 0⟩, ⟨11, 236, 2, 3659614, 5813367, 159452322848, 158973866239, 0⟩, ⟨11, 288, 3, 5813368, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_21 : List AQInterval := [⟨11, 271, 4, 2742438, 3670215, 16382885593, 15570020053, 0⟩, ⟨11, 268, 3, 3670216, 5484008, 27181415186, 26535991854, 0⟩, ⟨11, 289, 3, 5484009, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_22 : List AQInterval := [⟨11, 275, 4, 2873509, 3829990, 0, 0, 0⟩, ⟨11, 236, 2, 3829991, 5684748, 154084494174, 153443706418, 0⟩, ⟨11, 289, 3, 5684749, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_23 : List AQInterval := [⟨1, 205, 3, 3004580, 3571594, 6555608388, 6282530532, 0⟩, ⟨1, 188, 2, 3571595, 4801249, 52486402441, 52244534015, 0⟩, ⟨1, 208, 2, 4801250, 6560000, 0, 0, 0⟩]
private def mask_g6_1_23 (i : Nat) : Bool := (i == 1)
private def pSt_g6_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (173538, 18940938, 7262060, 2433233400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_23 : checkProfileCanon true 23 6 1 ivs_g6_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_23) (mask := mask_g6_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_1.symm)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_23_1.symm)
    (by decide +kernel)

private theorem hst_g6_1_24_2 : statsWU 276 87 42 = (461863, 73455997, 26044455, 13857129217) := groupStats_276_87_42
private def ivs_g6_1_24 : List AQInterval := [⟨2, 291, 4, 3135651, 4036777, 41015771928, 39453095460, 0⟩, ⟨2, 285, 3, 4036778, 5770461, 61947712690, 61108604656, 0⟩, ⟨2, 298, 3, 5770462, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_25 : List AQInterval := [⟨2, 295, 4, 3266722, 4212145, 9403331150, 8448946739, 0⟩, ⟨2, 289, 3, 4212146, 5999851, 38029845823, 37269419128, 0⟩, ⟨2, 299, 3, 5999852, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_26 : List AQInterval := [⟨2, 299, 4, 3397793, 4288845, 0, 0, 0⟩, ⟨2, 290, 3, 4288846, 6060560, 18771290879, 18102362057, 0⟩, ⟨2, 300, 3, 6060561, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_27 : List AQInterval := [⟨0, 310, 4, 3528864, 4727512, 0, 0, 0⟩, ⟨0, 301, 3, 4727513, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_28 : List AQInterval := [⟨0, 314, 4, 3659935, 4762980, 0, 0, 0⟩, ⟨0, 302, 3, 4762981, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_29 : List AQInterval := [⟨0, 311, 4, 3791006, 4535428, 0, 0, 0⟩, ⟨0, 300, 3, 4535429, 6393662, 38158605257, 37276180417, 0⟩, ⟨0, 308, 3, 6393663, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_30 : List AQInterval := [⟨0, 311, 4, 3922077, 4117582, 0, 0, 0⟩, ⟨0, 288, 3, 4117583, 5455255, 160110162251, 158609863937, 0⟩, ⟨0, 303, 3, 5455256, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_31 : List AQInterval := [⟨11, 273, 3, 4053148, 5220259, 38723532405, 37127875266, 0⟩, ⟨11, 244, 2, 5220260, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_32 : List AQInterval := [⟨1, 198, 2, 4184219, 5333609, 38935177903, 38505959295, 0⟩, ⟨1, 212, 2, 5333610, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_33 : List AQInterval := [⟨1, 202, 2, 4315290, 5664192, 30094046413, 29788029333, 0⟩, ⟨1, 212, 2, 5664193, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_34 : List AQInterval := [⟨2, 291, 3, 4446361, 5667958, 65278109924, 64410129709, 0⟩, ⟨2, 306, 3, 5667959, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_35 : List AQInterval := [⟨2, 295, 3, 4577432, 5901274, 41101680291, 40263605350, 0⟩, ⟨2, 307, 3, 5901275, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_36 : List AQInterval := [⟨2, 299, 3, 4708503, 6099834, 25470832693, 24440254856, 0⟩, ⟨2, 308, 3, 6099835, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_37 : List AQInterval := [⟨2, 302, 3, 4839574, 6271176, 1603522877, 889029280, 0⟩, ⟨2, 309, 3, 6271177, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_38 : List AQInterval := [⟨2, 306, 3, 4970645, 6403051, 0, 0, 0⟩, ⟨2, 310, 3, 6403052, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_39 : List AQInterval := [⟨2, 309, 3, 5101716, 6466173, 0, 0, 0⟩, ⟨2, 312, 3, 6466174, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_40 : List AQInterval := [⟨2, 312, 3, 5232787, 6498834, 0, 0, 0⟩, ⟨2, 314, 3, 6498835, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_41 : List AQInterval := [⟨2, 314, 3, 5363858, 6389371, 0, 0, 0⟩, ⟨2, 268, 2, 6389372, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_42 : List AQInterval := [⟨2, 310, 3, 5494929, 5728942, 0, 0, 0⟩, ⟨2, 264, 2, 5728943, 6560000, 129154989891, 128355509657, 0⟩]
private def mask_g6_1_42 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (426259, 63931927, 23986389, 11308482151)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_42 : checkProfileCanon true 42 6 1 ivs_g6_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_42) (mask := mask_g6_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_42_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_43_0 : statsWU 262 94 46 = (497448, 76413540, 30201072, 13767122124) := groupStats_262_94_46
private def ivs_g6_1_43 : List AQInterval := [⟨0, 315, 3, 5626000, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_44 : List AQInterval := [⟨0, 318, 3, 5757071, 6560000, 0, 0, 0⟩]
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
private def ivs_g6_1_45 : List AQInterval := [⟨0, 270, 2, 5888142, 6560000, 164650444339, 163765344744, 0⟩]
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
private def ivs_g6_1_46 : List AQInterval := [⟨0, 270, 2, 6019213, 6560000, 119209799654, 118551089799, 0⟩]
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
