import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup37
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

private abbrev pB_g8_3_0 := baseRank_92_44
private abbrev pT_g8_3_0 := tailRank_92_44
private theorem hpT_g8_3_0 : buildWUTables 92 44 = (pB_g8_3_0, pT_g8_3_0) := rank_eq_92_44
private abbrev pB_g8_3_2 := baseRank_85_40
private abbrev pT_g8_3_2 := tailRank_85_40
private theorem hpT_g8_3_2 : buildWUTables 85 40 = (pB_g8_3_2, pT_g8_3_2) := rank_eq_85_40
private abbrev pB_g8_3_8 := baseRank_72_33
private abbrev pT_g8_3_8 := tailRank_72_33
private theorem hpT_g8_3_8 : buildWUTables 72 33 = (pB_g8_3_8, pT_g8_3_8) := rank_eq_72_33
private abbrev pB_g8_3_11 := baseRank_80_40
private abbrev pT_g8_3_11 := tailRank_80_40
private theorem hpT_g8_3_11 : buildWUTables 80 40 = (pB_g8_3_11, pT_g8_3_11) := rank_eq_80_40
private abbrev pB_g8_3_21 := baseRank_83_39
private abbrev pT_g8_3_21 := tailRank_83_39
private theorem hpT_g8_3_21 : buildWUTables 83 39 = (pB_g8_3_21, pT_g8_3_21) := rank_eq_83_39
private def pTbl_g8_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g8_3_0, pT_g8_3_0)
  | 2 => (pB_g8_3_2, pT_g8_3_2)
  | 8 => (pB_g8_3_8, pT_g8_3_8)
  | 11 => (pB_g8_3_11, pT_g8_3_11)
  | 21 => (pB_g8_3_21, pT_g8_3_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_3_5_2 : statsWU 295 85 40 = (478101, 80381320, 26374685, 16149902870) := groupStats_295_85_40
private def ivs_g8_3_5 : List AQInterval := [⟨2, 255, 5, 642347, 1399767, 11494493998, 10114923786, 0⟩, ⟨2, 253, 4, 1399768, 1808134, 113856569235, 112218028791, 0⟩, ⟨2, 264, 4, 1808135, 2358741, 15666591146, 14744191204, 0⟩, ⟨2, 246, 2, 2358742, 6000000, 0, 0, 0⟩]
private def mask_g8_3_5 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (478101, 80381320, 26374685, 16149902870)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_5 : checkProfileCanon false 5 8 3 ivs_g8_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_5) (mask := mask_g8_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_5_2.symm)
    (by decide +kernel)

private theorem hst_g8_3_6_2 : statsWU 294 85 40 = (476215, 79824950, 26268290, 15985773720) := groupStats_294_85_40
private def ivs_g8_3_6 : List AQInterval := [⟨2, 260, 5, 773418, 1475166, 0, 0, 0⟩, ⟨2, 255, 4, 1475167, 1894261, 102107023102, 100053805291, 0⟩, ⟨2, 266, 4, 1894262, 2440362, 1636460767, 705937675, 0⟩, ⟨2, 247, 2, 2440363, 6000000, 5537020185, 4988359121, 0⟩]
private def mask_g8_3_6 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (476215, 79824950, 26268290, 15985773720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_6 : checkProfileCanon false 6 8 3 ivs_g8_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_6) (mask := mask_g8_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_6_2.symm)
    (by decide +kernel)

private theorem hst_g8_3_7_2 : statsWU 293 85 40 = (474329, 79270466, 26161895, 15822755424) := groupStats_293_85_40
private theorem hst_g8_3_7_11 : statsWU 277 80 40 = (400078, 63177023, 20801760, 11920735855) := groupStats_277_80_40
private def ivs_g8_3_7 : List AQInterval := [⟨2, 259, 5, 904489, 1448724, 0, 0, 0⟩, ⟨11, 245, 4, 1448725, 1955245, 18757371450, 17684065395, 0⟩, ⟨2, 268, 4, 1955246, 2488545, 19203427231, 18261176273, 0⟩, ⟨11, 236, 2, 2488546, 3918696, 201928974485, 201481563554, 0⟩, ⟨11, 240, 2, 3918697, 6000000, 0, 0, 0⟩]
private def mask_g8_3_7 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g8_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (474329, 79270466, 26161895, 15822755424)
  | 11 => (400078, 63177023, 20801760, 11920735855)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_7 : checkProfileCanon false 7 8 3 ivs_g8_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_7) (mask := mask_g8_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_2.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_7_2.symm | inr hi => subst hi; exact hst_g8_3_7_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_8_0 : statsWU 297 92 44 = (555660, 94889235, 33146610, 19246729845) := groupStats_297_92_44
private theorem hst_g8_3_8_2 : statsWU 292 85 40 = (472443, 78717868, 26055500, 15660844210) := groupStats_292_85_40
private theorem hst_g8_3_8_11 : statsWU 276 80 40 = (398397, 62711386, 20712380, 11791754406) := groupStats_276_80_40
private def ivs_g8_3_8 : List AQInterval := [⟨0, 266, 5, 1035560, 1605865, 38375077023, 36685244426, 0⟩, ⟨11, 249, 4, 1605866, 2113248, 7042976150, 6243267818, 0⟩, ⟨2, 271, 4, 2113249, 2609985, 0, 0, 0⟩, ⟨11, 236, 2, 2609986, 3742371, 208224481416, 207459793399, 0⟩, ⟨11, 242, 2, 3742372, 6000000, 0, 0, 0⟩]
private def mask_g8_3_8 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (555660, 94889235, 33146610, 19246729845)
  | 2 => (472443, 78717868, 26055500, 15660844210)
  | 11 => (398397, 62711386, 20712380, 11791754406)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_8 : checkProfileCanon false 8 8 3 ivs_g8_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_8) (mask := mask_g8_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_2.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_8_2.symm | inr hi => subst hi; exact hst_g8_3_8_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_9_0 : statsWU 296 92 44 = (553455, 94234350, 33011850, 19052229000) := groupStats_296_92_44
private theorem hst_g8_3_9_2 : statsWU 291 85 40 = (470557, 78167156, 25949105, 15500036306) := groupStats_291_85_40
private theorem hst_g8_3_9_11 : statsWU 275 80 40 = (396716, 62247430, 20623000, 11663702550) := groupStats_275_80_40
private def ivs_g8_3_9 : List AQInterval := [⟨11, 244, 4, 1166631, 1813679, 45695122752, 44570045151, 0⟩, ⟨2, 264, 4, 1813680, 2304073, 33535644268, 32257313976, 0⟩, ⟨0, 279, 4, 2304074, 2818569, 27014316106, 25913567705, 0⟩, ⟨11, 240, 2, 2818570, 4160799, 190967652899, 190524919408, 0⟩, ⟨11, 243, 2, 4160800, 6000000, 0, 0, 0⟩]
private def mask_g8_3_9 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (553455, 94234350, 33011850, 19052229000)
  | 2 => (470557, 78167156, 25949105, 15500036306)
  | 11 => (396716, 62247430, 20623000, 11663702550)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_9 : checkProfileCanon false 9 8 3 ivs_g8_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_9) (mask := mask_g8_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_2.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_9_2.symm | inr hi => subst hi; exact hst_g8_3_9_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_10_2 : statsWU 290 85 40 = (468671, 77618330, 25842710, 15340327940) := groupStats_290_85_40
private theorem hst_g8_3_10_11 : statsWU 274 80 40 = (395035, 61785155, 20533620, 11536576925) := groupStats_274_80_40
private def ivs_g8_3_10 : List AQInterval := [⟨11, 248, 4, 1297702, 1985239, 29604884640, 28673441184, 0⟩, ⟨2, 268, 4, 1985240, 2480833, 0, 0, 0⟩, ⟨11, 250, 3, 2480834, 2999107, 62426689209, 61356822609, 0⟩, ⟨11, 242, 2, 2999108, 4369460, 173622561076, 173183157818, 0⟩, ⟨11, 245, 2, 4369461, 6000000, 0, 0, 0⟩]
private def mask_g8_3_10 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g8_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (468671, 77618330, 25842710, 15340327940)
  | 11 => (395035, 61785155, 20533620, 11536576925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_10 : checkProfileCanon false 10 8 3 ivs_g8_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_10) (mask := mask_g8_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_2.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_10_2.symm | inr hi => subst hi; exact hst_g8_3_10_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_11_0 : statsWU 294 92 44 = (549045, 92931195, 32742330, 18667145595) := groupStats_294_92_44
private theorem hst_g8_3_11_2 : statsWU 289 85 40 = (466785, 77071390, 25736315, 15181715340) := groupStats_289_85_40
private theorem hst_g8_3_11_11 : statsWU 273 80 40 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_40
private def ivs_g8_3_11 : List AQInterval := [⟨11, 252, 4, 1428773, 2130656, 17261416906, 16244645175, 0⟩, ⟨2, 272, 4, 2130657, 2613442, 0, 0, 0⟩, ⟨11, 253, 3, 2613443, 3195655, 50016703468, 49037308830, 0⟩, ⟨0, 260, 2, 3195656, 4721558, 467521127281, 466896005302, 0⟩, ⟨0, 310, 3, 4721559, 6000000, 0, 0, 0⟩]
private def mask_g8_3_11 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (549045, 92931195, 32742330, 18667145595)
  | 2 => (466785, 77071390, 25736315, 15181715340)
  | 11 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_11 : checkProfileCanon false 11 8 3 ivs_g8_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_11) (mask := mask_g8_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_2.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_11_2.symm | inr hi => subst hi; exact hst_g8_3_11_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_12_0 : statsWU 293 92 44 = (546840, 92282925, 32607570, 18476554215) := groupStats_293_92_44
private theorem hst_g8_3_12_11 : statsWU 272 80 40 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_40
private def ivs_g8_3_12 : List AQInterval := [⟨11, 255, 4, 1559844, 2252529, 2091773766, 1318232029, 0⟩, ⟨0, 277, 4, 2252530, 2705004, 34957121427, 33176431042, 0⟩, ⟨11, 255, 3, 2705005, 3317619, 42933117440, 42149824022, 0⟩, ⟨11, 246, 2, 3317620, 4599755, 165339285189, 164904181559, 0⟩, ⟨11, 248, 2, 4599756, 6000000, 0, 0, 0⟩]
private def mask_g8_3_12 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (546840, 92282925, 32607570, 18476554215)
  | 11 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_12 : checkProfileCanon false 12 8 3 ivs_g8_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_12) (mask := mask_g8_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_12_0.symm | inr hi => subst hi; exact hst_g8_3_12_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_13_0 : statsWU 292 92 44 = (544635, 91636860, 32472810, 18287257170) := groupStats_292_92_44
private theorem hst_g8_3_13_2 : statsWU 287 85 40 = (463013, 75983168, 25523525, 14867762350) := groupStats_287_85_40
private theorem hst_g8_3_13_11 : statsWU 271 80 40 = (389992, 60408416, 20265480, 11160723816) := groupStats_271_80_40
private def ivs_g8_3_13 : List AQInterval := [⟨2, 268, 4, 1690915, 2340090, 67611216673, 66493104379, 0⟩, ⟨0, 279, 4, 2340091, 2791037, 12243647916, 11135310957, 0⟩, ⟨11, 257, 3, 2791038, 3410569, 42860128208, 42002543742, 0⟩, ⟨11, 245, 2, 3410570, 4399621, 163976516069, 163411223902, 0⟩, ⟨11, 249, 2, 4399622, 6000000, 0, 0, 0⟩]
private def mask_g8_3_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (544635, 91636860, 32472810, 18287257170)
  | 2 => (463013, 75983168, 25523525, 14867762350)
  | 11 => (389992, 60408416, 20265480, 11160723816)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_13 : checkProfileCanon false 13 8 3 ivs_g8_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_13) (mask := mask_g8_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_2.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_13_2.symm | inr hi => subst hi; exact hst_g8_3_13_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_14_0 : statsWU 291 92 44 = (542430, 90993000, 32338050, 18099250050) := groupStats_291_92_44
private theorem hst_g8_3_14_2 : statsWU 286 85 40 = (461127, 75441886, 25417130, 14712414416) := groupStats_286_85_40
private theorem hst_g8_3_14_11 : statsWU 270 80 40 = (388311, 59952865, 20176100, 11037269495) := groupStats_270_80_40
private def ivs_g8_3_14 : List AQInterval := [⟨2, 271, 4, 1821986, 2491237, 32550156319, 31623049702, 0⟩, ⟨0, 283, 4, 2491238, 2943576, 0, 0, 0⟩, ⟨11, 260, 3, 2943577, 3600574, 27654175263, 26938262993, 0⟩, ⟨11, 248, 2, 3600575, 4731990, 144992349781, 144568529060, 0⟩, ⟨11, 250, 2, 4731991, 6000000, 0, 0, 0⟩]
private def mask_g8_3_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (542430, 90993000, 32338050, 18099250050)
  | 2 => (461127, 75441886, 25417130, 14712414416)
  | 11 => (388311, 59952865, 20176100, 11037269495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_14 : checkProfileCanon false 14 8 3 ivs_g8_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_14) (mask := mask_g8_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_2.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_14_2.symm | inr hi => subst hi; exact hst_g8_3_14_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_15_0 : statsWU 290 92 44 = (540225, 90351345, 32203290, 17912528445) := groupStats_290_92_44
private theorem hst_g8_3_15_2 : statsWU 285 85 40 = (459241, 74902490, 25310735, 14558147160) := groupStats_285_85_40
private theorem hst_g8_3_15_11 : statsWU 269 80 40 = (386630, 59498995, 20086720, 10914724595) := groupStats_269_80_40
private def ivs_g8_3_15 : List AQInterval := [⟨2, 274, 4, 1953057, 2622468, 3254797279, 2331812809, 0⟩, ⟨0, 286, 4, 2622469, 3030211, 0, 0, 0⟩, ⟨11, 261, 3, 3030212, 3686127, 10717240836, 10127115548, 0⟩, ⟨0, 289, 3, 3686128, 4530591, 51544218537, 50732646339, 0⟩, ⟨0, 262, 2, 4530592, 6000000, 0, 0, 0⟩]
private def mask_g8_3_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (540225, 90351345, 32203290, 17912528445)
  | 2 => (459241, 74902490, 25310735, 14558147160)
  | 11 => (386630, 59498995, 20086720, 10914724595)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_15 : checkProfileCanon false 15 8 3 ivs_g8_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_15) (mask := mask_g8_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_2.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_15_2.symm | inr hi => subst hi; exact hst_g8_3_15_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_16_0 : statsWU 289 92 44 = (538020, 89711895, 32068530, 17727087945) := groupStats_289_92_44
private theorem hst_g8_3_16_2 : statsWU 284 85 40 = (457355, 74364980, 25204340, 14404956810) := groupStats_284_85_40
private theorem hst_g8_3_16_11 : statsWU 268 80 40 = (384949, 59046806, 19997340, 10793085754) := groupStats_268_80_40
private def ivs_g8_3_16 : List AQInterval := [⟨2, 278, 4, 2084128, 2697099, 0, 0, 0⟩, ⟨11, 253, 3, 2697100, 3116981, 48664681241, 47491948111, 0⟩, ⟨11, 263, 3, 3116982, 3773992, 11573240521, 10863092311, 0⟩, ⟨0, 290, 3, 3773993, 4611989, 17348476318, 16549350439, 0⟩, ⟨0, 263, 2, 4611990, 6000000, 0, 0, 0⟩]
private def mask_g8_3_16 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (538020, 89711895, 32068530, 17727087945)
  | 2 => (457355, 74364980, 25204340, 14404956810)
  | 11 => (384949, 59046806, 19997340, 10793085754)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_16 : checkProfileCanon false 16 8 3 ivs_g8_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_16) (mask := mask_g8_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_2.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_16_2.symm | inr hi => subst hi; exact hst_g8_3_16_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_17_0 : statsWU 288 92 44 = (535815, 89074650, 31933770, 17542924140) := groupStats_288_92_44
private theorem hst_g8_3_17_11 : statsWU 267 80 40 = (383268, 58596298, 19907960, 10672349610) := groupStats_267_80_40
private def ivs_g8_3_17 : List AQInterval := [⟨0, 282, 4, 2215199, 2807810, 43392807477, 42303181314, 0⟩, ⟨11, 256, 3, 2807811, 3286171, 46327966435, 44433849965, 0⟩, ⟨11, 266, 3, 3286172, 3939359, 0, 0, 0⟩, ⟨0, 294, 3, 3939360, 4806798, 16160728925, 15345226685, 0⟩, ⟨0, 265, 2, 4806799, 6000000, 0, 0, 0⟩]
private def mask_g8_3_17 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (535815, 89074650, 31933770, 17542924140)
  | 11 => (383268, 58596298, 19907960, 10672349610)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_17 : checkProfileCanon false 17 8 3 ivs_g8_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_17) (mask := mask_g8_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_17_0.symm | inr hi => subst hi; exact hst_g8_3_17_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_18_0 : statsWU 287 92 44 = (533610, 88439610, 31799010, 17360032620) := groupStats_287_92_44
private theorem hst_g8_3_18_2 : statsWU 282 85 40 = (453583, 73295618, 24991550, 14101791740) := groupStats_282_85_40
private theorem hst_g8_3_18_11 : statsWU 266 80 40 = (381587, 58147471, 19818580, 10552512801) := groupStats_266_80_40
private def ivs_g8_3_18 : List AQInterval := [⟨0, 286, 4, 2346270, 2954908, 17303872231, 15835392015, 0⟩, ⟨11, 259, 3, 2954909, 3489130, 29311406753, 28592528967, 0⟩, ⟨2, 281, 3, 3489131, 4161228, 39198402695, 38351794979, 0⟩, ⟨11, 254, 2, 4161229, 5123325, 117756485760, 117002231155, 0⟩, ⟨11, 256, 2, 5123326, 6000000, 0, 0, 0⟩]
private def mask_g8_3_18 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (533610, 88439610, 31799010, 17360032620)
  | 2 => (453583, 73295618, 24991550, 14101791740)
  | 11 => (381587, 58147471, 19818580, 10552512801)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_18 : checkProfileCanon false 18 8 3 ivs_g8_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_18) (mask := mask_g8_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_2.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_18_2.symm | inr hi => subst hi; exact hst_g8_3_18_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_19_0 : statsWU 286 92 44 = (531405, 87806775, 31664250, 17178408975) := groupStats_286_92_44
private theorem hst_g8_3_19_11 : statsWU 265 80 40 = (379906, 57700325, 19729200, 10433571965) := groupStats_265_80_40
private def ivs_g8_3_19 : List AQInterval := [⟨0, 290, 4, 2477341, 3059895, 0, 0, 0⟩, ⟨11, 261, 3, 3059896, 3612091, 18767928428, 17958146659, 0⟩, ⟨0, 286, 3, 3612092, 4313475, 60790071704, 59710087947, 0⟩, ⟨11, 256, 2, 4313476, 5309769, 106228099080, 105532646079, 0⟩, ⟨11, 257, 2, 5309770, 6000000, 0, 0, 0⟩]
private def mask_g8_3_19 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (531405, 87806775, 31664250, 17178408975)
  | 11 => (379906, 57700325, 19729200, 10433571965)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_19 : checkProfileCanon false 19 8 3 ivs_g8_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_19) (mask := mask_g8_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_19_0.symm | inr hi => subst hi; exact hst_g8_3_19_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_20_0 : statsWU 285 92 44 = (529200, 87176145, 31529490, 16998048795) := groupStats_285_92_44
private theorem hst_g8_3_20_2 : statsWU 280 85 40 = (449811, 72233800, 24778760, 13802889030) := groupStats_280_85_40
private theorem hst_g8_3_20_11 : statsWU 264 80 40 = (378225, 57254860, 19639820, 10315523740) := groupStats_264_80_40
private def ivs_g8_3_20 : List AQInterval := [⟨0, 290, 4, 2608412, 3014158, 0, 0, 0⟩, ⟨11, 260, 3, 3014159, 3512720, 28194027294, 27434284952, 0⟩, ⟨2, 281, 3, 3512721, 4137857, 39106862965, 38244873122, 0⟩, ⟨0, 298, 3, 4137858, 4975616, 12146961725, 11018445692, 0⟩, ⟨0, 269, 2, 4975617, 6000000, 0, 0, 0⟩]
private def mask_g8_3_20 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529200, 87176145, 31529490, 16998048795)
  | 2 => (449811, 72233800, 24778760, 13802889030)
  | 11 => (378225, 57254860, 19639820, 10315523740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_20 : checkProfileCanon false 20 8 3 ivs_g8_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_20) (mask := mask_g8_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_2.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_20_2.symm | inr hi => subst hi; exact hst_g8_3_20_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_21_0 : statsWU 284 92 44 = (526995, 86547720, 31394730, 16818947670) := groupStats_284_92_44
private theorem hst_g8_3_21_11 : statsWU 263 80 40 = (376544, 56811076, 19550440, 10198364764) := groupStats_263_80_40
private def ivs_g8_3_21 : List AQInterval := [⟨0, 288, 4, 2739483, 2959030, 0, 0, 0⟩, ⟨11, 259, 3, 2959031, 3384868, 42425143151, 41022559592, 0⟩, ⟨11, 268, 3, 3384869, 3956256, 7090804091, 6485847929, 0⟩, ⟨0, 293, 3, 3956257, 4739584, 0, 0, 0⟩, ⟨0, 276, 2, 4739585, 6000000, 238390647796, 237826498157, 0⟩]
private def mask_g8_3_21 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (526995, 86547720, 31394730, 16818947670)
  | 11 => (376544, 56811076, 19550440, 10198364764)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_21 : checkProfileCanon false 21 8 3 ivs_g8_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_21) (mask := mask_g8_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_21_0.symm | inr hi => subst hi; exact hst_g8_3_21_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_22_0 : statsWU 283 92 44 = (524790, 85921500, 31259970, 16641101190) := groupStats_283_92_44
private theorem hst_g8_3_22_11 : statsWU 262 80 40 = (374863, 56368973, 19461060, 10082091675) := groupStats_262_80_40
private def ivs_g8_3_22 : List AQInterval := [⟨0, 292, 4, 2870554, 2948274, 0, 0, 0⟩, ⟨11, 259, 3, 2948275, 3358603, 43314471742, 42003074241, 0⟩, ⟨11, 267, 3, 3358604, 3916016, 1129237038, 528773709, 0⟩, ⟨0, 292, 3, 3916017, 4667332, 8865536011, 8057284261, 0⟩, ⟨11, 260, 2, 4667333, 5601926, 86754166099, 85944201590, 0⟩, ⟨11, 260, 2, 5601927, 6000000, 0, 0, 0⟩]
private def mask_g8_3_22 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (524790, 85921500, 31259970, 16641101190)
  | 11 => (374863, 56368973, 19461060, 10082091675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_22 : checkProfileCanon false 22 8 3 ivs_g8_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_22) (mask := mask_g8_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_22_0.symm | inr hi => subst hi; exact hst_g8_3_22_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_23_0 : statsWU 282 92 44 = (522585, 85297485, 31125210, 16464504945) := groupStats_282_92_44
private theorem hst_g8_3_23_2 : statsWU 277 85 40 = (444153, 70655218, 24459575, 13362460880) := groupStats_277_85_40
private theorem hst_g8_3_23_11 : statsWU 261 80 40 = (373182, 55928551, 19371680, 9966701111) := groupStats_261_80_40
private def ivs_g8_3_23 : List AQInterval := [⟨11, 262, 3, 3001625, 3514384, 37707673625, 34750029807, 0⟩, ⟨2, 280, 3, 3514385, 4050432, 36219453785, 35359786649, 0⟩, ⟨0, 295, 3, 4050433, 4822894, 0, 0, 0⟩, ⟨11, 262, 2, 4822895, 5822996, 70838051089, 70315181633, 0⟩, ⟨11, 261, 2, 5822997, 6000000, 0, 0, 0⟩]
private def mask_g8_3_23 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (522585, 85297485, 31125210, 16464504945)
  | 2 => (444153, 70655218, 24459575, 13362460880)
  | 11 => (373182, 55928551, 19371680, 9966701111)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_23 : checkProfileCanon false 23 8 3 ivs_g8_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_23) (mask := mask_g8_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_2.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_23_2.symm | inr hi => subst hi; exact hst_g8_3_23_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_24_0 : statsWU 281 92 44 = (520380, 84675675, 30990450, 16289154525) := groupStats_281_92_44
private theorem hst_g8_3_24_11 : statsWU 260 80 40 = (371501, 55489810, 19282300, 9852189710) := groupStats_260_80_40
private def ivs_g8_3_24 : List AQInterval := [⟨11, 265, 3, 3132696, 3713472, 21181623788, 20458884283, 0⟩, ⟨0, 288, 3, 3713473, 4333578, 81816300380, 80594276593, 0⟩, ⟨0, 301, 3, 4333579, 5085573, 0, 0, 0⟩, ⟨0, 277, 2, 5085574, 6000000, 177249714655, 176646668257, 0⟩]
private def mask_g8_3_24 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (520380, 84675675, 30990450, 16289154525)
  | 11 => (371501, 55489810, 19282300, 9852189710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_24 : checkProfileCanon false 24 8 3 ivs_g8_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_24) (mask := mask_g8_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_24_0.symm | inr hi => subst hi; exact hst_g8_3_24_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_25_0 : statsWU 280 92 44 = (518175, 84056070, 30855690, 16115045520) := groupStats_280_92_44
private theorem hst_g8_3_25_11 : statsWU 259 80 40 = (369820, 55052750, 19192920, 9738554110) := groupStats_259_80_40
private def ivs_g8_3_25 : List AQInterval := [⟨11, 268, 3, 3263767, 3872763, 10224288039, 9375020412, 0⟩, ⟨0, 291, 3, 3872764, 4546498, 36724377627, 35717256385, 0⟩, ⟨0, 305, 3, 4546499, 5237419, 0, 0, 0⟩, ⟨0, 277, 2, 5237420, 6000000, 144304263944, 143720369914, 0⟩]
private def mask_g8_3_25 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (518175, 84056070, 30855690, 16115045520)
  | 11 => (369820, 55052750, 19192920, 9738554110)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_25 : checkProfileCanon false 25 8 3 ivs_g8_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_25) (mask := mask_g8_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_25_0.symm | inr hi => subst hi; exact hst_g8_3_25_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_26_0 : statsWU 279 92 44 = (515970, 83438670, 30720930, 15942173520) := groupStats_279_92_44
private theorem hst_g8_3_26_11 : statsWU 258 80 40 = (368139, 54617371, 19103540, 9625790949) := groupStats_258_80_40
private def ivs_g8_3_26 : List AQInterval := [⟨11, 271, 3, 3394838, 4006705, 2136265587, 1535475842, 0⟩, ⟨0, 294, 3, 4006706, 4713068, 19285539372, 18464289605, 0⟩, ⟨0, 308, 3, 4713069, 5329253, 0, 0, 0⟩, ⟨0, 278, 2, 5329254, 6000000, 134637217567, 134066232237, 0⟩]
private def mask_g8_3_26 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (515970, 83438670, 30720930, 15942173520)
  | 11 => (368139, 54617371, 19103540, 9625790949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_26 : checkProfileCanon false 26 8 3 ivs_g8_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_26) (mask := mask_g8_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_26_0.symm | inr hi => subst hi; exact hst_g8_3_26_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_27_0 : statsWU 278 92 44 = (513765, 82823475, 30586170, 15770534115) := groupStats_278_92_44
private theorem hst_g8_3_27_11 : statsWU 257 80 40 = (366458, 54183673, 19014160, 9513896865) := groupStats_257_80_40
private def ivs_g8_3_27 : List AQInterval := [⟨11, 274, 3, 3525909, 4081780, 0, 0, 0⟩, ⟨0, 296, 3, 4081781, 4795163, 20992977094, 19952190538, 0⟩, ⟨0, 309, 3, 4795164, 5344696, 0, 0, 0⟩, ⟨0, 278, 2, 5344697, 6000000, 148619046049, 147873180364, 0⟩]
private def mask_g8_3_27 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (513765, 82823475, 30586170, 15770534115)
  | 11 => (366458, 54183673, 19014160, 9513896865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_27 : checkProfileCanon false 27 8 3 ivs_g8_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_27) (mask := mask_g8_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_27_0.symm | inr hi => subst hi; exact hst_g8_3_27_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_28_0 : statsWU 277 92 44 = (511560, 82210485, 30451410, 15600122895) := groupStats_277_92_44
private def ivs_g8_3_28 : List AQInterval := [⟨0, 288, 3, 3656980, 4226683, 104948871180, 102783892973, 0⟩, ⟨0, 299, 3, 4226684, 4953307, 2031476469, 1204406941, 0⟩, ⟨0, 311, 3, 4953308, 5377355, 0, 0, 0⟩, ⟨0, 279, 2, 5377356, 6000000, 152998551404, 152147677593, 0⟩]
private def mask_g8_3_28 (i : Nat) : Bool := (i == 0)
private def pSt_g8_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (511560, 82210485, 30451410, 15600122895)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_28 : checkProfileCanon false 28 8 3 ivs_g8_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_28) (mask := mask_g8_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_0.symm)
    (by intro i hi; unfold mask_g8_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_28_0.symm)
    (by decide +kernel)

private theorem hst_g8_3_29_0 : statsWU 276 92 44 = (509355, 81599700, 30316650, 15430935450) := groupStats_276_92_44
private def ivs_g8_3_29 : List AQInterval := [⟨0, 292, 3, 3788051, 4483007, 71387566117, 69941800216, 0⟩, ⟨0, 304, 3, 4483008, 5148141, 0, 0, 0⟩, ⟨0, 313, 3, 5148142, 5378257, 0, 0, 0⟩, ⟨0, 279, 2, 5378258, 6000000, 168617252355, 167687563932, 0⟩]
private def mask_g8_3_29 (i : Nat) : Bool := (i == 0)
private def pSt_g8_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (509355, 81599700, 30316650, 15430935450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_29 : checkProfileCanon false 29 8 3 ivs_g8_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_29) (mask := mask_g8_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_0.symm)
    (by intro i hi; unfold mask_g8_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_29_0.symm)
    (by decide +kernel)

private theorem hst_g8_3_30_0 : statsWU 275 92 44 = (507150, 80991120, 30181890, 15262967370) := groupStats_275_92_44
private def ivs_g8_3_30 : List AQInterval := [⟨0, 296, 3, 3919122, 4694201, 51507133627, 50442099268, 0⟩, ⟨0, 307, 3, 4694202, 5239548, 0, 0, 0⟩, ⟨0, 312, 3, 5239549, 5342008, 0, 0, 0⟩, ⟨0, 280, 2, 5342009, 6000000, 210780610356, 209285413067, 0⟩]
private def mask_g8_3_30 (i : Nat) : Bool := (i == 0)
private def pSt_g8_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (507150, 80991120, 30181890, 15262967370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_30 : checkProfileCanon false 30 8 3 ivs_g8_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_30) (mask := mask_g8_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_0.symm)
    (by intro i hi; unfold mask_g8_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_30_0.symm)
    (by decide +kernel)

private theorem hst_g8_3_31_0 : statsWU 274 92 44 = (504945, 80384745, 30047130, 15096214245) := groupStats_274_92_44
private theorem hst_g8_3_31_11 : statsWU 253 80 40 = (359734, 52465691, 18656640, 9074944059) := groupStats_253_80_40
private def ivs_g8_3_31 : List AQInterval := [⟨0, 299, 3, 4050193, 4865328, 25170629548, 24160950186, 0⟩, ⟨0, 309, 3, 4865329, 5273580, 0, 0, 0⟩, ⟨11, 264, 2, 5273581, 6000000, 21035811385, 20622143465, 0⟩]
private def mask_g8_3_31 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (504945, 80384745, 30047130, 15096214245)
  | 11 => (359734, 52465691, 18656640, 9074944059)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_31 : checkProfileCanon false 31 8 3 ivs_g8_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_31) (mask := mask_g8_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_31_0.symm | inr hi => subst hi; exact hst_g8_3_31_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_32_0 : statsWU 273 92 44 = (502740, 79780575, 29912370, 14930671665) := groupStats_273_92_44
private theorem hst_g8_3_32_11 : statsWU 252 80 40 = (358053, 52040398, 18567260, 8967344930) := groupStats_252_80_40
private def ivs_g8_3_32 : List AQInterval := [⟨0, 302, 3, 4181264, 5022136, 2814987645, 1995938476, 0⟩, ⟨11, 261, 2, 5022137, 5509652, 69976309640, 68960964592, 0⟩, ⟨11, 264, 2, 5509653, 6000000, 0, 0, 0⟩]
private def mask_g8_3_32 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (502740, 79780575, 29912370, 14930671665)
  | 11 => (358053, 52040398, 18567260, 8967344930)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_32 : checkProfileCanon false 32 8 3 ivs_g8_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_32) (mask := mask_g8_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_32_0.symm | inr hi => subst hi; exact hst_g8_3_32_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_33_0 : statsWU 272 92 44 = (500535, 79178610, 29777610, 14766335220) := groupStats_272_92_44
private theorem hst_g8_3_33_11 : statsWU 251 80 40 = (356372, 51616786, 18477880, 8860594706) := groupStats_251_80_40
private def ivs_g8_3_33 : List AQInterval := [⟨0, 306, 3, 4312335, 5145294, 1785645367, 972181842, 0⟩, ⟨11, 264, 2, 5145295, 5844636, 58428967883, 57649545259, 0⟩, ⟨11, 264, 2, 5844637, 6000000, 0, 0, 0⟩]
private def mask_g8_3_33 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500535, 79178610, 29777610, 14766335220)
  | 11 => (356372, 51616786, 18477880, 8860594706)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_33 : checkProfileCanon false 33 8 3 ivs_g8_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_33) (mask := mask_g8_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_33_0.symm | inr hi => subst hi; exact hst_g8_3_33_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_34_0 : statsWU 271 92 44 = (498330, 78578850, 29642850, 14603200500) := groupStats_271_92_44
private theorem hst_g8_3_34_11 : statsWU 250 80 40 = (354691, 51194855, 18388500, 8754690025) := groupStats_250_80_40
private def ivs_g8_3_34 : List AQInterval := [⟨0, 309, 3, 4443406, 5187372, 0, 0, 0⟩, ⟨11, 265, 2, 5187373, 5880333, 63145904363, 62271681786, 0⟩, ⟨11, 265, 2, 5880334, 6000000, 0, 0, 0⟩]
private def mask_g8_3_34 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498330, 78578850, 29642850, 14603200500)
  | 11 => (354691, 51194855, 18388500, 8754690025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_34 : checkProfileCanon false 34 8 3 ivs_g8_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_34) (mask := mask_g8_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_34_0.symm | inr hi => subst hi; exact hst_g8_3_34_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_35_0 : statsWU 270 92 44 = (496125, 77981295, 29508090, 14441263095) := groupStats_270_92_44
private theorem hst_g8_3_35_11 : statsWU 249 80 40 = (353010, 50774605, 18299120, 8649627525) := groupStats_249_80_40
private def ivs_g8_3_35 : List AQInterval := [⟨0, 308, 3, 4574477, 5133828, 0, 0, 0⟩, ⟨11, 262, 2, 5133829, 5521479, 69366637351, 67159151381, 0⟩, ⟨11, 265, 2, 5521480, 6000000, 1249037153, 876727396, 0⟩]
private def mask_g8_3_35 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496125, 77981295, 29508090, 14441263095)
  | 11 => (353010, 50774605, 18299120, 8649627525)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_35 : checkProfileCanon false 35 8 3 ivs_g8_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_35) (mask := mask_g8_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_35_0.symm | inr hi => subst hi; exact hst_g8_3_35_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_36_8 : statsWU 181 72 33 = (198560, 21387700, 9156710, 2679109900) := groupStats_181_72_33
private theorem hst_g8_3_36_11 : statsWU 248 80 40 = (351329, 50356036, 18209740, 8545403844) := groupStats_248_80_40
private def ivs_g8_3_36 : List AQInterval := [⟨8, 221, 2, 4705548, 5823074, 0, 0, 0⟩, ⟨11, 265, 2, 5823075, 6000000, 0, 0, 0⟩]
private def mask_g8_3_36 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g8_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (198560, 21387700, 9156710, 2679109900)
  | 11 => (351329, 50356036, 18209740, 8545403844)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_36 : checkProfileCanon false 36 8 3 ivs_g8_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_36) (mask := mask_g8_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_8.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_36_8.symm | inr hi => subst hi; exact hst_g8_3_36_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_37_8 : statsWU 180 72 33 = (197200, 21141540, 9091855, 2634554940) := groupStats_180_72_33
private theorem hst_g8_3_37_11 : statsWU 247 80 40 = (349648, 49939148, 18120360, 8442015620) := groupStats_247_80_40
private def ivs_g8_3_37 : List AQInterval := [⟨8, 222, 2, 4836619, 5746424, 0, 0, 0⟩, ⟨11, 265, 2, 5746425, 6000000, 0, 0, 0⟩]
private def mask_g8_3_37 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g8_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (197200, 21141540, 9091855, 2634554940)
  | 11 => (349648, 49939148, 18120360, 8442015620)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_37 : checkProfileCanon false 37 8 3 ivs_g8_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_37) (mask := mask_g8_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_8.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_37_8.symm | inr hi => subst hi; exact hst_g8_3_37_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_38_8 : statsWU 179 72 33 = (195840, 20896740, 9027000, 2590490940) := groupStats_179_72_33
private theorem hst_g8_3_38_11 : statsWU 246 80 40 = (347967, 49523941, 18030980, 8339459491) := groupStats_246_80_40
private def ivs_g8_3_38 : List AQInterval := [⟨8, 220, 2, 4967690, 5626179, 0, 0, 0⟩, ⟨11, 265, 2, 5626180, 6000000, 6010507314, 5720098976, 0⟩]
private def mask_g8_3_38 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g8_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (195840, 20896740, 9027000, 2590490940)
  | 11 => (347967, 49523941, 18030980, 8339459491)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_38 : checkProfileCanon false 38 8 3 ivs_g8_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_38) (mask := mask_g8_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_8.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_38_8.symm | inr hi => subst hi; exact hst_g8_3_38_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_39_21 : statsWU 235 83 39 = (350100, 48129600, 18739280, 7772870100) := groupStats_235_83_39
private def ivs_g8_3_39 : List AQInterval := [⟨21, 257, 2, 5098761, 5706792, 61642796536, 60075464239, 0⟩, ⟨21, 259, 2, 5706793, 6000000, 0, 0, 0⟩]
private def mask_g8_3_39 (i : Nat) : Bool := (i == 21)
private def pSt_g8_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (350100, 48129600, 18739280, 7772870100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_39 : checkProfileCanon false 39 8 3 ivs_g8_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_39) (mask := mask_g8_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_21.symm)
    (by intro i hi; unfold mask_g8_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_39_21.symm)
    (by decide +kernel)

private theorem hst_g8_3_40_21 : statsWU 234 83 39 = (348300, 47706600, 18640140, 7673465100) := groupStats_234_83_39
private def ivs_g8_3_40 : List AQInterval := [⟨21, 260, 2, 5229832, 6000000, 48090092864, 47480869064, 0⟩]
private def mask_g8_3_40 (i : Nat) : Bool := (i == 21)
private def pSt_g8_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (348300, 47706600, 18640140, 7673465100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_40 : checkProfileCanon false 40 8 3 ivs_g8_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_40) (mask := mask_g8_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_21.symm)
    (by intro i hi; unfold mask_g8_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_40_21.symm)
    (by decide +kernel)

private theorem hst_g8_3_41_21 : statsWU 233 83 39 = (346500, 47285400, 18541000, 7574904300) := groupStats_233_83_39
private def ivs_g8_3_41 : List AQInterval := [⟨21, 259, 2, 5360903, 6000000, 16980390093, 16554764611, 0⟩]
private def mask_g8_3_41 (i : Nat) : Bool := (i == 21)
private def pSt_g8_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (346500, 47285400, 18541000, 7574904300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_41 : checkProfileCanon false 41 8 3 ivs_g8_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_41) (mask := mask_g8_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_21.symm)
    (by intro i hi; unfold mask_g8_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_41_21.symm)
    (by decide +kernel)

theorem groupLo_8_3_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 8 3 ivs = true := by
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
  | _ + 42 => omega

end Koala7000.Anchor25QCert
