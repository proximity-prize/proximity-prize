import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup28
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

private abbrev pB_g7_2_0 := baseRank_93_45
private abbrev pT_g7_2_0 := tailRank_93_45
private theorem hpT_g7_2_0 : buildWUTables 93 45 = (pB_g7_2_0, pT_g7_2_0) := rank_eq_93_45
private abbrev pB_g7_2_1 := baseRank_64_29
private abbrev pT_g7_2_1 := tailRank_64_29
private theorem hpT_g7_2_1 : buildWUTables 64 29 = (pB_g7_2_1, pT_g7_2_1) := rank_eq_64_29
private abbrev pB_g7_2_2 := baseRank_86_41
private abbrev pT_g7_2_2 := tailRank_86_41
private theorem hpT_g7_2_2 : buildWUTables 86 41 = (pB_g7_2_2, pT_g7_2_2) := rank_eq_86_41
private abbrev pB_g7_2_11 := baseRank_81_41
private abbrev pT_g7_2_11 := tailRank_81_41
private theorem hpT_g7_2_11 : buildWUTables 81 41 = (pB_g7_2_11, pT_g7_2_11) := rank_eq_81_41
private def pTbl_g7_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g7_2_0, pT_g7_2_0)
  | 1 => (pB_g7_2_1, pT_g7_2_1)
  | 2 => (pB_g7_2_2, pT_g7_2_2)
  | 11 => (pB_g7_2_11, pT_g7_2_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g7_2_5_2 : statsWU 295 86 41 = (488796, 82294345, 27291915, 16541205205) := groupStats_295_86_41
private theorem hst_g7_2_5_11 : statsWU 279 81 41 = (412419, 65636900, 21707819, 12476532880) := groupStats_279_81_41
private def ivs_g7_2_5 : List AQInterval := [⟨11, 237, 5, 644948, 1199404, 52368912197, 50942650604, 0⟩, ⟨11, 247, 5, 1199405, 1578300, 5891440576, 4867426962, 0⟩, ⟨2, 268, 5, 1578301, 1961988, 0, 0, 0⟩, ⟨11, 242, 3, 1961989, 2755646, 138291532417, 137661946864, 0⟩, ⟨11, 233, 2, 2755647, 6000000, 0, 0, 0⟩]
private def mask_g7_2_5 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g7_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (488796, 82294345, 27291915, 16541205205)
  | 11 => (412419, 65636900, 21707819, 12476532880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_5 : checkProfileCanon false 5 7 2 ivs_g7_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_5) (mask := mask_g7_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_2.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_5_2.symm | inr hi => subst hi; exact hst_g7_2_5_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_6_2 : statsWU 294 86 41 = (486864, 81724405, 27181574, 16373072905) := groupStats_294_86_41
private theorem hst_g7_2_6_11 : statsWU 278 81 41 = (410697, 65156462, 21615118, 12342490678) := groupStats_278_81_41
private def ivs_g7_2_6 : List AQInterval := [⟨11, 242, 5, 776019, 1374443, 32126274687, 30956138423, 0⟩, ⟨2, 262, 5, 1374444, 1763859, 13880492498, 12722348761, 0⟩, ⟨11, 250, 4, 1763860, 2224740, 46226592593, 45012302540, 0⟩, ⟨11, 217, 1, 2224741, 6000000, 364952069741, 364660466028, 0⟩]
private def mask_g7_2_6 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g7_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (486864, 81724405, 27181574, 16373072905)
  | 11 => (410697, 65156462, 21615118, 12342490678)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_6 : checkProfileCanon false 6 7 2 ivs_g7_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_6) (mask := mask_g7_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_2.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_6_2.symm | inr hi => subst hi; exact hst_g7_2_6_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_7_2 : statsWU 293 86 41 = (484932, 81156397, 27071233, 16206078553) := groupStats_293_86_41
private theorem hst_g7_2_7_11 : statsWU 277 81 41 = (408975, 64677746, 21522417, 12209407630) := groupStats_277_81_41
private def ivs_g7_2_7 : List AQInterval := [⟨11, 246, 5, 907090, 1516913, 11509167526, 10528144467, 0⟩, ⟨2, 267, 5, 1516914, 1896185, 20080594611, 18882340355, 0⟩, ⟨11, 253, 4, 1896186, 2377344, 23303467540, 22342149955, 0⟩, ⟨11, 234, 2, 2377345, 4124799, 209966659122, 209507143737, 0⟩, ⟨11, 289, 3, 4124800, 6000000, 0, 0, 0⟩]
private def mask_g7_2_7 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g7_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (484932, 81156397, 27071233, 16206078553)
  | 11 => (408975, 64677746, 21522417, 12209407630)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_7 : checkProfileCanon false 7 7 2 ivs_g7_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_7) (mask := mask_g7_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_2.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_7_2.symm | inr hi => subst hi; exact hst_g7_2_7_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_8_2 : statsWU 292 86 41 = (483000, 80590321, 26960892, 16040218285) := groupStats_292_86_41
private theorem hst_g7_2_8_11 : statsWU 276 81 41 = (407253, 64200752, 21429716, 12077280292) := groupStats_276_81_41
private def ivs_g7_2_8 : List AQInterval := [⟨11, 251, 5, 1038161, 1631345, 1717494359, 757439514, 0⟩, ⟨2, 270, 5, 1631346, 1987871, 0, 0, 0⟩, ⟨11, 255, 4, 1987872, 2471292, 9484492322, 8703152368, 0⟩, ⟨11, 251, 3, 2471293, 3246691, 97391817322, 96773111350, 0⟩, ⟨11, 237, 2, 3246692, 6000000, 0, 0, 0⟩]
private def mask_g7_2_8 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g7_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (483000, 80590321, 26960892, 16040218285)
  | 11 => (407253, 64200752, 21429716, 12077280292)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_8 : checkProfileCanon false 8 7 2 ivs_g7_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_8) (mask := mask_g7_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_2.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_8_2.symm | inr hi => subst hi; exact hst_g7_2_8_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_9_2 : statsWU 291 86 41 = (481068, 80026177, 26850551, 15875488237) := groupStats_291_86_41
private theorem hst_g7_2_9_11 : statsWU 275 81 41 = (405531, 63725480, 21337015, 11946105220) := groupStats_275_81_41
private def ivs_g7_2_9 : List AQInterval := [⟨2, 264, 5, 1169232, 1726771, 69971200286, 68565353744, 0⟩, ⟨11, 247, 4, 1726772, 2062522, 41066231667, 39934768130, 0⟩, ⟨11, 257, 4, 2062523, 2540781, 8894115732, 8104953176, 0⟩, ⟨11, 251, 3, 2540782, 3182661, 96180050226, 95574917978, 0⟩, ⟨11, 239, 2, 3182662, 6000000, 0, 0, 0⟩]
private def mask_g7_2_9 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g7_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (481068, 80026177, 26850551, 15875488237)
  | 11 => (405531, 63725480, 21337015, 11946105220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_9 : checkProfileCanon false 9 7 2 ivs_g7_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_9) (mask := mask_g7_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_2.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_9_2.symm | inr hi => subst hi; exact hst_g7_2_9_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_10_2 : statsWU 290 86 41 = (479136, 79463965, 26740210, 15711884545) := groupStats_290_86_41
private theorem hst_g7_2_10_11 : statsWU 274 81 41 = (403809, 63251930, 21244314, 11815878970) := groupStats_274_81_41
private def ivs_g7_2_10 : List AQInterval := [⟨2, 268, 5, 1300303, 1876237, 30349257983, 29194883560, 0⟩, ⟨11, 252, 4, 1876238, 2269580, 39225446154, 37478068956, 0⟩, ⟨2, 273, 4, 2269581, 2733961, 65523005969, 64374342080, 0⟩, ⟨11, 255, 3, 2733962, 3425420, 79845687944, 79240418482, 0⟩, ⟨11, 240, 2, 3425421, 6000000, 0, 0, 0⟩]
private def mask_g7_2_10 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g7_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (479136, 79463965, 26740210, 15711884545)
  | 11 => (403809, 63251930, 21244314, 11815878970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_10 : checkProfileCanon false 10 7 2 ivs_g7_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_10) (mask := mask_g7_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_2.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_10_2.symm | inr hi => subst hi; exact hst_g7_2_10_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_11_2 : statsWU 289 86 41 = (477204, 78903685, 26629869, 15549403345) := groupStats_289_86_41
private theorem hst_g7_2_11_11 : statsWU 273 81 41 = (402087, 62780102, 21151613, 11686598098) := groupStats_273_81_41
private def ivs_g7_2_11 : List AQInterval := [⟨2, 272, 5, 1431374, 1998561, 0, 0, 0⟩, ⟨11, 255, 4, 1998562, 2414971, 21044051319, 19949466935, 0⟩, ⟨2, 276, 4, 2414972, 2891805, 13624773795, 12699148050, 0⟩, ⟨11, 258, 3, 2891806, 3592555, 67942555906, 67340193594, 0⟩, ⟨11, 242, 2, 3592556, 6000000, 0, 0, 0⟩]
private def mask_g7_2_11 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g7_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (477204, 78903685, 26629869, 15549403345)
  | 11 => (402087, 62780102, 21151613, 11686598098)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_11 : checkProfileCanon false 11 7 2 ivs_g7_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_11) (mask := mask_g7_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_2.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_11_2.symm | inr hi => subst hi; exact hst_g7_2_11_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_12_0 : statsWU 293 93 45 = (557865, 94273550, 33631405, 18883583740) := groupStats_293_93_45
private theorem hst_g7_2_12_2 : statsWU 288 86 41 = (475272, 78345337, 26519528, 15388040773) := groupStats_288_86_41
private theorem hst_g7_2_12_11 : statsWU 272 81 41 = (400365, 62309996, 21058912, 11558259160) := groupStats_272_81_41
private def ivs_g7_2_12 : List AQInterval := [⟨2, 275, 5, 1562445, 2023960, 0, 0, 0⟩, ⟨11, 256, 4, 2023961, 2428573, 26719671044, 25556410622, 0⟩, ⟨2, 277, 4, 2428574, 2893539, 46020290200, 44373728191, 0⟩, ⟨0, 292, 4, 2893540, 3458242, 0, 0, 0⟩, ⟨0, 254, 2, 3458243, 6000000, 0, 0, 0⟩]
private def mask_g7_2_12 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g7_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (557865, 94273550, 33631405, 18883583740)
  | 2 => (475272, 78345337, 26519528, 15388040773)
  | 11 => (400365, 62309996, 21058912, 11558259160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_12 : checkProfileCanon false 12 7 2 ivs_g7_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_12) (mask := mask_g7_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_2.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_12_2.symm | inr hi => subst hi; exact hst_g7_2_12_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_13_0 : statsWU 292 93 45 = (555611, 93613128, 33492094, 18690080094) := groupStats_292_93_45
private theorem hst_g7_2_13_2 : statsWU 287 86 41 = (473340, 77788921, 26409187, 15227792965) := groupStats_287_86_41
private theorem hst_g7_2_13_11 : statsWU 271 81 41 = (398643, 61841612, 20966211, 11430858712) := groupStats_271_81_41
private def ivs_g7_2_13 : List AQInterval := [⟨0, 281, 5, 1693516, 2168564, 32277647568, 30130878092, 0⟩, ⟨11, 260, 4, 2168565, 2590577, 15989581350, 15183898231, 0⟩, ⟨2, 281, 4, 2590578, 3062265, 19467154776, 17955217538, 0⟩, ⟨11, 260, 3, 3062266, 3675750, 52337367432, 51648079877, 0⟩, ⟨11, 245, 2, 3675751, 6000000, 0, 0, 0⟩]
private def mask_g7_2_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g7_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (555611, 93613128, 33492094, 18690080094)
  | 2 => (473340, 77788921, 26409187, 15227792965)
  | 11 => (398643, 61841612, 20966211, 11430858712)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_13 : checkProfileCanon false 13 7 2 ivs_g7_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_13) (mask := mask_g7_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_2.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_13_2.symm | inr hi => subst hi; exact hst_g7_2_13_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_14_0 : statsWU 291 93 45 = (553357, 92954960, 33352783, 18497895038) := groupStats_291_93_45
private theorem hst_g7_2_14_11 : statsWU 270 81 41 = (396921, 61374950, 20873510, 11304393310) := groupStats_270_81_41
private def ivs_g7_2_14 : List AQInterval := [⟨0, 286, 5, 1824587, 2281774, 4750714349, 3406926445, 0⟩, ⟨11, 262, 4, 2281775, 2684717, 0, 0, 0⟩, ⟨0, 286, 4, 2684718, 3159652, 46741139208, 45312184712, 0⟩, ⟨11, 262, 3, 3159653, 3777903, 47934180195, 47067926857, 0⟩, ⟨11, 246, 2, 3777904, 6000000, 0, 0, 0⟩]
private def mask_g7_2_14 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (553357, 92954960, 33352783, 18497895038)
  | 11 => (396921, 61374950, 20873510, 11304393310)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_14 : checkProfileCanon false 14 7 2 ivs_g7_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_14) (mask := mask_g7_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_14_0.symm | inr hi => subst hi; exact hst_g7_2_14_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_15_0 : statsWU 290 93 45 = (551103, 92299046, 33213472, 18307024064) := groupStats_290_93_45
private theorem hst_g7_2_15_2 : statsWU 285 86 41 = (469476, 76681885, 26188505, 14910626185) := groupStats_285_86_41
private theorem hst_g7_2_15_11 : statsWU 269 81 41 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_41
private def ivs_g7_2_15 : List AQInterval := [⟨11, 259, 4, 1955658, 2449604, 36963905089, 35934379864, 0⟩, ⟨2, 277, 4, 2449605, 2868381, 39908213244, 38973506792, 0⟩, ⟨0, 291, 4, 2868382, 3375980, 16714460001, 15608253787, 0⟩, ⟨11, 267, 3, 3375981, 4072141, 34720496679, 33798475490, 0⟩, ⟨11, 247, 2, 4072142, 6000000, 0, 0, 0⟩]
private def mask_g7_2_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g7_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (551103, 92299046, 33213472, 18307024064)
  | 2 => (469476, 76681885, 26188505, 14910626185)
  | 11 => (395199, 60910010, 20780809, 11178859510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_15 : checkProfileCanon false 15 7 2 ivs_g7_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_15) (mask := mask_g7_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_2.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_15_2.symm | inr hi => subst hi; exact hst_g7_2_15_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_16_0 : statsWU 289 93 45 = (548849, 91645386, 33074161, 18117462664) := groupStats_289_93_45
private theorem hst_g7_2_16_2 : statsWU 284 86 41 = (467544, 76131265, 26078164, 14753699485) := groupStats_284_86_41
private theorem hst_g7_2_16_11 : statsWU 268 81 41 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_41
private def ivs_g7_2_16 : List AQInterval := [⟨11, 263, 4, 2086729, 2616480, 21026153277, 19607350248, 0⟩, ⟨2, 281, 4, 2616481, 3046497, 5134671073, 4205401041, 0⟩, ⟨0, 295, 4, 3046498, 3532542, 0, 0, 0⟩, ⟨11, 270, 3, 3532543, 4265278, 17634647379, 16888867812, 0⟩, ⟨11, 249, 2, 4265279, 6000000, 0, 0, 0⟩]
private def mask_g7_2_16 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g7_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (548849, 91645386, 33074161, 18117462664)
  | 2 => (467544, 76131265, 26078164, 14753699485)
  | 11 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_16 : checkProfileCanon false 16 7 2 ivs_g7_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_16) (mask := mask_g7_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_2.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_16_2.symm | inr hi => subst hi; exact hst_g7_2_16_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_17_0 : statsWU 288 93 45 = (546595, 90993980, 32934850, 17929206330) := groupStats_288_93_45
private theorem hst_g7_2_17_11 : statsWU 267 81 41 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_41
private def ivs_g7_2_17 : List AQInterval := [⟨11, 266, 4, 2217800, 2748214, 4131601617, 2938705909, 0⟩, ⟨0, 287, 4, 2748215, 3187730, 27384920616, 26310561641, 0⟩, ⟨11, 262, 3, 3187731, 3706359, 56946474205, 55898473172, 0⟩, ⟨11, 273, 3, 3706360, 4449236, 0, 0, 0⟩, ⟨11, 250, 2, 4449237, 6000000, 0, 0, 0⟩]
private def mask_g7_2_17 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (546595, 90993980, 32934850, 17929206330)
  | 11 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_17 : checkProfileCanon false 17 7 2 ivs_g7_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_17) (mask := mask_g7_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_17_0.symm | inr hi => subst hi; exact hst_g7_2_17_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_18_0 : statsWU 287 93 45 = (544341, 90344828, 32795539, 17742250554) := groupStats_287_93_45
private theorem hst_g7_2_18_2 : statsWU 282 86 41 = (463680, 75035821, 25857482, 14443140145) := groupStats_282_86_41
private theorem hst_g7_2_18_11 : statsWU 266 81 41 = (390033, 59525522, 20502706, 10807813282) := groupStats_266_81_41
private def ivs_g7_2_18 : List AQInterval := [⟨2, 278, 4, 2348871, 2793421, 79173587795, 77575141316, 0⟩, ⟨0, 289, 4, 2793422, 3230841, 50625785457, 48609270210, 0⟩, ⟨11, 262, 3, 3230842, 3735790, 41672257358, 40531330428, 0⟩, ⟨11, 274, 3, 3735791, 4464532, 8319994352, 7555223656, 0⟩, ⟨11, 252, 2, 4464533, 6000000, 0, 0, 0⟩]
private def mask_g7_2_18 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g7_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (544341, 90344828, 32795539, 17742250554)
  | 2 => (463680, 75035821, 25857482, 14443140145)
  | 11 => (390033, 59525522, 20502706, 10807813282)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_18 : checkProfileCanon false 18 7 2 ivs_g7_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_18) (mask := mask_g7_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_2.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_18_2.symm | inr hi => subst hi; exact hst_g7_2_18_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_19_0 : statsWU 286 93 45 = (542087, 89697930, 32656228, 17556590828) := groupStats_286_93_45
private theorem hst_g7_2_19_1 : statsWU 191 64 29 = (172800, 19168470, 7118540, 2510698410) := groupStats_191_64_29
private theorem hst_g7_2_19_2 : statsWU 281 86 41 = (461748, 74490997, 25747141, 14289499777) := groupStats_281_86_41
private theorem hst_g7_2_19_11 : statsWU 265 81 41 = (388311, 59067470, 20410005, 10685971450) := groupStats_265_81_41
private def ivs_g7_2_19 : List AQInterval := [⟨2, 282, 4, 2479942, 2974033, 47049203210, 45857923694, 0⟩, ⟨0, 294, 4, 2974034, 3437462, 22585017475, 20549523426, 0⟩, ⟨11, 267, 3, 3437463, 4040813, 28233525853, 27540209890, 0⟩, ⟨1, 201, 2, 4040814, 4885155, 8679086254, 8497730093, 0⟩, ⟨1, 168, 1, 4885156, 6000000, 0, 0, 0⟩]
private def mask_g7_2_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 2) || ((i == 11))))
private def pSt_g7_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (542087, 89697930, 32656228, 17556590828)
  | 1 => (172800, 19168470, 7118540, 2510698410)
  | 2 => (461748, 74490997, 25747141, 14289499777)
  | 11 => (388311, 59067470, 20410005, 10685971450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_19 : checkProfileCanon false 19 7 2 ivs_g7_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_19) (mask := mask_g7_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_2.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_19_2.symm | inr hi => subst hi; exact hst_g7_2_19_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_20_0 : statsWU 285 93 45 = (539833, 89053286, 32516917, 17372222644) := groupStats_285_93_45
private theorem hst_g7_2_20_1 : statsWU 190 64 29 = (171720, 18962190, 7072815, 2471298930) := groupStats_190_64_29
private theorem hst_g7_2_20_2 : statsWU 280 86 41 = (459816, 73948105, 25636800, 14136947125) := groupStats_280_86_41
private theorem hst_g7_2_20_11 : statsWU 264 81 41 = (386589, 58611140, 20317304, 10565044000) := groupStats_264_81_41
private def ivs_g7_2_20 : List AQInterval := [⟨2, 285, 4, 2611013, 3119849, 12453557335, 11520544123, 0⟩, ⟨0, 297, 4, 3119850, 3556594, 0, 0, 0⟩, ⟨11, 269, 3, 3556595, 4176394, 12372469990, 11784770705, 0⟩, ⟨1, 203, 2, 4176395, 5058598, 334362979, 153811453, 0⟩, ⟨1, 170, 1, 5058599, 6000000, 0, 0, 0⟩]
private def mask_g7_2_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 2) || ((i == 11))))
private def pSt_g7_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (539833, 89053286, 32516917, 17372222644)
  | 1 => (171720, 18962190, 7072815, 2471298930)
  | 2 => (459816, 73948105, 25636800, 14136947125)
  | 11 => (386589, 58611140, 20317304, 10565044000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_20 : checkProfileCanon false 20 7 2 ivs_g7_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_20) (mask := mask_g7_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_2.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_20_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_20_2.symm | inr hi => subst hi; exact hst_g7_2_20_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_21_0 : statsWU 284 93 45 = (537579, 88410896, 32377606, 17189141494) := groupStats_284_93_45
private theorem hst_g7_2_21_1 : statsWU 189 64 29 = (170640, 18756990, 7027090, 2432310930) := groupStats_189_64_29
private theorem hst_g7_2_21_11 : statsWU 263 81 41 = (384867, 58156532, 20224603, 10445027488) := groupStats_263_81_41
private def ivs_g7_2_21 : List AQInterval := [⟨0, 292, 4, 2742084, 3263764, 69220960437, 67606031555, 0⟩, ⟨11, 262, 3, 3263765, 3638132, 55094779237, 53796741685, 0⟩, ⟨11, 271, 3, 3638133, 4263068, 14574543129, 13979455538, 0⟩, ⟨1, 205, 2, 4263069, 5156133, 6809555888, 6626621582, 0⟩, ⟨1, 171, 1, 5156134, 6000000, 0, 0, 0⟩]
private def mask_g7_2_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (537579, 88410896, 32377606, 17189141494)
  | 1 => (170640, 18756990, 7027090, 2432310930)
  | 11 => (384867, 58156532, 20224603, 10445027488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_21 : checkProfileCanon false 21 7 2 ivs_g7_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_21) (mask := mask_g7_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_1.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_21_1.symm | inr hi => subst hi; exact hst_g7_2_21_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_22_0 : statsWU 283 93 45 = (535325, 87770760, 32238295, 17007342870) := groupStats_283_93_45
private theorem hst_g7_2_22_1 : statsWU 188 64 29 = (169560, 18552870, 6981365, 2393732250) := groupStats_188_64_29
private theorem hst_g7_2_22_11 : statsWU 262 81 41 = (383145, 57703646, 20131902, 10325918470) := groupStats_262_81_41
private def ivs_g7_2_22 : List AQInterval := [⟨0, 296, 4, 2873155, 3445177, 31277422978, 29822412968, 0⟩, ⟨11, 266, 3, 3445178, 3940544, 28774771316, 28082472240, 0⟩, ⟨1, 199, 2, 3940545, 4650932, 19919350605, 19709293379, 0⟩, ⟨0, 307, 3, 4650933, 5585999, 0, 0, 0⟩, ⟨0, 318, 3, 5586000, 6000000, 0, 0, 0⟩]
private def mask_g7_2_22 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (535325, 87770760, 32238295, 17007342870)
  | 1 => (169560, 18552870, 6981365, 2393732250)
  | 11 => (383145, 57703646, 20131902, 10325918470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_22 : checkProfileCanon false 22 7 2 ivs_g7_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_22) (mask := mask_g7_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_1.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_22_1.symm | inr hi => subst hi; exact hst_g7_2_22_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_23_0 : statsWU 282 93 45 = (533071, 87132878, 32098984, 16826822264) := groupStats_282_93_45
private theorem hst_g7_2_23_1 : statsWU 187 64 29 = (168480, 18349830, 6935640, 2355560730) := groupStats_187_64_29
private theorem hst_g7_2_23_11 : statsWU 261 81 41 = (381423, 57252482, 20039201, 10207713502) := groupStats_261_81_41
private def ivs_g7_2_23 : List AQInterval := [⟨0, 300, 4, 3004226, 3594575, 4604903676, 3515763808, 0⟩, ⟨11, 269, 3, 3594576, 4130922, 13797387421, 13208937851, 0⟩, ⟨1, 202, 2, 4130923, 4930727, 6672446702, 6461597626, 0⟩, ⟨11, 261, 2, 4930728, 6000000, 66758458289, 66360039305, 0⟩]
private def mask_g7_2_23 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (533071, 87132878, 32098984, 16826822264)
  | 1 => (168480, 18349830, 6935640, 2355560730)
  | 11 => (381423, 57252482, 20039201, 10207713502)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_23 : checkProfileCanon false 23 7 2 ivs_g7_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_23) (mask := mask_g7_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_1.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_23_1.symm | inr hi => subst hi; exact hst_g7_2_23_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_24_0 : statsWU 281 93 45 = (530817, 86497250, 31959673, 16647575168) := groupStats_281_93_45
private theorem hst_g7_2_24_1 : statsWU 186 64 29 = (167400, 18147870, 6889915, 2317794210) := groupStats_186_64_29
private theorem hst_g7_2_24_11 : statsWU 260 81 41 = (379701, 56803040, 19946500, 10090409140) := groupStats_260_81_41
private def ivs_g7_2_24 : List AQInterval := [⟨0, 303, 4, 3135297, 3635426, 0, 0, 0⟩, ⟨11, 270, 3, 3635427, 4164236, 16327597730, 15734794278, 0⟩, ⟨1, 203, 2, 4164237, 4956362, 13737272317, 13521274097, 0⟩, ⟨0, 277, 2, 4956363, 6000000, 304966071956, 304137560562, 0⟩]
private def mask_g7_2_24 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530817, 86497250, 31959673, 16647575168)
  | 1 => (167400, 18147870, 6889915, 2317794210)
  | 11 => (379701, 56803040, 19946500, 10090409140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_24 : checkProfileCanon false 24 7 2 ivs_g7_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_24) (mask := mask_g7_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_1.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_24_1.symm | inr hi => subst hi; exact hst_g7_2_24_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_25_0 : statsWU 280 93 45 = (528563, 85863876, 31820362, 16469597074) := groupStats_280_93_45
private theorem hst_g7_2_25_1 : statsWU 185 64 29 = (166320, 17946990, 6844190, 2280430530) := groupStats_185_64_29
private theorem hst_g7_2_25_11 : statsWU 259 81 41 = (377979, 56355320, 19853799, 9974001940) := groupStats_259_81_41
private def ivs_g7_2_25 : List AQInterval := [⟨0, 302, 4, 3266368, 3581990, 0, 0, 0⟩, ⟨11, 269, 3, 3581991, 4042467, 31949189077, 31158930174, 0⟩, ⟨1, 201, 2, 4042468, 4742781, 25149582797, 24925097802, 0⟩, ⟨0, 308, 3, 4742782, 5604467, 0, 0, 0⟩, ⟨0, 319, 3, 5604468, 6000000, 0, 0, 0⟩]
private def mask_g7_2_25 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (528563, 85863876, 31820362, 16469597074)
  | 1 => (166320, 17946990, 6844190, 2280430530)
  | 11 => (377979, 56355320, 19853799, 9974001940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_25 : checkProfileCanon false 25 7 2 ivs_g7_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_25) (mask := mask_g7_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_1.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_25_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_25_1.symm | inr hi => subst hi; exact hst_g7_2_25_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_26_0 : statsWU 279 93 45 = (526309, 85232756, 31681051, 16292883474) := groupStats_279_93_45
private theorem hst_g7_2_26_11 : statsWU 258 81 41 = (376257, 55909322, 19761098, 9858488458) := groupStats_258_81_41
private def ivs_g7_2_26 : List AQInterval := [⟨0, 302, 4, 3397439, 3524754, 0, 0, 0⟩, ⟨11, 267, 3, 3524755, 3872230, 40910994185, 39107062249, 0⟩, ⟨11, 275, 3, 3872231, 4421238, 3922813209, 3325068343, 0⟩, ⟨0, 301, 3, 4421239, 5243131, 15132714023, 14324990117, 0⟩, ⟨0, 277, 2, 5243132, 6000000, 223394802888, 222800635984, 0⟩]
private def mask_g7_2_26 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (526309, 85232756, 31681051, 16292883474)
  | 11 => (376257, 55909322, 19761098, 9858488458)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_26 : checkProfileCanon false 26 7 2 ivs_g7_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_26) (mask := mask_g7_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_26_0.symm | inr hi => subst hi; exact hst_g7_2_26_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_27_0 : statsWU 278 93 45 = (524055, 84603890, 31541740, 16117429860) := groupStats_278_93_45
private theorem hst_g7_2_27_1 : statsWU 183 64 29 = (164160, 17548470, 6752740, 2206903050) := groupStats_183_64_29
private theorem hst_g7_2_27_11 : statsWU 257 81 41 = (374535, 55465046, 19668397, 9743865250) := groupStats_257_81_41
private def ivs_g7_2_27 : List AQInterval := [⟨11, 267, 3, 3528510, 3821989, 46011111801, 44119601023, 0⟩, ⟨11, 274, 3, 3821990, 4334245, 10205172130, 9306241349, 0⟩, ⟨1, 205, 2, 4334246, 5125180, 1815777723, 1633627252, 0⟩, ⟨0, 315, 3, 5125181, 5874192, 0, 0, 0⟩, ⟨0, 319, 3, 5874193, 6000000, 0, 0, 0⟩]
private def mask_g7_2_27 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (524055, 84603890, 31541740, 16117429860)
  | 1 => (164160, 17548470, 6752740, 2206903050)
  | 11 => (374535, 55465046, 19668397, 9743865250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_27 : checkProfileCanon false 27 7 2 ivs_g7_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_27) (mask := mask_g7_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_1.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_27_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_27_1.symm | inr hi => subst hi; exact hst_g7_2_27_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_28_0 : statsWU 277 93 45 = (521801, 83977278, 31402429, 15943231724) := groupStats_277_93_45
private theorem hst_g7_2_28_1 : statsWU 182 64 29 = (163080, 17350830, 6707015, 2170734930) := groupStats_182_64_29
private theorem hst_g7_2_28_11 : statsWU 256 81 41 = (372813, 55022492, 19575696, 9630128872) := groupStats_256_81_41
private def ivs_g7_2_28 : List AQInterval := [⟨11, 272, 3, 3659581, 4116148, 33664023642, 32386645573, 0⟩, ⟨1, 201, 2, 4116149, 4780736, 11878088352, 11696869476, 0⟩, ⟨0, 309, 3, 4780737, 5605547, 9523498364, 8692778324, 0⟩, ⟨0, 320, 3, 5605548, 6000000, 0, 0, 0⟩]
private def mask_g7_2_28 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (521801, 83977278, 31402429, 15943231724)
  | 1 => (163080, 17350830, 6707015, 2170734930)
  | 11 => (372813, 55022492, 19575696, 9630128872)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_28 : checkProfileCanon false 28 7 2 ivs_g7_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_28) (mask := mask_g7_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_1.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_28_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_28_1.symm | inr hi => subst hi; exact hst_g7_2_28_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_29_0 : statsWU 276 93 45 = (519547, 83352920, 31263118, 15770284558) := groupStats_276_93_45
private theorem hst_g7_2_29_1 : statsWU 181 64 29 = (162000, 17154270, 6661290, 2134961010) := groupStats_181_64_29
private theorem hst_g7_2_29_11 : statsWU 255 81 41 = (371091, 54581660, 19482995, 9517275880) := groupStats_255_81_41
private def ivs_g7_2_29 : List AQInterval := [⟨11, 275, 3, 3790652, 4307928, 17877961848, 17043223961, 0⟩, ⟨1, 204, 2, 4307929, 5042560, 440136773, 259078503, 0⟩, ⟨0, 314, 3, 5042561, 5813917, 0, 0, 0⟩, ⟨0, 320, 3, 5813918, 6000000, 0, 0, 0⟩]
private def mask_g7_2_29 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (519547, 83352920, 31263118, 15770284558)
  | 1 => (162000, 17154270, 6661290, 2134961010)
  | 11 => (371091, 54581660, 19482995, 9517275880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_29 : checkProfileCanon false 29 7 2 ivs_g7_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_29) (mask := mask_g7_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_1.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_29_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_29_1.symm | inr hi => subst hi; exact hst_g7_2_29_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_30_0 : statsWU 275 93 45 = (517293, 82730816, 31123807, 15598583854) := groupStats_275_93_45
private def ivs_g7_2_30 : List AQInterval := [⟨0, 287, 3, 3921723, 4236885, 125298118970, 123832941224, 0⟩, ⟨0, 297, 3, 4236886, 4926120, 64097351480, 62901755350, 0⟩, ⟨0, 311, 3, 4926121, 5683711, 0, 0, 0⟩, ⟨0, 321, 3, 5683712, 6000000, 0, 0, 0⟩]
private def mask_g7_2_30 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (517293, 82730816, 31123807, 15598583854)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_30 : checkProfileCanon false 30 7 2 ivs_g7_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_30) (mask := mask_g7_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_30_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_31_0 : statsWU 274 93 45 = (515039, 82110966, 30984496, 15428125104) := groupStats_274_93_45
private def ivs_g7_2_31 : List AQInterval := [⟨0, 293, 3, 4052794, 4629459, 105450862976, 104263671294, 0⟩, ⟨0, 306, 3, 4629460, 5418081, 22951672768, 22113979146, 0⟩, ⟨0, 320, 3, 5418082, 5983752, 0, 0, 0⟩, ⟨0, 321, 3, 5983753, 6000000, 0, 0, 0⟩]
private def mask_g7_2_31 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (515039, 82110966, 30984496, 15428125104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_31 : checkProfileCanon false 31 7 2 ivs_g7_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_31) (mask := mask_g7_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_31_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_32_0 : statsWU 273 93 45 = (512785, 81493370, 30845185, 15258903800) := groupStats_273_93_45
private def ivs_g7_2_32 : List AQInterval := [⟨0, 298, 3, 4183865, 4895260, 94266784594, 92222088764, 0⟩, ⟨0, 311, 3, 4895261, 5661092, 0, 0, 0⟩, ⟨0, 322, 3, 5661093, 6000000, 0, 0, 0⟩]
private def mask_g7_2_32 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (512785, 81493370, 30845185, 15258903800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_32 : checkProfileCanon false 32 7 2 ivs_g7_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_32) (mask := mask_g7_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_32_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_33_0 : statsWU 272 93 45 = (510531, 80878028, 30705874, 15090915434) := groupStats_272_93_45
private def ivs_g7_2_33 : List AQInterval := [⟨0, 301, 3, 4314936, 5104792, 55462616031, 54510057231, 0⟩, ⟨0, 315, 3, 5104793, 5801103, 0, 0, 0⟩, ⟨0, 280, 2, 5801104, 6000000, 161342806474, 160367491443, 0⟩]
private def mask_g7_2_33 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (510531, 80878028, 30705874, 15090915434)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_33 : checkProfileCanon false 33 7 2 ivs_g7_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_33) (mask := mask_g7_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_33_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_34_0 : statsWU 271 93 45 = (508277, 80264940, 30566563, 14924155498) := groupStats_271_93_45
private def ivs_g7_2_34 : List AQInterval := [⟨0, 305, 3, 4446007, 5296528, 43262816309, 42211992250, 0⟩, ⟨0, 318, 3, 5296529, 5881733, 0, 0, 0⟩, ⟨0, 280, 2, 5881734, 6000000, 154804004352, 153662057704, 0⟩]
private def mask_g7_2_34 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (508277, 80264940, 30566563, 14924155498)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_34 : checkProfileCanon false 34 7 2 ivs_g7_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_34) (mask := mask_g7_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_34_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_35_0 : statsWU 270 93 45 = (506023, 79654106, 30427252, 14758619484) := groupStats_270_93_45
private def ivs_g7_2_35 : List AQInterval := [⟨0, 308, 3, 4577078, 5465889, 17430235511, 16430164497, 0⟩, ⟨0, 320, 3, 5465890, 5905767, 0, 0, 0⟩, ⟨0, 280, 2, 5905768, 6000000, 171199840994, 169255406457, 0⟩]
private def mask_g7_2_35 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (506023, 79654106, 30427252, 14758619484)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_35 : checkProfileCanon false 35 7 2 ivs_g7_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_35) (mask := mask_g7_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_35_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_36_0 : statsWU 269 93 45 = (503769, 79045526, 30287941, 14594302884) := groupStats_269_93_45
private def ivs_g7_2_36 : List AQInterval := [⟨0, 312, 3, 4708149, 5615620, 14139144623, 13322159533, 0⟩, ⟨0, 321, 3, 5615621, 5886895, 0, 0, 0⟩, ⟨0, 281, 2, 5886896, 6000000, 148116074037, 147327468798, 0⟩]
private def mask_g7_2_36 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (503769, 79045526, 30287941, 14594302884)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_36 : checkProfileCanon false 36 7 2 ivs_g7_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_36) (mask := mask_g7_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_36_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_37_0 : statsWU 268 93 45 = (501515, 78439200, 30148630, 14431201190) := groupStats_268_93_45
private def ivs_g7_2_37 : List AQInterval := [⟨0, 315, 3, 4839220, 5734312, 0, 0, 0⟩, ⟨0, 282, 2, 5734313, 6000000, 218161008803, 216667341831, 0⟩]
private def mask_g7_2_37 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501515, 78439200, 30148630, 14431201190)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_37 : checkProfileCanon false 37 7 2 ivs_g7_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_37) (mask := mask_g7_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_37_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_38_0 : statsWU 267 93 45 = (499261, 77835128, 30009319, 14269309894) := groupStats_267_93_45
private def ivs_g7_2_38 : List AQInterval := [⟨0, 318, 3, 4970291, 5789048, 0, 0, 0⟩, ⟨0, 282, 2, 5789049, 6000000, 200560041056, 198639667966, 0⟩]
private def mask_g7_2_38 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499261, 77835128, 30009319, 14269309894)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_38 : checkProfileCanon false 38 7 2 ivs_g7_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_38) (mask := mask_g7_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_38_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_39_0 : statsWU 266 93 45 = (497007, 77233310, 29870008, 14108624488) := groupStats_266_93_45
private theorem hst_g7_2_39_11 : statsWU 245 81 41 = (353871, 50268050, 18555985, 8436574510) := groupStats_245_81_41
private def ivs_g7_2_39 : List AQInterval := [⟨0, 319, 3, 5101362, 5757887, 0, 0, 0⟩, ⟨11, 266, 2, 5757888, 6000000, 25209764151, 24713489972, 0⟩]
private def mask_g7_2_39 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497007, 77233310, 29870008, 14108624488)
  | 11 => (353871, 50268050, 18555985, 8436574510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_39 : checkProfileCanon false 39 7 2 ivs_g7_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_39) (mask := mask_g7_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_39_0.symm | inr hi => subst hi; exact hst_g7_2_39_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_40_0 : statsWU 265 93 45 = (494753, 76633746, 29730697, 13949140464) := groupStats_265_93_45
private theorem hst_g7_2_40_11 : statsWU 244 81 41 = (352149, 49846160, 18463284, 8333211460) := groupStats_244_81_41
private def ivs_g7_2_40 : List AQInterval := [⟨0, 318, 3, 5232433, 5703479, 0, 0, 0⟩, ⟨11, 266, 2, 5703480, 6000000, 36639779493, 36155947656, 0⟩]
private def mask_g7_2_40 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494753, 76633746, 29730697, 13949140464)
  | 11 => (352149, 49846160, 18463284, 8333211460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_40 : checkProfileCanon false 40 7 2 ivs_g7_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_40) (mask := mask_g7_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_40_0.symm | inr hi => subst hi; exact hst_g7_2_40_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_41_0 : statsWU 264 93 45 = (492499, 76036436, 29591386, 13790853314) := groupStats_264_93_45
private theorem hst_g7_2_41_11 : statsWU 243 81 41 = (350427, 49425992, 18370583, 8230690468) := groupStats_243_81_41
private def ivs_g7_2_41 : List AQInterval := [⟨0, 316, 3, 5363504, 5644854, 0, 0, 0⟩, ⟨11, 267, 2, 5644855, 6000000, 53436193338, 52807582304, 0⟩]
private def mask_g7_2_41 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (492499, 76036436, 29591386, 13790853314)
  | 11 => (350427, 49425992, 18370583, 8230690468)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_41 : checkProfileCanon false 41 7 2 ivs_g7_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_41) (mask := mask_g7_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_41_0.symm | inr hi => subst hi; exact hst_g7_2_41_11.symm)
    (by decide +kernel)

theorem groupLo_7_2_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 7 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g7_2_5, hpr_g7_2_5⟩
  | 6 => exact ⟨ivs_g7_2_6, hpr_g7_2_6⟩
  | 7 => exact ⟨ivs_g7_2_7, hpr_g7_2_7⟩
  | 8 => exact ⟨ivs_g7_2_8, hpr_g7_2_8⟩
  | 9 => exact ⟨ivs_g7_2_9, hpr_g7_2_9⟩
  | 10 => exact ⟨ivs_g7_2_10, hpr_g7_2_10⟩
  | 11 => exact ⟨ivs_g7_2_11, hpr_g7_2_11⟩
  | 12 => exact ⟨ivs_g7_2_12, hpr_g7_2_12⟩
  | 13 => exact ⟨ivs_g7_2_13, hpr_g7_2_13⟩
  | 14 => exact ⟨ivs_g7_2_14, hpr_g7_2_14⟩
  | 15 => exact ⟨ivs_g7_2_15, hpr_g7_2_15⟩
  | 16 => exact ⟨ivs_g7_2_16, hpr_g7_2_16⟩
  | 17 => exact ⟨ivs_g7_2_17, hpr_g7_2_17⟩
  | 18 => exact ⟨ivs_g7_2_18, hpr_g7_2_18⟩
  | 19 => exact ⟨ivs_g7_2_19, hpr_g7_2_19⟩
  | 20 => exact ⟨ivs_g7_2_20, hpr_g7_2_20⟩
  | 21 => exact ⟨ivs_g7_2_21, hpr_g7_2_21⟩
  | 22 => exact ⟨ivs_g7_2_22, hpr_g7_2_22⟩
  | 23 => exact ⟨ivs_g7_2_23, hpr_g7_2_23⟩
  | 24 => exact ⟨ivs_g7_2_24, hpr_g7_2_24⟩
  | 25 => exact ⟨ivs_g7_2_25, hpr_g7_2_25⟩
  | 26 => exact ⟨ivs_g7_2_26, hpr_g7_2_26⟩
  | 27 => exact ⟨ivs_g7_2_27, hpr_g7_2_27⟩
  | 28 => exact ⟨ivs_g7_2_28, hpr_g7_2_28⟩
  | 29 => exact ⟨ivs_g7_2_29, hpr_g7_2_29⟩
  | 30 => exact ⟨ivs_g7_2_30, hpr_g7_2_30⟩
  | 31 => exact ⟨ivs_g7_2_31, hpr_g7_2_31⟩
  | 32 => exact ⟨ivs_g7_2_32, hpr_g7_2_32⟩
  | 33 => exact ⟨ivs_g7_2_33, hpr_g7_2_33⟩
  | 34 => exact ⟨ivs_g7_2_34, hpr_g7_2_34⟩
  | 35 => exact ⟨ivs_g7_2_35, hpr_g7_2_35⟩
  | 36 => exact ⟨ivs_g7_2_36, hpr_g7_2_36⟩
  | 37 => exact ⟨ivs_g7_2_37, hpr_g7_2_37⟩
  | 38 => exact ⟨ivs_g7_2_38, hpr_g7_2_38⟩
  | 39 => exact ⟨ivs_g7_2_39, hpr_g7_2_39⟩
  | 40 => exact ⟨ivs_g7_2_40, hpr_g7_2_40⟩
  | 41 => exact ⟨ivs_g7_2_41, hpr_g7_2_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
