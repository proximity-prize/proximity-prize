import ProximityPrize.SubmissionLower.AnchorRankGroup47
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup8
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

private abbrev pB_g7_1_0 := baseRank_93_46
private abbrev pT_g7_1_0 := tailRank_93_46
private theorem hpT_g7_1_0 : buildWUTables 93 46 = (pB_g7_1_0, pT_g7_1_0) := rank_eq_93_46
private abbrev pB_g7_1_1 := baseRank_64_30
private abbrev pT_g7_1_1 := tailRank_64_30
private theorem hpT_g7_1_1 : buildWUTables 64 30 = (pB_g7_1_1, pT_g7_1_1) := rank_eq_64_30
private abbrev pB_g7_1_2 := baseRank_86_42
private abbrev pT_g7_1_2 := tailRank_86_42
private theorem hpT_g7_1_2 : buildWUTables 86 42 = (pB_g7_1_2, pT_g7_1_2) := rank_eq_86_42
private abbrev pB_g7_1_11 := baseRank_81_42
private abbrev pT_g7_1_11 := tailRank_81_42
private theorem hpT_g7_1_11 : buildWUTables 81 42 = (pB_g7_1_11, pT_g7_1_11) := rank_eq_81_42
private abbrev pB_g7_1_7 := baseRank_76_37
private abbrev pT_g7_1_7 := tailRank_76_37
private theorem hpT_g7_1_7 : buildWUTables 76 37 = (pB_g7_1_7, pT_g7_1_7) := rank_eq_76_37
private def pTbl_g7_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 7 => (pB_g7_1_7, pT_g7_1_7)
  | 0 => (pB_g7_1_0, pT_g7_1_0)
  | 1 => (pB_g7_1_1, pT_g7_1_1)
  | 2 => (pB_g7_1_2, pT_g7_1_2)
  | 11 => (pB_g7_1_11, pT_g7_1_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g7_1_6_2 : statsWU 294 86 42 = (487620, 81851790, 27245832, 16398538050) := groupStats_294_86_42
private theorem hst_g7_1_6_11 : statsWU 278 81 42 = (410697, 65156462, 21615118, 12342490678) := groupStats_278_81_42
private def ivs_g7_1_6 : List AQInterval := [⟨11, 241, 5, 776019, 1237699, 56962232860, 56249370926, 0⟩, ⟨11, 242, 5, 1237700, 1434010, 0, 0, 0⟩, ⟨2, 262, 5, 1434011, 1774521, 0, 0, 0⟩, ⟨11, 249, 4, 1774522, 2211135, 26480708826, 25962856071, 0⟩, ⟨11, 250, 4, 2211136, 2271238, 5976733014, 5472552939, 0⟩, ⟨11, 219, 1, 2271239, 6000000, 401115670182, 400905110910, 0⟩]
private def mask_g7_1_6 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g7_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (487620, 81851790, 27245832, 16398538050)
  | 11 => (410697, 65156462, 21615118, 12342490678)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_6 : checkProfileCanon false 6 7 1 ivs_g7_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_6) (mask := mask_g7_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_2.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_6_2.symm | inr hi => subst hi; exact hst_g7_1_6_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_7_2 : statsWU 293 86 42 = (485685, 81282900, 27135236, 16231284390) := groupStats_293_86_42
private theorem hst_g7_1_7_11 : statsWU 277 81 42 = (408975, 64677746, 21522417, 12209407630) := groupStats_277_81_42
private def ivs_g7_1_7 : List AQInterval := [⟨11, 245, 5, 907090, 1488158, 11874291355, 11193601904, 0⟩, ⟨11, 246, 5, 1488159, 1535514, 0, 0, 0⟩, ⟨2, 266, 5, 1535515, 1895557, 0, 0, 0⟩, ⟨11, 253, 4, 1895558, 2307796, 53520644921, 52972054441, 0⟩, ⟨11, 253, 4, 2307797, 2399073, 0, 0, 0⟩, ⟨11, 219, 1, 2399074, 6000000, 391343672184, 391135847448, 0⟩]
private def mask_g7_1_7 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g7_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (485685, 81282900, 27135236, 16231284390)
  | 11 => (408975, 64677746, 21522417, 12209407630)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_7 : checkProfileCanon false 7 7 1 ivs_g7_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_7) (mask := mask_g7_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_2.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_7_2.symm | inr hi => subst hi; exact hst_g7_1_7_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_8_2 : statsWU 292 86 42 = (483750, 80715945, 27024640, 16065166575) := groupStats_292_86_42
private theorem hst_g7_1_8_11 : statsWU 276 81 42 = (407253, 64200752, 21429716, 12077280292) := groupStats_276_81_42
private def ivs_g7_1_8 : List AQInterval := [⟨11, 250, 5, 1038161, 1612054, 0, 0, 0⟩, ⟨11, 251, 5, 1612055, 1629289, 0, 0, 0⟩, ⟨2, 270, 5, 1629290, 2003648, 0, 0, 0⟩, ⟨11, 255, 4, 2003649, 2465433, 11558692755, 11037421830, 0⟩, ⟨11, 256, 4, 2465434, 2517830, 0, 0, 0⟩, ⟨11, 236, 2, 2517831, 3869700, 252361338366, 252048575811, 0⟩, ⟨11, 234, 2, 3869701, 5657282, 0, 0, 0⟩, ⟨11, 237, 2, 5657283, 6000000, 0, 0, 0⟩]
private def mask_g7_1_8 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g7_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (483750, 80715945, 27024640, 16065166575)
  | 11 => (407253, 64200752, 21429716, 12077280292)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_8 : checkProfileCanon false 8 7 1 ivs_g7_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_8) (mask := mask_g7_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_2.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_8_2.symm | inr hi => subst hi; exact hst_g7_1_8_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_9_2 : statsWU 291 86 42 = (481815, 80150925, 26914044, 15900180735) := groupStats_291_86_42
private theorem hst_g7_1_9_11 : statsWU 275 81 42 = (405531, 63725480, 21337015, 11946105220) := groupStats_275_81_42
private def ivs_g7_1_9 : List AQInterval := [⟨2, 262, 5, 1169232, 1563275, 121873144990, 121042185878, 0⟩, ⟨2, 263, 5, 1563276, 1778038, 0, 0, 0⟩, ⟨2, 272, 5, 1778039, 2043466, 0, 0, 0⟩, ⟨11, 257, 4, 2043467, 2476603, 36228644921, 35683486903, 0⟩, ⟨11, 257, 4, 2476604, 2548200, 0, 0, 0⟩, ⟨11, 251, 3, 2548201, 3173871, 97769022573, 97361576709, 0⟩, ⟨11, 251, 3, 3173872, 3477321, 0, 0, 0⟩, ⟨11, 239, 2, 3477322, 6000000, 0, 0, 0⟩]
private def mask_g7_1_9 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g7_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (481815, 80150925, 26914044, 15900180735)
  | 11 => (405531, 63725480, 21337015, 11946105220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_9 : checkProfileCanon false 9 7 1 ivs_g7_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_9) (mask := mask_g7_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_2.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_9_2.symm | inr hi => subst hi; exact hst_g7_1_9_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_10_2 : statsWU 290 86 42 = (479880, 79587840, 26803448, 15736323000) := groupStats_290_86_42
private theorem hst_g7_1_10_11 : statsWU 274 81 42 = (403809, 63251930, 21244314, 11815878970) := groupStats_274_81_42
private def ivs_g7_1_10 : List AQInterval := [⟨2, 267, 5, 1300303, 1852097, 40445999151, 39646644018, 0⟩, ⟨2, 268, 5, 1852098, 1925162, 0, 0, 0⟩, ⟨11, 251, 4, 1925163, 2266233, 7052724942, 6545126697, 0⟩, ⟨11, 262, 4, 2266234, 2729878, 0, 0, 0⟩, ⟨11, 255, 3, 2729879, 3405011, 85735016556, 85327570692, 0⟩, ⟨11, 255, 3, 3405012, 3675526, 0, 0, 0⟩, ⟨11, 240, 2, 3675527, 6000000, 0, 0, 0⟩]
private def mask_g7_1_10 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g7_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (479880, 79587840, 26803448, 15736323000)
  | 11 => (403809, 63251930, 21244314, 11815878970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_10 : checkProfileCanon false 10 7 1 ivs_g7_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_10) (mask := mask_g7_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_2.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_10_2.symm | inr hi => subst hi; exact hst_g7_1_10_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_11_2 : statsWU 289 86 42 = (477945, 79026690, 26692852, 15573589500) := groupStats_289_86_42
private theorem hst_g7_1_11_11 : statsWU 273 81 42 = (402087, 62780102, 21151613, 11686598098) := groupStats_273_81_42
private def ivs_g7_1_11 : List AQInterval := [⟨2, 270, 5, 1431374, 1969766, 0, 0, 0⟩, ⟨2, 272, 5, 1969767, 2018789, 0, 0, 0⟩, ⟨11, 255, 4, 2018790, 2429787, 11550692755, 11029423418, 0⟩, ⟨2, 275, 4, 2429788, 2858007, 2328101103, 1732749978, 0⟩, ⟨2, 276, 4, 2858008, 2902396, 0, 0, 0⟩, ⟨11, 258, 3, 2902397, 3577494, 71959016556, 71554305228, 0⟩, ⟨11, 258, 3, 3577495, 3791794, 0, 0, 0⟩, ⟨11, 242, 2, 3791795, 6000000, 0, 0, 0⟩]
private def mask_g7_1_11 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g7_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (477945, 79026690, 26692852, 15573589500)
  | 11 => (402087, 62780102, 21151613, 11686598098)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_11 : checkProfileCanon false 11 7 1 ivs_g7_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_11) (mask := mask_g7_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_2.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_11_2.symm | inr hi => subst hi; exact hst_g7_1_11_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_12_2 : statsWU 288 86 42 = (476010, 78467475, 26582256, 15411976365) := groupStats_288_86_42
private theorem hst_g7_1_12_11 : statsWU 272 81 42 = (400365, 62309996, 21058912, 11558259160) := groupStats_272_81_42
private def ivs_g7_1_12 : List AQInterval := [⟨2, 276, 5, 1562445, 2067348, 0, 0, 0⟩, ⟨11, 257, 4, 2067349, 2437928, 35858644921, 35313560348, 0⟩, ⟨11, 257, 4, 2437929, 2511904, 0, 0, 0⟩, ⟨2, 278, 4, 2511905, 2973466, 9563274339, 8956400289, 0⟩, ⟨11, 258, 3, 2973467, 3582491, 53015034636, 52621261452, 0⟩, ⟨11, 259, 3, 3582492, 3763040, 0, 0, 0⟩, ⟨11, 243, 2, 3763041, 6000000, 0, 0, 0⟩]
private def mask_g7_1_12 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g7_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (476010, 78467475, 26582256, 15411976365)
  | 11 => (400365, 62309996, 21058912, 11558259160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_12 : checkProfileCanon false 12 7 1 ivs_g7_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_12) (mask := mask_g7_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_2.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_12_2.symm | inr hi => subst hi; exact hst_g7_1_12_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_13_0 : statsWU 292 93 46 = (556104, 93696568, 33537696, 18706698608) := groupStats_292_93_46
private theorem hst_g7_1_13_2 : statsWU 287 86 42 = (474075, 77910195, 26471660, 15251479725) := groupStats_287_86_42
private theorem hst_g7_1_13_11 : statsWU 271 81 42 = (398643, 61841612, 20966211, 11430858712) := groupStats_271_81_42
private def ivs_g7_1_13 : List AQInterval := [⟨0, 278, 5, 1693516, 2009063, 77306459730, 76367781417, 0⟩, ⟨0, 280, 5, 2009064, 2187204, 0, 0, 0⟩, ⟨11, 259, 4, 2187205, 2580014, 0, 0, 0⟩, ⟨2, 279, 4, 2580015, 3007733, 0, 0, 0⟩, ⟨2, 280, 4, 3007734, 3047898, 0, 0, 0⟩, ⟨11, 259, 3, 3047899, 3604673, 54719028600, 54322520880, 0⟩, ⟨11, 260, 3, 3604674, 3749420, 0, 0, 0⟩, ⟨11, 245, 2, 3749421, 6000000, 0, 0, 0⟩]
private def mask_g7_1_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g7_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (556104, 93696568, 33537696, 18706698608)
  | 2 => (474075, 77910195, 26471660, 15251479725)
  | 11 => (398643, 61841612, 20966211, 11430858712)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_13 : checkProfileCanon false 13 7 1 ivs_g7_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_13) (mask := mask_g7_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_2.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_13_2.symm | inr hi => subst hi; exact hst_g7_1_13_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_14_0 : statsWU 291 93 46 = (553848, 93037816, 33398200, 18514343024) := groupStats_291_93_46
private theorem hst_g7_1_14_11 : statsWU 270 81 42 = (396921, 61374950, 20873510, 11304393310) := groupStats_270_81_42
private def ivs_g7_1_14 : List AQInterval := [⟨0, 284, 5, 1824587, 2274701, 0, 0, 0⟩, ⟨11, 262, 4, 2274702, 2680045, 0, 0, 0⟩, ⟨11, 263, 4, 2680046, 2715674, 0, 0, 0⟩, ⟨0, 286, 4, 2715675, 3175596, 31217433257, 30512163154, 0⟩, ⟨0, 287, 4, 3175597, 3233774, 0, 0, 0⟩, ⟨11, 263, 3, 3233775, 3846935, 42665022573, 42268514853, 0⟩, ⟨11, 263, 3, 3846936, 3913136, 0, 0, 0⟩, ⟨11, 246, 2, 3913137, 6000000, 0, 0, 0⟩]
private def mask_g7_1_14 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (553848, 93037816, 33398200, 18514343024)
  | 11 => (396921, 61374950, 20873510, 11304393310)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_14 : checkProfileCanon false 14 7 1 ivs_g7_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_14) (mask := mask_g7_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_14_0.symm | inr hi => subst hi; exact hst_g7_1_14_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_15_0 : statsWU 290 93 46 = (551592, 92381320, 33258704, 18323302688) := groupStats_290_93_46
private theorem hst_g7_1_15_2 : statsWU 285 86 42 = (470205, 76801440, 26250468, 14933820450) := groupStats_285_86_42
private theorem hst_g7_1_15_11 : statsWU 269 81 42 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_42
private def ivs_g7_1_15 : List AQInterval := [⟨11, 256, 4, 1955658, 2229931, 55276621283, 54718297951, 0⟩, ⟨11, 259, 4, 2229932, 2550771, 0, 0, 0⟩, ⟨2, 276, 4, 2550772, 2854673, 4699292170, 4100100467, 0⟩, ⟨0, 290, 4, 2854674, 3353315, 0, 0, 0⟩, ⟨11, 266, 3, 3353316, 4032278, 28889022573, 28495249389, 0⟩, ⟨11, 266, 3, 4032279, 4080800, 0, 0, 0⟩, ⟨11, 247, 2, 4080801, 6000000, 0, 0, 0⟩]
private def mask_g7_1_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g7_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (551592, 92381320, 33258704, 18323302688)
  | 2 => (470205, 76801440, 26250468, 14933820450)
  | 11 => (395199, 60910010, 20780809, 11178859510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_15 : checkProfileCanon false 15 7 1 ivs_g7_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_15) (mask := mask_g7_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_2.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_15_2.symm | inr hi => subst hi; exact hst_g7_1_15_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_16_0 : statsWU 289 93 46 = (549336, 91727080, 33119208, 18133573088) := groupStats_289_93_46
private theorem hst_g7_1_16_2 : statsWU 284 86 42 = (468270, 76249965, 26139872, 14776650075) := groupStats_284_86_42
private theorem hst_g7_1_16_11 : statsWU 268 81 42 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_42
private def ivs_g7_1_16 : List AQInterval := [⟨11, 260, 4, 2086729, 2430961, 38056621283, 37501716121, 0⟩, ⟨11, 263, 4, 2430962, 2684561, 0, 0, 0⟩, ⟨2, 281, 4, 2684562, 3053869, 0, 0, 0⟩, ⟨0, 295, 4, 3053870, 3535044, 0, 0, 0⟩, ⟨11, 269, 3, 3535045, 4215116, 15113022573, 14721983925, 0⟩, ⟨11, 270, 3, 4215117, 4299653, 0, 0, 0⟩, ⟨11, 249, 2, 4299654, 6000000, 0, 0, 0⟩]
private def mask_g7_1_16 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g7_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (549336, 91727080, 33119208, 18133573088)
  | 2 => (468270, 76249965, 26139872, 14776650075)
  | 11 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_16 : checkProfileCanon false 16 7 1 ivs_g7_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_16) (mask := mask_g7_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_2.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_16_2.symm | inr hi => subst hi; exact hst_g7_1_16_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_17_0 : statsWU 288 93 46 = (547080, 91075096, 32979712, 17945149712) := groupStats_288_93_46
private theorem hst_g7_1_17_11 : statsWU 267 81 42 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_42
private def ivs_g7_1_17 : List AQInterval := [⟨11, 265, 4, 2217800, 2730738, 0, 0, 0⟩, ⟨11, 266, 4, 2730739, 2757495, 0, 0, 0⟩, ⟨0, 288, 4, 2757496, 3166004, 85642972583, 84906862726, 0⟩, ⟨0, 287, 4, 3166005, 3200456, 0, 0, 0⟩, ⟨11, 261, 3, 3200457, 3689237, 39239034636, 38847995988, 0⟩, ⟨11, 262, 3, 3689238, 3779477, 22101046731, 21718211691, 0⟩, ⟨11, 275, 3, 3779478, 4523592, 6631004556, 6234496836, 0⟩, ⟨11, 250, 2, 4523593, 6000000, 0, 0, 0⟩]
private def mask_g7_1_17 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (547080, 91075096, 32979712, 17945149712)
  | 11 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_17 : checkProfileCanon false 17 7 1 ivs_g7_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_17) (mask := mask_g7_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_17_0.symm | inr hi => subst hi; exact hst_g7_1_17_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_18_0 : statsWU 287 93 46 = (544824, 90425368, 32840216, 17758028048) := groupStats_287_93_46
private theorem hst_g7_1_18_11 : statsWU 266 81 42 = (390033, 59525522, 20502706, 10807813282) := groupStats_266_81_42
private def ivs_g7_1_18 : List AQInterval := [⟨11, 268, 4, 2348871, 2762397, 0, 0, 0⟩, ⟨0, 288, 4, 2762398, 3153603, 84823772583, 84087764358, 0⟩, ⟨0, 288, 4, 3153604, 3233816, 0, 0, 0⟩, ⟨11, 262, 3, 3233817, 3674905, 59905010550, 59500307559, 0⟩, ⟨11, 262, 3, 3674906, 3762871, 22101046731, 21718211691, 0⟩, ⟨11, 273, 3, 3762872, 4432699, 0, 0, 0⟩, ⟨11, 252, 2, 4432700, 6000000, 0, 0, 0⟩]
private def mask_g7_1_18 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (544824, 90425368, 32840216, 17758028048)
  | 11 => (390033, 59525522, 20502706, 10807813282)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_18 : checkProfileCanon false 18 7 1 ivs_g7_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_18) (mask := mask_g7_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_18_0.symm | inr hi => subst hi; exact hst_g7_1_18_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_19_0 : statsWU 286 93 46 = (542568, 89777896, 32700720, 17572203584) := groupStats_286_93_46
private theorem hst_g7_1_19_1 : statsWU 191 64 30 = (173600, 19257665, 7168130, 2522350495) := groupStats_191_64_30
private theorem hst_g7_1_19_2 : statsWU 281 86 42 = (462465, 74607150, 25808084, 14311729560) := groupStats_281_86_42
private theorem hst_g7_1_19_11 : statsWU 265 81 42 = (388311, 59067470, 20410005, 10685971450) := groupStats_265_81_42
private def ivs_g7_1_19 : List AQInterval := [⟨2, 280, 4, 2479942, 2785201, 93012786238, 92360583125, 0⟩, ⟨2, 281, 4, 2785202, 3013082, 0, 0, 0⟩, ⟨0, 293, 4, 3013083, 3431119, 0, 0, 0⟩, ⟨11, 266, 3, 3431120, 3979706, 28887022573, 28493249786, 0⟩, ⟨11, 267, 3, 3979707, 4087450, 0, 0, 0⟩, ⟨1, 201, 2, 4087451, 4863155, 18578893327, 18454839164, 0⟩, ⟨1, 201, 2, 4863156, 4936409, 0, 0, 0⟩, ⟨1, 169, 1, 4936410, 6000000, 0, 0, 0⟩]
private def mask_g7_1_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 2) || ((i == 11))))
private def pSt_g7_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (542568, 89777896, 32700720, 17572203584)
  | 1 => (173600, 19257665, 7168130, 2522350495)
  | 2 => (462465, 74607150, 25808084, 14311729560)
  | 11 => (388311, 59067470, 20410005, 10685971450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_19 : checkProfileCanon false 19 7 1 ivs_g7_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_19) (mask := mask_g7_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_2.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_19_2.symm | inr hi => subst hi; exact hst_g7_1_19_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_20_0 : statsWU 285 93 46 = (540312, 89132680, 32561224, 17387671808) := groupStats_285_93_46
private theorem hst_g7_1_20_1 : statsWU 190 64 30 = (172515, 19050430, 7122095, 2482768610) := groupStats_190_64_30
private theorem hst_g7_1_20_2 : statsWU 280 86 42 = (460530, 74063415, 25697488, 14158940025) := groupStats_280_86_42
private theorem hst_g7_1_20_11 : statsWU 264 81 42 = (386589, 58611140, 20317304, 10565044000) := groupStats_264_81_42
private def ivs_g7_1_20 : List AQInterval := [⟨2, 284, 4, 2611013, 2975185, 62052786238, 61404424100, 0⟩, ⟨2, 285, 4, 2975186, 3148276, 0, 0, 0⟩, ⟨0, 298, 4, 3148277, 3593534, 0, 0, 0⟩, ⟨11, 270, 3, 3593535, 4213979, 16847016556, 16453244960, 0⟩, ⟨11, 270, 3, 4213980, 4250880, 0, 0, 0⟩, ⟨1, 203, 2, 4250881, 5080492, 0, 0, 0⟩, ⟨1, 169, 1, 5080493, 6000000, 0, 0, 0⟩]
private def mask_g7_1_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 2) || ((i == 11))))
private def pSt_g7_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (540312, 89132680, 32561224, 17387671808)
  | 1 => (172515, 19050430, 7122095, 2482768610)
  | 2 => (460530, 74063415, 25697488, 14158940025)
  | 11 => (386589, 58611140, 20317304, 10565044000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_20 : checkProfileCanon false 20 7 1 ivs_g7_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_20) (mask := mask_g7_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_2.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_20_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_20_2.symm | inr hi => subst hi; exact hst_g7_1_20_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_21_0 : statsWU 284 93 46 = (538056, 88489720, 32421728, 17204428208) := groupStats_284_93_46
private theorem hst_g7_1_21_1 : statsWU 189 64 30 = (171430, 18844280, 7076060, 2443600110) := groupStats_189_64_30
private theorem hst_g7_1_21_11 : statsWU 263 81 42 = (384867, 58156532, 20224603, 10445027488) := groupStats_263_81_42
private def ivs_g7_1_21 : List AQInterval := [⟨0, 292, 4, 2742084, 3218518, 92910132716, 92157294073, 0⟩, ⟨0, 292, 4, 3218519, 3368460, 0, 0, 0⟩, ⟨0, 302, 4, 3368461, 3699968, 0, 0, 0⟩, ⟨11, 271, 3, 3699969, 4293655, 0, 0, 0⟩, ⟨1, 205, 2, 4293656, 5154132, 12652488239, 12527149384, 0⟩, ⟨1, 205, 2, 5154133, 5216528, 0, 0, 0⟩, ⟨1, 171, 1, 5216529, 6000000, 0, 0, 0⟩]
private def mask_g7_1_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (538056, 88489720, 32421728, 17204428208)
  | 1 => (171430, 18844280, 7076060, 2443600110)
  | 11 => (384867, 58156532, 20224603, 10445027488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_21 : checkProfileCanon false 21 7 1 ivs_g7_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_21) (mask := mask_g7_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_1.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_21_1.symm | inr hi => subst hi; exact hst_g7_1_21_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_22_0 : statsWU 283 93 46 = (535800, 87849016, 32282232, 17022468272) := groupStats_283_93_46
private theorem hst_g7_1_22_11 : statsWU 262 81 42 = (383145, 57703646, 20131902, 10325918470) := groupStats_262_81_42
private def ivs_g7_1_22 : List AQInterval := [⟨0, 296, 4, 2873155, 3400160, 56814132716, 56065772233, 0⟩, ⟨0, 296, 4, 3400161, 3500164, 0, 0, 0⟩, ⟨11, 268, 3, 3500165, 3957912, 51096992608, 50686915031, 0⟩, ⟨11, 266, 3, 3957913, 3973079, 0, 0, 0⟩, ⟨0, 291, 3, 3973080, 4631326, 107537871120, 106996964178, 0⟩, ⟨0, 291, 3, 4631327, 4715753, 0, 0, 0⟩, ⟨0, 306, 3, 4715754, 5543974, 0, 0, 0⟩, ⟨0, 317, 3, 5543975, 6000000, 0, 0, 0⟩]
private def mask_g7_1_22 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (535800, 87849016, 32282232, 17022468272)
  | 11 => (383145, 57703646, 20131902, 10325918470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_22 : checkProfileCanon false 22 7 1 ivs_g7_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_22) (mask := mask_g7_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_22_0.symm | inr hi => subst hi; exact hst_g7_1_22_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_23_0 : statsWU 282 93 46 = (533544, 87210568, 32142736, 16841787488) := groupStats_282_93_46
private theorem hst_g7_1_23_1 : statsWU 187 64 30 = (169260, 18435235, 6983990, 2366494585) := groupStats_187_64_30
private theorem hst_g7_1_23_11 : statsWU 261 81 42 = (381423, 57252482, 20039201, 10207713502) := groupStats_261_81_42
private def ivs_g7_1_23 : List AQInterval := [⟨0, 298, 4, 3004226, 3549934, 0, 0, 0⟩, ⟨0, 300, 4, 3549935, 3608918, 0, 0, 0⟩, ⟨11, 269, 3, 3608919, 4121881, 15071022573, 14679992262, 0⟩, ⟨11, 269, 3, 4121882, 4148499, 0, 0, 0⟩, ⟨1, 202, 2, 4148500, 4886615, 20662090778, 20536766215, 0⟩, ⟨1, 202, 2, 4886616, 4976748, 0, 0, 0⟩, ⟨11, 263, 2, 4976749, 6000000, 90431350389, 90155504070, 0⟩]
private def mask_g7_1_23 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (533544, 87210568, 32142736, 16841787488)
  | 1 => (169260, 18435235, 6983990, 2366494585)
  | 11 => (381423, 57252482, 20039201, 10207713502)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_23 : checkProfileCanon false 23 7 1 ivs_g7_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_23) (mask := mask_g7_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_1.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_23_1.symm | inr hi => subst hi; exact hst_g7_1_23_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_24_0 : statsWU 281 93 46 = (531288, 86574376, 32003240, 16662381344) := groupStats_281_93_46
private theorem hst_g7_1_24_1 : statsWU 186 64 30 = (168175, 18232340, 6937955, 2328553220) := groupStats_186_64_30
private theorem hst_g7_1_24_11 : statsWU 260 81 42 = (379701, 56803040, 19946500, 10090409140) := groupStats_260_81_42
private def ivs_g7_1_24 : List AQInterval := [⟨0, 303, 4, 3135297, 3653215, 0, 0, 0⟩, ⟨11, 271, 3, 3653216, 4131507, 37158992608, 36751681724, 0⟩, ⟨11, 271, 3, 4131508, 4250543, 0, 0, 0⟩, ⟨1, 203, 2, 4250544, 5043729, 0, 0, 0⟩, ⟨11, 263, 2, 5043730, 6000000, 90431350389, 90155504070, 0⟩]
private def mask_g7_1_24 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (531288, 86574376, 32003240, 16662381344)
  | 1 => (168175, 18232340, 6937955, 2328553220)
  | 11 => (379701, 56803040, 19946500, 10090409140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_24 : checkProfileCanon false 24 7 1 ivs_g7_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_24) (mask := mask_g7_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_1.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_24_1.symm | inr hi => subst hi; exact hst_g7_1_24_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_25_0 : statsWU 280 93 46 = (529032, 85940440, 31863744, 16484245328) := groupStats_280_93_46
private theorem hst_g7_1_25_1 : statsWU 185 64 30 = (167090, 18030530, 6891920, 2291016560) := groupStats_185_64_30
private theorem hst_g7_1_25_11 : statsWU 259 81 42 = (377979, 56355320, 19853799, 9974001940) := groupStats_259_81_42
private def ivs_g7_1_25 : List AQInterval := [⟨0, 303, 4, 3266368, 3600916, 0, 0, 0⟩, ⟨11, 269, 3, 3600917, 4028985, 33665004556, 33263130587, 0⟩, ⟨11, 270, 3, 4028986, 4175631, 0, 0, 0⟩, ⟨1, 202, 2, 4175632, 4866882, 20457290778, 20331991623, 0⟩, ⟨0, 311, 3, 4866883, 5738203, 0, 0, 0⟩, ⟨0, 318, 3, 5738204, 6000000, 0, 0, 0⟩]
private def mask_g7_1_25 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529032, 85940440, 31863744, 16484245328)
  | 1 => (167090, 18030530, 6891920, 2291016560)
  | 11 => (377979, 56355320, 19853799, 9974001940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_25 : checkProfileCanon false 25 7 1 ivs_g7_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_25) (mask := mask_g7_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_1.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_25_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_25_1.symm | inr hi => subst hi; exact hst_g7_1_25_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_26_0 : statsWU 279 93 46 = (526776, 85308760, 31724248, 16307374928) := groupStats_279_93_46
private theorem hst_g7_1_26_11 : statsWU 258 81 42 = (376257, 55909322, 19761098, 9858488458) := groupStats_258_81_42
private def ivs_g7_1_26 : List AQInterval := [⟨0, 302, 4, 3397439, 3539880, 0, 0, 0⟩, ⟨11, 267, 3, 3539881, 3828980, 48674998575, 48267770664, 0⟩, ⟨11, 268, 3, 3828981, 4027880, 0, 0, 0⟩, ⟨0, 290, 3, 4027881, 4573130, 61377901772, 60854890399, 0⟩, ⟨0, 291, 3, 4573131, 4661508, 0, 0, 0⟩, ⟨0, 304, 3, 4661509, 5414249, 0, 0, 0⟩, ⟨0, 318, 3, 5414250, 5996832, 0, 0, 0⟩, ⟨0, 319, 3, 5996833, 6000000, 0, 0, 0⟩]
private def mask_g7_1_26 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (526776, 85308760, 31724248, 16307374928)
  | 11 => (376257, 55909322, 19761098, 9858488458)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_26 : checkProfileCanon false 26 7 1 ivs_g7_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_26) (mask := mask_g7_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_26_0.symm | inr hi => subst hi; exact hst_g7_1_26_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_27_0 : statsWU 278 93 46 = (524520, 84679336, 31584752, 16131765632) := groupStats_278_93_46
private theorem hst_g7_1_27_1 : statsWU 183 64 30 = (164920, 17630165, 6799850, 2217148675) := groupStats_183_64_30
private theorem hst_g7_1_27_11 : statsWU 257 81 42 = (374535, 55465046, 19668397, 9743865250) := groupStats_257_81_42
private def ivs_g7_1_27 : List AQInterval := [⟨11, 265, 3, 3528510, 3684608, 45299010550, 44897206850, 0⟩, ⟨11, 267, 3, 3684609, 3884909, 30113016556, 29716611659, 0⟩, ⟨11, 267, 3, 3884910, 3927148, 11563034636, 11177489674, 0⟩, ⟨11, 274, 3, 3927149, 4358907, 0, 0, 0⟩, ⟨1, 204, 2, 4358908, 5088834, 0, 0, 0⟩, ⟨1, 205, 2, 5088835, 5162091, 0, 0, 0⟩, ⟨0, 316, 3, 5162092, 5916975, 0, 0, 0⟩, ⟨0, 319, 3, 5916976, 6000000, 0, 0, 0⟩]
private def mask_g7_1_27 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (524520, 84679336, 31584752, 16131765632)
  | 1 => (164920, 17630165, 6799850, 2217148675)
  | 11 => (374535, 55465046, 19668397, 9743865250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_27 : checkProfileCanon false 27 7 1 ivs_g7_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_27) (mask := mask_g7_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_1.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_27_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_27_1.symm | inr hi => subst hi; exact hst_g7_1_27_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_28_0 : statsWU 277 93 46 = (522264, 84052168, 31445256, 15957412928) := groupStats_277_93_46
private theorem hst_g7_1_28_11 : statsWU 256 81 42 = (372813, 55022492, 19575696, 9630128872) := groupStats_256_81_42
private def ivs_g7_1_28 : List AQInterval := [⟨11, 271, 3, 3659581, 4048882, 36178992608, 35771876254, 0⟩, ⟨11, 272, 3, 4048883, 4237736, 0, 0, 0⟩, ⟨0, 294, 3, 4237737, 4818605, 36475494087, 35952521223, 0⟩, ⟨0, 294, 3, 4818606, 4841494, 0, 0, 0⟩, ⟨0, 310, 3, 4841495, 5630101, 21355418172, 20804182878, 0⟩, ⟨0, 319, 3, 5630102, 6000000, 0, 0, 0⟩]
private def mask_g7_1_28 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (522264, 84052168, 31445256, 15957412928)
  | 11 => (372813, 55022492, 19575696, 9630128872)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_28 : checkProfileCanon false 28 7 1 ivs_g7_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_28) (mask := mask_g7_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_28_0.symm | inr hi => subst hi; exact hst_g7_1_28_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_29_0 : statsWU 276 93 46 = (520008, 83427256, 31305760, 15784312304) := groupStats_276_93_46
private theorem hst_g7_1_29_1 : statsWU 181 64 30 = (162750, 17234140, 6707780, 2144873570) := groupStats_181_64_30
private theorem hst_g7_1_29_11 : statsWU 255 81 42 = (371091, 54581660, 19482995, 9517275880) := groupStats_255_81_42
private def ivs_g7_1_29 : List AQInterval := [⟨11, 275, 3, 3790652, 4268712, 23932986656, 23525938189, 0⟩, ⟨11, 275, 3, 4268713, 4371306, 0, 0, 0⟩, ⟨1, 204, 2, 4371307, 5067642, 0, 0, 0⟩, ⟨0, 314, 3, 5067643, 5821807, 0, 0, 0⟩, ⟨0, 320, 3, 5821808, 6000000, 0, 0, 0⟩]
private def mask_g7_1_29 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (520008, 83427256, 31305760, 15784312304)
  | 1 => (162750, 17234140, 6707780, 2144873570)
  | 11 => (371091, 54581660, 19482995, 9517275880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_29 : checkProfileCanon false 29 7 1 ivs_g7_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_29) (mask := mask_g7_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_1.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_29_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_29_1.symm | inr hi => subst hi; exact hst_g7_1_29_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_30_0 : statsWU 275 93 46 = (517752, 82804600, 31166264, 15612459248) := groupStats_275_93_46
private theorem hst_g7_1_30_11 : statsWU 254 81 42 = (369369, 54142550, 19390294, 9405302830) := groupStats_254_81_42
private def ivs_g7_1_30 : List AQInterval := [⟨11, 276, 3, 3921723, 4397653, 0, 0, 0⟩, ⟨0, 299, 3, 4397654, 5100002, 15525078760, 14998620236, 0⟩, ⟨0, 314, 3, 5100003, 5810378, 0, 0, 0⟩, ⟨0, 320, 3, 5810379, 6000000, 0, 0, 0⟩]
private def mask_g7_1_30 (i : Nat) : Bool := (i == 0) || (((i == 11)))
private def pSt_g7_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (517752, 82804600, 31166264, 15612459248)
  | 11 => (369369, 54142550, 19390294, 9405302830)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_30 : checkProfileCanon false 30 7 1 ivs_g7_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_30) (mask := mask_g7_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_30_0.symm | inr hi => subst hi; exact hst_g7_1_30_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_31_0 : statsWU 274 93 46 = (515496, 82184200, 31026768, 15441849248) := groupStats_274_93_46
private def ivs_g7_1_31 : List AQInterval := [⟨0, 293, 3, 4052794, 4529575, 150638633195, 150077322835, 0⟩, ⟨0, 293, 3, 4529576, 4729340, 0, 0, 0⟩, ⟨0, 305, 3, 4729341, 5414702, 0, 0, 0⟩, ⟨0, 320, 3, 5414703, 5994311, 0, 0, 0⟩, ⟨0, 321, 3, 5994312, 6000000, 0, 0, 0⟩]
private def mask_g7_1_31 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (515496, 82184200, 31026768, 15441849248)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_31 : checkProfileCanon false 31 7 1 ivs_g7_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_31) (mask := mask_g7_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_31_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_32_0 : statsWU 273 93 46 = (513240, 81566056, 30887272, 15272477792) := groupStats_273_93_46
private def ivs_g7_1_32 : List AQInterval := [⟨0, 298, 3, 4183865, 4814725, 128878618172, 128314043281, 0⟩, ⟨0, 297, 3, 4814726, 4976187, 0, 0, 0⟩, ⟨0, 311, 3, 4976188, 5666638, 0, 0, 0⟩, ⟨0, 321, 3, 5666639, 6000000, 0, 0, 0⟩]
private def mask_g7_1_32 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (513240, 81566056, 30887272, 15272477792)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_32 : checkProfileCanon false 32 7 1 ivs_g7_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_32) (mask := mask_g7_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_32_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_33_0 : statsWU 272 93 46 = (510984, 80950168, 30747776, 15104340368) := groupStats_272_93_46
private def ivs_g7_1_33 : List AQInterval := [⟨0, 300, 3, 4314936, 5054835, 57713848306, 57170065496, 0⟩, ⟨0, 301, 3, 5054836, 5187108, 0, 0, 0⟩, ⟨0, 316, 3, 5187109, 5846066, 0, 0, 0⟩, ⟨0, 322, 3, 5846067, 6000000, 0, 0, 0⟩]
private def mask_g7_1_33 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (510984, 80950168, 30747776, 15104340368)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_33 : checkProfileCanon false 33 7 1 ivs_g7_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_33) (mask := mask_g7_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_33_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_34_0 : statsWU 271 93 46 = (508728, 80336536, 30608280, 14937432464) := groupStats_271_93_46
private def ivs_g7_1_34 : List AQInterval := [⟨0, 303, 3, 4446007, 5238437, 28837048306, 28296848024, 0⟩, ⟨0, 305, 3, 5238438, 5380335, 0, 0, 0⟩, ⟨0, 319, 3, 5380336, 5916844, 0, 0, 0⟩, ⟨0, 280, 2, 5916845, 6000000, 179304752509, 178946053481, 0⟩]
private def mask_g7_1_34 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (508728, 80336536, 30608280, 14937432464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_34 : checkProfileCanon false 34 7 1 ivs_g7_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_34) (mask := mask_g7_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_34_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_35_0 : statsWU 270 93 46 = (506472, 79725160, 30468784, 14771749568) := groupStats_270_93_46
private def ivs_g7_1_35 : List AQInterval := [⟨0, 306, 3, 4577078, 5416136, 0, 0, 0⟩, ⟨0, 308, 3, 5416137, 5504429, 0, 0, 0⟩, ⟨0, 320, 3, 5504430, 5918653, 0, 0, 0⟩, ⟨0, 281, 2, 5918654, 6000000, 184427947358, 184066567786, 0⟩]
private def mask_g7_1_35 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (506472, 79725160, 30468784, 14771749568)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_35 : checkProfileCanon false 35 7 1 ivs_g7_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_35) (mask := mask_g7_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_35_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_36_0 : statsWU 269 93 46 = (504216, 79116040, 30329288, 14607287168) := groupStats_269_93_46
private def ivs_g7_1_36 : List AQInterval := [⟨0, 311, 3, 4708149, 5579424, 16881810696, 16328162436, 0⟩, ⟨0, 311, 3, 5579425, 5615040, 0, 0, 0⟩, ⟨0, 321, 3, 5615041, 5904617, 0, 0, 0⟩, ⟨0, 281, 2, 5904618, 6000000, 216184737078, 215815336518, 0⟩]
private def mask_g7_1_36 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (504216, 79116040, 30329288, 14607287168)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_36 : checkProfileCanon false 36 7 1 ivs_g7_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_36) (mask := mask_g7_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_36_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_37_0 : statsWU 268 93 46 = (501960, 78509176, 30189792, 14444040752) := groupStats_268_93_46
private def ivs_g7_1_37 : List AQInterval := [⟨0, 314, 3, 4839220, 5710305, 0, 0, 0⟩, ⟨0, 315, 3, 5710306, 5744024, 0, 0, 0⟩, ⟨0, 318, 3, 5744025, 5832287, 0, 0, 0⟩, ⟨0, 283, 2, 5832288, 6000000, 226178326831, 225803618381, 0⟩]
private def mask_g7_1_37 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501960, 78509176, 30189792, 14444040752)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_37 : checkProfileCanon false 37 7 1 ivs_g7_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_37) (mask := mask_g7_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_37_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_38_0 : statsWU 267 93 46 = (499704, 77904568, 30050296, 14282005808) := groupStats_267_93_46
private def ivs_g7_1_38 : List AQInterval := [⟨0, 318, 3, 4970291, 5805844, 0, 0, 0⟩, ⟨0, 282, 2, 5805845, 6000000, 220901531950, 220529510396, 0⟩]
private def mask_g7_1_38 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499704, 77904568, 30050296, 14282005808)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_38 : checkProfileCanon false 38 7 1 ivs_g7_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_38) (mask := mask_g7_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_38_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_39_0 : statsWU 266 93 46 = (497448, 77302216, 29910800, 14121177824) := groupStats_266_93_46
private theorem hst_g7_1_39_7 : statsWU 184 76 37 = (223440, 24609180, 10895607, 3140895700) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 76 37 = (57760, 3070780, 2530838, 176880500)) (by decide +kernel : tailPlate 76 37 = (1520, 76741)) (by decide +kernel)
private def ivs_g7_1_39 : List AQInterval := [⟨0, 319, 3, 5101362, 5784321, 532973711, 0, 0⟩, ⟨7, 220, 2, 5784322, 6000000, 0, 0, 0⟩]
private def mask_g7_1_39 (i : Nat) : Bool := (i == 0) || (((i == 7)))
private def pSt_g7_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497448, 77302216, 29910800, 14121177824)
  | 7 => (223440, 24609180, 10895607, 3140895700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_39 : checkProfileCanon false 39 7 1 ivs_g7_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_39) (mask := mask_g7_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => subst hi; exact hpT_g7_1_7.symm)
    (by intro i hi; unfold mask_g7_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_39_0.symm | inr hi => subst hi; exact hst_g7_1_39_7.symm)
    (by decide +kernel)

private theorem hst_g7_1_40_0 : statsWU 265 93 46 = (495192, 76702120, 29771304, 13961552288) := groupStats_265_93_46
private theorem hst_g7_1_40_11 : statsWU 244 81 42 = (352149, 49846160, 18463284, 8333211460) := groupStats_244_81_42
private def ivs_g7_1_40 : List AQInterval := [⟨0, 318, 3, 5232433, 5728468, 0, 0, 0⟩, ⟨11, 266, 2, 5728469, 6000000, 37735370545, 37477986314, 0⟩]
private def mask_g7_1_40 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495192, 76702120, 29771304, 13961552288)
  | 11 => (352149, 49846160, 18463284, 8333211460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_40 : checkProfileCanon false 40 7 1 ivs_g7_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_40) (mask := mask_g7_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_40_0.symm | inr hi => subst hi; exact hst_g7_1_40_11.symm)
    (by decide +kernel)

private theorem hst_g7_1_41_0 : statsWU 264 93 46 = (492936, 76104280, 29631808, 13803124688) := groupStats_264_93_46
private theorem hst_g7_1_41_11 : statsWU 243 81 42 = (350427, 49425992, 18370583, 8230690468) := groupStats_243_81_42
private def ivs_g7_1_41 : List AQInterval := [⟨0, 317, 3, 5363504, 5668852, 0, 0, 0⟩, ⟨11, 268, 2, 5668853, 6000000, 71341346374, 71067695465, 0⟩]
private def mask_g7_1_41 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (492936, 76104280, 29631808, 13803124688)
  | 11 => (350427, 49425992, 18370583, 8230690468)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_41 : checkProfileCanon false 41 7 1 ivs_g7_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_41) (mask := mask_g7_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => subst hi; exact hpT_g7_1_11.symm)
    (by intro i hi; unfold mask_g7_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_41_0.symm | inr hi => subst hi; exact hst_g7_1_41_11.symm)
    (by decide +kernel)

theorem groupLo_7_1_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 7 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g7_1_6, hpr_g7_1_6⟩
  | 7 => exact ⟨ivs_g7_1_7, hpr_g7_1_7⟩
  | 8 => exact ⟨ivs_g7_1_8, hpr_g7_1_8⟩
  | 9 => exact ⟨ivs_g7_1_9, hpr_g7_1_9⟩
  | 10 => exact ⟨ivs_g7_1_10, hpr_g7_1_10⟩
  | 11 => exact ⟨ivs_g7_1_11, hpr_g7_1_11⟩
  | 12 => exact ⟨ivs_g7_1_12, hpr_g7_1_12⟩
  | 13 => exact ⟨ivs_g7_1_13, hpr_g7_1_13⟩
  | 14 => exact ⟨ivs_g7_1_14, hpr_g7_1_14⟩
  | 15 => exact ⟨ivs_g7_1_15, hpr_g7_1_15⟩
  | 16 => exact ⟨ivs_g7_1_16, hpr_g7_1_16⟩
  | 17 => exact ⟨ivs_g7_1_17, hpr_g7_1_17⟩
  | 18 => exact ⟨ivs_g7_1_18, hpr_g7_1_18⟩
  | 19 => exact ⟨ivs_g7_1_19, hpr_g7_1_19⟩
  | 20 => exact ⟨ivs_g7_1_20, hpr_g7_1_20⟩
  | 21 => exact ⟨ivs_g7_1_21, hpr_g7_1_21⟩
  | 22 => exact ⟨ivs_g7_1_22, hpr_g7_1_22⟩
  | 23 => exact ⟨ivs_g7_1_23, hpr_g7_1_23⟩
  | 24 => exact ⟨ivs_g7_1_24, hpr_g7_1_24⟩
  | 25 => exact ⟨ivs_g7_1_25, hpr_g7_1_25⟩
  | 26 => exact ⟨ivs_g7_1_26, hpr_g7_1_26⟩
  | 27 => exact ⟨ivs_g7_1_27, hpr_g7_1_27⟩
  | 28 => exact ⟨ivs_g7_1_28, hpr_g7_1_28⟩
  | 29 => exact ⟨ivs_g7_1_29, hpr_g7_1_29⟩
  | 30 => exact ⟨ivs_g7_1_30, hpr_g7_1_30⟩
  | 31 => exact ⟨ivs_g7_1_31, hpr_g7_1_31⟩
  | 32 => exact ⟨ivs_g7_1_32, hpr_g7_1_32⟩
  | 33 => exact ⟨ivs_g7_1_33, hpr_g7_1_33⟩
  | 34 => exact ⟨ivs_g7_1_34, hpr_g7_1_34⟩
  | 35 => exact ⟨ivs_g7_1_35, hpr_g7_1_35⟩
  | 36 => exact ⟨ivs_g7_1_36, hpr_g7_1_36⟩
  | 37 => exact ⟨ivs_g7_1_37, hpr_g7_1_37⟩
  | 38 => exact ⟨ivs_g7_1_38, hpr_g7_1_38⟩
  | 39 => exact ⟨ivs_g7_1_39, hpr_g7_1_39⟩
  | 40 => exact ⟨ivs_g7_1_40, hpr_g7_1_40⟩
  | 41 => exact ⟨ivs_g7_1_41, hpr_g7_1_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
