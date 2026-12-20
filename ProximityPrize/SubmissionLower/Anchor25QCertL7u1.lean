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
private def pTbl_g7_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g7_1_0, pT_g7_1_0)
  | 1 => (pB_g7_1_1, pT_g7_1_1)
  | 2 => (pB_g7_1_2, pT_g7_1_2)
  | 11 => (pB_g7_1_11, pT_g7_1_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g7_1_6_2 : statsWU 294 86 42 = (487620, 81851790, 27245832, 16398538050) := groupStats_294_86_42
private theorem hst_g7_1_6_11 : statsWU 278 81 42 = (410697, 65156462, 21615118, 12342490678) := groupStats_278_81_42
private def ivs_g7_1_6 : List AQInterval := [⟨11, 242, 5, 776019, 1374443, 32126274687, 30956138423, 0⟩, ⟨2, 262, 5, 1374444, 1763746, 28185488219, 27025569371, 0⟩, ⟨11, 250, 4, 1763747, 2224594, 46313556741, 45099485680, 0⟩, ⟨11, 217, 1, 2224595, 6000000, 365262805512, 364971176214, 0⟩]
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
private def ivs_g7_1_7 : List AQInterval := [⟨11, 246, 5, 907090, 1516913, 11509167526, 10528144467, 0⟩, ⟨2, 266, 5, 1516914, 1898733, 0, 0, 0⟩, ⟨11, 253, 4, 1898734, 2379715, 21630126884, 20667285488, 0⟩, ⟨11, 219, 1, 2379716, 6000000, 389640949551, 389343245492, 0⟩]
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
private def ivs_g7_1_8 : List AQInterval := [⟨11, 251, 5, 1038161, 1631345, 1717494359, 757439514, 0⟩, ⟨2, 270, 5, 1631346, 2006871, 0, 0, 0⟩, ⟨11, 256, 4, 2006872, 2492918, 19432227018, 18316578876, 0⟩, ⟨11, 234, 2, 2492919, 3707868, 245483805010, 245034161875, 0⟩, ⟨11, 291, 3, 3707869, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_9 : List AQInterval := [⟨2, 263, 5, 1169232, 1704155, 79815135977, 78008362075, 0⟩, ⟨2, 272, 5, 1704156, 2047114, 0, 0, 0⟩, ⟨11, 257, 4, 2047115, 2514941, 21823799227, 20572173750, 0⟩, ⟨11, 251, 3, 2514942, 3116158, 115481014327, 114665434653, 0⟩, ⟨11, 239, 2, 3116159, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_10 : List AQInterval := [⟨2, 268, 5, 1300303, 1866525, 48138032266, 46504672420, 0⟩, ⟨11, 251, 4, 1866526, 2253399, 26014941625, 25080296262, 0⟩, ⟨11, 262, 4, 2253400, 2733644, 0, 0, 0⟩, ⟨11, 255, 3, 2733645, 3425048, 79989968112, 79384678660, 0⟩, ⟨11, 240, 2, 3425049, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_11 : List AQInterval := [⟨2, 272, 5, 1431374, 1999009, 14485742083, 12980481873, 0⟩, ⟨11, 255, 4, 1999010, 2415588, 20752131642, 19656660170, 0⟩, ⟨2, 276, 4, 2415589, 2889718, 25847268461, 24736096101, 0⟩, ⟨11, 258, 3, 2889719, 3590206, 68901461044, 68298958002, 0⟩, ⟨11, 242, 2, 3590207, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_12 : List AQInterval := [⟨2, 276, 5, 1562445, 2075398, 0, 0, 0⟩, ⟨11, 257, 4, 2075399, 2500205, 12394554148, 11604051775, 0⟩, ⟨2, 278, 4, 2500206, 2978175, 8076159220, 7161826431, 0⟩, ⟨11, 259, 3, 2978176, 3625953, 61653072214, 60915201118, 0⟩, ⟨11, 243, 2, 3625954, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_13 : List AQInterval := [⟨0, 280, 5, 1693516, 2163370, 30498445218, 28340245010, 0⟩, ⟨11, 259, 4, 2163371, 2580949, 2551240671, 1749973677, 0⟩, ⟨2, 280, 4, 2580950, 3051494, 1761901327, 838534746, 0⟩, ⟨11, 260, 3, 3051495, 3667465, 56252187029, 55565131104, 0⟩, ⟨11, 245, 2, 3667466, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_14 : List AQInterval := [⟨0, 285, 5, 1824587, 2303286, 0, 0, 0⟩, ⟨11, 263, 4, 2303287, 2720364, 0, 0, 0⟩, ⟨0, 287, 4, 2720365, 3207894, 45859750201, 44333758669, 0⟩, ⟨11, 263, 3, 3207895, 3857963, 39793503540, 39115479290, 0⟩, ⟨11, 246, 2, 3857964, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_15 : List AQInterval := [⟨11, 259, 4, 1955658, 2449604, 36963905089, 35934379864, 0⟩, ⟨2, 276, 4, 2449605, 2839915, 31938342313, 30797478065, 0⟩, ⟨0, 290, 4, 2839916, 3341778, 18664179521, 17567417278, 0⟩, ⟨11, 266, 3, 3341779, 4023788, 33232713468, 32361851372, 0⟩, ⟨11, 247, 2, 4023789, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_16 : List AQInterval := [⟨11, 263, 4, 2086729, 2616480, 21026153277, 19607350248, 0⟩, ⟨2, 281, 4, 2616481, 3046333, 16583962821, 15653272010, 0⟩, ⟨0, 295, 4, 3046334, 3539165, 0, 0, 0⟩, ⟨11, 270, 3, 3539166, 4272215, 14830057851, 14239610598, 0⟩, ⟨11, 249, 2, 4272216, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_17 : List AQInterval := [⟨11, 266, 4, 2217800, 2748214, 4131601617, 2938705909, 0⟩, ⟨0, 287, 4, 2748215, 3185736, 36223890440, 34587803232, 0⟩, ⟨11, 262, 3, 3185737, 3703638, 57951385248, 56907384117, 0⟩, ⟨11, 273, 3, 3703639, 4449236, 0, 0, 0⟩, ⟨11, 250, 2, 4449237, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_18 : List AQInterval := [⟨11, 268, 4, 2348871, 2777008, 0, 0, 0⟩, ⟨0, 288, 4, 2777009, 3215294, 37147562565, 35764369925, 0⟩, ⟨11, 262, 3, 3215295, 3707524, 50871591395, 49757566449, 0⟩, ⟨11, 273, 3, 3707525, 4435975, 1433158769, 845544578, 0⟩, ⟨11, 252, 2, 4435976, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_19 : List AQInterval := [⟨2, 281, 4, 2479942, 2950462, 51931667339, 50739428149, 0⟩, ⟨0, 293, 4, 2950463, 3423510, 11843259199, 10056679573, 0⟩, ⟨11, 267, 3, 3423511, 4013907, 36785913307, 35762771700, 0⟩, ⟨1, 201, 2, 4013908, 4833715, 24919556717, 24663900404, 0⟩, ⟨1, 169, 1, 4833716, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_20 : List AQInterval := [⟨2, 285, 4, 2611013, 3119491, 23952048876, 23017608799, 0⟩, ⟨0, 297, 4, 3119492, 3565544, 0, 0, 0⟩, ⟨11, 270, 3, 3565545, 4183294, 27798570677, 27023443367, 0⟩, ⟨1, 203, 2, 4183295, 5062927, 5833630012, 5652429955, 0⟩, ⟨1, 169, 1, 5062928, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_21 : List AQInterval := [⟨0, 292, 4, 2742084, 3254497, 80095999102, 78479720570, 0⟩, ⟨0, 300, 4, 3254498, 3648117, 0, 0, 0⟩, ⟨11, 271, 3, 3648118, 4273417, 10304054330, 9709428903, 0⟩, ⟨1, 205, 2, 4273418, 5167310, 11076075412, 10892631571, 0⟩, ⟨1, 171, 1, 5167311, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_22 : List AQInterval := [⟨0, 296, 4, 2873155, 3438893, 41198342440, 39742101284, 0⟩, ⟨11, 266, 3, 3438894, 3923882, 33527138295, 32462904567, 0⟩, ⟨0, 291, 3, 3923883, 4605629, 126377072327, 124864004370, 0⟩, ⟨0, 306, 3, 4605630, 5543690, 4647094831, 3835865877, 0⟩, ⟨0, 317, 3, 5543691, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_23 : List AQInterval := [⟨0, 300, 4, 3004226, 3594996, 12013132560, 10923073352, 0⟩, ⟨11, 269, 3, 3594997, 4131159, 13661814241, 13073385764, 0⟩, ⟨1, 202, 2, 4131160, 4919232, 14830305780, 14618425853, 0⟩, ⟨11, 262, 2, 4919233, 6000000, 76218648356, 75815213243, 0⟩]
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
private def ivs_g7_1_24 : List AQInterval := [⟨0, 304, 4, 3135297, 3676484, 0, 0, 0⟩, ⟨11, 271, 3, 3676485, 4219892, 14726838289, 14130086972, 0⟩, ⟨1, 203, 2, 4219893, 5028100, 5498815866, 5317855375, 0⟩, ⟨11, 262, 2, 5028101, 6000000, 64932658771, 64537341584, 0⟩]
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
private def ivs_g7_1_25 : List AQInterval := [⟨0, 303, 4, 3266368, 3622321, 0, 0, 0⟩, ⟨11, 270, 3, 3622322, 4098165, 30255655202, 29402408683, 0⟩, ⟨1, 201, 2, 4098166, 4818450, 16464259805, 16256035099, 0⟩, ⟨0, 310, 3, 4818451, 5700617, 0, 0, 0⟩, ⟨0, 318, 3, 5700618, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_26 : List AQInterval := [⟨0, 302, 4, 3397439, 3559887, 0, 0, 0⟩, ⟨11, 268, 3, 3559888, 3971619, 31299917735, 30535960971, 0⟩, ⟨0, 291, 3, 3971620, 4555403, 127138537635, 125395389465, 0⟩, ⟨0, 304, 3, 4555404, 5411522, 5862789770, 5040081168, 0⟩, ⟨0, 318, 3, 5411523, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_27 : List AQInterval := [⟨11, 267, 3, 3528510, 3821989, 46011111801, 44119601023, 0⟩, ⟨11, 274, 3, 3821990, 4334245, 10205172130, 9306241349, 0⟩, ⟨1, 205, 2, 4334246, 5122362, 8993312510, 8810271473, 0⟩, ⟨0, 315, 3, 5122363, 5886815, 0, 0, 0⟩, ⟨0, 319, 3, 5886816, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_28 : List AQInterval := [⟨11, 272, 3, 3659581, 4116148, 33664023642, 32386645573, 0⟩, ⟨0, 294, 3, 4116149, 4758827, 89137063746, 87810523007, 0⟩, ⟨0, 308, 3, 4758828, 5585999, 0, 0, 0⟩, ⟨0, 319, 3, 5586000, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_29 : List AQInterval := [⟨11, 275, 3, 3790652, 4307928, 17877961848, 17043223961, 0⟩, ⟨1, 204, 2, 4307929, 5040127, 7547542638, 7365602512, 0⟩, ⟨0, 314, 3, 5040128, 5827354, 0, 0, 0⟩, ⟨0, 319, 3, 5827355, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_30 : List AQInterval := [⟨0, 286, 3, 3921723, 4076765, 162702956144, 151938310187, 0⟩, ⟨0, 293, 3, 4076766, 4652251, 104342607297, 103113856082, 0⟩, ⟨0, 306, 3, 4652252, 5462757, 9460695100, 8374626834, 0⟩, ⟨0, 320, 3, 5462758, 6000000, 0, 0, 0⟩]
private def mask_g7_1_30 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (517752, 82804600, 31166264, 15612459248)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_30 : checkProfileCanon false 30 7 1 ivs_g7_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_30) (mask := mask_g7_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_30_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_31_0 : statsWU 274 93 46 = (515496, 82184200, 31026768, 15441849248) := groupStats_274_93_46
private def ivs_g7_1_31 : List AQInterval := [⟨0, 293, 3, 4052794, 4610441, 118764215507, 115826711606, 0⟩, ⟨0, 305, 3, 4610442, 5410750, 6213611439, 5381846696, 0⟩, ⟨0, 320, 3, 5410751, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_32 : List AQInterval := [⟨0, 297, 3, 4183865, 4876374, 83665501394, 82539475193, 0⟩, ⟨0, 311, 3, 4876375, 5646452, 13812966133, 12959866608, 0⟩, ⟨0, 321, 3, 5646453, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_33 : List AQInterval := [⟨0, 301, 3, 4314936, 5100273, 62695210763, 61291730854, 0⟩, ⟨0, 315, 3, 5100274, 5816529, 0, 0, 0⟩, ⟨0, 322, 3, 5816530, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_1_34 : List AQInterval := [⟨0, 305, 3, 4446007, 5292264, 50378007157, 49326300125, 0⟩, ⟨0, 318, 3, 5292265, 5898586, 0, 0, 0⟩, ⟨0, 280, 2, 5898587, 6000000, 158903632205, 157708169443, 0⟩]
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
private def ivs_g7_1_35 : List AQInterval := [⟨0, 308, 3, 4577078, 5462298, 24257062960, 23256144795, 0⟩, ⟨0, 320, 3, 5462299, 5928111, 0, 0, 0⟩, ⟨0, 281, 2, 5928112, 6000000, 135480690916, 134664061524, 0⟩]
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
private def ivs_g7_1_36 : List AQInterval := [⟨0, 311, 3, 4708149, 5618549, 2285651609, 1467627764, 0⟩, ⟨0, 321, 3, 5618550, 5916939, 0, 0, 0⟩, ⟨0, 281, 2, 5916940, 6000000, 147364634014, 146555240595, 0⟩]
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
private def ivs_g7_1_37 : List AQInterval := [⟨0, 315, 3, 4839220, 5738564, 5113898979, 4301381115, 0⟩, ⟨0, 283, 2, 5738565, 6000000, 223758291230, 222066942839, 0⟩]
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
private def ivs_g7_1_38 : List AQInterval := [⟨0, 318, 3, 4970291, 5816187, 0, 0, 0⟩, ⟨0, 282, 2, 5816188, 6000000, 188800110674, 187768760457, 0⟩]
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
private def ivs_g7_1_39 : List AQInterval := [⟨0, 319, 3, 5101362, 5799343, 0, 0, 0⟩, ⟨0, 283, 2, 5799344, 6000000, 217024432909, 214703759951, 0⟩]
private def mask_g7_1_39 (i : Nat) : Bool := (i == 0)
private def pSt_g7_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497448, 77302216, 29910800, 14121177824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_39 : checkProfileCanon false 39 7 1 ivs_g7_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_39) (mask := mask_g7_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_0.symm)
    (by intro i hi; unfold mask_g7_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_39_0.symm)
    (by decide +kernel)

private theorem hst_g7_1_40_0 : statsWU 265 93 46 = (495192, 76702120, 29771304, 13961552288) := groupStats_265_93_46
private theorem hst_g7_1_40_11 : statsWU 244 81 42 = (352149, 49846160, 18463284, 8333211460) := groupStats_244_81_42
private def ivs_g7_1_40 : List AQInterval := [⟨0, 319, 3, 5232433, 5745161, 0, 0, 0⟩, ⟨11, 266, 2, 5745162, 6000000, 31822325589, 31328599341, 0⟩]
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
private def ivs_g7_1_41 : List AQInterval := [⟨0, 317, 3, 5363504, 5688306, 0, 0, 0⟩, ⟨11, 266, 2, 5688307, 6000000, 46507501545, 45843928621, 0⟩]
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
