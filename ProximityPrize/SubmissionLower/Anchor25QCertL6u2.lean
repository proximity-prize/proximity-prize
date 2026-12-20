import ProximityPrize.SubmissionLower.AnchorRankGroup14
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
private abbrev pB_g6_2_10 := baseRank_52_23
private abbrev pT_g6_2_10 := tailRank_52_23
private theorem hpT_g6_2_10 : buildWUTables 52 23 = (pB_g6_2_10, pT_g6_2_10) := rank_eq_52_23
private abbrev pB_g6_2_11 := baseRank_82_41
private abbrev pT_g6_2_11 := tailRank_82_41
private theorem hpT_g6_2_11 : buildWUTables 82 41 = (pB_g6_2_11, pT_g6_2_11) := rank_eq_82_41
private def pTbl_g6_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g6_2_0, pT_g6_2_0)
  | 1 => (pB_g6_2_1, pT_g6_2_1)
  | 2 => (pB_g6_2_2, pT_g6_2_2)
  | 10 => (pB_g6_2_10, pT_g6_2_10)
  | 11 => (pB_g6_2_11, pT_g6_2_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_2_4_2 : statsWU 296 87 41 = (500409, 84617813, 28244503, 17070970063) := groupStats_296_87_41
private theorem hst_g6_2_4_11 : statsWU 280 82 41 = (423360, 67690119, 22556478, 12916960119) := groupStats_280_82_41
private def ivs_g6_2_4 : List AQInterval := [⟨2, 257, 7, 516478, 1017843, 4889140105, 3316678285, 0⟩, ⟨2, 257, 6, 1017844, 1313367, 43423405823, 41046385014, 0⟩, ⟨11, 247, 5, 1313368, 1639243, 58222471359, 56318212006, 0⟩, ⟨11, 235, 3, 1639244, 2379900, 221456436707, 220809066842, 0⟩, ⟨11, 227, 2, 2379901, 6000000, 0, 0, 0⟩]
private def mask_g6_2_4 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (500409, 84617813, 28244503, 17070970063)
  | 11 => (423360, 67690119, 22556478, 12916960119)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_4 : checkProfileCanon false 4 6 2 ivs_g6_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_4) (mask := mask_g6_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_2.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_4_2.symm | inr hi => subst hi; exact hst_g6_2_4_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_5_2 : statsWU 295 87 41 = (498435, 84033509, 28130508, 16898016079) := groupStats_295_87_41
private theorem hst_g6_2_5_11 : statsWU 279 82 41 = (421596, 67196199, 22460333, 12778662519) := groupStats_279_82_41
private def ivs_g6_2_5 : List AQInterval := [⟨11, 242, 6, 647549, 1133805, 34000867853, 32552866362, 0⟩, ⟨2, 262, 6, 1133806, 1438104, 41207391283, 39788573655, 0⟩, ⟨11, 250, 5, 1438105, 1782365, 15573935943, 14277005175, 0⟩, ⟨11, 250, 4, 1782366, 2291254, 105489304682, 104672633572, 0⟩, ⟨11, 229, 2, 2291255, 6000000, 0, 0, 0⟩]
private def mask_g6_2_5 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (498435, 84033509, 28130508, 16898016079)
  | 11 => (421596, 67196199, 22460333, 12778662519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_5 : checkProfileCanon false 5 6 2 ivs_g6_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_5) (mask := mask_g6_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_2.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_5_2.symm | inr hi => subst hi; exact hst_g6_2_5_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_6_2 : statsWU 294 87 41 = (496461, 83451179, 28016513, 16726228729) := groupStats_294_87_41
private theorem hst_g6_2_6_11 : statsWU 278 82 41 = (419832, 66704043, 22364188, 12641350995) := groupStats_278_82_41
private def ivs_g6_2_6 : List AQInterval := [⟨11, 247, 6, 778620, 1278855, 10188652866, 9012439063, 0⟩, ⟨2, 267, 6, 1278856, 1582925, 0, 0, 0⟩, ⟨11, 255, 5, 1582926, 1947964, 8831187944, 7844820891, 0⟩, ⟨11, 253, 4, 1947965, 2449641, 68762636592, 67957459565, 0⟩, ⟨11, 230, 2, 2449642, 6000000, 0, 0, 0⟩]
private def mask_g6_2_6 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (496461, 83451179, 28016513, 16726228729)
  | 11 => (419832, 66704043, 22364188, 12641350995)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_6 : checkProfileCanon false 6 6 2 ivs_g6_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_6) (mask := mask_g6_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_2.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_6_2.symm | inr hi => subst hi; exact hst_g6_2_6_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_7_2 : statsWU 293 87 41 = (494487, 82870823, 27902518, 16555604065) := groupStats_293_87_41
private theorem hst_g6_2_7_11 : statsWU 277 82 41 = (418068, 66213651, 22268043, 12505022019) := groupStats_277_82_41
private def ivs_g6_2_7 : List AQInterval := [⟨11, 252, 6, 909691, 1345111, 0, 0, 0⟩, ⟨2, 269, 6, 1345112, 1618499, 0, 0, 0⟩, ⟨11, 256, 5, 1618500, 1970014, 8068359798, 7075518908, 0⟩, ⟨2, 278, 5, 1970015, 2364728, 2488754818, 1321462030, 0⟩, ⟨2, 240, 2, 2364729, 6000000, 0, 0, 0⟩]
private def mask_g6_2_7 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (494487, 82870823, 27902518, 16555604065)
  | 11 => (418068, 66213651, 22268043, 12505022019)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_7 : checkProfileCanon false 7 6 2 ivs_g6_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_7) (mask := mask_g6_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_2.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_7_2.symm | inr hi => subst hi; exact hst_g6_2_7_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_8_2 : statsWU 292 87 41 = (492513, 82292441, 27788523, 16386138139) := groupStats_292_87_41
private theorem hst_g6_2_8_11 : statsWU 276 82 41 = (416304, 65725023, 22171898, 12369672063) := groupStats_276_82_41
private def ivs_g6_2_8 : List AQInterval := [⟨2, 267, 6, 1040762, 1507873, 47662019449, 45912377800, 0⟩, ⟨11, 252, 5, 1507874, 1816032, 18289095431, 16757351824, 0⟩, ⟨2, 273, 5, 1816033, 2160891, 52821355465, 51234115843, 0⟩, ⟨11, 258, 4, 2160892, 2606676, 64674482912, 63606560355, 0⟩, ⟨11, 233, 2, 2606677, 6000000, 0, 0, 0⟩]
private def mask_g6_2_8 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (492513, 82292441, 27788523, 16386138139)
  | 11 => (416304, 65725023, 22171898, 12369672063)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_8 : checkProfileCanon false 8 6 2 ivs_g6_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_8) (mask := mask_g6_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_2.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_8_2.symm | inr hi => subst hi; exact hst_g6_2_8_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_9_2 : statsWU 291 87 41 = (490539, 81716033, 27674528, 16217827003) := groupStats_291_87_41
private theorem hst_g6_2_9_11 : statsWU 275 82 41 = (414540, 65238159, 22075753, 12235297599) := groupStats_275_82_41
private def ivs_g6_2_9 : List AQInterval := [⟨2, 272, 6, 1171833, 1642451, 8467954993, 7089419552, 0⟩, ⟨11, 257, 5, 1642452, 1970124, 15120827133, 14120513323, 0⟩, ⟨2, 278, 5, 1970125, 2330491, 28667270633, 27496714880, 0⟩, ⟨11, 262, 4, 2330492, 2806313, 36818860748, 35771517618, 0⟩, ⟨11, 235, 2, 2806314, 6000000, 0, 0, 0⟩]
private def mask_g6_2_9 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (490539, 81716033, 27674528, 16217827003)
  | 11 => (414540, 65238159, 22075753, 12235297599)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_9 : checkProfileCanon false 9 6 2 ivs_g6_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_9) (mask := mask_g6_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_2.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_9_2.symm | inr hi => subst hi; exact hst_g6_2_9_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_10_0 : statsWU 295 94 45 = (572700, 97489525, 34880765, 19664148425) := groupStats_295_94_45
private theorem hst_g6_2_10_2 : statsWU 290 87 41 = (488565, 81141599, 27560533, 16050666709) := groupStats_290_87_41
private theorem hst_g6_2_10_11 : statsWU 274 82 41 = (412776, 64753059, 21979608, 12101895099) := groupStats_274_82_41
private def ivs_g6_2_10 : List AQInterval := [⟨2, 273, 6, 1302904, 1641829, 0, 0, 0⟩, ⟨11, 257, 5, 1641830, 1960956, 12422227989, 11422575906, 0⟩, ⟨2, 277, 5, 1960957, 2299695, 11100508531, 9936724943, 0⟩, ⟨11, 261, 4, 2299696, 2727413, 49558810979, 48351921586, 0⟩, ⟨0, 253, 2, 2727414, 4405549, 635761398911, 635101060815, 0⟩, ⟨0, 293, 3, 4405550, 6000000, 0, 0, 0⟩]
private def mask_g6_2_10 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (572700, 97489525, 34880765, 19664148425)
  | 2 => (488565, 81141599, 27560533, 16050666709)
  | 11 => (412776, 64753059, 21979608, 12101895099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_10 : checkProfileCanon false 10 6 2 ivs_g6_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_10) (mask := mask_g6_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_2.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_10_2.symm | inr hi => subst hi; exact hst_g6_2_10_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_11_0 : statsWU 294 94 45 = (570400, 96811025, 34737130, 19463990925) := groupStats_294_94_45
private theorem hst_g6_2_11_2 : statsWU 289 87 41 = (486591, 80569139, 27446538, 15884653309) := groupStats_289_87_41
private theorem hst_g6_2_11_11 : statsWU 273 82 41 = (411012, 64269723, 21883463, 11969461035) := groupStats_273_82_41
private def ivs_g6_2_11 : List AQInterval := [⟨11, 255, 5, 1433975, 1822621, 40974267747, 39666553284, 0⟩, ⟨2, 273, 5, 1822622, 2120264, 65055764929, 63446983866, 0⟩, ⟨0, 285, 5, 2120265, 2464103, 44760874109, 43407137342, 0⟩, ⟨11, 265, 4, 2464104, 2927452, 23338860156, 22352304046, 0⟩, ⟨11, 221, 1, 2927453, 6000000, 377672262812, 377381107761, 0⟩]
private def mask_g6_2_11 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (570400, 96811025, 34737130, 19463990925)
  | 2 => (486591, 80569139, 27446538, 15884653309)
  | 11 => (411012, 64269723, 21883463, 11969461035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_11 : checkProfileCanon false 11 6 2 ivs_g6_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_11) (mask := mask_g6_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_2.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_11_2.symm | inr hi => subst hi; exact hst_g6_2_11_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_12_0 : statsWU 293 94 45 = (568100, 96134825, 34593495, 19265188125) := groupStats_293_94_45
private theorem hst_g6_2_12_2 : statsWU 288 87 41 = (484617, 79998653, 27332543, 15719782855) := groupStats_288_87_41
private theorem hst_g6_2_12_11 : statsWU 272 82 41 = (409248, 63788151, 21787318, 11837991879) := groupStats_272_82_41
private def ivs_g6_2_12 : List AQInterval := [⟨11, 260, 5, 1565046, 1999136, 19871969404, 18881556538, 0⟩, ⟨2, 278, 5, 1999137, 2312016, 7687140795, 6512725304, 0⟩, ⟨0, 291, 5, 2312017, 2676255, 0, 0, 0⟩, ⟨11, 271, 4, 2676256, 3167880, 15583293296, 14782794419, 0⟩, ⟨11, 239, 2, 3167881, 6000000, 0, 0, 0⟩]
private def mask_g6_2_12 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (568100, 96134825, 34593495, 19265188125)
  | 2 => (484617, 79998653, 27332543, 15719782855)
  | 11 => (409248, 63788151, 21787318, 11837991879)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_12 : checkProfileCanon false 12 6 2 ivs_g6_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_12) (mask := mask_g6_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_2.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_12_2.symm | inr hi => subst hi; exact hst_g6_2_12_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_13_0 : statsWU 292 94 45 = (565800, 95460925, 34449860, 19067735425) := groupStats_292_94_45
private theorem hst_g6_2_13_11 : statsWU 271 82 41 = (407484, 63308343, 21691173, 11707484103) := groupStats_271_82_41
private def ivs_g6_2_13 : List AQInterval := [⟨11, 264, 5, 1696117, 2131387, 757938397, 0, 0⟩, ⟨0, 285, 5, 2131388, 2442682, 45091457724, 43735927992, 0⟩, ⟨11, 264, 4, 2442683, 2848970, 32792496729, 31826577274, 0⟩, ⟨0, 289, 4, 2848971, 3341151, 111476363383, 109783153498, 0⟩, ⟨0, 255, 2, 3341152, 6000000, 39277383472, 38718834783, 0⟩]
private def mask_g6_2_13 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g6_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (565800, 95460925, 34449860, 19067735425)
  | 11 => (407484, 63308343, 21691173, 11707484103)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_13 : checkProfileCanon false 13 6 2 ivs_g6_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_13) (mask := mask_g6_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_13_0.symm | inr hi => subst hi; exact hst_g6_2_13_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_14_0 : statsWU 291 94 45 = (563500, 94789325, 34306225, 18871628225) := groupStats_291_94_45
private theorem hst_g6_2_14_2 : statsWU 286 87 41 = (480669, 78863603, 27104553, 15393454993) := groupStats_286_87_41
private theorem hst_g6_2_14_11 : statsWU 270 82 41 = (405720, 62830299, 21595028, 11577934179) := groupStats_270_82_41
private def ivs_g6_2_14 : List AQInterval := [⟨2, 278, 5, 1827188, 2201641, 74173211706, 72540231996, 0⟩, ⟨0, 288, 5, 2201642, 2522971, 52628875080, 51234985622, 0⟩, ⟨11, 266, 4, 2522972, 2921672, 29352260559, 28284557044, 0⟩, ⟨0, 291, 4, 2921673, 3431443, 97408420941, 95323134829, 0⟩, ⟨0, 239, 1, 3431444, 6000000, 842820921016, 842418854531, 0⟩]
private def mask_g6_2_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (563500, 94789325, 34306225, 18871628225)
  | 2 => (480669, 78863603, 27104553, 15393454993)
  | 11 => (405720, 62830299, 21595028, 11577934179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_14 : checkProfileCanon false 14 6 2 ivs_g6_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_14) (mask := mask_g6_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_2.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_14_2.symm | inr hi => subst hi; exact hst_g6_2_14_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_15_0 : statsWU 290 94 45 = (561200, 94120025, 34162590, 18676861925) := groupStats_290_94_45
private theorem hst_g6_2_15_2 : statsWU 285 87 41 = (478695, 78299039, 26990558, 15231989689) := groupStats_285_87_41
private theorem hst_g6_2_15_11 : statsWU 269 82 41 = (403956, 62354019, 21498883, 11449338579) := groupStats_269_82_41
private def ivs_g6_2_15 : List AQInterval := [⟨2, 283, 5, 1958259, 2374296, 37401247380, 36235237079, 0⟩, ⟨0, 293, 5, 2374297, 2705649, 0, 0, 0⟩, ⟨11, 271, 4, 2705650, 3129511, 17565408405, 16760321048, 0⟩, ⟨0, 296, 4, 3129512, 3691354, 20627974304, 19336799019, 0⟩, ⟨0, 258, 2, 3691355, 6000000, 45245917301, 44720689848, 0⟩]
private def mask_g6_2_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (561200, 94120025, 34162590, 18676861925)
  | 2 => (478695, 78299039, 26990558, 15231989689)
  | 11 => (403956, 62354019, 21498883, 11449338579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_15 : checkProfileCanon false 15 6 2 ivs_g6_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_15) (mask := mask_g6_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_2.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_15_2.symm | inr hi => subst hi; exact hst_g6_2_15_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_16_0 : statsWU 289 94 45 = (558900, 93453025, 34018955, 18483431925) := groupStats_289_94_45
private theorem hst_g6_2_16_2 : statsWU 284 87 41 = (476721, 77736449, 26876563, 15071651539) := groupStats_284_87_41
private theorem hst_g6_2_16_11 : statsWU 268 82 41 = (402192, 61879503, 21402738, 11321693775) := groupStats_268_82_41
private def ivs_g6_2_16 : List AQInterval := [⟨2, 287, 5, 2089330, 2492842, 6423349820, 5278257805, 0⟩, ⟨11, 264, 4, 2492843, 2810932, 27987414742, 26974442447, 0⟩, ⟨11, 273, 4, 2810933, 3228899, 0, 0, 0⟩, ⟨0, 299, 4, 3228900, 3807186, 20188338741, 18742679839, 0⟩, ⟨0, 263, 2, 3807187, 6000000, 240795967080, 240200622817, 0⟩]
private def mask_g6_2_16 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (558900, 93453025, 34018955, 18483431925)
  | 2 => (476721, 77736449, 26876563, 15071651539)
  | 11 => (402192, 61879503, 21402738, 11321693775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_16 : checkProfileCanon false 16 6 2 ivs_g6_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_16) (mask := mask_g6_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_2.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_16_2.symm | inr hi => subst hi; exact hst_g6_2_16_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_17_0 : statsWU 288 94 45 = (556600, 92788325, 33875320, 18291333625) := groupStats_288_94_45
private theorem hst_g6_2_17_10 : statsWU 163 52 23 = (99360, 9345300, 3320160, 1042730460) := groupStats_163_52_23
private theorem hst_g6_2_17_11 : statsWU 267 82 41 = (400428, 61406751, 21306593, 11194996239) := groupStats_267_82_41
private def ivs_g6_2_17 : List AQInterval := [⟨0, 293, 5, 2220401, 2636715, 36618219454, 34525715539, 0⟩, ⟨11, 268, 4, 2636716, 2995210, 12298724643, 11510189625, 0⟩, ⟨0, 292, 4, 2995211, 3462108, 74150190565, 72806240827, 0⟩, ⟨10, 172, 2, 3462109, 4061889, 6510483217, 6405508704, 0⟩, ⟨10, 150, 1, 4061890, 6000000, 20436326124, 20412597690, 0⟩]
private def mask_g6_2_17 (i : Nat) : Bool := (i == 0) || ((i == 10) || ((i == 11)))
private def pSt_g6_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (556600, 92788325, 33875320, 18291333625)
  | 10 => (99360, 9345300, 3320160, 1042730460)
  | 11 => (400428, 61406751, 21306593, 11194996239)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_17 : checkProfileCanon false 17 6 2 ivs_g6_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_17) (mask := mask_g6_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_10.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_17_10.symm | inr hi => subst hi; exact hst_g6_2_17_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_18_0 : statsWU 287 94 45 = (554300, 92125925, 33731685, 18100562425) := groupStats_287_94_45
private theorem hst_g6_2_18_11 : statsWU 266 82 41 = (398664, 60935763, 21210448, 11069242443) := groupStats_266_82_41
private def ivs_g6_2_18 : List AQInterval := [⟨0, 298, 5, 2351472, 2790069, 3063119888, 1696476893, 0⟩, ⟨11, 272, 4, 2790070, 3163013, 0, 0, 0⟩, ⟨0, 297, 4, 3163014, 3679367, 54316104836, 52981962629, 0⟩, ⟨11, 271, 3, 3679368, 4315922, 59195908246, 58345951735, 0⟩, ⟨11, 248, 2, 4315923, 6000000, 0, 0, 0⟩]
private def mask_g6_2_18 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g6_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (554300, 92125925, 33731685, 18100562425)
  | 11 => (398664, 60935763, 21210448, 11069242443)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_18 : checkProfileCanon false 18 6 2 ivs_g6_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_18) (mask := mask_g6_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_18_0.symm | inr hi => subst hi; exact hst_g6_2_18_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_19_0 : statsWU 286 94 45 = (552000, 91465825, 33588050, 17911113725) := groupStats_286_94_45
private theorem hst_g6_2_19_1 : statsWU 191 65 29 = (177045, 19679930, 7394465, 2579563040) := groupStats_191_65_29
private theorem hst_g6_2_19_10 : statsWU 161 52 23 = (97920, 9111300, 3270760, 1004705100) := groupStats_161_52_23
private theorem hst_g6_2_19_11 : statsWU 265 82 41 = (396900, 60466539, 21114303, 10944428859) := groupStats_265_82_41
private def ivs_g6_2_19 : List AQInterval := [⟨0, 300, 5, 2482543, 2788356, 0, 0, 0⟩, ⟨11, 272, 4, 2788357, 3147746, 0, 0, 0⟩, ⟨0, 296, 4, 3147747, 3637632, 43252670545, 41941859497, 0⟩, ⟨10, 174, 2, 3637633, 4225426, 0, 0, 0⟩, ⟨1, 175, 1, 4225427, 6000000, 190364719090, 190195724811, 0⟩]
private def mask_g6_2_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 10) || ((i == 11))))
private def pSt_g6_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (552000, 91465825, 33588050, 17911113725)
  | 1 => (177045, 19679930, 7394465, 2579563040)
  | 10 => (97920, 9111300, 3270760, 1004705100)
  | 11 => (396900, 60466539, 21114303, 10944428859)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_19 : checkProfileCanon false 19 6 2 ivs_g6_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_19) (mask := mask_g6_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_10.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_19_10.symm | inr hi => subst hi; exact hst_g6_2_19_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_20_0 : statsWU 285 94 45 = (549700, 90808025, 33444415, 17722982925) := groupStats_285_94_45
private theorem hst_g6_2_20_11 : statsWU 264 82 41 = (395136, 59999079, 21018158, 10820551959) := groupStats_264_82_41
private def ivs_g6_2_20 : List AQInterval := [⟨11, 269, 4, 2613614, 2922740, 32816014726, 31370560170, 0⟩, ⟨11, 276, 4, 2922741, 3275195, 1244639769, 433177271, 0⟩, ⟨0, 299, 4, 3275196, 3781880, 2780660871, 1709930146, 0⟩, ⟨11, 272, 3, 3781881, 4409449, 36242789650, 35463469304, 0⟩, ⟨0, 270, 2, 4409450, 6000000, 313031038114, 312451126570, 0⟩]
private def mask_g6_2_20 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g6_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (549700, 90808025, 33444415, 17722982925)
  | 11 => (395136, 59999079, 21018158, 10820551959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_20 : checkProfileCanon false 20 6 2 ivs_g6_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_20) (mask := mask_g6_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_20_0.symm | inr hi => subst hi; exact hst_g6_2_20_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_21_0 : statsWU 284 94 45 = (547400, 90152525, 33300780, 17536165425) := groupStats_284_94_45
private theorem hst_g6_2_21_1 : statsWU 189 65 29 = (174825, 19257020, 7299115, 2498998130) := groupStats_189_65_29
private theorem hst_g6_2_21_10 : statsWU 159 52 23 = (96480, 8880180, 3221360, 967609980) := groupStats_159_52_23
private theorem hst_g6_2_21_11 : statsWU 263 82 41 = (393372, 59533383, 20922013, 10697608215) := groupStats_263_82_41
private def ivs_g6_2_21 : List AQInterval := [⟨11, 274, 4, 2744685, 3127782, 18370909834, 17439296035, 0⟩, ⟨0, 295, 4, 3127783, 3573567, 45369114769, 44098886439, 0⟩, ⟨10, 173, 2, 3573568, 4091798, 4649653677, 4545487010, 0⟩, ⟨1, 201, 2, 4091799, 4926782, 33235886921, 33000554476, 0⟩, ⟨1, 214, 2, 4926783, 6000000, 0, 0, 0⟩]
private def mask_g6_2_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 10) || ((i == 11))))
private def pSt_g6_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (547400, 90152525, 33300780, 17536165425)
  | 1 => (174825, 19257020, 7299115, 2498998130)
  | 10 => (96480, 8880180, 3221360, 967609980)
  | 11 => (393372, 59533383, 20922013, 10697608215)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_21 : checkProfileCanon false 21 6 2 ivs_g6_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_21) (mask := mask_g6_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_10.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_21_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_21_10.symm | inr hi => subst hi; exact hst_g6_2_21_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_22_0 : statsWU 283 94 45 = (545100, 89499325, 33157145, 17350656625) := groupStats_283_94_45
private theorem hst_g6_2_22_1 : statsWU 188 65 29 = (173715, 19047230, 7251440, 2459347820) := groupStats_188_65_29
private theorem hst_g6_2_22_11 : statsWU 262 82 41 = (391608, 59069451, 20825868, 10575594099) := groupStats_262_82_41
private def ivs_g6_2_22 : List AQInterval := [⟨11, 277, 4, 2875756, 3264558, 0, 0, 0⟩, ⟨0, 299, 4, 3264559, 3752527, 17350065703, 15803846825, 0⟩, ⟨11, 271, 3, 3752528, 4287903, 49388032161, 48439278383, 0⟩, ⟨1, 204, 2, 4287904, 5216365, 17710673674, 17500087711, 0⟩, ⟨1, 215, 2, 5216366, 6000000, 0, 0, 0⟩]
private def mask_g6_2_22 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g6_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (545100, 89499325, 33157145, 17350656625)
  | 1 => (173715, 19047230, 7251440, 2459347820)
  | 11 => (391608, 59069451, 20825868, 10575594099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_22 : checkProfileCanon false 22 6 2 ivs_g6_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_22) (mask := mask_g6_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_1.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_22_1.symm | inr hi => subst hi; exact hst_g6_2_22_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_23_0 : statsWU 282 94 45 = (542800, 88848425, 33013510, 17166451925) := groupStats_282_94_45
private theorem hst_g6_2_23_1 : statsWU 187 65 29 = (172605, 18838550, 7203765, 2420115980) := groupStats_187_65_29
private theorem hst_g6_2_23_11 : statsWU 261 82 41 = (389844, 58607283, 20729723, 10454506083) := groupStats_261_82_41
private def ivs_g6_2_23 : List AQInterval := [⟨0, 292, 4, 3006827, 3369933, 93656785600, 89716752712, 0⟩, ⟨0, 303, 4, 3369934, 3883591, 29065126527, 27965903762, 0⟩, ⟨11, 274, 3, 3883592, 4467483, 40335271733, 39461500820, 0⟩, ⟨1, 207, 2, 4467484, 5453344, 10620182334, 10409273720, 0⟩, ⟨1, 215, 2, 5453345, 6000000, 0, 0, 0⟩]
private def mask_g6_2_23 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g6_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (542800, 88848425, 33013510, 17166451925)
  | 1 => (172605, 18838550, 7203765, 2420115980)
  | 11 => (389844, 58607283, 20729723, 10454506083)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_23 : checkProfileCanon false 23 6 2 ivs_g6_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_23) (mask := mask_g6_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_1.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_23_1.symm | inr hi => subst hi; exact hst_g6_2_23_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_24_0 : statsWU 281 94 45 = (540500, 88199825, 32869875, 16983546725) := groupStats_281_94_45
private theorem hst_g6_2_24_1 : statsWU 186 65 29 = (171495, 18630980, 7156090, 2381300390) := groupStats_186_65_29
private def ivs_g6_2_24 : List AQInterval := [⟨0, 298, 4, 3137898, 3637286, 65952539609, 63402202929, 0⟩, ⟨0, 309, 4, 3637287, 4116358, 0, 0, 0⟩, ⟨1, 201, 2, 4116359, 4893710, 34188451222, 33949701709, 0⟩, ⟨0, 275, 2, 4893711, 6000000, 338728081583, 338058563847, 0⟩]
private def mask_g6_2_24 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g6_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (540500, 88199825, 32869875, 16983546725)
  | 1 => (171495, 18630980, 7156090, 2381300390)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_24 : checkProfileCanon false 24 6 2 ivs_g6_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_24) (mask := mask_g6_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => subst hi; exact hpT_g6_2_1.symm)
    (by intro i hi; unfold mask_g6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_24_0.symm | inr hi => subst hi; exact hst_g6_2_24_1.symm)
    (by decide +kernel)

private theorem hst_g6_2_25_0 : statsWU 280 94 45 = (538200, 87553525, 32726240, 16801936425) := groupStats_280_94_45
private theorem hst_g6_2_25_1 : statsWU 185 65 29 = (170385, 18424520, 7108415, 2342898830) := groupStats_185_65_29
private theorem hst_g6_2_25_11 : statsWU 259 82 41 = (386316, 57688239, 20537433, 10215094239) := groupStats_259_82_41
private def ivs_g6_2_25 : List AQInterval := [⟨0, 303, 4, 3268969, 3832463, 45287945550, 43715445038, 0⟩, ⟨11, 272, 3, 3832464, 4291620, 50495161662, 48978924156, 0⟩, ⟨1, 204, 2, 4291621, 5159678, 24056623480, 23844989908, 0⟩, ⟨1, 216, 2, 5159679, 6000000, 0, 0, 0⟩]
private def mask_g6_2_25 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g6_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (538200, 87553525, 32726240, 16801936425)
  | 1 => (170385, 18424520, 7108415, 2342898830)
  | 11 => (386316, 57688239, 20537433, 10215094239)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_25 : checkProfileCanon false 25 6 2 ivs_g6_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_25) (mask := mask_g6_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_1.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_25_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_25_1.symm | inr hi => subst hi; exact hst_g6_2_25_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_26_0 : statsWU 279 94 45 = (535900, 86909525, 32582605, 16621616425) := groupStats_279_94_45
private def ivs_g6_2_26 : List AQInterval := [⟨0, 308, 4, 3400040, 4005273, 30374677395, 29275091779, 0⟩, ⟨0, 288, 3, 4005274, 4365212, 189074903420, 186733272600, 0⟩, ⟨0, 298, 3, 4365213, 5134347, 84463669064, 83344912254, 0⟩, ⟨0, 313, 3, 5134348, 6000000, 0, 0, 0⟩]
private def mask_g6_2_26 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (535900, 86909525, 32582605, 16621616425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_26 : checkProfileCanon false 26 6 2 ivs_g6_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_26) (mask := mask_g6_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_26_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_27_0 : statsWU 278 94 45 = (533600, 86267825, 32438970, 16442582125) := groupStats_278_94_45
private def ivs_g6_2_27 : List AQInterval := [⟨0, 312, 4, 3531111, 4156173, 3529692642, 2442255678, 0⟩, ⟨0, 293, 3, 4156174, 4727914, 159215087166, 157150293196, 0⟩, ⟨0, 306, 3, 4727915, 5631617, 19896225406, 19092503454, 0⟩, ⟨0, 314, 3, 5631618, 6000000, 0, 0, 0⟩]
private def mask_g6_2_27 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (533600, 86267825, 32438970, 16442582125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_27 : checkProfileCanon false 27 6 2 ivs_g6_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_27) (mask := mask_g6_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_27_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_28_0 : statsWU 277 94 45 = (531300, 85628425, 32295335, 16264828925) := groupStats_277_94_45
private def ivs_g6_2_28 : List AQInterval := [⟨0, 315, 4, 3662182, 4196572, 0, 0, 0⟩, ⟨0, 293, 3, 4196573, 4760401, 126629745390, 125360529577, 0⟩, ⟨0, 307, 3, 4760402, 5657821, 33588318756, 32778986991, 0⟩, ⟨0, 314, 3, 5657822, 6000000, 0, 0, 0⟩]
private def mask_g6_2_28 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (531300, 85628425, 32295335, 16264828925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_28 : checkProfileCanon false 28 6 2 ivs_g6_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_28) (mask := mask_g6_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_28_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_29_0 : statsWU 276 94 45 = (529000, 84991325, 32151700, 16088352225) := groupStats_276_94_45
private def ivs_g6_2_29 : List AQInterval := [⟨0, 314, 4, 3793253, 4150852, 0, 0, 0⟩, ⟨0, 292, 3, 4150853, 4618011, 170665013561, 168658593103, 0⟩, ⟨0, 304, 3, 4618012, 5436410, 75110602915, 73866598916, 0⟩, ⟨0, 314, 3, 5436411, 6000000, 0, 0, 0⟩]
private def mask_g6_2_29 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529000, 84991325, 32151700, 16088352225)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_29 : checkProfileCanon false 29 6 2 ivs_g6_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_29) (mask := mask_g6_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_29_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_30_1 : statsWU 180 65 29 = (164835, 17408870, 6870040, 2157023780) := groupStats_180_65_29
private theorem hst_g6_2_30_10 : statsWU 150 52 23 = (90000, 7875780, 2999060, 811884780) := groupStats_150_52_23
private def ivs_g6_2_30 : List AQInterval := [⟨10, 177, 2, 3924324, 4191122, 0, 0, 0⟩, ⟨1, 201, 2, 4191123, 4840948, 31351450234, 31099514132, 0⟩, ⟨1, 212, 2, 4840949, 5775578, 0, 0, 0⟩, ⟨1, 217, 2, 5775579, 6000000, 0, 0, 0⟩]
private def mask_g6_2_30 (i : Nat) : Bool := (i == 1) || ((i == 10))
private def pSt_g6_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (164835, 17408870, 6870040, 2157023780)
  | 10 => (90000, 7875780, 2999060, 811884780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_30 : checkProfileCanon false 30 6 2 ivs_g6_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_30) (mask := mask_g6_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_1.symm | inr hi => subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_30_1.symm | inr hi => subst hi; exact hst_g6_2_30_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_31_1 : statsWU 179 65 29 = (163725, 17209070, 6822365, 2121059780) := groupStats_179_65_29
private theorem hst_g6_2_31_11 : statsWU 253 82 41 = (375732, 54973443, 19960563, 9518718195) := groupStats_253_82_41
private def ivs_g6_2_31 : List AQInterval := [⟨11, 275, 3, 4055395, 4403382, 32789091954, 31124821083, 0⟩, ⟨1, 205, 2, 4403383, 5200582, 18977194178, 18753049238, 0⟩, ⟨1, 217, 2, 5200583, 6000000, 0, 0, 0⟩]
private def mask_g6_2_31 (i : Nat) : Bool := (i == 1) || ((i == 11))
private def pSt_g6_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163725, 17209070, 6822365, 2121059780)
  | 11 => (375732, 54973443, 19960563, 9518718195)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_31 : checkProfileCanon false 31 6 2 ivs_g6_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_31) (mask := mask_g6_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_1.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_31_1.symm | inr hi => subst hi; exact hst_g6_2_31_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_32_1 : statsWU 178 65 29 = (162615, 17010380, 6774690, 2085494270) := groupStats_178_65_29
private def ivs_g6_2_32 : List AQInterval := [⟨1, 201, 2, 4186466, 4780160, 37268313996, 36814597864, 0⟩, ⟨1, 211, 2, 4780161, 5693824, 0, 0, 0⟩, ⟨1, 217, 2, 5693825, 6000000, 0, 0, 0⟩]
private def mask_g6_2_32 (i : Nat) : Bool := (i == 1)
private def pSt_g6_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162615, 17010380, 6774690, 2085494270)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_32 : checkProfileCanon false 32 6 2 ivs_g6_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_32) (mask := mask_g6_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_1.symm)
    (by intro i hi; unfold mask_g6_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_32_1.symm)
    (by decide +kernel)

private theorem hst_g6_2_33_2 : statsWU 267 87 41 = (443163, 68474441, 24938648, 12514531939) := groupStats_267_87_41
private def ivs_g6_2_33 : List AQInterval := [⟨2, 289, 3, 4317537, 4534784, 84463100913, 83296796063, 0⟩, ⟨2, 296, 3, 4534785, 5053574, 38718251363, 37897270253, 0⟩, ⟨2, 308, 3, 5053575, 5675406, 12085402998, 11358934307, 0⟩, ⟨2, 317, 3, 5675407, 6000000, 0, 0, 0⟩]
private def mask_g6_2_33 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (443163, 68474441, 24938648, 12514531939)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_33 : checkProfileCanon false 33 6 2 ivs_g6_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_33) (mask := mask_g6_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_33_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_34_2 : statsWU 266 87 41 = (441189, 67947383, 24824653, 12373807453) := groupStats_266_87_41
private def ivs_g6_2_34 : List AQInterval := [⟨2, 294, 3, 4448608, 4878133, 65357029253, 64465716345, 0⟩, ⟨2, 304, 3, 4878134, 5506168, 3345529726, 2617955225, 0⟩, ⟨2, 315, 3, 5506169, 5941495, 0, 0, 0⟩, ⟨2, 318, 3, 5941496, 6000000, 0, 0, 0⟩]
private def mask_g6_2_34 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (441189, 67947383, 24824653, 12373807453)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_34 : checkProfileCanon false 34 6 2 ivs_g6_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_34) (mask := mask_g6_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_34_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_35_1 : statsWU 175 65 29 = (159285, 16420970, 6631665, 1981166480) := groupStats_175_65_29
private def ivs_g6_2_35 : List AQInterval := [⟨1, 209, 2, 4579679, 5489266, 8088319477, 7864149582, 0⟩, ⟨1, 218, 2, 5489267, 6000000, 0, 0, 0⟩]
private def mask_g6_2_35 (i : Nat) : Bool := (i == 1)
private def pSt_g6_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (159285, 16420970, 6631665, 1981166480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_35 : checkProfileCanon false 35 6 2 ivs_g6_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_35) (mask := mask_g6_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_1.symm)
    (by intro i hi; unfold mask_g6_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_35_1.symm)
    (by decide +kernel)

private theorem hst_g6_2_36_1 : statsWU 174 65 29 = (158175, 16226720, 6583990, 1947172730) := groupStats_174_65_29
private def ivs_g6_2_36 : List AQInterval := [⟨1, 212, 2, 4710750, 5670578, 5941187975, 5757792207, 0⟩, ⟨1, 218, 2, 5670579, 6000000, 0, 0, 0⟩]
private def mask_g6_2_36 (i : Nat) : Bool := (i == 1)
private def pSt_g6_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (158175, 16226720, 6583990, 1947172730)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_36 : checkProfileCanon false 36 6 2 ivs_g6_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_36) (mask := mask_g6_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_1.symm)
    (by intro i hi; unfold mask_g6_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_36_1.symm)
    (by decide +kernel)

private theorem hst_g6_2_37_1 : statsWU 173 65 29 = (157065, 16033580, 6536315, 1913566370) := groupStats_173_65_29
private def ivs_g6_2_37 : List AQInterval := [⟨1, 214, 2, 4841821, 5810339, 0, 0, 0⟩, ⟨1, 219, 2, 5810340, 6000000, 0, 0, 0⟩]
private def mask_g6_2_37 (i : Nat) : Bool := (i == 1)
private def pSt_g6_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (157065, 16033580, 6536315, 1913566370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_37 : checkProfileCanon false 37 6 2 ivs_g6_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_37) (mask := mask_g6_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_1.symm)
    (by intro i hi; unfold mask_g6_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_37_1.symm)
    (by decide +kernel)

private theorem hst_g6_2_38_1 : statsWU 172 65 29 = (155955, 15841550, 6488640, 1880345180) := groupStats_172_65_29
private def ivs_g6_2_38 : List AQInterval := [⟨1, 217, 2, 4972892, 5933729, 0, 0, 0⟩, ⟨1, 219, 2, 5933730, 6000000, 0, 0, 0⟩]
private def mask_g6_2_38 (i : Nat) : Bool := (i == 1)
private def pSt_g6_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (155955, 15841550, 6488640, 1880345180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_38 : checkProfileCanon false 38 6 2 ivs_g6_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_38) (mask := mask_g6_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_1.symm)
    (by intro i hi; unfold mask_g6_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_38_1.symm)
    (by decide +kernel)

private theorem hst_g6_2_39_1 : statsWU 171 65 29 = (154845, 15650630, 6440965, 1847506940) := groupStats_171_65_29
private def ivs_g6_2_39 : List AQInterval := [⟨1, 219, 2, 5103963, 5982738, 0, 0, 0⟩, ⟨1, 220, 2, 5982739, 6000000, 0, 0, 0⟩]
private def mask_g6_2_39 (i : Nat) : Bool := (i == 1)
private def pSt_g6_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (154845, 15650630, 6440965, 1847506940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_39 : checkProfileCanon false 39 6 2 ivs_g6_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_39) (mask := mask_g6_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_1.symm)
    (by intro i hi; unfold mask_g6_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_39_1.symm)
    (by decide +kernel)

private theorem hst_g6_2_40_0 : statsWU 265 94 45 = (503700, 78135025, 30571715, 14230041925) := groupStats_265_94_45
private def ivs_g6_2_40 : List AQInterval := [⟨0, 316, 3, 5235034, 6000000, 0, 0, 0⟩]
private def mask_g6_2_40 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (503700, 78135025, 30571715, 14230041925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_40 : checkProfileCanon false 40 6 2 ivs_g6_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_40) (mask := mask_g6_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_40_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_41_0 : statsWU 264 94 45 = (501400, 77525525, 30428080, 14068524425) := groupStats_264_94_45
private def ivs_g6_2_41 : List AQInterval := [⟨0, 317, 3, 5366105, 6000000, 0, 0, 0⟩]
private def mask_g6_2_41 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501400, 77525525, 30428080, 14068524425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_41 : checkProfileCanon false 41 6 2 ivs_g6_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_41) (mask := mask_g6_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_41_0.symm)
    (by decide +kernel)

theorem groupLo_6_2_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 6 2 ivs = true := by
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
  | _ + 42 => omega

end Koala7000.Anchor25QCert
