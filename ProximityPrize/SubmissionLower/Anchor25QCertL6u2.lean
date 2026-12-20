import ProximityPrize.SubmissionLower.AnchorRankGroup25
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
private abbrev pB_g6_2_37 := baseRank_93_45
private abbrev pT_g6_2_37 := tailRank_93_45
private theorem hpT_g6_2_37 : buildWUTables 93 45 = (pB_g6_2_37, pT_g6_2_37) := rank_eq_93_45
private def pTbl_g6_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 37 => (pB_g6_2_37, pT_g6_2_37)
  | 0 => (pB_g6_2_0, pT_g6_2_0)
  | 1 => (pB_g6_2_1, pT_g6_2_1)
  | 2 => (pB_g6_2_2, pT_g6_2_2)
  | 10 => (pB_g6_2_10, pT_g6_2_10)
  | 11 => (pB_g6_2_11, pT_g6_2_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_2_4_2 : statsWU 296 87 41 = (500409, 84617813, 28244503, 17070970063) := groupStats_296_87_41
private theorem hst_g6_2_4_11 : statsWU 280 82 41 = (423360, 67690119, 22556478, 12916960119) := groupStats_280_82_41
private def ivs_g6_2_4 : List AQInterval := [⟨2, 256, 7, 516478, 1006364, 0, 0, 0⟩, ⟨2, 257, 7, 1006365, 1019745, 0, 0, 0⟩, ⟨2, 257, 6, 1019746, 1273336, 96180005554, 95217477863, 0⟩, ⟨2, 257, 6, 1273337, 1320256, 0, 0, 0⟩, ⟨11, 247, 5, 1320257, 1633231, 60558321030, 59879748780, 0⟩, ⟨11, 247, 5, 1633232, 1681595, 7252421319, 6624245043, 0⟩, ⟨11, 226, 2, 1681596, 3197879, 338419338366, 338089493298, 0⟩, ⟨11, 235, 3, 3197880, 3313713, 0, 0, 0⟩, ⟨11, 227, 2, 3313714, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_5 : List AQInterval := [⟨11, 239, 6, 647549, 963144, 62119885243, 61267995497, 0⟩, ⟨11, 242, 6, 963145, 1184656, 0, 0, 0⟩, ⟨2, 262, 6, 1184657, 1459635, 0, 0, 0⟩, ⟨11, 250, 5, 1459636, 1784955, 10256391069, 9615609249, 0⟩, ⟨11, 250, 4, 1784956, 2213164, 131512637018, 130945427635, 0⟩, ⟨11, 250, 4, 2213165, 2521687, 0, 0, 0⟩, ⟨11, 229, 2, 2521688, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_6 : List AQInterval := [⟨11, 244, 6, 778620, 1136148, 36759896856, 35917651431, 0⟩, ⟨11, 247, 6, 1136149, 1290534, 0, 0, 0⟩, ⟨2, 267, 6, 1290535, 1580445, 0, 0, 0⟩, ⟨11, 254, 5, 1580446, 1918543, 0, 0, 0⟩, ⟨11, 255, 5, 1918544, 1952297, 0, 0, 0⟩, ⟨11, 254, 4, 1952298, 2384959, 113872637018, 113308929175, 0⟩, ⟨11, 253, 4, 2384960, 2585708, 0, 0, 0⟩, ⟨11, 230, 2, 2585709, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_7 : List AQInterval := [⟨11, 251, 6, 909691, 1337108, 0, 0, 0⟩, ⟨2, 269, 6, 1337109, 1615675, 0, 0, 0⟩, ⟨11, 256, 5, 1615676, 1957825, 16942330974, 16276364268, 0⟩, ⟨11, 256, 5, 1957826, 1975028, 0, 0, 0⟩, ⟨2, 278, 5, 1975029, 2362587, 0, 0, 0⟩, ⟨2, 240, 2, 2362588, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_8 : List AQInterval := [⟨2, 264, 6, 1040762, 1236951, 103367114736, 102367640637, 0⟩, ⟨2, 267, 6, 1236952, 1560268, 0, 0, 0⟩, ⟨11, 252, 5, 1560269, 1823570, 0, 0, 0⟩, ⟨2, 273, 5, 1823571, 2148959, 66890843060, 66105638992, 0⟩, ⟨2, 273, 5, 2148960, 2183650, 0, 0, 0⟩, ⟨11, 258, 4, 2183651, 2635874, 47566700784, 47041469784, 0⟩, ⟨11, 258, 4, 2635875, 2685696, 0, 0, 0⟩, ⟨11, 233, 2, 2685697, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_9 : List AQInterval := [⟨2, 270, 6, 1171833, 1611743, 0, 0, 0⟩, ⟨2, 272, 6, 1611744, 1647130, 0, 0, 0⟩, ⟨11, 257, 5, 1647131, 1963287, 17912321030, 17242214011, 0⟩, ⟨11, 257, 5, 1963288, 1985202, 0, 0, 0⟩, ⟨2, 278, 5, 1985203, 2327017, 28990043060, 28209541060, 0⟩, ⟨2, 278, 5, 2327018, 2344442, 0, 0, 0⟩, ⟨11, 262, 4, 2344443, 2815522, 29926700784, 29404971324, 0⟩, ⟨11, 262, 4, 2815523, 2842945, 0, 0, 0⟩, ⟨11, 235, 2, 2842946, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_10 : List AQInterval := [⟨2, 273, 6, 1302904, 1632822, 0, 0, 0⟩, ⟨11, 256, 5, 1632823, 1922083, 16632330974, 15966425803, 0⟩, ⟨11, 257, 5, 1922084, 1972344, 0, 0, 0⟩, ⟨2, 277, 5, 1972345, 2288431, 26430054104, 25654254172, 0⟩, ⟨2, 277, 5, 2288432, 2301541, 0, 0, 0⟩, ⟨11, 259, 4, 2301542, 2666557, 25322724942, 24811500102, 0⟩, ⟨11, 261, 4, 2666558, 2768743, 0, 0, 0⟩, ⟨0, 256, 2, 2768744, 4516372, 690693491307, 690247050912, 0⟩, ⟨0, 253, 2, 4516373, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_11 : List AQInterval := [⟨11, 254, 5, 1433975, 1792279, 40544301219, 39861836781, 0⟩, ⟨11, 255, 5, 1792280, 1890356, 0, 0, 0⟩, ⟨2, 273, 5, 1890357, 2149526, 0, 0, 0⟩, ⟨0, 286, 5, 2149527, 2489280, 53194547199, 52293585474, 0⟩, ⟨11, 265, 4, 2489281, 2943734, 10730708826, 10215982446, 0⟩, ⟨11, 221, 1, 2943735, 6000000, 389139674190, 388933083330, 0⟩]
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
private def ivs_g6_2_12 : List AQInterval := [⟨11, 257, 5, 1565046, 1815130, 43100271719, 42405588415, 0⟩, ⟨11, 260, 5, 1815131, 2037210, 0, 0, 0⟩, ⟨2, 278, 5, 2037211, 2312466, 0, 0, 0⟩, ⟨0, 291, 5, 2312467, 2673009, 0, 0, 0⟩, ⟨11, 270, 4, 2673010, 3152126, 0, 0, 0⟩, ⟨11, 271, 4, 3152127, 3192310, 0, 0, 0⟩, ⟨11, 239, 2, 3192311, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_13 : List AQInterval := [⟨11, 263, 5, 1696117, 2101689, 0, 0, 0⟩, ⟨0, 284, 5, 2101690, 2353476, 104423309479, 103501017341, 0⟩, ⟨0, 285, 5, 2353477, 2456721, 0, 0, 0⟩, ⟨11, 264, 4, 2456722, 2785572, 57110652846, 56564495976, 0⟩, ⟨11, 264, 4, 2785573, 2876457, 0, 0, 0⟩, ⟨0, 289, 4, 2876458, 3362448, 82926243454, 82218606437, 0⟩, ⟨0, 289, 4, 3362449, 3386040, 30193484436, 29508659436, 0⟩, ⟨0, 255, 2, 3386041, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_14 : List AQInterval := [⟨2, 277, 5, 1827188, 2173655, 73425199151, 72621752536, 0⟩, ⟨2, 278, 5, 2173656, 2286793, 0, 0, 0⟩, ⟨0, 288, 5, 2286794, 2555911, 0, 0, 0⟩, ⟨11, 266, 4, 2555912, 2948806, 12278700784, 11760474452, 0⟩, ⟨0, 290, 4, 2948807, 3423220, 34110274164, 33420885252, 0⟩, ⟨0, 291, 4, 3423221, 3476457, 0, 0, 0⟩, ⟨0, 239, 1, 3476458, 6000000, 850162759585, 849882441458, 0⟩]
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
private def ivs_g6_2_15 : List AQInterval := [⟨2, 280, 5, 1958259, 2094305, 78369166546, 77552162381, 0⟩, ⟨2, 282, 5, 2094306, 2396854, 0, 0, 0⟩, ⟨2, 283, 5, 2396855, 2425115, 0, 0, 0⟩, ⟨0, 293, 5, 2425116, 2701528, 0, 0, 0⟩, ⟨11, 270, 4, 2701529, 3117405, 0, 0, 0⟩, ⟨11, 271, 4, 3117406, 3158097, 0, 0, 0⟩, ⟨0, 296, 4, 3158098, 3700335, 0, 0, 0⟩, ⟨0, 258, 2, 3700336, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_16 : List AQInterval := [⟨2, 286, 5, 2089330, 2481195, 0, 0, 0⟩, ⟨2, 287, 5, 2481196, 2501890, 0, 0, 0⟩, ⟨11, 264, 4, 2501891, 2734648, 56550652846, 56004607136, 0⟩, ⟨11, 264, 4, 2734649, 2829876, 9188716879, 8677493627, 0⟩, ⟨11, 273, 4, 2829877, 3224697, 0, 0, 0⟩, ⟨0, 298, 4, 3224698, 3774806, 0, 0, 0⟩, ⟨0, 299, 4, 3774807, 3815525, 0, 0, 0⟩, ⟨0, 266, 2, 3815526, 5308205, 546594301395, 546169743243, 0⟩, ⟨0, 263, 2, 5308206, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_17 : List AQInterval := [⟨0, 294, 5, 2220401, 2577004, 69268047401, 68325471739, 0⟩, ⟨0, 293, 5, 2577005, 2675282, 0, 0, 0⟩, ⟨11, 268, 4, 2675283, 3003553, 0, 0, 0⟩, ⟨0, 291, 4, 3003554, 3437776, 37899063909, 37205133714, 0⟩, ⟨0, 292, 4, 3437777, 3493996, 0, 0, 0⟩, ⟨10, 171, 2, 3493997, 4018845, 0, 0, 0⟩, ⟨10, 172, 2, 4018846, 4099285, 0, 0, 0⟩, ⟨10, 150, 1, 4099286, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_18 : List AQInterval := [⟨0, 297, 5, 2351472, 2763798, 0, 0, 0⟩, ⟨0, 298, 5, 2763799, 2786288, 0, 0, 0⟩, ⟨11, 271, 4, 2786289, 3117585, 0, 0, 0⟩, ⟨11, 272, 4, 3117586, 3158325, 0, 0, 0⟩, ⟨0, 295, 4, 3158326, 3628936, 0, 0, 0⟩, ⟨0, 297, 4, 3628937, 3714821, 0, 0, 0⟩, ⟨11, 270, 3, 3714822, 4312717, 37895034636, 37504262772, 0⟩, ⟨11, 271, 3, 4312718, 4423505, 0, 0, 0⟩, ⟨11, 248, 2, 4423506, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_19 : List AQInterval := [⟨0, 299, 5, 2482543, 2771114, 0, 0, 0⟩, ⟨11, 271, 4, 2771115, 3101484, 0, 0, 0⟩, ⟨0, 294, 4, 3101485, 3546618, 49207833257, 48500331220, 0⟩, ⟨0, 296, 4, 3546619, 3662262, 0, 0, 0⟩, ⟨10, 174, 2, 3662263, 4219287, 0, 0, 0⟩, ⟨10, 177, 2, 4219288, 4403182, 0, 0, 0⟩, ⟨1, 175, 1, 4403183, 6000000, 183244648584, 183161802624, 0⟩]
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
private def ivs_g6_2_20 : List AQInterval := [⟨11, 268, 4, 2613614, 2860545, 37990652846, 37448291296, 0⟩, ⟨11, 269, 4, 2860546, 2995517, 0, 0, 0⟩, ⟨11, 276, 4, 2995518, 3270255, 0, 0, 0⟩, ⟨0, 299, 4, 3270256, 3769978, 16292623082, 15585165112, 0⟩, ⟨11, 271, 3, 3769979, 4340088, 39935028600, 39541455504, 0⟩, ⟨11, 272, 3, 4340089, 4460601, 1651058850, 1277094378, 0⟩, ⟨0, 273, 2, 4460602, 5761297, 486011896344, 485592848949, 0⟩, ⟨0, 270, 2, 5761298, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_21 : List AQInterval := [⟨11, 274, 4, 2744685, 3099347, 23116637018, 22570944241, 0⟩, ⟨11, 274, 4, 3099348, 3184894, 0, 0, 0⟩, ⟨0, 295, 4, 3184895, 3596117, 0, 0, 0⟩, ⟨10, 173, 2, 3596118, 4048693, 9289417178, 9215684353, 0⟩, ⟨10, 173, 2, 4048694, 4124143, 0, 0, 0⟩, ⟨1, 202, 2, 4124144, 4968645, 38681290778, 38553730708, 0⟩, ⟨1, 201, 2, 4968646, 5044226, 0, 0, 0⟩, ⟨1, 214, 2, 5044227, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_22 : List AQInterval := [⟨11, 277, 4, 2875756, 3244441, 4098644921, 3559864708, 0⟩, ⟨0, 299, 4, 3244442, 3697349, 66260582628, 65530865265, 0⟩, ⟨0, 299, 4, 3697350, 3757712, 0, 0, 0⟩, ⟨11, 270, 3, 3757713, 4254135, 37893034636, 37502263169, 0⟩, ⟨11, 271, 3, 4254136, 4359498, 0, 0, 0⟩, ⟨1, 204, 2, 4359499, 5237647, 12502095886, 12379811549, 0⟩, ⟨1, 204, 2, 5237648, 5284479, 0, 0, 0⟩, ⟨1, 215, 2, 5284480, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_23 : List AQInterval := [⟨0, 292, 4, 3006827, 3291929, 139786972583, 139044145486, 0⟩, ⟨0, 292, 4, 3291930, 3407670, 0, 0, 0⟩, ⟨0, 303, 4, 3407671, 3878293, 29460582628, 28735430765, 0⟩, ⟨0, 303, 4, 3878294, 3906232, 0, 0, 0⟩, ⟨11, 273, 3, 3906233, 4450679, 23781034636, 23393064401, 0⟩, ⟨11, 274, 3, 4450680, 4542818, 0, 0, 0⟩, ⟨1, 207, 2, 4542819, 5498043, 0, 0, 0⟩, ⟨1, 215, 2, 5498044, 5995302, 0, 0, 0⟩, ⟨1, 216, 2, 5995303, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_24 : List AQInterval := [⟨0, 299, 4, 3137898, 3586510, 112730942633, 111979582021, 0⟩, ⟨0, 298, 4, 3586511, 3692223, 0, 0, 0⟩, ⟨0, 309, 4, 3692224, 4111701, 0, 0, 0⟩, ⟨1, 200, 2, 4111702, 4813365, 33647695886, 33522788173, 0⟩, ⟨1, 201, 2, 4813366, 5014421, 0, 0, 0⟩, ⟨0, 275, 2, 5014422, 6000000, 329848737078, 329465235078, 0⟩]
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
private def ivs_g6_2_25 : List AQInterval := [⟨0, 304, 4, 3268969, 3798613, 79121332716, 78370204746, 0⟩, ⟨0, 303, 4, 3798614, 3882618, 0, 0, 0⟩, ⟨11, 271, 3, 3882619, 4296289, 19747046731, 19364678960, 0⟩, ⟨11, 272, 3, 4296290, 4374134, 0, 0, 0⟩, ⟨1, 204, 2, 4374135, 5212297, 12402895886, 12280623856, 0⟩, ⟨1, 204, 2, 5212298, 5258620, 0, 0, 0⟩, ⟨1, 216, 2, 5258621, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_26 : List AQInterval := [⟨0, 305, 4, 3400040, 3944522, 0, 0, 0⟩, ⟨0, 308, 4, 3944523, 4050331, 0, 0, 0⟩, ⟨0, 290, 3, 4050332, 4451592, 214689855892, 214129609889, 0⟩, ⟨0, 298, 3, 4451593, 5135797, 79608286416, 79076917002, 0⟩, ⟨0, 298, 3, 5135798, 5195970, 0, 0, 0⟩, ⟨0, 313, 3, 5195971, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_27 : List AQInterval := [⟨0, 311, 4, 3531111, 4128643, 0, 0, 0⟩, ⟨0, 312, 4, 4128644, 4153977, 0, 0, 0⟩, ⟨0, 292, 3, 4153978, 4693717, 137841886416, 137303292396, 0⟩, ⟨0, 293, 3, 4693718, 4826877, 55934724901, 55421571038, 0⟩, ⟨0, 306, 3, 4826878, 5647999, 0, 0, 0⟩, ⟨0, 314, 3, 5648000, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_28 : List AQInterval := [⟨0, 315, 4, 3662182, 4184955, 0, 0, 0⟩, ⟨0, 293, 3, 4184956, 4664230, 184632255892, 184075738910, 0⟩, ⟨0, 293, 3, 4664231, 4812798, 55880324901, 55367177787, 0⟩, ⟨0, 307, 3, 4812799, 5692490, 0, 0, 0⟩, ⟨0, 314, 3, 5692491, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_29 : List AQInterval := [⟨0, 314, 4, 3793253, 4137416, 0, 0, 0⟩, ⟨0, 291, 3, 4137417, 4540120, 175099471120, 174550182317, 0⟩, ⟨0, 292, 3, 4540121, 4706214, 94328309470, 93804266294, 0⟩, ⟨0, 292, 3, 4706215, 4718419, 51179532632, 50670037918, 0⟩, ⟨0, 304, 3, 4718420, 5521159, 0, 0, 0⟩, ⟨0, 314, 3, 5521160, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_30 : List AQInterval := [⟨10, 176, 2, 3924324, 4126109, 0, 0, 0⟩, ⟨1, 200, 2, 4126110, 4660353, 47273290778, 47144664763, 0⟩, ⟨1, 201, 2, 4660354, 4946036, 0, 0, 0⟩, ⟨1, 213, 2, 4946037, 5827080, 0, 0, 0⟩, ⟨1, 217, 2, 5827081, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_31 : List AQInterval := [⟨11, 275, 3, 4055395, 4338554, 46635004556, 46230556042, 0⟩, ⟨11, 275, 3, 4338555, 4454858, 7457040680, 7074710227, 0⟩, ⟨1, 205, 2, 4454859, 5223804, 13817293327, 13693829900, 0⟩, ⟨1, 205, 2, 5223805, 5283160, 0, 0, 0⟩, ⟨1, 217, 2, 5283161, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_32 : List AQInterval := [⟨1, 201, 2, 4186466, 4698490, 48332488239, 48202722834, 0⟩, ⟨1, 201, 2, 4698491, 4920212, 0, 0, 0⟩, ⟨1, 213, 2, 4920213, 5808870, 0, 0, 0⟩, ⟨1, 217, 2, 5808871, 6000000, 0, 0, 0⟩]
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
private theorem hst_g6_2_33_37 : statsWU 273 93 45 = (512785, 81493370, 30845185, 15258903800) := groupStats_273_93_45
private def ivs_g6_2_33 : List AQInterval := [⟨37, 295, 3, 4317537, 4855158, 141329884160, 140789961778, 0⟩, ⟨2, 303, 3, 4855159, 5468526, 0, 0, 0⟩, ⟨2, 315, 3, 5468527, 5949796, 0, 0, 0⟩, ⟨2, 318, 3, 5949797, 6000000, 0, 0, 0⟩]
private def mask_g6_2_33 (i : Nat) : Bool := (i == 2) || (((i == 37)))
private def pSt_g6_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (443163, 68474441, 24938648, 12514531939)
  | 37 => (512785, 81493370, 30845185, 15258903800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_33 : checkProfileCanon false 33 6 2 ivs_g6_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_33) (mask := mask_g6_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_2.symm | inr hi => subst hi; exact hpT_g6_2_37.symm)
    (by intro i hi; unfold mask_g6_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_33_2.symm | inr hi => subst hi; exact hst_g6_2_33_37.symm)
    (by decide +kernel)

private theorem hst_g6_2_34_2 : statsWU 266 87 41 = (441189, 67947383, 24824653, 12373807453) := groupStats_266_87_41
private def ivs_g6_2_34 : List AQInterval := [⟨2, 294, 3, 4448608, 4773422, 104011625826, 103532574660, 0⟩, ⟨2, 294, 3, 4773423, 4939364, 0, 0, 0⟩, ⟨2, 304, 3, 4939365, 5505116, 0, 0, 0⟩, ⟨2, 315, 3, 5505117, 5933122, 0, 0, 0⟩, ⟨2, 318, 3, 5933123, 5995110, 0, 0, 0⟩, ⟨2, 319, 3, 5995111, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_35 : List AQInterval := [⟨1, 208, 2, 4579679, 5440436, 4214090778, 4090806795, 0⟩, ⟨1, 209, 2, 5440437, 5526646, 0, 0, 0⟩, ⟨1, 218, 2, 5526647, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_36 : List AQInterval := [⟨1, 211, 2, 4710750, 5643159, 0, 0, 0⟩, ⟨1, 212, 2, 5643160, 5704622, 0, 0, 0⟩, ⟨1, 218, 2, 5704623, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_37 : List AQInterval := [⟨1, 214, 2, 4841821, 5804025, 0, 0, 0⟩, ⟨1, 219, 2, 5804026, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_38 : List AQInterval := [⟨1, 216, 2, 4972892, 5883554, 0, 0, 0⟩, ⟨1, 219, 2, 5883555, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_39 : List AQInterval := [⟨1, 219, 2, 5103963, 5973317, 0, 0, 0⟩, ⟨1, 221, 2, 5973318, 6000000, 0, 0, 0⟩]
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
private def ivs_g6_2_40 : List AQInterval := [⟨0, 316, 3, 5235034, 5998351, 0, 0, 0⟩, ⟨0, 317, 3, 5998352, 6000000, 0, 0, 0⟩]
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
