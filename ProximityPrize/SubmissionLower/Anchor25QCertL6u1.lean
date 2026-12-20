import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup43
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
private abbrev pB_g6_1_10 := baseRank_52_24
private abbrev pT_g6_1_10 := tailRank_52_24
private theorem hpT_g6_1_10 : buildWUTables 52 24 = (pB_g6_1_10, pT_g6_1_10) := rank_eq_52_24
private abbrev pB_g6_1_11 := baseRank_82_42
private abbrev pT_g6_1_11 := tailRank_82_42
private theorem hpT_g6_1_11 : buildWUTables 82 42 = (pB_g6_1_11, pT_g6_1_11) := rank_eq_82_42
private abbrev pB_g6_1_8 := baseRank_74_35
private abbrev pT_g6_1_8 := tailRank_74_35
private theorem hpT_g6_1_8 : buildWUTables 74 35 = (pB_g6_1_8, pT_g6_1_8) := rank_eq_74_35
private def pTbl_g6_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 8 => (pB_g6_1_8, pT_g6_1_8)
  | 0 => (pB_g6_1_0, pT_g6_1_0)
  | 1 => (pB_g6_1_1, pT_g6_1_1)
  | 2 => (pB_g6_1_2, pT_g6_1_2)
  | 10 => (pB_g6_1_10, pT_g6_1_10)
  | 11 => (pB_g6_1_11, pT_g6_1_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_1_5_2 : statsWU 295 87 42 = (499445, 84204449, 28216858, 16932313949) := groupStats_295_87_42
private theorem hst_g6_1_5_11 : statsWU 279 82 42 = (421596, 67196199, 22460333, 12778662519) := groupStats_279_82_42
private def ivs_g6_1_5 : List AQInterval := [⟨11, 239, 6, 647549, 963144, 62119885243, 61267995497, 0⟩, ⟨11, 242, 6, 963145, 1184656, 0, 0, 0⟩, ⟨2, 261, 6, 1184657, 1436332, 0, 0, 0⟩, ⟨11, 250, 5, 1436333, 1759074, 36966340941, 36300356370, 0⟩, ⟨11, 250, 5, 1759075, 1784955, 10256391069, 9615609249, 0⟩, ⟨11, 250, 4, 1784956, 2213164, 131512637018, 130945427635, 0⟩, ⟨11, 249, 4, 2213165, 2460167, 0, 0, 0⟩, ⟨11, 229, 2, 2460168, 6000000, 0, 0, 0⟩]
private def mask_g6_1_5 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (499445, 84204449, 28216858, 16932313949)
  | 11 => (421596, 67196199, 22460333, 12778662519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_5 : checkProfileCanon false 5 6 1 ivs_g6_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_5) (mask := mask_g6_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_5_2.symm | inr hi => subst hi; exact hst_g6_1_5_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_6_2 : statsWU 294 87 42 = (497467, 83620939, 28102521, 16760178499) := groupStats_294_87_42
private theorem hst_g6_1_6_11 : statsWU 278 82 42 = (419832, 66704043, 22364188, 12641350995) := groupStats_278_82_42
private def ivs_g6_1_6 : List AQInterval := [⟨11, 244, 6, 778620, 1136148, 36759896856, 35917651431, 0⟩, ⟨11, 247, 6, 1136149, 1290534, 0, 0, 0⟩, ⟨2, 266, 6, 1290535, 1565083, 0, 0, 0⟩, ⟨11, 253, 5, 1565084, 1883518, 0, 0, 0⟩, ⟨11, 254, 5, 1883519, 1918543, 0, 0, 0⟩, ⟨11, 252, 4, 1918544, 2310147, 110372652846, 109815923469, 0⟩, ⟨11, 252, 4, 2310148, 2524430, 0, 0, 0⟩, ⟨11, 230, 2, 2524431, 6000000, 0, 0, 0⟩]
private def mask_g6_1_6 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (497467, 83620939, 28102521, 16760178499)
  | 11 => (419832, 66704043, 22364188, 12641350995)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_6 : checkProfileCanon false 6 6 1 ivs_g6_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_6) (mask := mask_g6_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_6_2.symm | inr hi => subst hi; exact hst_g6_1_6_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_7_2 : statsWU 293 87 42 = (495489, 83039407, 27988184, 16589208091) := groupStats_293_87_42
private theorem hst_g6_1_7_11 : statsWU 277 82 42 = (418068, 66213651, 22268043, 12505022019) := groupStats_277_82_42
private def ivs_g6_1_7 : List AQInterval := [⟨11, 251, 6, 909691, 1337108, 0, 0, 0⟩, ⟨2, 269, 6, 1337109, 1615585, 22784805554, 21831383455, 0⟩, ⟨2, 269, 6, 1615586, 1630533, 0, 0, 0⟩, ⟨11, 256, 5, 1630534, 1957825, 16942330974, 16276364268, 0⟩, ⟨11, 256, 5, 1957826, 1975028, 0, 0, 0⟩, ⟨11, 253, 4, 1975029, 2366035, 87670676740, 87127939628, 0⟩, ⟨11, 253, 4, 2366036, 2464318, 0, 0, 0⟩, ⟨11, 232, 2, 2464319, 6000000, 0, 0, 0⟩]
private def mask_g6_1_7 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (495489, 83039407, 27988184, 16589208091)
  | 11 => (418068, 66213651, 22268043, 12505022019)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_7 : checkProfileCanon false 7 6 1 ivs_g6_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_7) (mask := mask_g6_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_7_2.symm | inr hi => subst hi; exact hst_g6_1_7_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_8_2 : statsWU 292 87 42 = (493511, 82459853, 27873847, 16419398769) := groupStats_292_87_42
private theorem hst_g6_1_8_11 : statsWU 276 82 42 = (416304, 65725023, 22171898, 12369672063) := groupStats_276_82_42
private def ivs_g6_1_8 : List AQInterval := [⟨2, 263, 6, 1040762, 1231675, 118227927573, 117231706095, 0⟩, ⟨2, 265, 6, 1231676, 1518571, 0, 0, 0⟩, ⟨2, 266, 6, 1518572, 1544961, 0, 0, 0⟩, ⟨11, 254, 5, 1544962, 1838987, 41424301219, 40741662101, 0⟩, ⟨2, 272, 5, 1838988, 2147313, 27262109640, 26508254280, 0⟩, ⟨11, 256, 4, 2147314, 2543084, 44476716879, 43958488959, 0⟩, ⟨11, 256, 4, 2543085, 2560005, 0, 0, 0⟩, ⟨11, 233, 2, 2560006, 6000000, 0, 0, 0⟩]
private def mask_g6_1_8 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (493511, 82459853, 27873847, 16419398769)
  | 11 => (416304, 65725023, 22171898, 12369672063)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_8 : checkProfileCanon false 8 6 1 ivs_g6_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_8) (mask := mask_g6_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_8_2.symm | inr hi => subst hi; exact hst_g6_1_8_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_9_2 : statsWU 291 87 42 = (491533, 81882277, 27759510, 16250746577) := groupStats_291_87_42
private theorem hst_g6_1_9_11 : statsWU 275 82 42 = (414540, 65238159, 22075753, 12235297599) := groupStats_275_82_42
private def ivs_g6_1_9 : List AQInterval := [⟨2, 268, 6, 1171833, 1468685, 72429540459, 71444116587, 0⟩, ⟨2, 271, 6, 1468686, 1652411, 0, 0, 0⟩, ⟨11, 256, 5, 1652412, 1952175, 0, 0, 0⟩, ⟨2, 276, 5, 1952176, 2286733, 0, 0, 0⟩, ⟨2, 277, 5, 2286734, 2321706, 0, 0, 0⟩, ⟨11, 261, 4, 2321707, 2772767, 28370708826, 27852480906, 0⟩, ⟨11, 261, 4, 2772768, 2791475, 0, 0, 0⟩, ⟨11, 235, 2, 2791476, 6000000, 0, 0, 0⟩]
private def mask_g6_1_9 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (491533, 81882277, 27759510, 16250746577)
  | 11 => (414540, 65238159, 22075753, 12235297599)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_9 : checkProfileCanon false 9 6 1 ivs_g6_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_9) (mask := mask_g6_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_9_2.symm | inr hi => subst hi; exact hst_g6_1_9_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_10_2 : statsWU 290 87 42 = (489555, 81306679, 27645173, 16083247559) := groupStats_290_87_42
private theorem hst_g6_1_10_11 : statsWU 274 82 42 = (412776, 64753059, 21979608, 12101895099) := groupStats_274_82_42
private def ivs_g6_1_10 : List AQInterval := [⟨2, 275, 6, 1302904, 1701140, 0, 0, 0⟩, ⟨11, 258, 5, 1701141, 2004429, 0, 0, 0⟩, ⟨11, 259, 5, 2004430, 2035599, 0, 0, 0⟩, ⟨2, 279, 5, 2035600, 2380108, 0, 0, 0⟩, ⟨11, 262, 4, 2380109, 2801198, 29926700784, 29404971324, 0⟩, ⟨11, 263, 4, 2801199, 2868435, 0, 0, 0⟩, ⟨11, 236, 2, 2868436, 6000000, 0, 0, 0⟩]
private def mask_g6_1_10 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (489555, 81306679, 27645173, 16083247559)
  | 11 => (412776, 64753059, 21979608, 12101895099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_10 : checkProfileCanon false 10 6 1 ivs_g6_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_10) (mask := mask_g6_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_10_2.symm | inr hi => subst hi; exact hst_g6_1_10_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_11_0 : statsWU 294 94 46 = (571144, 96937876, 34806320, 19489432284) := groupStats_294_94_46
private theorem hst_g6_1_11_2 : statsWU 289 87 42 = (487577, 80733059, 27530836, 15916897759) := groupStats_289_87_42
private theorem hst_g6_1_11_11 : statsWU 273 82 42 = (411012, 64269723, 21883463, 11969461035) := groupStats_273_82_42
private def ivs_g6_1_11 : List AQInterval := [⟨11, 254, 5, 1433975, 1792279, 40544301219, 39861836781, 0⟩, ⟨11, 255, 5, 1792280, 1890356, 0, 0, 0⟩, ⟨11, 262, 5, 1890357, 2109967, 0, 0, 0⟩, ⟨2, 281, 5, 2109968, 2435829, 0, 0, 0⟩, ⟨2, 282, 5, 2435830, 2467197, 0, 0, 0⟩, ⟨11, 264, 4, 2467198, 2901070, 9196716879, 8685492039, 0⟩, ⟨0, 256, 2, 2901071, 4516818, 661602301395, 661163475063, 0⟩, ⟨0, 255, 2, 4516819, 6000000, 0, 0, 0⟩]
private def mask_g6_1_11 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (571144, 96937876, 34806320, 19489432284)
  | 2 => (487577, 80733059, 27530836, 15916897759)
  | 11 => (411012, 64269723, 21883463, 11969461035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_11 : checkProfileCanon false 11 6 1 ivs_g6_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_11) (mask := mask_g6_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_11_2.symm | inr hi => subst hi; exact hst_g6_1_11_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_12_0 : statsWU 293 94 46 = (568841, 96260794, 34662406, 19290370176) := groupStats_293_94_46
private theorem hst_g6_1_12_2 : statsWU 288 87 42 = (485599, 80161417, 27416499, 15751693221) := groupStats_288_87_42
private theorem hst_g6_1_12_11 : statsWU 272 82 42 = (409248, 63788151, 21787318, 11837991879) := groupStats_272_82_42
private def ivs_g6_1_12 : List AQInterval := [⟨11, 257, 5, 1565046, 1815130, 43100271719, 42405588415, 0⟩, ⟨11, 260, 5, 1815131, 2037210, 0, 0, 0⟩, ⟨2, 278, 5, 2037211, 2324856, 0, 0, 0⟩, ⟨0, 291, 5, 2324857, 2679402, 0, 0, 0⟩, ⟨11, 270, 4, 2679403, 3152126, 0, 0, 0⟩, ⟨11, 271, 4, 3152127, 3192310, 0, 0, 0⟩, ⟨11, 239, 2, 3192311, 6000000, 0, 0, 0⟩]
private def mask_g6_1_12 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (568841, 96260794, 34662406, 19290370176)
  | 2 => (485599, 80161417, 27416499, 15751693221)
  | 11 => (409248, 63788151, 21787318, 11837991879)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_12 : checkProfileCanon false 12 6 1 ivs_g6_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_12) (mask := mask_g6_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_12_2.symm | inr hi => subst hi; exact hst_g6_1_12_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_13_0 : statsWU 292 94 46 = (566538, 95586015, 34518492, 19092659929) := groupStats_292_94_46
private theorem hst_g6_1_13_2 : statsWU 287 87 42 = (483621, 79591753, 27302162, 15587629989) := groupStats_287_87_42
private theorem hst_g6_1_13_11 : statsWU 271 82 42 = (407484, 63308343, 21691173, 11707484103) := groupStats_271_82_42
private def ivs_g6_1_13 : List AQInterval := [⟨11, 263, 5, 1696117, 2101689, 0, 0, 0⟩, ⟨2, 281, 5, 2101690, 2413987, 0, 0, 0⟩, ⟨2, 282, 5, 2413988, 2445808, 0, 0, 0⟩, ⟨11, 264, 4, 2445809, 2785572, 57110652846, 56564495976, 0⟩, ⟨11, 264, 4, 2785573, 2876457, 0, 0, 0⟩, ⟨0, 289, 4, 2876458, 3362403, 90366243454, 89657683412, 0⟩, ⟨0, 289, 4, 3362404, 3386363, 37393484436, 36707766186, 0⟩, ⟨0, 255, 2, 3386364, 6000000, 0, 0, 0⟩]
private def mask_g6_1_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (566538, 95586015, 34518492, 19092659929)
  | 2 => (483621, 79591753, 27302162, 15587629989)
  | 11 => (407484, 63308343, 21691173, 11707484103)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_13 : checkProfileCanon false 13 6 1 ivs_g6_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_13) (mask := mask_g6_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_13_2.symm | inr hi => subst hi; exact hst_g6_1_13_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_14_0 : statsWU 291 94 46 = (564235, 94913539, 34374578, 18896296937) := groupStats_291_94_46
private theorem hst_g6_1_14_2 : statsWU 286 87 42 = (481643, 79024067, 27187825, 15424704107) := groupStats_286_87_42
private theorem hst_g6_1_14_11 : statsWU 270 82 42 = (405720, 62830299, 21595028, 11577934179) := groupStats_270_82_42
private def ivs_g6_1_14 : List AQInterval := [⟨2, 275, 5, 1827188, 2125999, 82228421049, 81432575793, 0⟩, ⟨2, 276, 5, 2126000, 2224746, 0, 0, 0⟩, ⟨2, 283, 5, 2224747, 2462296, 0, 0, 0⟩, ⟨11, 264, 4, 2462297, 2770405, 56958652846, 56412526148, 0⟩, ⟨11, 264, 4, 2770406, 2861643, 9196716879, 8685492039, 0⟩, ⟨2, 284, 4, 2861644, 3269914, 32910492170, 32307800515, 0⟩, ⟨2, 285, 4, 3269915, 3326367, 0, 0, 0⟩, ⟨0, 281, 3, 3326368, 4073874, 356417833195, 355830993353, 0⟩, ⟨0, 279, 3, 4073875, 4563714, 0, 0, 0⟩, ⟨0, 300, 3, 4563715, 6000000, 0, 0, 0⟩]
private def mask_g6_1_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (564235, 94913539, 34374578, 18896296937)
  | 2 => (481643, 79024067, 27187825, 15424704107)
  | 11 => (405720, 62830299, 21595028, 11577934179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_14 : checkProfileCanon false 14 6 1 ivs_g6_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_14) (mask := mask_g6_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_14_2.symm | inr hi => subst hi; exact hst_g6_1_14_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_15_0 : statsWU 290 94 46 = (561932, 94243366, 34230664, 18701276594) := groupStats_290_94_46
private theorem hst_g6_1_15_2 : statsWU 285 87 42 = (479665, 78458359, 27073488, 15262911619) := groupStats_285_87_42
private theorem hst_g6_1_15_11 : statsWU 269 82 42 = (403956, 62354019, 21498883, 11449338579) := groupStats_269_82_42
private def ivs_g6_1_15 : List AQInterval := [⟨2, 279, 5, 1958259, 2128500, 89709977380, 88895867345, 0⟩, ⟨2, 282, 5, 2128501, 2420336, 0, 0, 0⟩, ⟨0, 293, 5, 2420337, 2710526, 0, 0, 0⟩, ⟨11, 271, 4, 2710527, 3120184, 20204660792, 19668984325, 0⟩, ⟨11, 271, 4, 3120185, 3158097, 0, 0, 0⟩, ⟨0, 296, 4, 3158098, 3700295, 12577453672, 11882600849, 0⟩, ⟨0, 258, 2, 3700296, 6000000, 0, 0, 0⟩]
private def mask_g6_1_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (561932, 94243366, 34230664, 18701276594)
  | 2 => (479665, 78458359, 27073488, 15262911619)
  | 11 => (403956, 62354019, 21498883, 11449338579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_15 : checkProfileCanon false 15 6 1 ivs_g6_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_15) (mask := mask_g6_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_15_2.symm | inr hi => subst hi; exact hst_g6_1_15_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_16_0 : statsWU 289 94 46 = (559629, 93575496, 34086750, 18507594294) := groupStats_289_94_46
private theorem hst_g6_1_16_2 : statsWU 284 87 42 = (477687, 77894629, 26959151, 15102248569) := groupStats_284_87_42
private theorem hst_g6_1_16_11 : statsWU 268 82 42 = (402192, 61879503, 21402738, 11321693775) := groupStats_268_82_42
private def ivs_g6_1_16 : List AQInterval := [⟨2, 284, 5, 2089330, 2461437, 0, 0, 0⟩, ⟨2, 286, 5, 2461438, 2511093, 0, 0, 0⟩, ⟨11, 264, 4, 2511094, 2799976, 32916684740, 32387992297, 0⟩, ⟨11, 264, 4, 2799977, 2829876, 9188716879, 8677493627, 0⟩, ⟨11, 273, 4, 2829877, 3224697, 0, 0, 0⟩, ⟨0, 298, 4, 3224698, 3770667, 20689433257, 19985469284, 0⟩, ⟨0, 299, 4, 3770668, 3822277, 0, 0, 0⟩, ⟨0, 266, 2, 3822278, 5314320, 551058301395, 550633189428, 0⟩, ⟨0, 263, 2, 5314321, 6000000, 0, 0, 0⟩]
private def mask_g6_1_16 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (559629, 93575496, 34086750, 18507594294)
  | 2 => (477687, 77894629, 26959151, 15102248569)
  | 11 => (402192, 61879503, 21402738, 11321693775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_16 : checkProfileCanon false 16 6 1 ivs_g6_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_16) (mask := mask_g6_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_16_2.symm | inr hi => subst hi; exact hst_g6_1_16_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_17_0 : statsWU 288 94 46 = (557326, 92909929, 33942836, 18315245431) := groupStats_288_94_46
private theorem hst_g6_1_17_11 : statsWU 267 82 42 = (400428, 61406751, 21306593, 11194996239) := groupStats_267_82_42
private def ivs_g6_1_17 : List AQInterval := [⟨0, 293, 5, 2220401, 2578473, 76608859730, 75670267963, 0⟩, ⟨0, 293, 5, 2578474, 2685094, 0, 0, 0⟩, ⟨11, 268, 4, 2685095, 3003553, 0, 0, 0⟩, ⟨0, 290, 4, 3003554, 3390243, 41246274164, 40555999942, 0⟩, ⟨0, 291, 4, 3390244, 3444397, 0, 0, 0⟩, ⟨0, 304, 4, 3444398, 4013795, 0, 0, 0⟩, ⟨0, 266, 2, 4013796, 5314044, 517336711535, 516919808734, 0⟩, ⟨0, 263, 2, 5314045, 6000000, 0, 0, 0⟩]
private def mask_g6_1_17 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g6_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (557326, 92909929, 33942836, 18315245431)
  | 11 => (400428, 61406751, 21306593, 11194996239)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_17 : checkProfileCanon false 17 6 1 ivs_g6_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_17) (mask := mask_g6_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_17_0.symm | inr hi => subst hi; exact hst_g6_1_17_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_18_0 : statsWU 287 94 46 = (555023, 92246665, 33798922, 18124225399) := groupStats_287_94_46
private theorem hst_g6_1_18_10 : statsWU 162 52 24 = (99325, 9292325, 3329700, 1030724525) := groupStats_162_52_24
private theorem hst_g6_1_18_11 : statsWU 266 82 42 = (398664, 60935763, 21210448, 11069242443) := groupStats_266_82_42
private def ivs_g6_1_18 : List AQInterval := [⟨0, 296, 5, 2351472, 2755928, 0, 0, 0⟩, ⟨0, 298, 5, 2755929, 2807969, 0, 0, 0⟩, ⟨11, 272, 4, 2807970, 3158325, 0, 0, 0⟩, ⟨0, 295, 4, 3158326, 3629772, 8347063909, 7656800009, 0⟩, ⟨0, 297, 4, 3629773, 3719207, 0, 0, 0⟩, ⟨10, 175, 2, 3719208, 4337934, 0, 0, 0⟩, ⟨10, 149, 1, 4337935, 6000000, 0, 0, 0⟩]
private def mask_g6_1_18 (i : Nat) : Bool := (i == 0) || ((i == 10) || ((i == 11)))
private def pSt_g6_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (555023, 92246665, 33798922, 18124225399)
  | 10 => (99325, 9292325, 3329700, 1030724525)
  | 11 => (398664, 60935763, 21210448, 11069242443)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_18 : checkProfileCanon false 18 6 1 ivs_g6_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_18) (mask := mask_g6_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_10.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_18_10.symm | inr hi => subst hi; exact hst_g6_1_18_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_19_0 : statsWU 286 94 46 = (552720, 91585704, 33655008, 17934529592) := groupStats_286_94_46
private theorem hst_g6_1_19_11 : statsWU 265 82 42 = (396900, 60466539, 21114303, 10944428859) := groupStats_265_82_42
private def ivs_g6_1_19 : List AQInterval := [⟨0, 301, 5, 2482543, 2837504, 0, 0, 0⟩, ⟨11, 273, 4, 2837505, 3182128, 0, 0, 0⟩, ⟨0, 295, 4, 3182129, 3620056, 0, 0, 0⟩, ⟨0, 298, 4, 3620057, 3752469, 0, 0, 0⟩, ⟨11, 271, 3, 3752470, 4353714, 39935028600, 39541455504, 0⟩, ⟨11, 272, 3, 4353715, 4475007, 1651058850, 1277094378, 0⟩, ⟨11, 250, 2, 4475008, 6000000, 0, 0, 0⟩]
private def mask_g6_1_19 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g6_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (552720, 91585704, 33655008, 17934529592)
  | 11 => (396900, 60466539, 21114303, 10944428859)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_19 : checkProfileCanon false 19 6 1 ivs_g6_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_19) (mask := mask_g6_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_19_0.symm | inr hi => subst hi; exact hst_g6_1_19_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_20_0 : statsWU 285 94 46 = (550417, 90927046, 33511094, 17746153404) := groupStats_285_94_46
private theorem hst_g6_1_20_11 : statsWU 264 82 42 = (395136, 59999079, 21018158, 10820551959) := groupStats_264_82_42
private def ivs_g6_1_20 : List AQInterval := [⟨11, 268, 4, 2613614, 2860545, 37990652846, 37448291296, 0⟩, ⟨11, 269, 4, 2860546, 2995517, 0, 0, 0⟩, ⟨11, 276, 4, 2995518, 3270255, 0, 0, 0⟩, ⟨0, 299, 4, 3270256, 3772091, 23732623082, 23024242087, 0⟩, ⟨0, 299, 4, 3772092, 3785044, 0, 0, 0⟩, ⟨11, 272, 3, 3785045, 4391536, 41991022573, 41594648642, 0⟩, ⟨11, 272, 3, 4391537, 4460601, 1651058850, 1277094378, 0⟩, ⟨0, 273, 2, 4460602, 5766696, 490418296344, 489998702280, 0⟩, ⟨0, 270, 2, 5766697, 6000000, 0, 0, 0⟩]
private def mask_g6_1_20 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g6_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (550417, 90927046, 33511094, 17746153404)
  | 11 => (395136, 59999079, 21018158, 10820551959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_20 : checkProfileCanon false 20 6 1 ivs_g6_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_20) (mask := mask_g6_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_20_0.symm | inr hi => subst hi; exact hst_g6_1_20_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_21_0 : statsWU 284 94 46 = (548114, 90270691, 33367180, 17559092229) := groupStats_284_94_46
private theorem hst_g6_1_21_1 : statsWU 189 65 30 = (175770, 19361670, 7358160, 2512541940) := groupStats_189_65_30
private theorem hst_g6_1_21_11 : statsWU 263 82 42 = (393372, 59533383, 20922013, 10697608215) := groupStats_263_82_42
private def ivs_g6_1_21 : List AQInterval := [⟨11, 274, 4, 2744685, 3099347, 23116637018, 22570944241, 0⟩, ⟨11, 274, 4, 3099348, 3184894, 0, 0, 0⟩, ⟨0, 295, 4, 3184895, 3596743, 7883063909, 7192857574, 0⟩, ⟨0, 307, 4, 3596744, 4089750, 0, 0, 0⟩, ⟨1, 200, 2, 4089751, 4842531, 39238095886, 39112494614, 0⟩, ⟨1, 201, 2, 4842532, 5062166, 0, 0, 0⟩, ⟨1, 213, 2, 5062167, 6000000, 0, 0, 0⟩]
private def mask_g6_1_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g6_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (548114, 90270691, 33367180, 17559092229)
  | 1 => (175770, 19361670, 7358160, 2512541940)
  | 11 => (393372, 59533383, 20922013, 10697608215)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_21 : checkProfileCanon false 21 6 1 ivs_g6_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_21) (mask := mask_g6_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_1.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_21_1.symm | inr hi => subst hi; exact hst_g6_1_21_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_22_0 : statsWU 283 94 46 = (545811, 89616639, 33223266, 17373341461) := groupStats_283_94_46
private theorem hst_g6_1_22_1 : statsWU 188 65 30 = (174654, 19150746, 7310110, 2472677304) := groupStats_188_65_30
private theorem hst_g6_1_22_10 : statsWU 158 52 24 = (96425, 8826875, 3229900, 956016175) := groupStats_158_52_24
private theorem hst_g6_1_22_11 : statsWU 262 82 42 = (391608, 59069451, 20825868, 10575594099) := groupStats_262_82_42
private def ivs_g6_1_22 : List AQInterval := [⟨11, 277, 4, 2875756, 3244441, 4098644921, 3559864708, 0⟩, ⟨0, 299, 4, 3244442, 3698610, 73940582628, 73209912465, 0⟩, ⟨0, 299, 4, 3698611, 3764010, 0, 0, 0⟩, ⟨10, 175, 2, 3764011, 4287796, 0, 0, 0⟩, ⟨1, 204, 2, 4287797, 5166621, 33526090778, 33399170275, 0⟩, ⟨1, 204, 2, 5166622, 5311528, 0, 0, 0⟩, ⟨1, 214, 2, 5311529, 6000000, 0, 0, 0⟩]
private def mask_g6_1_22 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 10) || ((i == 11))))
private def pSt_g6_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (545811, 89616639, 33223266, 17373341461)
  | 1 => (174654, 19150746, 7310110, 2472677304)
  | 10 => (96425, 8826875, 3229900, 956016175)
  | 11 => (391608, 59069451, 20825868, 10575594099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_22 : checkProfileCanon false 22 6 1 ivs_g6_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_22) (mask := mask_g6_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_10.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_22_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_22_10.symm | inr hi => subst hi; exact hst_g6_1_22_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_23_0 : statsWU 282 94 46 = (543508, 88964890, 33079352, 17188896494) := groupStats_282_94_46
private theorem hst_g6_1_23_1 : statsWU 187 65 30 = (173538, 18940938, 7262060, 2433233400) := groupStats_187_65_30
private theorem hst_g6_1_23_2 : statsWU 277 87 42 = (463841, 74003903, 26158792, 14008899179) := groupStats_277_87_42
private theorem hst_g6_1_23_11 : statsWU 261 82 42 = (389844, 58607283, 20729723, 10454506083) := groupStats_261_82_42
private def ivs_g6_1_23 : List AQInterval := [⟨2, 288, 4, 3006827, 3234173, 86305621225, 85668140063, 0⟩, ⟨2, 288, 4, 3234174, 3343446, 939292170, 340566942, 0⟩, ⟨0, 300, 4, 3343447, 3795182, 0, 0, 0⟩, ⟨0, 301, 4, 3795183, 3836731, 0, 0, 0⟩, ⟨11, 273, 3, 3836732, 4323520, 64172998575, 63762694311, 0⟩, ⟨11, 272, 3, 4323521, 4413321, 1651058850, 1277094378, 0⟩, ⟨1, 205, 2, 4413322, 5297752, 20303693327, 20179425181, 0⟩, ⟨1, 205, 2, 5297753, 5380489, 0, 0, 0⟩, ⟨1, 215, 2, 5380490, 6000000, 0, 0, 0⟩]
private def mask_g6_1_23 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 2) || ((i == 11))))
private def pSt_g6_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (543508, 88964890, 33079352, 17188896494)
  | 1 => (173538, 18940938, 7262060, 2433233400)
  | 2 => (463841, 74003903, 26158792, 14008899179)
  | 11 => (389844, 58607283, 20729723, 10454506083)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_23 : checkProfileCanon false 23 6 1 ivs_g6_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_23) (mask := mask_g6_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_23_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_23_2.symm | inr hi => subst hi; exact hst_g6_1_23_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_24_0 : statsWU 281 94 46 = (541205, 88315444, 32935438, 17005752722) := groupStats_281_94_46
private theorem hst_g6_1_24_1 : statsWU 186 65 30 = (172422, 18732246, 7214010, 2394207996) := groupStats_186_65_30
private def ivs_g6_1_24 : List AQInterval := [⟨0, 298, 4, 3137898, 3560117, 117383752584, 116635765281, 0⟩, ⟨0, 298, 4, 3560118, 3696803, 0, 0, 0⟩, ⟨0, 309, 4, 3696804, 4124707, 0, 0, 0⟩, ⟨1, 200, 2, 4124708, 4812474, 39090895886, 38965312876, 0⟩, ⟨1, 201, 2, 4812475, 5030808, 0, 0, 0⟩, ⟨0, 275, 2, 5030809, 6000000, 333880737078, 333496734858, 0⟩]
private def mask_g6_1_24 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g6_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (541205, 88315444, 32935438, 17005752722)
  | 1 => (172422, 18732246, 7214010, 2394207996)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_24 : checkProfileCanon false 24 6 1 ivs_g6_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_24) (mask := mask_g6_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => subst hi; exact hpT_g6_1_1.symm)
    (by intro i hi; unfold mask_g6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_24_0.symm | inr hi => subst hi; exact hst_g6_1_24_1.symm)
    (by decide +kernel)

private theorem hst_g6_1_25_0 : statsWU 280 94 46 = (538902, 87668301, 32791524, 16823905539) := groupStats_280_94_46
private theorem hst_g6_1_25_1 : statsWU 185 65 30 = (171306, 18524670, 7165960, 2355598860) := groupStats_185_65_30
private theorem hst_g6_1_25_10 : statsWU 155 52 24 = (94250, 8485400, 3155050, 902403150) := groupStats_155_52_24
private def ivs_g6_1_25 : List AQInterval := [⟨0, 303, 4, 3268969, 3778141, 83802942633, 83055170901, 0⟩, ⟨0, 303, 4, 3778142, 3894375, 0, 0, 0⟩, ⟨10, 176, 2, 3894376, 4312480, 0, 0, 0⟩, ⟨1, 204, 2, 4312481, 5141784, 33254090778, 33127204020, 0⟩, ⟨1, 203, 2, 5141785, 5204070, 0, 0, 0⟩, ⟨1, 215, 2, 5204071, 6000000, 0, 0, 0⟩]
private def mask_g6_1_25 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 10)))
private def pSt_g6_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (538902, 87668301, 32791524, 16823905539)
  | 1 => (171306, 18524670, 7165960, 2355598860)
  | 10 => (94250, 8485400, 3155050, 902403150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_25 : checkProfileCanon false 25 6 1 ivs_g6_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_25) (mask := mask_g6_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_1.symm | inr hi => subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_25_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_25_1.symm | inr hi => subst hi; exact hst_g6_1_25_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_26_0 : statsWU 279 94 46 = (536599, 87023461, 32647610, 16643350339) := groupStats_279_94_46
private theorem hst_g6_1_26_1 : statsWU 184 65 30 = (170190, 18318210, 7117910, 2317403760) := groupStats_184_65_30
private theorem hst_g6_1_26_11 : statsWU 258 82 42 = (384552, 57231363, 20441288, 10096763355) := groupStats_258_82_42
private def ivs_g6_1_26 : List AQInterval := [⟨0, 305, 4, 3400040, 3958976, 0, 0, 0⟩, ⟨0, 308, 4, 3958977, 4068275, 0, 0, 0⟩, ⟨11, 275, 3, 4068276, 4558352, 0, 0, 0⟩, ⟨1, 207, 2, 4558353, 5466875, 9474893327, 9351968629, 0⟩, ⟨1, 207, 2, 5466876, 5505430, 0, 0, 0⟩, ⟨1, 215, 2, 5505431, 6000000, 0, 0, 0⟩]
private def mask_g6_1_26 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g6_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (536599, 87023461, 32647610, 16643350339)
  | 1 => (170190, 18318210, 7117910, 2317403760)
  | 11 => (384552, 57231363, 20441288, 10096763355)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_26 : checkProfileCanon false 26 6 1 ivs_g6_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_26) (mask := mask_g6_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_1.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_26_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_26_1.symm | inr hi => subst hi; exact hst_g6_1_26_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_27_0 : statsWU 278 94 46 = (534296, 86380924, 32503696, 16464082516) := groupStats_278_94_46
private def ivs_g6_1_27 : List AQInterval := [⟨0, 310, 4, 3531111, 4116777, 0, 0, 0⟩, ⟨0, 291, 3, 4116778, 4477835, 224478648306, 223914176238, 0⟩, ⟨0, 292, 3, 4477836, 4751286, 56625932632, 56115762224, 0⟩, ⟨0, 305, 3, 4751287, 5602858, 0, 0, 0⟩, ⟨0, 313, 3, 5602859, 6000000, 0, 0, 0⟩]
private def mask_g6_1_27 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (534296, 86380924, 32503696, 16464082516)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_27 : checkProfileCanon false 27 6 1 ivs_g6_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_27) (mask := mask_g6_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_27_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_28_0 : statsWU 277 94 46 = (531993, 85740690, 32359782, 16286097464) := groupStats_277_94_46
private def ivs_g6_1_28 : List AQInterval := [⟨0, 315, 4, 3662182, 4221769, 0, 0, 0⟩, ⟨0, 294, 3, 4221770, 4709544, 195000248306, 194439433402, 0⟩, ⟨0, 294, 3, 4709545, 4890457, 22456340372, 21953481910, 0⟩, ⟨0, 308, 3, 4890458, 5755583, 0, 0, 0⟩, ⟨0, 313, 3, 5755584, 5998519, 0, 0, 0⟩, ⟨0, 314, 3, 5998520, 6000000, 0, 0, 0⟩]
private def mask_g6_1_28 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (531993, 85740690, 32359782, 16286097464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_28 : checkProfileCanon false 28 6 1 ivs_g6_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_28) (mask := mask_g6_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_28_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_29_0 : statsWU 276 94 46 = (529690, 85102759, 32215868, 16109390577) := groupStats_276_94_46
private def ivs_g6_1_29 : List AQInterval := [⟨0, 315, 4, 3793253, 4187559, 0, 0, 0⟩, ⟨0, 292, 3, 4187560, 4591828, 185345863497, 184792277169, 0⟩, ⟨0, 293, 3, 4591829, 4785096, 17771548120, 17272346822, 0⟩, ⟨0, 293, 3, 4785097, 4795216, 61198724901, 60684917973, 0⟩, ⟨0, 306, 3, 4795217, 5639850, 0, 0, 0⟩, ⟨0, 314, 3, 5639851, 6000000, 0, 0, 0⟩]
private def mask_g6_1_29 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529690, 85102759, 32215868, 16109390577)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_29 : checkProfileCanon false 29 6 1 ivs_g6_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_29) (mask := mask_g6_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_29_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_30_0 : statsWU 275 94 46 = (527387, 84467131, 32071954, 15933957249) := groupStats_275_94_46
private theorem hst_g6_1_30_8 : statsWU 187 74 35 = (217440, 24179640, 10329930, 3128027640) := groupStats_187_74_35
private def ivs_g6_1_30 : List AQInterval := [⟨0, 314, 4, 3924324, 4134223, 0, 0, 0⟩, ⟨8, 204, 2, 4134224, 5145668, 67660416204, 67499655024, 0⟩, ⟨0, 314, 3, 5145669, 6000000, 0, 0, 0⟩]
private def mask_g6_1_30 (i : Nat) : Bool := (i == 0) || (((i == 8)))
private def pSt_g6_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (527387, 84467131, 32071954, 15933957249)
  | 8 => (217440, 24179640, 10329930, 3128027640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_30 : checkProfileCanon false 30 6 1 ivs_g6_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_30) (mask := mask_g6_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => subst hi; exact hpT_g6_1_8.symm)
    (by intro i hi; unfold mask_g6_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_30_0.symm | inr hi => subst hi; exact hst_g6_1_30_8.symm)
    (by decide +kernel)

private theorem hst_g6_1_31_1 : statsWU 179 65 30 = (164610, 17302650, 6877660, 2132560680) := groupStats_179_65_30
private theorem hst_g6_1_31_11 : statsWU 253 82 42 = (375732, 54973443, 19960563, 9518718195) := groupStats_253_82_42
private def ivs_g6_1_31 : List AQInterval := [⟨11, 275, 3, 4055395, 4338554, 46635004556, 46230556042, 0⟩, ⟨11, 275, 3, 4338555, 4454858, 7457040680, 7074710227, 0⟩, ⟨1, 205, 2, 4454859, 5229545, 19202893327, 19078761749, 0⟩, ⟨1, 216, 2, 5229546, 6000000, 0, 0, 0⟩]
private def mask_g6_1_31 (i : Nat) : Bool := (i == 1) || ((i == 11))
private def pSt_g6_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (164610, 17302650, 6877660, 2132560680)
  | 11 => (375732, 54973443, 19960563, 9518718195)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_31 : checkProfileCanon false 31 6 1 ivs_g6_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_31) (mask := mask_g6_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_1.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_31_1.symm | inr hi => subst hi; exact hst_g6_1_31_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_32_1 : statsWU 178 65 30 = (163494, 17102886, 6829610, 2096802924) := groupStats_178_65_30
private def ivs_g6_1_32 : List AQInterval := [⟨1, 200, 2, 4186466, 4621267, 51964490778, 51835282761, 0⟩, ⟨1, 200, 2, 4621268, 4813972, 0, 0, 0⟩, ⟨1, 209, 2, 4813973, 5597538, 0, 0, 0⟩, ⟨1, 216, 2, 5597539, 6000000, 0, 0, 0⟩]
private def mask_g6_1_32 (i : Nat) : Bool := (i == 1)
private def pSt_g6_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163494, 17102886, 6829610, 2096802924)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_32 : checkProfileCanon false 32 6 1 ivs_g6_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_32) (mask := mask_g6_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_1.symm)
    (by intro i hi; unfold mask_g6_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_32_1.symm)
    (by decide +kernel)

private theorem hst_g6_1_33_1 : statsWU 177 65 30 = (162378, 16904238, 6781560, 2061443580) := groupStats_177_65_30
private def ivs_g6_1_33 : List AQInterval := [⟨1, 204, 2, 4317537, 4968998, 45308485711, 45178091855, 0⟩, ⟨1, 204, 2, 4968999, 5206464, 0, 0, 0⟩, ⟨1, 216, 2, 5206465, 6000000, 0, 0, 0⟩]
private def mask_g6_1_33 (i : Nat) : Bool := (i == 1)
private def pSt_g6_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162378, 16904238, 6781560, 2061443580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_33 : checkProfileCanon false 33 6 1 ivs_g6_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_33) (mask := mask_g6_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_1.symm)
    (by intro i hi; unfold mask_g6_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_33_1.symm)
    (by decide +kernel)

private theorem hst_g6_1_34_2 : statsWU 266 87 42 = (442083, 68085727, 24901085, 12398937727) := groupStats_266_87_42
private def ivs_g6_1_34 : List AQInterval := [⟨2, 293, 3, 4448608, 4723104, 108424432453, 107947464743, 0⟩, ⟨2, 293, 3, 4723105, 4861722, 0, 0, 0⟩, ⟨2, 303, 3, 4861723, 5473691, 1790845748, 1332385384, 0⟩, ⟨2, 315, 3, 5473692, 5966851, 0, 0, 0⟩, ⟨2, 317, 3, 5966852, 6000000, 0, 0, 0⟩]
private def mask_g6_1_34 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (442083, 68085727, 24901085, 12398937727)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_34 : checkProfileCanon false 34 6 1 ivs_g6_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_34) (mask := mask_g6_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_34_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_35_2 : statsWU 265 87 42 = (440105, 67559579, 24786748, 12258982359) := groupStats_265_87_42
private def ivs_g6_1_35 : List AQInterval := [⟨2, 297, 3, 4579679, 4978465, 86526825826, 86049943868, 0⟩, ⟨2, 297, 3, 4978466, 5123033, 0, 0, 0⟩, ⟨2, 308, 3, 5123034, 5689199, 0, 0, 0⟩, ⟨2, 317, 3, 5689200, 6000000, 0, 0, 0⟩]
private def mask_g6_1_35 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (440105, 67559579, 24786748, 12258982359)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_35 : checkProfileCanon false 35 6 1 ivs_g6_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_35) (mask := mask_g6_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_35_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_36_2 : statsWU 264 87 42 = (438127, 67035409, 24672411, 12120077309) := groupStats_264_87_42
private def ivs_g6_1_36 : List AQInterval := [⟨2, 301, 3, 4710750, 5212525, 64597219214, 64120432933, 0⟩, ⟨2, 301, 3, 5212526, 5341442, 0, 0, 0⟩, ⟨2, 312, 3, 5341443, 5836258, 0, 0, 0⟩, ⟨2, 318, 3, 5836259, 5996663, 0, 0, 0⟩, ⟨2, 319, 3, 5996664, 6000000, 0, 0, 0⟩]
private def mask_g6_1_36 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (438127, 67035409, 24672411, 12120077309)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_36 : checkProfileCanon false 36 6 1 ivs_g6_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_36) (mask := mask_g6_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_36_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_37_1 : statsWU 173 65 30 = (157914, 16120806, 6589360, 1923945684) := groupStats_173_65_30
private def ivs_g6_1_37 : List AQInterval := [⟨1, 214, 2, 4841821, 5813057, 6406080691, 6278520224, 0⟩, ⟨1, 214, 2, 5813058, 5854644, 0, 0, 0⟩, ⟨1, 217, 2, 5854645, 6000000, 0, 0, 0⟩]
private def mask_g6_1_37 (i : Nat) : Bool := (i == 1)
private def pSt_g6_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (157914, 16120806, 6589360, 1923945684)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_37 : checkProfileCanon false 37 6 1 ivs_g6_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_37) (mask := mask_g6_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_1.symm)
    (by intro i hi; unfold mask_g6_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_37_1.symm)
    (by decide +kernel)

private theorem hst_g6_1_38_1 : statsWU 172 65 30 = (156798, 15927738, 6541310, 1890544920) := groupStats_172_65_30
private def ivs_g6_1_38 : List AQInterval := [⟨1, 216, 2, 4972892, 5947387, 0, 0, 0⟩, ⟨1, 218, 2, 5947388, 6000000, 0, 0, 0⟩]
private def mask_g6_1_38 (i : Nat) : Bool := (i == 1)
private def pSt_g6_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (156798, 15927738, 6541310, 1890544920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_38 : checkProfileCanon false 38 6 1 ivs_g6_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_38) (mask := mask_g6_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_1.symm)
    (by intro i hi; unfold mask_g6_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_38_1.symm)
    (by decide +kernel)

private theorem hst_g6_1_39_1 : statsWU 171 65 30 = (155682, 15735786, 6493260, 1857529176) := groupStats_171_65_30
private def ivs_g6_1_39 : List AQInterval := [⟨1, 218, 2, 5103963, 6000000, 0, 0, 0⟩]
private def mask_g6_1_39 (i : Nat) : Bool := (i == 1)
private def pSt_g6_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (155682, 15735786, 6493260, 1857529176)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_39 : checkProfileCanon false 39 6 1 ivs_g6_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_39) (mask := mask_g6_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_1.symm)
    (by intro i hi; unfold mask_g6_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_39_1.symm)
    (by decide +kernel)

private theorem hst_g6_1_40_1 : statsWU 170 65 30 = (154566, 15544950, 6445210, 1824896220) := groupStats_170_65_30
private def ivs_g6_1_40 : List AQInterval := [⟨1, 218, 2, 5235034, 6000000, 0, 0, 0⟩]
private def mask_g6_1_40 (i : Nat) : Bool := (i == 1)
private def pSt_g6_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (154566, 15544950, 6445210, 1824896220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_40 : checkProfileCanon false 40 6 1 ivs_g6_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_40) (mask := mask_g6_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_1.symm)
    (by intro i hi; unfold mask_g6_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_40_1.symm)
    (by decide +kernel)

private theorem hst_g6_1_41_1 : statsWU 169 65 30 = (153450, 15355230, 6397160, 1792643820) := groupStats_169_65_30
private def ivs_g6_1_41 : List AQInterval := [⟨1, 219, 2, 5366105, 6000000, 0, 0, 0⟩]
private def mask_g6_1_41 (i : Nat) : Bool := (i == 1)
private def pSt_g6_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (153450, 15355230, 6397160, 1792643820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_41 : checkProfileCanon false 41 6 1 ivs_g6_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_41) (mask := mask_g6_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_1.symm)
    (by intro i hi; unfold mask_g6_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_41_1.symm)
    (by decide +kernel)

theorem groupLo_6_1_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 6 1 ivs = true := by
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
  | _ + 42 => omega

end Koala7000.Anchor25QCert
