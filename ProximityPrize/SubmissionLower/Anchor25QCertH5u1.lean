import ProximityPrize.SubmissionLower.RouteStats7039AG11
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup48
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

private abbrev pB_g5_1_0 := baseRank_95_46
private abbrev pT_g5_1_0 := tailRank_95_46
private theorem hpT_g5_1_0 : buildWUTables 95 46 = (pB_g5_1_0, pT_g5_1_0) := rank_eq_95_46
private abbrev pB_g5_1_1 := baseRank_66_30
private abbrev pT_g5_1_1 := tailRank_66_30
private theorem hpT_g5_1_1 : buildWUTables 66 30 = (pB_g5_1_1, pT_g5_1_1) := rank_eq_66_30
private abbrev pB_g5_1_2 := baseRank_88_42
private abbrev pT_g5_1_2 := tailRank_88_42
private theorem hpT_g5_1_2 : buildWUTables 88 42 = (pB_g5_1_2, pT_g5_1_2) := rank_eq_88_42
private abbrev pB_g5_1_7 := baseRank_78_37
private abbrev pT_g5_1_7 := tailRank_78_37
private theorem hpT_g5_1_7 : buildWUTables 78 37 = (pB_g5_1_7, pT_g5_1_7) := rank_eq_78_37
private abbrev pB_g5_1_9 := baseRank_66_31
private abbrev pT_g5_1_9 := tailRank_66_31
private theorem hpT_g5_1_9 : buildWUTables 66 31 = (pB_g5_1_9, pT_g5_1_9) := rank_eq_66_31
private abbrev pB_g5_1_11 := baseRank_83_42
private abbrev pT_g5_1_11 := tailRank_83_42
private theorem hpT_g5_1_11 : buildWUTables 83 42 = (pB_g5_1_11, pT_g5_1_11) := rank_eq_83_42
private abbrev pB_g5_1_18 := baseRank_86_42
private abbrev pT_g5_1_18 := tailRank_86_42
private theorem hpT_g5_1_18 : buildWUTables 86 42 = (pB_g5_1_18, pT_g5_1_18) := rank_eq_86_42
private abbrev pB_g5_1_35 := baseRank_80_39
private abbrev pT_g5_1_35 := tailRank_80_39
private theorem hpT_g5_1_35 : buildWUTables 80 39 = (pB_g5_1_35, pT_g5_1_35) := rank_eq_80_39
private abbrev pB_g5_1_36 := baseRank_87_43
private abbrev pT_g5_1_36 := tailRank_87_43
private theorem hpT_g5_1_36 : buildWUTables 87 43 = (pB_g5_1_36, pT_g5_1_36) := rank_eq_87_43
private abbrev pB_g5_1_37 := baseRank_94_46
private abbrev pT_g5_1_37 := tailRank_94_46
private theorem hpT_g5_1_37 : buildWUTables 94 46 = (pB_g5_1_37, pT_g5_1_37) := rank_eq_94_46
private abbrev pB_g5_1_21 := baseRank_86_41
private abbrev pT_g5_1_21 := tailRank_86_41
private theorem hpT_g5_1_21 : buildWUTables 86 41 = (pB_g5_1_21, pT_g5_1_21) := rank_eq_86_41
private abbrev pB_g5_1_28 := baseRank_117_58
private abbrev pT_g5_1_28 := tailRank_117_58
private theorem hpT_g5_1_28 : buildWUTables 117 58 = (pB_g5_1_28, pT_g5_1_28) := rank_eq_117_58
private def pTbl_g5_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 21 => (pB_g5_1_21, pT_g5_1_21)
  | 28 => (pB_g5_1_28, pT_g5_1_28)
  | 0 => (pB_g5_1_0, pT_g5_1_0)
  | 1 => (pB_g5_1_1, pT_g5_1_1)
  | 2 => (pB_g5_1_2, pT_g5_1_2)
  | 7 => (pB_g5_1_7, pT_g5_1_7)
  | 9 => (pB_g5_1_9, pT_g5_1_9)
  | 11 => (pB_g5_1_11, pT_g5_1_11)
  | 18 => (pB_g5_1_18, pT_g5_1_18)
  | 35 => (pB_g5_1_35, pT_g5_1_35)
  | 36 => (pB_g5_1_36, pT_g5_1_36)
  | 37 => (pB_g5_1_37, pT_g5_1_37)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g5_1_4_2 : statsWU 296 88 42 = (511313, 86581661, 29201515, 17474574479) := groupStats_296_88_42
private def ivs_g5_1_4 : List AQInterval := [⟨2, 248, 8, 517635, 549537, 143142337926, 141829535547, 0⟩, ⟨2, 250, 8, 549538, 1088195, 78867242538, 77603945265, 0⟩, ⟨2, 250, 8, 1088196, 1159509, 0, 0, 0⟩, ⟨2, 264, 7, 1159510, 1801320, 0, 0, 0⟩, ⟨2, 266, 3, 1801321, 6560000, 0, 0, 0⟩]
private def mask_g5_1_4 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (511313, 86581661, 29201515, 17474574479)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_4 : checkProfileCanon true 4 5 1 ivs_g5_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_4) (mask := mask_g5_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_4_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_5_2 : statsWU 295 88 42 = (509292, 85983445, 29083394, 17297502543) := groupStats_295_88_42
private def ivs_g5_1_5 : List AQInterval := [⟨2, 256, 8, 648706, 794083, 84937537926, 83631956580, 0⟩, ⟨2, 259, 8, 794084, 1306174, 0, 0, 0⟩, ⟨2, 261, 6, 1306175, 2064921, 86938591943, 86051207221, 0⟩, ⟨2, 261, 6, 2064922, 2110718, 0, 0, 0⟩, ⟨2, 267, 3, 2110719, 6560000, 0, 0, 0⟩]
private def mask_g5_1_5 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (509292, 85983445, 29083394, 17297502543)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_5 : checkProfileCanon true 5 5 1 ivs_g5_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_5) (mask := mask_g5_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_5_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_6_2 : statsWU 294 88 42 = (507271, 85387250, 28965273, 17121625018) := groupStats_294_88_42
private def ivs_g5_1_6 : List AQInterval := [⟨2, 259, 8, 779777, 1166105, 0, 0, 0⟩, ⟨2, 267, 7, 1166106, 1773667, 54822844895, 53722266409, 0⟩, ⟨2, 268, 7, 1773668, 1843754, 0, 0, 0⟩, ⟨2, 222, 2, 1843755, 6560000, 0, 0, 0⟩]
private def mask_g5_1_6 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (507271, 85387250, 28965273, 17121625018)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_6 : checkProfileCanon true 6 5 1 ivs_g5_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_6) (mask := mask_g5_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_6_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_7_11 : statsWU 277 83 42 = (427119, 67746973, 23019276, 12800471383) := groupStats_277_83_42
private def ivs_g5_1_7 : List AQInterval := [⟨11, 251, 7, 910848, 1542916, 0, 0, 0⟩, ⟨11, 252, 7, 1542917, 1560197, 0, 0, 0⟩, ⟨11, 246, 5, 1560198, 2450051, 41422482000, 40811613336, 0⟩, ⟨11, 248, 5, 2450052, 2574613, 0, 0, 0⟩, ⟨11, 263, 3, 2574614, 6560000, 0, 0, 0⟩]
private def mask_g5_1_7 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (427119, 67746973, 23019276, 12800471383)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_7 : checkProfileCanon true 7 5 1 ivs_g5_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_7) (mask := mask_g5_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_7_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_8_2 : statsWU 292 88 42 = (503229, 84200923, 28729031, 16773437033) := groupStats_292_88_42
private theorem hst_g5_1_8_11 : statsWU 276 83 42 = (425313, 67246711, 22919645, 12661898809) := groupStats_276_83_42
private def ivs_g5_1_8 : List AQInterval := [⟨11, 253, 7, 1041919, 1121639, 0, 0, 0⟩, ⟨2, 266, 7, 1121640, 1665113, 51907660319, 50813566828, 0⟩, ⟨2, 267, 7, 1665114, 1748520, 0, 0, 0⟩, ⟨11, 253, 5, 1748521, 2703874, 22616461761, 22001291205, 0⟩, ⟨11, 253, 5, 2703875, 2733582, 0, 0, 0⟩, ⟨11, 264, 3, 2733583, 6560000, 0, 0, 0⟩]
private def mask_g5_1_8 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g5_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (503229, 84200923, 28729031, 16773437033)
  | 11 => (425313, 67246711, 22919645, 12661898809)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_8 : checkProfileCanon true 8 5 1 ivs_g5_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_8) (mask := mask_g5_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_2.symm | inr hi => subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_8_2.symm | inr hi => subst hi; exact hst_g5_1_8_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_9_2 : statsWU 291 88 42 = (501208, 83610791, 28610910, 16601118489) := groupStats_291_88_42
private def ivs_g5_1_9 : List AQInterval := [⟨2, 269, 7, 1172990, 1334239, 56208414161, 55095462376, 0⟩, ⟨2, 272, 7, 1334240, 1817238, 0, 0, 0⟩, ⟨2, 264, 5, 1817239, 2617544, 116094199191, 115364874858, 0⟩, ⟨2, 264, 5, 2617545, 2686331, 0, 0, 0⟩, ⟨2, 227, 2, 2686332, 6560000, 0, 0, 0⟩]
private def mask_g5_1_9 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (501208, 83610791, 28610910, 16601118489)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_9 : checkProfileCanon true 9 5 1 ivs_g5_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_9) (mask := mask_g5_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_9_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_10_2 : statsWU 290 88 42 = (499187, 83022680, 28492789, 16429978188) := groupStats_290_88_42
private def ivs_g5_1_10 : List AQInterval := [⟨2, 274, 7, 1304061, 1557041, 0, 0, 0⟩, ⟨2, 270, 6, 1557042, 2142256, 107834471574, 106896707949, 0⟩, ⟨2, 271, 6, 2142257, 2278476, 0, 0, 0⟩, ⟨2, 230, 2, 2278477, 4584497, 548380104360, 548035901787, 0⟩, ⟨2, 230, 2, 4584498, 6560000, 0, 0, 0⟩]
private def mask_g5_1_10 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (499187, 83022680, 28492789, 16429978188)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_10 : checkProfileCanon true 10 5 1 ivs_g5_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_10) (mask := mask_g5_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_10_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_11_11 : statsWU 273 83 42 = (419895, 65756761, 22620752, 12252158947) := groupStats_273_83_42
private theorem hst_g5_1_11_35 : statsWU 288 80 39 = (418320, 68369140, 21765020, 13393862860) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 80 39 = (67200, 3763060, 3101320, 228267340)) (by decide +kernel : tailPlate 80 39 = (1680, 89300)) (by decide +kernel)
private def ivs_g5_1_11 : List AQInterval := [⟨35, 269, 6, 1435132, 2396555, 24410808450, 23617134387, 0⟩, ⟨11, 258, 4, 2396556, 3727575, 50090765361, 49590670416, 0⟩, ⟨11, 273, 3, 3727576, 6560000, 0, 0, 0⟩]
private def mask_g5_1_11 (i : Nat) : Bool := (i == 11) || (((i == 35)))
private def pSt_g5_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (419895, 65756761, 22620752, 12252158947)
  | 35 => (418320, 68369140, 21765020, 13393862860)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_11 : checkProfileCanon true 11 5 1 ivs_g5_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_11) (mask := mask_g5_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_11.symm | inr hi => subst hi; exact hpT_g5_1_35.symm)
    (by intro i hi; unfold mask_g5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_11_11.symm | inr hi => subst hi; exact hst_g5_1_11_35.symm)
    (by decide +kernel)

private theorem hst_g5_1_12_35 : statsWU 287 80 39 = (416640, 67885300, 21675720, 13254516940) := groupStats_287_80_39
private def ivs_g5_1_12 : List AQInterval := [⟨35, 272, 6, 1566203, 1619015, 28730774657, 27923148823, 0⟩, ⟨35, 273, 6, 1619016, 2450927, 0, 0, 0⟩, ⟨35, 274, 6, 2450928, 2475791, 0, 0, 0⟩, ⟨35, 226, 2, 2475792, 5622602, 411148222884, 410868099684, 0⟩, ⟨35, 226, 2, 5622603, 6560000, 0, 0, 0⟩]
private def mask_g5_1_12 (i : Nat) : Bool := (i == 35)
private def pSt_g5_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 35 => (416640, 67885300, 21675720, 13254516940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_12 : checkProfileCanon true 12 5 1 ivs_g5_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_12) (mask := mask_g5_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_35.symm)
    (by intro i hi; unfold mask_g5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_12_35.symm)
    (by decide +kernel)

private theorem hst_g5_1_13_9 : statsWU 178 66 31 = (168192, 17632992, 7138208, 2163537888) := groupStats_178_66_31
private theorem hst_g5_1_13_36 : statsWU 290 87 43 = (490050, 81389220, 27687990, 16099538070) := groupStats_290_87_43
private def ivs_g5_1_13 : List AQInterval := [⟨36, 282, 6, 1697274, 2438736, 66499626486, 65550902088, 0⟩, ⟨36, 282, 6, 2438737, 2593054, 0, 0, 0⟩, ⟨9, 131, 1, 2593055, 6560000, 168153492420, 168089921604, 0⟩]
private def mask_g5_1_13 (i : Nat) : Bool := (i == 9) || ((i == 36))
private def pSt_g5_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (168192, 17632992, 7138208, 2163537888)
  | 36 => (490050, 81389220, 27687990, 16099538070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_13 : checkProfileCanon true 13 5 1 ivs_g5_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_13) (mask := mask_g5_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_9.symm | inr hi => subst hi; exact hpT_g5_1_36.symm)
    (by intro i hi; unfold mask_g5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_13_9.symm | inr hi => subst hi; exact hst_g5_1_13_36.symm)
    (by decide +kernel)

private theorem hst_g5_1_14_2 : statsWU 286 88 42 = (491103, 80690446, 28020305, 15757118574) := groupStats_286_88_42
private theorem hst_g5_1_14_36 : statsWU 289 87 43 = (488070, 80815020, 27573480, 15933020070) := groupStats_289_87_43
private def ivs_g5_1_14 : List AQInterval := [⟨36, 287, 6, 1828345, 2601702, 7045539489, 6107734179, 0⟩, ⟨2, 271, 4, 2601703, 3696015, 121729772816, 121148078491, 0⟩, ⟨2, 234, 2, 3696016, 6560000, 0, 0, 0⟩]
private def mask_g5_1_14 (i : Nat) : Bool := (i == 2) || (((i == 36)))
private def pSt_g5_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (491103, 80690446, 28020305, 15757118574)
  | 36 => (488070, 80815020, 27573480, 15933020070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_14 : checkProfileCanon true 14 5 1 ivs_g5_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_14) (mask := mask_g5_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_2.symm | inr hi => subst hi; exact hpT_g5_1_36.symm)
    (by intro i hi; unfold mask_g5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_14_2.symm | inr hi => subst hi; exact hst_g5_1_14_36.symm)
    (by decide +kernel)

private theorem hst_g5_1_15_28 : statsWU 362 117 58 = (1077930, 225590630, 81810580, 55857579760) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 117 58 = (207090, 17024450, 14030200, 1514406100)) (by decide +kernel : tailPlate 117 58 = (3540, 275530)) (by decide +kernel)
private theorem hst_g5_1_15_37 : statsWU 291 94 46 = (564235, 94913539, 34374578, 18896296937) := groupStats_291_94_46
private def ivs_g5_1_15 : List AQInterval := [⟨28, 369, 8, 1959416, 2022239, 0, 0, 0⟩, ⟨37, 294, 6, 2022240, 3016731, 18944516045, 17876635273, 0⟩, ⟨37, 241, 2, 3016732, 6560000, 549474411360, 549093152013, 0⟩]
private def mask_g5_1_15 (i : Nat) : Bool := (i == 28) || (((i == 37)))
private def pSt_g5_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 28 => (1077930, 225590630, 81810580, 55857579760)
  | 37 => (564235, 94913539, 34374578, 18896296937)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_15 : checkProfileCanon true 15 5 1 ivs_g5_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_15) (mask := mask_g5_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_28.symm | inr hi => subst hi; exact hpT_g5_1_37.symm)
    (by intro i hi; unfold mask_g5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_15_28.symm | inr hi => subst hi; exact hst_g5_1_15_37.symm)
    (by decide +kernel)

private theorem hst_g5_1_16_0 : statsWU 289 95 46 = (569875, 95420575, 35060120, 18881369925) := groupStats_289_95_46
private def ivs_g5_1_16 : List AQInterval := [⟨0, 296, 6, 2090487, 2694900, 0, 0, 0⟩, ⟨0, 298, 6, 2694901, 2745881, 0, 0, 0⟩, ⟨0, 276, 4, 2745882, 3766524, 128116777412, 127456715287, 0⟩, ⟨0, 278, 4, 3766525, 3954377, 0, 0, 0⟩, ⟨0, 287, 3, 3954378, 6560000, 0, 0, 0⟩]
private def mask_g5_1_16 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (569875, 95420575, 35060120, 18881369925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_16 : checkProfileCanon true 16 5 1 ivs_g5_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_16) (mask := mask_g5_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_16_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_17_0 : statsWU 288 95 46 = (567525, 94741425, 34911741, 18685095575) := groupStats_288_95_46
private theorem hst_g5_1_17_11 : statsWU 267 83 42 = (409059, 62825623, 22022966, 11459254513) := groupStats_267_83_42
private theorem hst_g5_1_17_21 : statsWU 257 86 41 = (415380, 61994821, 23098957, 10919558545) := groupStats_257_86_41
private def ivs_g5_1_17 : List AQInterval := [⟨0, 300, 6, 2221558, 2276205, 0, 0, 0⟩, ⟨21, 265, 5, 2276206, 2700051, 32746309465, 32068666592, 0⟩, ⟨11, 264, 4, 2700052, 3819371, 35784749178, 35281069323, 0⟩, ⟨11, 242, 2, 3819372, 6560000, 0, 0, 0⟩]
private def mask_g5_1_17 (i : Nat) : Bool := (i == 0) || ((i == 11) || (((i == 21))))
private def pSt_g5_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (567525, 94741425, 34911741, 18685095575)
  | 11 => (409059, 62825623, 22022966, 11459254513)
  | 21 => (415380, 61994821, 23098957, 10919558545)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_17 : checkProfileCanon true 17 5 1 ivs_g5_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_17) (mask := mask_g5_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_11.symm | inr hi => subst hi; exact hpT_g5_1_21.symm)
    (by intro i hi; unfold mask_g5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_17_11.symm | inr hi => subst hi; exact hst_g5_1_17_21.symm)
    (by decide +kernel)

private theorem hst_g5_1_18_18 : statsWU 256 86 42 = (414090, 61594275, 23043184, 10808750685) := groupStats_256_86_42
private def ivs_g5_1_18 : List AQInterval := [⟨18, 270, 5, 2352629, 3241033, 8619104740, 7945017002, 0⟩, ⟨18, 271, 5, 3241034, 3292406, 0, 0, 0⟩, ⟨18, 223, 2, 3292407, 5751201, 320162609256, 319888363641, 0⟩, ⟨18, 222, 2, 5751202, 6560000, 0, 0, 0⟩]
private def mask_g5_1_18 (i : Nat) : Bool := (i == 18)
private def pSt_g5_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 18 => (414090, 61594275, 23043184, 10808750685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_18 : checkProfileCanon true 18 5 1 ivs_g5_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_18) (mask := mask_g5_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_18.symm)
    (by intro i hi; unfold mask_g5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_18_18.symm)
    (by decide +kernel)

private theorem hst_g5_1_19_7 : statsWU 204 78 37 = (264936, 31976525, 13290348, 4502994433) := groupStats_204_78_37
private def ivs_g5_1_19 : List AQInterval := [⟨7, 221, 4, 2483700, 3801999, 37995900973, 37634273276, 0⟩, ⟨7, 220, 4, 3802000, 3982810, 0, 0, 0⟩, ⟨7, 233, 3, 3982811, 6560000, 0, 0, 0⟩]
private def mask_g5_1_19 (i : Nat) : Bool := (i == 7)
private def pSt_g5_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (264936, 31976525, 13290348, 4502994433)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_19 : checkProfileCanon true 19 5 1 ivs_g5_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_19) (mask := mask_g5_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_7.symm)
    (by intro i hi; unfold mask_g5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_19_7.symm)
    (by decide +kernel)

private theorem hst_g5_1_20_2 : statsWU 280 88 42 = (478977, 77252725, 27311579, 14782489303) := groupStats_280_88_42
private theorem hst_g5_1_20_37 : statsWU 286 94 46 = (552720, 91585704, 33655008, 17934529592) := groupStats_286_94_46
private def ivs_g5_1_20 : List AQInterval := [⟨37, 298, 5, 2614771, 3767600, 87386557159, 86485307609, 0⟩, ⟨2, 280, 3, 3767601, 5552926, 203147679178, 202677509696, 0⟩, ⟨2, 303, 3, 5552927, 6560000, 0, 0, 0⟩]
private def mask_g5_1_20 (i : Nat) : Bool := (i == 2) || (((i == 37)))
private def pSt_g5_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (478977, 77252725, 27311579, 14782489303)
  | 37 => (552720, 91585704, 33655008, 17934529592)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_20 : checkProfileCanon true 20 5 1 ivs_g5_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_20) (mask := mask_g5_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_2.symm | inr hi => subst hi; exact hpT_g5_1_37.symm)
    (by intro i hi; unfold mask_g5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_20_2.symm | inr hi => subst hi; exact hst_g5_1_20_37.symm)
    (by decide +kernel)

private theorem hst_g5_1_21_2 : statsWU 279 88 42 = (476956, 76686845, 27193458, 14624042903) := groupStats_279_88_42
private def ivs_g5_1_21 : List AQInterval := [⟨2, 297, 5, 2745842, 3393989, 0, 0, 0⟩, ⟨2, 298, 5, 3393990, 3425257, 0, 0, 0⟩, ⟨2, 296, 4, 3425258, 4678470, 25275292170, 24673547757, 0⟩, ⟨2, 296, 4, 4678471, 4713388, 0, 0, 0⟩, ⟨2, 292, 3, 4713389, 6560000, 0, 0, 0⟩]
private def mask_g5_1_21 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (476956, 76686845, 27193458, 14624042903)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_21 : checkProfileCanon true 21 5 1 ivs_g5_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_21) (mask := mask_g5_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_21_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_22_0 : statsWU 283 95 46 = (555775, 91380925, 34169846, 17723969075) := groupStats_283_95_46
private def ivs_g5_1_22 : List AQInterval := [⟨0, 310, 5, 2876913, 3763657, 14176896980, 13260838933, 0⟩, ⟨0, 310, 5, 3763658, 3790043, 0, 0, 0⟩, ⟨0, 281, 3, 3790044, 5398426, 251134724901, 250597354038, 0⟩, ⟨0, 281, 3, 5398427, 5757897, 0, 0, 0⟩, ⟨0, 294, 3, 5757898, 6558776, 0, 0, 0⟩, ⟨0, 295, 3, 6558777, 6560000, 0, 0, 0⟩]
private def mask_g5_1_22 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (555775, 91380925, 34169846, 17723969075)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_22 : checkProfileCanon true 22 5 1 ivs_g5_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_22) (mask := mask_g5_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_22_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_23_0 : statsWU 282 95 46 = (553425, 90715875, 34021467, 17535759925) := groupStats_282_95_46
private def ivs_g5_1_23 : List AQInterval := [⟨0, 314, 5, 3007984, 3804681, 0, 0, 0⟩, ⟨0, 281, 3, 3804682, 5361396, 251080324901, 250542960787, 0⟩, ⟨0, 281, 3, 5361397, 5718936, 0, 0, 0⟩, ⟨0, 295, 3, 5718937, 6560000, 0, 0, 0⟩]
private def mask_g5_1_23 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (553425, 90715875, 34021467, 17535759925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_23 : checkProfileCanon true 23 5 1 ivs_g5_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_23) (mask := mask_g5_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_23_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_24_1 : statsWU 186 66 30 = (176638, 19230602, 7492266, 2459782792) := groupStats_186_66_30
private def ivs_g5_1_24 : List AQInterval := [⟨1, 208, 3, 3139055, 3907859, 29004326681, 28812820630, 0⟩, ⟨1, 207, 3, 3907860, 4023113, 0, 0, 0⟩, ⟨1, 196, 2, 4023114, 5662075, 50831706205, 50708763245, 0⟩, ⟨1, 196, 2, 5662076, 5927132, 0, 0, 0⟩, ⟨1, 205, 2, 5927133, 6560000, 0, 0, 0⟩]
private def mask_g5_1_24 (i : Nat) : Bool := (i == 1)
private def pSt_g5_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (176638, 19230602, 7492266, 2459782792)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_24 : checkProfileCanon true 24 5 1 ivs_g5_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_24) (mask := mask_g5_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_1.symm)
    (by intro i hi; unfold mask_g5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_24_1.symm)
    (by decide +kernel)

private theorem hst_g5_1_25_1 : statsWU 185 66 30 = (175491, 19017260, 7442170, 2420101180) := groupStats_185_66_30
private def ivs_g5_1_25 : List AQInterval := [⟨1, 210, 3, 3270126, 4130052, 0, 0, 0⟩, ⟨1, 211, 3, 4130053, 4180010, 0, 0, 0⟩, ⟨1, 200, 2, 4180011, 5964655, 45202901030, 45078601918, 0⟩, ⟨1, 199, 2, 5964656, 6138509, 0, 0, 0⟩, ⟨1, 205, 2, 6138510, 6560000, 0, 0, 0⟩]
private def mask_g5_1_25 (i : Nat) : Bool := (i == 1)
private def pSt_g5_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (175491, 19017260, 7442170, 2420101180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_25 : checkProfileCanon true 25 5 1 ivs_g5_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_25) (mask := mask_g5_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_1.symm)
    (by intro i hi; unfold mask_g5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_25_1.symm)
    (by decide +kernel)

private theorem hst_g5_1_26_1 : statsWU 184 66 30 = (174344, 18805065, 7392074, 2380845105) := groupStats_184_66_30
private def ivs_g5_1_26 : List AQInterval := [⟨1, 215, 3, 3401197, 4308690, 0, 0, 0⟩, ⟨1, 199, 2, 4308691, 6109345, 0, 0, 0⟩, ⟨1, 201, 2, 6109346, 6266665, 0, 0, 0⟩, ⟨1, 205, 2, 6266666, 6560000, 0, 0, 0⟩]
private def mask_g5_1_26 (i : Nat) : Bool := (i == 1)
private def pSt_g5_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (174344, 18805065, 7392074, 2380845105)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_26 : checkProfileCanon true 26 5 1 ivs_g5_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_26) (mask := mask_g5_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_1.symm)
    (by intro i hi; unfold mask_g5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_26_1.symm)
    (by decide +kernel)

private theorem hst_g5_1_27_2 : statsWU 273 88 42 = (464830, 73334006, 26484732, 13696947552) := groupStats_273_88_42
private def ivs_g5_1_27 : List AQInterval := [⟨2, 296, 4, 3532268, 4325649, 70043256564, 69421822539, 0⟩, ⟨2, 296, 4, 4325650, 4483389, 0, 0, 0⟩, ⟨2, 290, 3, 4483390, 6263647, 0, 0, 0⟩, ⟨2, 300, 3, 6263648, 6560000, 0, 0, 0⟩]
private def mask_g5_1_27 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (464830, 73334006, 26484732, 13696947552)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_27 : checkProfileCanon true 27 5 1 ivs_g5_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_27) (mask := mask_g5_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_27_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_28_2 : statsWU 272 88 42 = (462809, 72782273, 26366611, 13546324443) := groupStats_272_88_42
private def ivs_g5_1_28 : List AQInterval := [⟨2, 302, 4, 3663339, 4568737, 44340838856, 43715563459, 0⟩, ⟨2, 302, 4, 4568738, 4683159, 0, 0, 0⟩, ⟨2, 258, 2, 4683160, 6560000, 306239295384, 305921569932, 0⟩]
private def mask_g5_1_28 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (462809, 72782273, 26366611, 13546324443)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_28 : checkProfileCanon true 28 5 1 ivs_g5_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_28) (mask := mask_g5_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_28_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_29_2 : statsWU 271 88 42 = (460788, 72232561, 26248490, 13396802779) := groupStats_271_88_42
private def ivs_g5_1_29 : List AQInterval := [⟨2, 306, 4, 3794410, 4744430, 12004838856, 11383575144, 0⟩, ⟨2, 306, 4, 4744431, 4775008, 0, 0, 0⟩, ⟨2, 297, 3, 4775009, 6560000, 0, 0, 0⟩]
private def mask_g5_1_29 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (460788, 72232561, 26248490, 13396802779)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_29 : checkProfileCanon true 29 5 1 ivs_g5_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_29) (mask := mask_g5_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_29_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_30_2 : statsWU 270 88 42 = (458767, 71684870, 26130369, 13248378518) := groupStats_270_88_42
private def ivs_g5_1_30 : List AQInterval := [⟨2, 309, 4, 3925481, 4804745, 0, 0, 0⟩, ⟨2, 310, 4, 4804746, 4837908, 0, 0, 0⟩, ⟨2, 298, 3, 4837909, 6560000, 0, 0, 0⟩]
private def mask_g5_1_30 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458767, 71684870, 26130369, 13248378518)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_30 : checkProfileCanon true 30 5 1 ivs_g5_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_30) (mask := mask_g5_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_30_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_31_2 : statsWU 269 88 42 = (456746, 71139200, 26012248, 13101047618) := groupStats_269_88_42
private def ivs_g5_1_31 : List AQInterval := [⟨2, 309, 4, 4056552, 4641958, 0, 0, 0⟩, ⟨2, 295, 3, 4641959, 6259509, 73682079178, 73227971522, 0⟩, ⟨2, 296, 3, 6259510, 6468164, 0, 0, 0⟩, ⟨2, 298, 3, 6468165, 6560000, 0, 0, 0⟩]
private def mask_g5_1_31 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456746, 71139200, 26012248, 13101047618)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_31 : checkProfileCanon true 31 5 1 ivs_g5_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_31) (mask := mask_g5_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_31_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_32_1 : statsWU 178 66 30 = (167462, 17555982, 7091498, 2154116468) := groupStats_178_66_30
private def ivs_g5_1_32 : List AQInterval := [⟨1, 195, 2, 4187623, 5169344, 63138903614, 63013405165, 0⟩, ⟨1, 196, 2, 5169345, 5646433, 0, 0, 0⟩, ⟨1, 208, 2, 5646434, 6560000, 0, 0, 0⟩]
private def mask_g5_1_32 (i : Nat) : Bool := (i == 1)
private def pSt_g5_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (167462, 17555982, 7091498, 2154116468)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_32 : checkProfileCanon true 32 5 1 ivs_g5_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_32) (mask := mask_g5_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_1.symm)
    (by intro i hi; unfold mask_g5_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_32_1.symm)
    (by decide +kernel)

private theorem hst_g5_1_33_1 : statsWU 177 66 30 = (166315, 17351816, 7041402, 2117774920) := groupStats_177_66_30
private def ivs_g5_1_33 : List AQInterval := [⟨1, 200, 2, 4318694, 5562469, 59276495886, 59148408600, 0⟩, ⟨1, 200, 2, 5562470, 5957528, 0, 0, 0⟩, ⟨1, 208, 2, 5957529, 6560000, 0, 0, 0⟩]
private def mask_g5_1_33 (i : Nat) : Bool := (i == 1)
private def pSt_g5_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (166315, 17351816, 7041402, 2117774920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_33 : checkProfileCanon true 33 5 1 ivs_g5_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_33) (mask := mask_g5_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_1.symm)
    (by intro i hi; unfold mask_g5_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_33_1.symm)
    (by decide +kernel)

private theorem hst_g5_1_34_1 : statsWU 176 66 30 = (165168, 17148797, 6991306, 2081840557) := groupStats_176_66_30
private def ivs_g5_1_34 : List AQInterval := [⟨1, 202, 2, 4449765, 5880058, 32847701030, 32724934735, 0⟩, ⟨1, 203, 2, 5880059, 6164207, 0, 0, 0⟩, ⟨1, 209, 2, 6164208, 6560000, 0, 0, 0⟩]
private def mask_g5_1_34 (i : Nat) : Bool := (i == 1)
private def pSt_g5_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (165168, 17148797, 6991306, 2081840557)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_34 : checkProfileCanon true 34 5 1 ivs_g5_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_34) (mask := mask_g5_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_1.symm)
    (by intro i hi; unfold mask_g5_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_34_1.symm)
    (by decide +kernel)

private theorem hst_g5_1_35_2 : statsWU 265 88 42 = (448662, 68976730, 25539764, 12522576788) := groupStats_265_88_42
private def ivs_g5_1_35 : List AQInterval := [⟨2, 287, 3, 4580836, 5515225, 116158892606, 115704846088, 0⟩, ⟨2, 288, 3, 5515226, 5842140, 0, 0, 0⟩, ⟨2, 301, 3, 5842141, 6560000, 0, 0, 0⟩]
private def mask_g5_1_35 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (448662, 68976730, 25539764, 12522576788)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_35 : checkProfileCanon true 35 5 1 ivs_g5_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_35) (mask := mask_g5_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_35_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_36_2 : statsWU 264 88 42 = (446641, 68441165, 25421643, 12380652063) := groupStats_264_88_42
private def ivs_g5_1_36 : List AQInterval := [⟨2, 294, 3, 4711907, 5895345, 106773265778, 106309732945, 0⟩, ⟨2, 294, 3, 5895346, 6163982, 0, 0, 0⟩, ⟨2, 302, 3, 6163983, 6560000, 0, 0, 0⟩]
private def mask_g5_1_36 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (446641, 68441165, 25421643, 12380652063)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_36 : checkProfileCanon true 36 5 1 ivs_g5_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_36) (mask := mask_g5_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_36_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_37_2 : statsWU 263 88 42 = (444620, 67907621, 25303522, 12239796447) := groupStats_263_88_42
private def ivs_g5_1_37 : List AQInterval := [⟨2, 298, 3, 4842978, 6125804, 84955659091, 84492178265, 0⟩, ⟨2, 298, 3, 6125805, 6348907, 0, 0, 0⟩, ⟨2, 302, 3, 6348908, 6560000, 0, 0, 0⟩]
private def mask_g5_1_37 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (444620, 67907621, 25303522, 12239796447)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_37 : checkProfileCanon true 37 5 1 ivs_g5_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_37) (mask := mask_g5_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_37_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_38_2 : statsWU 262 88 42 = (442599, 67376098, 25185401, 12100005898) := groupStats_262_88_42
private def ivs_g5_1_38 : List AQInterval := [⟨2, 303, 3, 4974049, 6250151, 103890025826, 103410989746, 0⟩, ⟨2, 303, 3, 6250152, 6560000, 0, 0, 0⟩]
private def mask_g5_1_38 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (442599, 67376098, 25185401, 12100005898)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_38 : checkProfileCanon true 38 5 1 ivs_g5_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_38) (mask := mask_g5_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_38_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_39_2 : statsWU 261 88 42 = (440578, 66846596, 25067280, 11961276374) := groupStats_261_88_42
private def ivs_g5_1_39 : List AQInterval := [⟨2, 303, 3, 5105120, 6530032, 0, 0, 0⟩, ⟨2, 304, 3, 6530033, 6560000, 0, 0, 0⟩]
private def mask_g5_1_39 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (440578, 66846596, 25067280, 11961276374)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_39 : checkProfileCanon true 39 5 1 ivs_g5_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_39) (mask := mask_g5_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_39_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_40_2 : statsWU 260 88 42 = (438557, 66319115, 24949159, 11823603833) := groupStats_260_88_42
private def ivs_g5_1_40 : List AQInterval := [⟨2, 305, 3, 5236191, 6560000, 0, 0, 0⟩]
private def mask_g5_1_40 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (438557, 66319115, 24949159, 11823603833)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_40 : checkProfileCanon true 40 5 1 ivs_g5_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_40) (mask := mask_g5_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_40_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_41_2 : statsWU 259 88 42 = (436536, 65793655, 24831038, 11686984233) := groupStats_259_88_42
private def ivs_g5_1_41 : List AQInterval := [⟨2, 306, 3, 5367262, 6560000, 0, 0, 0⟩]
private def mask_g5_1_41 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (436536, 65793655, 24831038, 11686984233)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_41 : checkProfileCanon true 41 5 1 ivs_g5_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_41) (mask := mask_g5_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_41_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_42_2 : statsWU 258 88 42 = (434515, 65270216, 24712917, 11551413532) := groupStats_258_88_42
private def ivs_g5_1_42 : List AQInterval := [⟨2, 307, 3, 5498333, 6560000, 6322059091, 5868333746, 0⟩]
private def mask_g5_1_42 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (434515, 65270216, 24712917, 11551413532)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_42 : checkProfileCanon true 42 5 1 ivs_g5_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_42) (mask := mask_g5_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_42_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_43_2 : statsWU 257 88 42 = (432494, 64748798, 24594796, 11416887688) := groupStats_257_88_42
private def ivs_g5_1_43 : List AQInterval := [⟨2, 308, 3, 5629404, 6560000, 0, 0, 0⟩]
private def mask_g5_1_43 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (432494, 64748798, 24594796, 11416887688)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_43 : checkProfileCanon true 43 5 1 ivs_g5_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_43) (mask := mask_g5_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_43_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_44_2 : statsWU 256 88 42 = (430473, 64229401, 24476675, 11283402659) := groupStats_256_88_42
private def ivs_g5_1_44 : List AQInterval := [⟨2, 310, 3, 5760475, 6560000, 0, 0, 0⟩]
private def mask_g5_1_44 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (430473, 64229401, 24476675, 11283402659)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_44 : checkProfileCanon true 44 5 1 ivs_g5_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_44) (mask := mask_g5_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_44_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_45_2 : statsWU 255 88 42 = (428452, 63712025, 24358554, 11150954403) := groupStats_255_88_42
private def ivs_g5_1_45 : List AQInterval := [⟨2, 312, 3, 5891546, 6560000, 0, 0, 0⟩]
private def mask_g5_1_45 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428452, 63712025, 24358554, 11150954403)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_45 : checkProfileCanon true 45 5 1 ivs_g5_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_45) (mask := mask_g5_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_45_2.symm)
    (by decide +kernel)

private theorem hst_g5_1_46_2 : statsWU 254 88 42 = (426431, 63196670, 24240433, 11019538878) := groupStats_254_88_42
private def ivs_g5_1_46 : List AQInterval := [⟨2, 317, 3, 6022617, 6441198, 0, 0, 0⟩, ⟨2, 269, 2, 6441199, 6560000, 125826517824, 125540083515, 0⟩]
private def mask_g5_1_46 (i : Nat) : Bool := (i == 2)
private def pSt_g5_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (426431, 63196670, 24240433, 11019538878)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_46 : checkProfileCanon true 46 5 1 ivs_g5_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_46) (mask := mask_g5_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_2.symm)
    (by intro i hi; unfold mask_g5_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_46_2.symm)
    (by decide +kernel)

theorem groupHi_5_1_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 5 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g5_1_4, hpr_g5_1_4⟩
  | 5 => exact ⟨ivs_g5_1_5, hpr_g5_1_5⟩
  | 6 => exact ⟨ivs_g5_1_6, hpr_g5_1_6⟩
  | 7 => exact ⟨ivs_g5_1_7, hpr_g5_1_7⟩
  | 8 => exact ⟨ivs_g5_1_8, hpr_g5_1_8⟩
  | 9 => exact ⟨ivs_g5_1_9, hpr_g5_1_9⟩
  | 10 => exact ⟨ivs_g5_1_10, hpr_g5_1_10⟩
  | 11 => exact ⟨ivs_g5_1_11, hpr_g5_1_11⟩
  | 12 => exact ⟨ivs_g5_1_12, hpr_g5_1_12⟩
  | 13 => exact ⟨ivs_g5_1_13, hpr_g5_1_13⟩
  | 14 => exact ⟨ivs_g5_1_14, hpr_g5_1_14⟩
  | 15 => exact ⟨ivs_g5_1_15, hpr_g5_1_15⟩
  | 16 => exact ⟨ivs_g5_1_16, hpr_g5_1_16⟩
  | 17 => exact ⟨ivs_g5_1_17, hpr_g5_1_17⟩
  | 18 => exact ⟨ivs_g5_1_18, hpr_g5_1_18⟩
  | 19 => exact ⟨ivs_g5_1_19, hpr_g5_1_19⟩
  | 20 => exact ⟨ivs_g5_1_20, hpr_g5_1_20⟩
  | 21 => exact ⟨ivs_g5_1_21, hpr_g5_1_21⟩
  | 22 => exact ⟨ivs_g5_1_22, hpr_g5_1_22⟩
  | 23 => exact ⟨ivs_g5_1_23, hpr_g5_1_23⟩
  | 24 => exact ⟨ivs_g5_1_24, hpr_g5_1_24⟩
  | 25 => exact ⟨ivs_g5_1_25, hpr_g5_1_25⟩
  | 26 => exact ⟨ivs_g5_1_26, hpr_g5_1_26⟩
  | 27 => exact ⟨ivs_g5_1_27, hpr_g5_1_27⟩
  | 28 => exact ⟨ivs_g5_1_28, hpr_g5_1_28⟩
  | 29 => exact ⟨ivs_g5_1_29, hpr_g5_1_29⟩
  | 30 => exact ⟨ivs_g5_1_30, hpr_g5_1_30⟩
  | 31 => exact ⟨ivs_g5_1_31, hpr_g5_1_31⟩
  | 32 => exact ⟨ivs_g5_1_32, hpr_g5_1_32⟩
  | 33 => exact ⟨ivs_g5_1_33, hpr_g5_1_33⟩
  | 34 => exact ⟨ivs_g5_1_34, hpr_g5_1_34⟩
  | 35 => exact ⟨ivs_g5_1_35, hpr_g5_1_35⟩
  | 36 => exact ⟨ivs_g5_1_36, hpr_g5_1_36⟩
  | 37 => exact ⟨ivs_g5_1_37, hpr_g5_1_37⟩
  | 38 => exact ⟨ivs_g5_1_38, hpr_g5_1_38⟩
  | 39 => exact ⟨ivs_g5_1_39, hpr_g5_1_39⟩
  | 40 => exact ⟨ivs_g5_1_40, hpr_g5_1_40⟩
  | 41 => exact ⟨ivs_g5_1_41, hpr_g5_1_41⟩
  | 42 => exact ⟨ivs_g5_1_42, hpr_g5_1_42⟩
  | 43 => exact ⟨ivs_g5_1_43, hpr_g5_1_43⟩
  | 44 => exact ⟨ivs_g5_1_44, hpr_g5_1_44⟩
  | 45 => exact ⟨ivs_g5_1_45, hpr_g5_1_45⟩
  | 46 => exact ⟨ivs_g5_1_46, hpr_g5_1_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
