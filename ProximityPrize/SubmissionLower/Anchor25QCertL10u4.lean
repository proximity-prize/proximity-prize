import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup36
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

private abbrev pB_g10_4_0 := baseRank_90_43
private abbrev pT_g10_4_0 := tailRank_90_43
private theorem hpT_g10_4_0 : buildWUTables 90 43 = (pB_g10_4_0, pT_g10_4_0) := rank_eq_90_43
private abbrev pB_g10_4_2 := baseRank_83_39
private abbrev pT_g10_4_2 := tailRank_83_39
private theorem hpT_g10_4_2 : buildWUTables 83 39 = (pB_g10_4_2, pT_g10_4_2) := rank_eq_83_39
private abbrev pB_g10_4_11 := baseRank_78_39
private abbrev pT_g10_4_11 := tailRank_78_39
private theorem hpT_g10_4_11 : buildWUTables 78 39 = (pB_g10_4_11, pT_g10_4_11) := rank_eq_78_39
private abbrev pB_g10_4_12 := baseRank_67_34
private abbrev pT_g10_4_12 := tailRank_67_34
private theorem hpT_g10_4_12 : buildWUTables 67 34 = (pB_g10_4_12, pT_g10_4_12) := rank_eq_67_34
private abbrev pB_g10_4_14 := baseRank_69_32
private abbrev pT_g10_4_14 := tailRank_69_32
private theorem hpT_g10_4_14 : buildWUTables 69 32 = (pB_g10_4_14, pT_g10_4_14) := rank_eq_69_32
private abbrev pB_g10_4_16 := baseRank_74_34
private abbrev pT_g10_4_16 := tailRank_74_34
private theorem hpT_g10_4_16 : buildWUTables 74 34 = (pB_g10_4_16, pT_g10_4_16) := rank_eq_74_34
private abbrev pB_g10_4_20 := baseRank_64_30
private abbrev pT_g10_4_20 := tailRank_64_30
private theorem hpT_g10_4_20 : buildWUTables 64 30 = (pB_g10_4_20, pT_g10_4_20) := rank_eq_64_30
private abbrev pB_g10_4_18 := baseRank_81_39
private abbrev pT_g10_4_18 := tailRank_81_39
private theorem hpT_g10_4_18 : buildWUTables 81 39 = (pB_g10_4_18, pT_g10_4_18) := rank_eq_81_39
private def pTbl_g10_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 18 => (pB_g10_4_18, pT_g10_4_18)
  | 0 => (pB_g10_4_0, pT_g10_4_0)
  | 2 => (pB_g10_4_2, pT_g10_4_2)
  | 11 => (pB_g10_4_11, pT_g10_4_11)
  | 12 => (pB_g10_4_12, pT_g10_4_12)
  | 14 => (pB_g10_4_14, pT_g10_4_14)
  | 16 => (pB_g10_4_16, pT_g10_4_16)
  | 20 => (pB_g10_4_20, pT_g10_4_20)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_4_6_2 : statsWU 294 83 39 = (456300, 76272600, 24588540, 15261563100) := groupStats_294_83_39
private def ivs_g10_4_6 : List AQInterval := [⟨2, 255, 4, 768216, 1614553, 0, 0, 0⟩, ⟨2, 246, 3, 1614554, 1932305, 154072445748, 153595092948, 0⟩, ⟨2, 247, 3, 1932306, 2049238, 127650059091, 127181281491, 0⟩, ⟨2, 247, 3, 2049239, 2068586, 99768479178, 99311135178, 0⟩, ⟨2, 257, 3, 2068587, 2755060, 60203652414, 59740591614, 0⟩, ⟨2, 257, 3, 2755061, 2797037, 4498092606, 4057899006, 0⟩, ⟨2, 232, 1, 2797038, 6000000, 619103617470, 618874945470, 0⟩]
private def mask_g10_4_6 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456300, 76272600, 24588540, 15261563100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_6 : checkProfileCanon false 6 10 4 ivs_g10_4_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_6) (mask := mask_g10_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_6_2.symm)
    (by decide +kernel)

private theorem hst_g10_4_7_0 : statsWU 298 90 43 = (536448, 91627888, 31323644, 18629029232) := groupStats_298_90_43
private theorem hst_g10_4_7_2 : statsWU 293 83 39 = (454500, 75743400, 24489400, 15105978300) := groupStats_293_83_39
private theorem hst_g10_4_7_11 : statsWU 277 78 39 = (382400, 60206000, 19396260, 11350041200) := groupStats_277_78_39
private def ivs_g10_4_7 : List AQInterval := [⟨0, 258, 4, 899287, 1662928, 71767712989, 71009665706, 0⟩, ⟨0, 259, 4, 1662929, 1820744, 0, 0, 0⟩, ⟨11, 240, 3, 1820745, 2433637, 0, 0, 0⟩, ⟨2, 265, 3, 2433638, 3216383, 17579639094, 17116578294, 0⟩, ⟨2, 265, 3, 3216384, 3238548, 0, 0, 0⟩, ⟨2, 258, 2, 3238549, 6000000, 0, 0, 0⟩]
private def mask_g10_4_7 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (536448, 91627888, 31323644, 18629029232)
  | 2 => (454500, 75743400, 24489400, 15105978300)
  | 11 => (382400, 60206000, 19396260, 11350041200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_7 : checkProfileCanon false 7 10 4 ivs_g10_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_7) (mask := mask_g10_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_2.symm | inr hi => subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_7_2.symm | inr hi => subst hi; exact hst_g10_4_7_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_8_0 : statsWU 297 90 43 = (534336, 90998512, 31197386, 18441475184) := groupStats_297_90_43
private theorem hst_g10_4_8_2 : statsWU 292 83 39 = (452700, 75216000, 24390260, 14951450100) := groupStats_292_83_39
private theorem hst_g10_4_8_11 : statsWU 276 78 39 = (380800, 59762800, 19313320, 11227274800) := groupStats_276_78_39
private def ivs_g10_4_8 : List AQInterval := [⟨0, 262, 4, 1030358, 1828300, 37975712989, 37221858026, 0⟩, ⟨0, 262, 4, 1828301, 1905731, 0, 0, 0⟩, ⟨11, 243, 3, 1905732, 2592735, 0, 0, 0⟩, ⟨2, 268, 3, 2592736, 3374075, 0, 0, 0⟩, ⟨2, 259, 2, 3374076, 6000000, 0, 0, 0⟩]
private def mask_g10_4_8 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (534336, 90998512, 31197386, 18441475184)
  | 2 => (452700, 75216000, 24390260, 14951450100)
  | 11 => (380800, 59762800, 19313320, 11227274800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_8 : checkProfileCanon false 8 10 4 ivs_g10_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_8) (mask := mask_g10_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_2.symm | inr hi => subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_8_2.symm | inr hi => subst hi; exact hst_g10_4_8_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_9_0 : statsWU 296 90 43 = (532224, 90371248, 31071128, 18255177776) := groupStats_296_90_43
private theorem hst_g10_4_9_2 : statsWU 291 83 39 = (450900, 74690400, 24291120, 14797974900) := groupStats_291_83_39
private theorem hst_g10_4_9_11 : statsWU 275 78 39 = (379200, 59321200, 19230380, 11105393200) := groupStats_275_78_39
private def ivs_g10_4_9 : List AQInterval := [⟨0, 264, 4, 1161429, 1945982, 0, 0, 0⟩, ⟨11, 245, 3, 1945983, 2656022, 12311004556, 11913369356, 0⟩, ⟨11, 246, 3, 2656023, 2736337, 0, 0, 0⟩, ⟨2, 271, 3, 2736338, 3498748, 0, 0, 0⟩, ⟨2, 261, 2, 3498749, 6000000, 0, 0, 0⟩]
private def mask_g10_4_9 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532224, 90371248, 31071128, 18255177776)
  | 2 => (450900, 74690400, 24291120, 14797974900)
  | 11 => (379200, 59321200, 19230380, 11105393200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_9 : checkProfileCanon false 9 10 4 ivs_g10_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_9) (mask := mask_g10_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_2.symm | inr hi => subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_9_2.symm | inr hi => subst hi; exact hst_g10_4_9_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_10_0 : statsWU 295 90 43 = (530112, 89746096, 30944870, 18070132784) := groupStats_295_90_43
private theorem hst_g10_4_10_2 : statsWU 290 83 39 = (449100, 74166600, 24191980, 14645549100) := groupStats_290_83_39
private theorem hst_g10_4_10_11 : statsWU 274 78 39 = (377600, 58881200, 19147440, 10984393200) := groupStats_274_78_39
private def ivs_g10_4_10 : List AQInterval := [⟨0, 267, 4, 1292500, 1970142, 0, 0, 0⟩, ⟨11, 246, 3, 1970143, 2688392, 13146998575, 12746822972, 0⟩, ⟨11, 246, 3, 2688393, 2724652, 0, 0, 0⟩, ⟨2, 271, 3, 2724653, 3488584, 0, 0, 0⟩, ⟨2, 232, 1, 3488585, 6000000, 555494026392, 555276787992, 0⟩]
private def mask_g10_4_10 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530112, 89746096, 30944870, 18070132784)
  | 2 => (449100, 74166600, 24191980, 14645549100)
  | 11 => (377600, 58881200, 19147440, 10984393200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_10 : checkProfileCanon false 10 10 4 ivs_g10_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_10) (mask := mask_g10_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_2.symm | inr hi => subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_10_2.symm | inr hi => subst hi; exact hst_g10_4_10_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_11_0 : statsWU 294 90 43 = (528000, 89123056, 30818612, 17886335984) := groupStats_294_90_43
private theorem hst_g10_4_11_11 : statsWU 273 78 39 = (376000, 58442800, 19064500, 10864271600) := groupStats_273_78_39
private def ivs_g10_4_11 : List AQInterval := [⟨11, 237, 3, 1423571, 2093554, 51472998575, 51065215261, 0⟩, ⟨11, 240, 3, 2093555, 2377733, 0, 0, 0⟩, ⟨11, 253, 3, 2377734, 3014443, 0, 0, 0⟩, ⟨0, 276, 3, 3014444, 3667873, 0, 0, 0⟩, ⟨0, 264, 2, 3667874, 6000000, 0, 0, 0⟩]
private def mask_g10_4_11 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (528000, 89123056, 30818612, 17886335984)
  | 11 => (376000, 58442800, 19064500, 10864271600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_11 : checkProfileCanon false 11 10 4 ivs_g10_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_11) (mask := mask_g10_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_0.symm | inr hi => subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_11_0.symm | inr hi => subst hi; exact hst_g10_4_11_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_12_0 : statsWU 293 90 43 = (525888, 88502128, 30692354, 17703783152) := groupStats_293_90_43
private theorem hst_g10_4_12_2 : statsWU 288 83 39 = (445500, 73124400, 23993700, 14343831300) := groupStats_288_83_39
private theorem hst_g10_4_12_11 : statsWU 272 78 39 = (374400, 58006000, 18981560, 10745025200) := groupStats_272_78_39
private def ivs_g10_4_12 : List AQInterval := [⟨11, 241, 3, 1554642, 2328883, 39490992608, 39083218822, 0⟩, ⟨11, 244, 3, 2328884, 2596462, 0, 0, 0⟩, ⟨2, 264, 3, 2596463, 3135433, 0, 0, 0⟩, ⟨0, 281, 3, 3135434, 3901154, 0, 0, 0⟩, ⟨0, 266, 2, 3901155, 6000000, 0, 0, 0⟩]
private def mask_g10_4_12 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (525888, 88502128, 30692354, 17703783152)
  | 2 => (445500, 73124400, 23993700, 14343831300)
  | 11 => (374400, 58006000, 18981560, 10745025200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_12 : checkProfileCanon false 12 10 4 ivs_g10_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_12) (mask := mask_g10_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_2.symm | inr hi => subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_12_2.symm | inr hi => subst hi; exact hst_g10_4_12_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_13_0 : statsWU 292 90 43 = (523776, 87883312, 30566096, 17522470064) := groupStats_292_90_43
private theorem hst_g10_4_13_2 : statsWU 287 83 39 = (443700, 72606000, 23894560, 14194532100) := groupStats_287_83_39
private theorem hst_g10_4_13_11 : statsWU 271 78 39 = (372800, 57570800, 18898620, 10626650800) := groupStats_271_78_39
private def ivs_g10_4_13 : List AQInterval := [⟨11, 244, 3, 1685713, 2506874, 26690992608, 26285759622, 0⟩, ⟨11, 247, 3, 2506875, 2735971, 0, 0, 0⟩, ⟨2, 268, 3, 2735972, 3323151, 0, 0, 0⟩, ⟨0, 285, 3, 3323152, 4065886, 0, 0, 0⟩, ⟨0, 267, 2, 4065887, 6000000, 0, 0, 0⟩]
private def mask_g10_4_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (523776, 87883312, 30566096, 17522470064)
  | 2 => (443700, 72606000, 23894560, 14194532100)
  | 11 => (372800, 57570800, 18898620, 10626650800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_13 : checkProfileCanon false 13 10 4 ivs_g10_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_13) (mask := mask_g10_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_2.symm | inr hi => subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_13_2.symm | inr hi => subst hi; exact hst_g10_4_13_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_14_0 : statsWU 291 90 43 = (521664, 87266608, 30439838, 17342392496) := groupStats_291_90_43
private theorem hst_g10_4_14_2 : statsWU 286 83 39 = (441900, 72089400, 23795420, 14046267900) := groupStats_286_83_39
private theorem hst_g10_4_14_11 : statsWU 270 78 39 = (371200, 57137200, 18815680, 10509145200) := groupStats_270_78_39
private def ivs_g10_4_14 : List AQInterval := [⟨11, 250, 3, 1816784, 2691324, 31612957156, 31192672709, 0⟩, ⟨11, 250, 3, 2691325, 2858349, 0, 0, 0⟩, ⟨2, 271, 3, 2858350, 3446170, 0, 0, 0⟩, ⟨0, 287, 3, 3446171, 4135419, 0, 0, 0⟩, ⟨0, 268, 2, 4135420, 6000000, 0, 0, 0⟩]
private def mask_g10_4_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (521664, 87266608, 30439838, 17342392496)
  | 2 => (441900, 72089400, 23795420, 14046267900)
  | 11 => (371200, 57137200, 18815680, 10509145200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_14 : checkProfileCanon false 14 10 4 ivs_g10_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_14) (mask := mask_g10_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_2.symm | inr hi => subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_14_2.symm | inr hi => subst hi; exact hst_g10_4_14_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_15_0 : statsWU 290 90 43 = (519552, 86652016, 30313580, 17163546224) := groupStats_290_90_43
private theorem hst_g10_4_15_11 : statsWU 269 78 39 = (369600, 56705200, 18732740, 10392505200) := groupStats_269_78_39
private def ivs_g10_4_15 : List AQInterval := [⟨11, 253, 3, 1947855, 2847241, 18812957156, 18395213509, 0⟩, ⟨11, 252, 3, 2847242, 2922530, 0, 0, 0⟩, ⟨0, 275, 3, 2922531, 3571590, 0, 0, 0⟩, ⟨0, 289, 3, 3571591, 4193334, 0, 0, 0⟩, ⟨0, 275, 2, 4193335, 5515303, 288027876284, 287625427459, 0⟩, ⟨0, 272, 2, 5515304, 6000000, 0, 0, 0⟩]
private def mask_g10_4_15 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (519552, 86652016, 30313580, 17163546224)
  | 11 => (369600, 56705200, 18732740, 10392505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_15 : checkProfileCanon false 15 10 4 ivs_g10_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_15) (mask := mask_g10_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_0.symm | inr hi => subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_15_0.symm | inr hi => subst hi; exact hst_g10_4_15_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_16_0 : statsWU 289 90 43 = (517440, 86039536, 30187322, 16985927024) := groupStats_289_90_43
private theorem hst_g10_4_16_11 : statsWU 268 78 39 = (368000, 56274800, 18649800, 10276727600) := groupStats_268_78_39
private def ivs_g10_4_16 : List AQInterval := [⟨11, 254, 3, 2078926, 2954839, 4318968900, 3908764680, 0⟩, ⟨11, 255, 3, 2954840, 3004454, 0, 0, 0⟩, ⟨0, 277, 3, 3004455, 3658222, 7893063497, 7361492407, 0⟩, ⟨0, 290, 3, 3658223, 4212599, 0, 0, 0⟩, ⟨0, 272, 2, 4212600, 5451558, 218466311535, 218086487343, 0⟩, ⟨0, 273, 2, 5451559, 6000000, 0, 0, 0⟩]
private def mask_g10_4_16 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (517440, 86039536, 30187322, 16985927024)
  | 11 => (368000, 56274800, 18649800, 10276727600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_16 : checkProfileCanon false 16 10 4 ivs_g10_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_16) (mask := mask_g10_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_0.symm | inr hi => subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_16_0.symm | inr hi => subst hi; exact hst_g10_4_16_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_17_0 : statsWU 288 90 43 = (515328, 85429168, 30061064, 16809530672) := groupStats_288_90_43
private theorem hst_g10_4_17_2 : statsWU 283 83 39 = (436500, 70550400, 23498000, 13607649300) := groupStats_283_83_39
private theorem hst_g10_4_17_11 : statsWU 267 78 39 = (366400, 55846000, 18566860, 10161809200) := groupStats_267_78_39
private def ivs_g10_4_17 : List AQInterval := [⟨2, 267, 3, 2209997, 2876216, 104856366978, 104353848348, 0⟩, ⟨2, 267, 3, 2876217, 3228844, 0, 0, 0⟩, ⟨0, 279, 3, 3228845, 3753657, 0, 0, 0⟩, ⟨0, 291, 3, 3753658, 4227646, 0, 0, 0⟩, ⟨11, 258, 2, 4227647, 5346876, 49531338366, 49258837566, 0⟩, ⟨11, 258, 2, 5346877, 5611616, 0, 0, 0⟩, ⟨11, 263, 2, 5611617, 6000000, 0, 0, 0⟩]
private def mask_g10_4_17 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (515328, 85429168, 30061064, 16809530672)
  | 2 => (436500, 70550400, 23498000, 13607649300)
  | 11 => (366400, 55846000, 18566860, 10161809200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_17 : checkProfileCanon false 17 10 4 ivs_g10_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_17) (mask := mask_g10_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_2.symm | inr hi => subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_17_2.symm | inr hi => subst hi; exact hst_g10_4_17_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_18_0 : statsWU 287 90 43 = (513216, 84820912, 29934806, 16634352944) := groupStats_287_90_43
private theorem hst_g10_4_18_2 : statsWU 282 83 39 = (434700, 70041000, 23398860, 13463489100) := groupStats_282_83_39
private theorem hst_g10_4_18_11 : statsWU 266 78 39 = (364800, 55418800, 18483920, 10047746800) := groupStats_266_78_39
private def ivs_g10_4_18 : List AQInterval := [⟨2, 269, 3, 2341068, 3177377, 52437192936, 51951482889, 0⟩, ⟨2, 270, 3, 3177378, 3355076, 0, 0, 0⟩, ⟨0, 284, 3, 3355077, 3967941, 0, 0, 0⟩, ⟨11, 251, 2, 3967942, 4666850, 63977350389, 63706755189, 0⟩, ⟨11, 251, 2, 4666851, 4793936, 25975374588, 25721929788, 0⟩, ⟨0, 277, 2, 4793937, 6000000, 0, 0, 0⟩]
private def mask_g10_4_18 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (513216, 84820912, 29934806, 16634352944)
  | 2 => (434700, 70041000, 23398860, 13463489100)
  | 11 => (364800, 55418800, 18483920, 10047746800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_18 : checkProfileCanon false 18 10 4 ivs_g10_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_18) (mask := mask_g10_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_2.symm | inr hi => subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_18_2.symm | inr hi => subst hi; exact hst_g10_4_18_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_19_0 : statsWU 286 90 43 = (511104, 84214768, 29808548, 16460389616) := groupStats_286_90_43
private theorem hst_g10_4_19_2 : statsWU 281 83 39 = (432900, 69533400, 23299720, 13320345900) := groupStats_281_83_39
private theorem hst_g10_4_19_11 : statsWU 265 78 39 = (363200, 54993200, 18400980, 9934537200) := groupStats_265_78_39
private def ivs_g10_4_19 : List AQInterval := [⟨2, 272, 3, 2472139, 3340396, 29397192936, 28914341289, 0⟩, ⟨2, 272, 3, 3340397, 3423833, 0, 0, 0⟩, ⟨0, 286, 3, 3423834, 4036199, 0, 0, 0⟩, ⟨11, 252, 2, 4036200, 4795713, 52819354410, 52552570410, 0⟩, ⟨11, 253, 2, 4795714, 5000193, 3759382680, 3513560280, 0⟩, ⟨11, 265, 2, 5000194, 6000000, 0, 0, 0⟩]
private def mask_g10_4_19 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (511104, 84214768, 29808548, 16460389616)
  | 2 => (432900, 69533400, 23299720, 13320345900)
  | 11 => (363200, 54993200, 18400980, 9934537200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_19 : checkProfileCanon false 19 10 4 ivs_g10_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_19) (mask := mask_g10_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_2.symm | inr hi => subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_19_2.symm | inr hi => subst hi; exact hst_g10_4_19_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_20_0 : statsWU 285 90 43 = (508992, 83610736, 29682290, 16287636464) := groupStats_285_90_43
private theorem hst_g10_4_20_2 : statsWU 280 83 39 = (431100, 69027600, 23200580, 13178216100) := groupStats_280_83_39
private theorem hst_g10_4_20_11 : statsWU 264 78 39 = (361600, 54569200, 18318040, 9822177200) := groupStats_264_78_39
private def ivs_g10_4_20 : List AQInterval := [⟨2, 274, 3, 2603210, 3469040, 4613199478, 4136019770, 0⟩, ⟨0, 286, 3, 3469041, 4022078, 0, 0, 0⟩, ⟨11, 251, 2, 4022079, 4686298, 51273358437, 51008480037, 0⟩, ⟨11, 254, 2, 4686299, 5088554, 0, 0, 0⟩, ⟨11, 265, 2, 5088555, 6000000, 0, 0, 0⟩]
private def mask_g10_4_20 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (508992, 83610736, 29682290, 16287636464)
  | 2 => (431100, 69027600, 23200580, 13178216100)
  | 11 => (361600, 54569200, 18318040, 9822177200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_20 : checkProfileCanon false 20 10 4 ivs_g10_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_20) (mask := mask_g10_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_2.symm | inr hi => subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_20_2.symm | inr hi => subst hi; exact hst_g10_4_20_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_21_0 : statsWU 284 90 43 = (506880, 83008816, 29556032, 16116089264) := groupStats_284_90_43
private theorem hst_g10_4_21_2 : statsWU 279 83 39 = (429300, 68523600, 23101440, 13037096100) := groupStats_279_83_39
private theorem hst_g10_4_21_11 : statsWU 263 78 39 = (360000, 54146800, 18235100, 9710663600) := groupStats_263_78_39
private def ivs_g10_4_21 : List AQInterval := [⟨2, 277, 3, 2734281, 3539742, 0, 0, 0⟩, ⟨0, 288, 3, 3539743, 4079104, 0, 0, 0⟩, ⟨11, 253, 2, 4079105, 4839628, 54377350389, 54108660789, 0⟩, ⟨11, 254, 2, 4839629, 5074301, 5265378633, 5017650633, 0⟩, ⟨11, 265, 2, 5074302, 6000000, 0, 0, 0⟩]
private def mask_g10_4_21 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (506880, 83008816, 29556032, 16116089264)
  | 2 => (429300, 68523600, 23101440, 13037096100)
  | 11 => (360000, 54146800, 18235100, 9710663600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_21 : checkProfileCanon false 21 10 4 ivs_g10_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_21) (mask := mask_g10_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_2.symm | inr hi => subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_21_2.symm | inr hi => subst hi; exact hst_g10_4_21_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_22_0 : statsWU 283 90 43 = (504768, 82409008, 29429774, 15945743792) := groupStats_283_90_43
private theorem hst_g10_4_22_11 : statsWU 262 78 39 = (358400, 53726000, 18152160, 9599993200) := groupStats_262_78_39
private def ivs_g10_4_22 : List AQInterval := [⟨0, 279, 3, 2865352, 3606103, 45355425672, 44804190378, 0⟩, ⟨0, 280, 3, 3606104, 3737627, 0, 0, 0⟩, ⟨0, 290, 3, 3737628, 4115301, 0, 0, 0⟩, ⟨11, 253, 2, 4115302, 4820000, 54377350389, 54108660789, 0⟩, ⟨11, 254, 2, 4820001, 5051329, 5265378633, 5017650633, 0⟩, ⟨11, 265, 2, 5051330, 6000000, 0, 0, 0⟩]
private def mask_g10_4_22 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (504768, 82409008, 29429774, 15945743792)
  | 11 => (358400, 53726000, 18152160, 9599993200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_22 : checkProfileCanon false 22 10 4 ivs_g10_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_22) (mask := mask_g10_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_0.symm | inr hi => subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_22_0.symm | inr hi => subst hi; exact hst_g10_4_22_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_23_0 : statsWU 282 90 43 = (502656, 81811312, 29303516, 15776595824) := groupStats_282_90_43
private theorem hst_g10_4_23_11 : statsWU 261 78 39 = (356800, 53306800, 18069220, 9490162800) := groupStats_261_78_39
private def ivs_g10_4_23 : List AQInterval := [⟨0, 282, 3, 2996423, 3779340, 18321825672, 17773944234, 0⟩, ⟨0, 283, 3, 3779341, 3856695, 0, 0, 0⟩, ⟨0, 291, 3, 3856696, 4108182, 0, 0, 0⟩, ⟨11, 252, 2, 4108183, 4711236, 52819354410, 52552570410, 0⟩, ⟨11, 254, 2, 4711237, 5024498, 17889370545, 17635925745, 0⟩, ⟨11, 265, 2, 5024499, 6000000, 0, 0, 0⟩]
private def mask_g10_4_23 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (502656, 81811312, 29303516, 15776595824)
  | 11 => (356800, 53306800, 18069220, 9490162800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_23 : checkProfileCanon false 23 10 4 ivs_g10_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_23) (mask := mask_g10_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_0.symm | inr hi => subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_23_0.symm | inr hi => subst hi; exact hst_g10_4_23_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_24_0 : statsWU 281 90 43 = (500544, 81215728, 29177258, 15608641136) := groupStats_281_90_43
private theorem hst_g10_4_24_11 : statsWU 260 78 39 = (355200, 52889200, 17986280, 9381169200) := groupStats_260_78_39
private def ivs_g10_4_24 : List AQInterval := [⟨0, 285, 3, 3127494, 3919820, 0, 0, 0⟩, ⟨0, 291, 3, 3919821, 4075287, 0, 0, 0⟩, ⟨11, 251, 2, 4075288, 4415502, 76723342366, 76447031954, 0⟩, ⟨11, 252, 2, 4415503, 4756218, 27489370545, 27234020145, 0⟩, ⟨11, 263, 2, 4756219, 5755626, 19131342366, 18866463966, 0⟩, ⟨11, 263, 2, 5755627, 5843109, 0, 0, 0⟩, ⟨11, 266, 2, 5843110, 6000000, 0, 0, 0⟩]
private def mask_g10_4_24 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500544, 81215728, 29177258, 15608641136)
  | 11 => (355200, 52889200, 17986280, 9381169200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_24 : checkProfileCanon false 24 10 4 ivs_g10_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_24) (mask := mask_g10_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_0.symm | inr hi => subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_24_0.symm | inr hi => subst hi; exact hst_g10_4_24_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_25_0 : statsWU 280 90 43 = (498432, 80622256, 29051000, 15441875504) := groupStats_280_90_43
private theorem hst_g10_4_25_16 : statsWU 242 74 34 = (295610, 41063960, 14144830, 6785320010) := groupStats_242_74_34
private def ivs_g10_4_25 : List AQInterval := [⟨0, 290, 3, 3258565, 4029187, 1835388422, 1274764078, 0⟩, ⟨16, 240, 2, 4029188, 4946739, 37362652026, 37140470976, 0⟩, ⟨16, 241, 2, 4946740, 5142118, 0, 0, 0⟩, ⟨16, 254, 2, 5142119, 6000000, 0, 0, 0⟩]
private def mask_g10_4_25 (i : Nat) : Bool := (i == 0) || ((i == 16))
private def pSt_g10_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498432, 80622256, 29051000, 15441875504)
  | 16 => (295610, 41063960, 14144830, 6785320010)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_25 : checkProfileCanon false 25 10 4 ivs_g10_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_25) (mask := mask_g10_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_0.symm | inr hi => subst hi; exact hpT_g10_4_16.symm)
    (by intro i hi; unfold mask_g10_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_25_0.symm | inr hi => subst hi; exact hst_g10_4_25_16.symm)
    (by decide +kernel)

private theorem hst_g10_4_26_16 : statsWU 241 74 34 = (294175, 40716690, 14074480, 6701280670) := groupStats_241_74_34
private theorem hst_g10_4_26_20 : statsWU 229 64 30 = (214830, 27936580, 8917460, 4354220010) := groupStats_229_64_30
private def ivs_g10_4_26 : List AQInterval := [⟨20, 225, 2, 3389636, 3813317, 46130765261, 45952450726, 0⟩, ⟨20, 226, 2, 3813318, 4243822, 0, 0, 0⟩, ⟨16, 241, 2, 4243823, 5117165, 0, 0, 0⟩, ⟨16, 254, 2, 5117166, 6000000, 0, 0, 0⟩]
private def mask_g10_4_26 (i : Nat) : Bool := (i == 16) || ((i == 20))
private def pSt_g10_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (294175, 40716690, 14074480, 6701280670)
  | 20 => (214830, 27936580, 8917460, 4354220010)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_26 : checkProfileCanon false 26 10 4 ivs_g10_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_26) (mask := mask_g10_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_16.symm | inr hi => subst hi; exact hpT_g10_4_20.symm)
    (by intro i hi; unfold mask_g10_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_26_16.symm | inr hi => subst hi; exact hst_g10_4_26_20.symm)
    (by decide +kernel)

private theorem hst_g10_4_27_11 : statsWU 257 78 39 = (350400, 51646000, 17737460, 9059177200) := groupStats_257_78_39
private theorem hst_g10_4_27_14 : statsWU 247 69 32 = (267729, 37550612, 11978241, 6311821318) := groupStats_247_69_32
private theorem hst_g10_4_27_20 : statsWU 228 64 30 = (213745, 27688115, 8871425, 4297321525) := groupStats_228_64_30
private def ivs_g10_4_27 : List AQInterval := [⟨20, 229, 2, 3520707, 4062235, 38213959581, 38034372264, 0⟩, ⟨20, 229, 2, 4062236, 4440900, 0, 0, 0⟩, ⟨14, 249, 2, 4440901, 5189299, 0, 0, 0⟩, ⟨11, 266, 2, 5189300, 6000000, 0, 0, 0⟩]
private def mask_g10_4_27 (i : Nat) : Bool := (i == 11) || ((i == 14) || ((i == 20)))
private def pSt_g10_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (350400, 51646000, 17737460, 9059177200)
  | 14 => (267729, 37550612, 11978241, 6311821318)
  | 20 => (213745, 27688115, 8871425, 4297321525)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_27 : checkProfileCanon false 27 10 4 ivs_g10_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_27) (mask := mask_g10_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_14.symm | inr hi => subst hi; exact hpT_g10_4_20.symm)
    (by intro i hi; unfold mask_g10_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_27_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_27_14.symm | inr hi => subst hi; exact hst_g10_4_27_20.symm)
    (by decide +kernel)

private theorem hst_g10_4_28_11 : statsWU 256 78 39 = (348800, 51234800, 17654520, 8953498800) := groupStats_256_78_39
private theorem hst_g10_4_28_14 : statsWU 246 69 32 = (266475, 37240874, 11920898, 6235316032) := groupStats_246_69_32
private theorem hst_g10_4_28_20 : statsWU 227 64 30 = (212660, 27440735, 8825390, 4240918885) := groupStats_227_64_30
private def ivs_g10_4_28 : List AQInterval := [⟨20, 231, 2, 3651778, 4231493, 27797959581, 27619664499, 0⟩, ⟨20, 230, 2, 4231494, 4471523, 0, 0, 0⟩, ⟨14, 251, 2, 4471524, 5302418, 0, 0, 0⟩, ⟨11, 266, 2, 5302419, 6000000, 0, 0, 0⟩]
private def mask_g10_4_28 (i : Nat) : Bool := (i == 11) || ((i == 14) || ((i == 20)))
private def pSt_g10_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (348800, 51234800, 17654520, 8953498800)
  | 14 => (266475, 37240874, 11920898, 6235316032)
  | 20 => (212660, 27440735, 8825390, 4240918885)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_28 : checkProfileCanon false 28 10 4 ivs_g10_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_28) (mask := mask_g10_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_14.symm | inr hi => subst hi; exact hpT_g10_4_20.symm)
    (by intro i hi; unfold mask_g10_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_28_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_28_14.symm | inr hi => subst hi; exact hst_g10_4_28_20.symm)
    (by decide +kernel)

private theorem hst_g10_4_29_11 : statsWU 255 78 39 = (347200, 50825200, 17571580, 8848641200) := groupStats_255_78_39
private theorem hst_g10_4_29_20 : statsWU 226 64 30 = (211575, 27194440, 8779355, 4185009920) := groupStats_226_64_30
private def ivs_g10_4_29 : List AQInterval := [⟨20, 230, 2, 3782849, 4424393, 722773822, 553491434, 0⟩, ⟨20, 232, 2, 4424394, 4548065, 0, 0, 0⟩, ⟨11, 259, 2, 4548066, 5348475, 25577350389, 25314377589, 0⟩, ⟨11, 259, 2, 5348476, 5434802, 209366505, 0, 0⟩, ⟨11, 267, 2, 5434803, 6000000, 0, 0, 0⟩]
private def mask_g10_4_29 (i : Nat) : Bool := (i == 11) || ((i == 20))
private def pSt_g10_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (347200, 50825200, 17571580, 8848641200)
  | 20 => (211575, 27194440, 8779355, 4185009920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_29 : checkProfileCanon false 29 10 4 ivs_g10_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_29) (mask := mask_g10_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_11.symm | inr hi => subst hi; exact hpT_g10_4_20.symm)
    (by intro i hi; unfold mask_g10_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_29_11.symm | inr hi => subst hi; exact hst_g10_4_29_20.symm)
    (by decide +kernel)

private theorem hst_g10_4_30_11 : statsWU 254 78 39 = (345600, 50417200, 17488640, 8744601200) := groupStats_254_78_39
private theorem hst_g10_4_30_20 : statsWU 225 64 30 = (210490, 26949230, 8733320, 4129592460) := groupStats_225_64_30
private def ivs_g10_4_30 : List AQInterval := [⟨20, 232, 2, 3913920, 4493764, 0, 0, 0⟩, ⟨20, 234, 2, 4493765, 4587527, 0, 0, 0⟩, ⟨11, 259, 2, 4587528, 5329794, 25575350389, 25312377986, 0⟩, ⟨11, 260, 2, 5329795, 5506619, 0, 0, 0⟩, ⟨11, 267, 2, 5506620, 6000000, 0, 0, 0⟩]
private def mask_g10_4_30 (i : Nat) : Bool := (i == 11) || ((i == 20))
private def pSt_g10_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (345600, 50417200, 17488640, 8744601200)
  | 20 => (210490, 26949230, 8733320, 4129592460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_30 : checkProfileCanon false 30 10 4 ivs_g10_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_30) (mask := mask_g10_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_11.symm | inr hi => subst hi; exact hpT_g10_4_20.symm)
    (by intro i hi; unfold mask_g10_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_30_11.symm | inr hi => subst hi; exact hst_g10_4_30_20.symm)
    (by decide +kernel)

private theorem hst_g10_4_31_11 : statsWU 253 78 39 = (344000, 50010800, 17405700, 8641375600) := groupStats_253_78_39
private theorem hst_g10_4_31_12 : statsWU 238 67 34 = (244545, 33079025, 10646335, 5359284595) := groupStats_238_67_34
private def ivs_g10_4_31 : List AQInterval := [⟨12, 243, 2, 4044991, 4497918, 30511500845, 30309550915, 0⟩, ⟨12, 243, 2, 4497919, 4743203, 0, 0, 0⟩, ⟨11, 261, 2, 4743204, 5517458, 15975350389, 15714283586, 0⟩, ⟨11, 261, 2, 5517459, 5574593, 0, 0, 0⟩, ⟨11, 267, 2, 5574594, 6000000, 0, 0, 0⟩]
private def mask_g10_4_31 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g10_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (344000, 50010800, 17405700, 8641375600)
  | 12 => (244545, 33079025, 10646335, 5359284595)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_31 : checkProfileCanon false 31 10 4 ivs_g10_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_31) (mask := mask_g10_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_11.symm | inr hi => subst hi; exact hpT_g10_4_12.symm)
    (by intro i hi; unfold mask_g10_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_31_11.symm | inr hi => subst hi; exact hst_g10_4_31_12.symm)
    (by decide +kernel)

private theorem hst_g10_4_32_16 : statsWU 235 74 34 = (285565, 38663205, 13652380, 6211499385) := groupStats_235_74_34
private def ivs_g10_4_32 : List AQInterval := [⟨16, 242, 2, 4176062, 4768273, 58969037539, 58738424606, 0⟩, ⟨16, 243, 2, 4768274, 5120829, 0, 0, 0⟩, ⟨16, 256, 2, 5120830, 5995276, 0, 0, 0⟩, ⟨16, 257, 2, 5995277, 6000000, 0, 0, 0⟩]
private def mask_g10_4_32 (i : Nat) : Bool := (i == 16)
private def pSt_g10_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (285565, 38663205, 13652380, 6211499385)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_32 : checkProfileCanon false 32 10 4 ivs_g10_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_32) (mask := mask_g10_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_16.symm)
    (by intro i hi; unfold mask_g10_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_32_16.symm)
    (by decide +kernel)

private theorem hst_g10_4_33_16 : statsWU 234 74 34 = (284130, 38325980, 13582030, 6132251510) := groupStats_234_74_34
private def ivs_g10_4_33 : List AQInterval := [⟨16, 246, 2, 4307133, 5081508, 49189830347, 48957575422, 0⟩, ⟨16, 247, 2, 5081509, 5419372, 0, 0, 0⟩, ⟨16, 257, 2, 5419373, 6000000, 0, 0, 0⟩]
private def mask_g10_4_33 (i : Nat) : Bool := (i == 16)
private def pSt_g10_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (284130, 38325980, 13582030, 6132251510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_33 : checkProfileCanon false 33 10 4 ivs_g10_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_33) (mask := mask_g10_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_16.symm)
    (by intro i hi; unfold mask_g10_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_33_16.symm)
    (by decide +kernel)

private theorem hst_g10_4_34_16 : statsWU 233 74 34 = (282695, 37990190, 13511680, 6053676650) := groupStats_233_74_34
private def ivs_g10_4_34 : List AQInterval := [⟨16, 246, 2, 4438204, 5256714, 13749844767, 13527711357, 0⟩, ⟨16, 249, 2, 5256715, 5533018, 0, 0, 0⟩, ⟨16, 258, 2, 5533019, 6000000, 0, 0, 0⟩]
private def mask_g10_4_34 (i : Nat) : Bool := (i == 16)
private def pSt_g10_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (282695, 37990190, 13511680, 6053676650)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_34 : checkProfileCanon false 34 10 4 ivs_g10_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_34) (mask := mask_g10_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_16.symm)
    (by intro i hi; unfold mask_g10_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_34_16.symm)
    (by decide +kernel)

private theorem hst_g10_4_35_11 : statsWU 249 78 39 = (337600, 48401200, 17073940, 8236553200) := groupStats_249_78_39
private theorem hst_g10_4_35_18 : statsWU 239 81 39 = (343140, 47706780, 17967660, 7819842400) := groupStats_239_81_39
private def ivs_g10_4_35 : List AQInterval := [⟨18, 254, 2, 4569275, 5269595, 88840919803, 88559859683, 0⟩, ⟨11, 268, 2, 5269596, 6000000, 0, 0, 0⟩]
private def mask_g10_4_35 (i : Nat) : Bool := (i == 11) || (((i == 18)))
private def pSt_g10_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337600, 48401200, 17073940, 8236553200)
  | 18 => (343140, 47706780, 17967660, 7819842400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_35 : checkProfileCanon false 35 10 4 ivs_g10_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_35) (mask := mask_g10_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_11.symm | inr hi => subst hi; exact hpT_g10_4_18.symm)
    (by intro i hi; unfold mask_g10_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_35_11.symm | inr hi => subst hi; exact hst_g10_4_35_18.symm)
    (by decide +kernel)

private theorem hst_g10_4_36_11 : statsWU 248 78 39 = (336000, 48002800, 16991000, 8137351600) := groupStats_248_78_39
private def ivs_g10_4_36 : List AQInterval := [⟨11, 262, 2, 4700346, 5305288, 42271330391, 41997104626, 0⟩, ⟨11, 262, 2, 5305289, 5558578, 0, 0, 0⟩, ⟨11, 268, 2, 5558579, 6000000, 0, 0, 0⟩]
private def mask_g10_4_36 (i : Nat) : Bool := (i == 11)
private def pSt_g10_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (336000, 48002800, 16991000, 8137351600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_36 : checkProfileCanon false 36 10 4 ivs_g10_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_36) (mask := mask_g10_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_36_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_37_11 : statsWU 247 78 39 = (334400, 47606000, 16908060, 8038945200) := groupStats_247_78_39
private def ivs_g10_4_37 : List AQInterval := [⟨11, 263, 2, 4831417, 5535979, 18801342366, 18536529471, 0⟩, ⟨11, 265, 2, 5535980, 5783699, 0, 0, 0⟩, ⟨11, 268, 2, 5783700, 5996487, 0, 0, 0⟩, ⟨11, 269, 2, 5996488, 6000000, 0, 0, 0⟩]
private def mask_g10_4_37 (i : Nat) : Bool := (i == 11)
private def pSt_g10_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334400, 47606000, 16908060, 8038945200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_37 : checkProfileCanon false 37 10 4 ivs_g10_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_37) (mask := mask_g10_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_37_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_38_11 : statsWU 246 78 39 = (332800, 47210800, 16825120, 7941330800) := groupStats_246_78_39
private def ivs_g10_4_38 : List AQInterval := [⟨11, 265, 2, 4962488, 5719396, 9201342366, 8938435071, 0⟩, ⟨11, 267, 2, 5719397, 5911191, 0, 0, 0⟩, ⟨11, 269, 2, 5911192, 6000000, 0, 0, 0⟩]
private def mask_g10_4_38 (i : Nat) : Bool := (i == 11)
private def pSt_g10_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (332800, 47210800, 16825120, 7941330800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_38 : checkProfileCanon false 38 10 4 ivs_g10_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_38) (mask := mask_g10_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_38_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_39_2 : statsWU 261 83 39 = (396900, 59759400, 21316920, 10665507900) := groupStats_261_83_39
private def ivs_g10_4_39 : List AQInterval := [⟨2, 275, 2, 5093559, 5490378, 95404028278, 95085818486, 0⟩, ⟨2, 276, 2, 5490379, 5800185, 6386459497, 6091687394, 0⟩, ⟨2, 278, 2, 5800186, 6000000, 12284050549, 11984994419, 0⟩]
private def mask_g10_4_39 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (396900, 59759400, 21316920, 10665507900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_39 : checkProfileCanon false 39 10 4 ivs_g10_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_39) (mask := mask_g10_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_39_2.symm)
    (by decide +kernel)

private theorem hst_g10_4_40_2 : statsWU 260 83 39 = (395100, 59289600, 21217780, 10542890100) := groupStats_260_83_39
private def ivs_g10_4_40 : List AQInterval := [⟨2, 279, 2, 5224630, 5847141, 83720819423, 83400543643, 0⟩, ⟨2, 280, 2, 5847142, 6000000, 18127241621, 17823916153, 0⟩]
private def mask_g10_4_40 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395100, 59289600, 21217780, 10542890100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_40 : checkProfileCanon false 40 10 4 ivs_g10_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_40) (mask := mask_g10_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_40_2.symm)
    (by decide +kernel)

private theorem hst_g10_4_41_2 : statsWU 259 83 39 = (393300, 58821600, 21118640, 10421210100) := groupStats_259_83_39
private def ivs_g10_4_41 : List AQInterval := [⟨2, 279, 2, 5355701, 6000000, 38082437166, 37774867371, 0⟩]
private def mask_g10_4_41 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393300, 58821600, 21118640, 10421210100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_41 : checkProfileCanon false 41 10 4 ivs_g10_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_41) (mask := mask_g10_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_41_2.symm)
    (by decide +kernel)

theorem groupLo_10_4_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 10 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g10_4_6, hpr_g10_4_6⟩
  | 7 => exact ⟨ivs_g10_4_7, hpr_g10_4_7⟩
  | 8 => exact ⟨ivs_g10_4_8, hpr_g10_4_8⟩
  | 9 => exact ⟨ivs_g10_4_9, hpr_g10_4_9⟩
  | 10 => exact ⟨ivs_g10_4_10, hpr_g10_4_10⟩
  | 11 => exact ⟨ivs_g10_4_11, hpr_g10_4_11⟩
  | 12 => exact ⟨ivs_g10_4_12, hpr_g10_4_12⟩
  | 13 => exact ⟨ivs_g10_4_13, hpr_g10_4_13⟩
  | 14 => exact ⟨ivs_g10_4_14, hpr_g10_4_14⟩
  | 15 => exact ⟨ivs_g10_4_15, hpr_g10_4_15⟩
  | 16 => exact ⟨ivs_g10_4_16, hpr_g10_4_16⟩
  | 17 => exact ⟨ivs_g10_4_17, hpr_g10_4_17⟩
  | 18 => exact ⟨ivs_g10_4_18, hpr_g10_4_18⟩
  | 19 => exact ⟨ivs_g10_4_19, hpr_g10_4_19⟩
  | 20 => exact ⟨ivs_g10_4_20, hpr_g10_4_20⟩
  | 21 => exact ⟨ivs_g10_4_21, hpr_g10_4_21⟩
  | 22 => exact ⟨ivs_g10_4_22, hpr_g10_4_22⟩
  | 23 => exact ⟨ivs_g10_4_23, hpr_g10_4_23⟩
  | 24 => exact ⟨ivs_g10_4_24, hpr_g10_4_24⟩
  | 25 => exact ⟨ivs_g10_4_25, hpr_g10_4_25⟩
  | 26 => exact ⟨ivs_g10_4_26, hpr_g10_4_26⟩
  | 27 => exact ⟨ivs_g10_4_27, hpr_g10_4_27⟩
  | 28 => exact ⟨ivs_g10_4_28, hpr_g10_4_28⟩
  | 29 => exact ⟨ivs_g10_4_29, hpr_g10_4_29⟩
  | 30 => exact ⟨ivs_g10_4_30, hpr_g10_4_30⟩
  | 31 => exact ⟨ivs_g10_4_31, hpr_g10_4_31⟩
  | 32 => exact ⟨ivs_g10_4_32, hpr_g10_4_32⟩
  | 33 => exact ⟨ivs_g10_4_33, hpr_g10_4_33⟩
  | 34 => exact ⟨ivs_g10_4_34, hpr_g10_4_34⟩
  | 35 => exact ⟨ivs_g10_4_35, hpr_g10_4_35⟩
  | 36 => exact ⟨ivs_g10_4_36, hpr_g10_4_36⟩
  | 37 => exact ⟨ivs_g10_4_37, hpr_g10_4_37⟩
  | 38 => exact ⟨ivs_g10_4_38, hpr_g10_4_38⟩
  | 39 => exact ⟨ivs_g10_4_39, hpr_g10_4_39⟩
  | 40 => exact ⟨ivs_g10_4_40, hpr_g10_4_40⟩
  | 41 => exact ⟨ivs_g10_4_41, hpr_g10_4_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
