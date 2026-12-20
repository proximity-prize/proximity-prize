import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup22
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

private abbrev pB_g13_5_0 := baseRank_87_42
private abbrev pT_g13_5_0 := tailRank_87_42
private theorem hpT_g13_5_0 : buildWUTables 87 42 = (pB_g13_5_0, pT_g13_5_0) := rank_eq_87_42
private abbrev pB_g13_5_1 := baseRank_58_26
private abbrev pT_g13_5_1 := tailRank_58_26
private theorem hpT_g13_5_1 : buildWUTables 58 26 = (pB_g13_5_1, pT_g13_5_1) := rank_eq_58_26
private abbrev pB_g13_5_2 := baseRank_80_38
private abbrev pT_g13_5_2 := tailRank_80_38
private theorem hpT_g13_5_2 : buildWUTables 80 38 = (pB_g13_5_2, pT_g13_5_2) := rank_eq_80_38
private abbrev pB_g13_5_11 := baseRank_75_38
private abbrev pT_g13_5_11 := tailRank_75_38
private theorem hpT_g13_5_11 : buildWUTables 75 38 = (pB_g13_5_11, pT_g13_5_11) := rank_eq_75_38
private def pTbl_g13_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g13_5_0, pT_g13_5_0)
  | 1 => (pB_g13_5_1, pT_g13_5_1)
  | 2 => (pB_g13_5_2, pT_g13_5_2)
  | 11 => (pB_g13_5_11, pT_g13_5_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g13_5_8_0 : statsWU 297 87 42 = (503401, 85377403, 28445532, 17280095799) := groupStats_297_87_42
private theorem hst_g13_5_8_11 : statsWU 276 75 38 = (354939, 55453723, 17321863, 10404097691) := groupStats_276_75_38
private def ivs_g13_5_8 : List AQInterval := [⟨0, 257, 3, 1022555, 2195899, 38932506460, 37912207907, 0⟩, ⟨11, 234, 2, 2195900, 3085845, 59109416217, 58294510123, 0⟩, ⟨11, 248, 2, 3085846, 4394704, 5547081238, 5152832937, 0⟩, ⟨11, 211, 1, 4394705, 6000000, 0, 0, 0⟩]
private def mask_g13_5_8 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (503401, 85377403, 28445532, 17280095799)
  | 11 => (354939, 55453723, 17321863, 10404097691)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_8 : checkProfileCanon false 8 13 5 ivs_g13_5_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_8) (mask := mask_g13_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_8_0.symm | inr hi => subst hi; exact hst_g13_5_8_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_9_0 : statsWU 296 87 42 = (501423, 84789937, 28331195, 17105618397) := groupStats_296_87_42
private theorem hst_g13_5_9_11 : statsWU 275 75 38 = (353457, 55044691, 17248010, 10291204859) := groupStats_275_75_38
private def ivs_g13_5_9 : List AQInterval := [⟨0, 259, 3, 1153626, 2325081, 12070536647, 11173290640, 0⟩, ⟨11, 236, 2, 2325082, 3290423, 49415742661, 48716313394, 0⟩, ⟨11, 251, 2, 3290424, 4592035, 1095481545, 698661392, 0⟩, ⟨11, 212, 1, 4592036, 6000000, 0, 0, 0⟩]
private def mask_g13_5_9 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501423, 84789937, 28331195, 17105618397)
  | 11 => (353457, 55044691, 17248010, 10291204859)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_9 : checkProfileCanon false 9 13 5 ivs_g13_5_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_9) (mask := mask_g13_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_9_0.symm | inr hi => subst hi; exact hst_g13_5_9_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_10_0 : statsWU 295 87 42 = (499445, 84204449, 28216858, 16932313949) := groupStats_295_87_42
private theorem hst_g13_5_10_2 : statsWU 290 80 38 = (420927, 69217616, 21884135, 13651012544) := groupStats_290_80_38
private theorem hst_g13_5_10_11 : statsWU 274 75 38 = (351975, 54637141, 17174157, 10179128609) := groupStats_274_75_38
private def ivs_g13_5_10 : List AQInterval := [⟨0, 262, 3, 1284697, 2425827, 0, 0, 0⟩, ⟨11, 238, 2, 2425828, 3434396, 48789659038, 48190942984, 0⟩, ⟨2, 263, 2, 3434397, 4724277, 48195248236, 47672974907, 0⟩, ⟨2, 282, 2, 4724278, 6000000, 0, 0, 0⟩]
private def mask_g13_5_10 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g13_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499445, 84204449, 28216858, 16932313949)
  | 2 => (420927, 69217616, 21884135, 13651012544)
  | 11 => (351975, 54637141, 17174157, 10179128609)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_10 : checkProfileCanon false 10 13 5 ivs_g13_5_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_10) (mask := mask_g13_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_2.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_10_2.symm | inr hi => subst hi; exact hst_g13_5_10_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_11_0 : statsWU 294 87 42 = (497467, 83620939, 28102521, 16760178499) := groupStats_294_87_42
private theorem hst_g13_5_11_2 : statsWU 289 80 38 = (419250, 68731286, 21795072, 13509976844) := groupStats_289_80_38
private theorem hst_g13_5_11_11 : statsWU 273 75 38 = (350493, 54231073, 17100304, 10067865977) := groupStats_273_75_38
private def ivs_g13_5_11 : List AQInterval := [⟨0, 264, 3, 1415768, 2438038, 0, 0, 0⟩, ⟨11, 238, 2, 2438039, 3417236, 49256046639, 48651469343, 0⟩, ⟨2, 262, 2, 3417237, 4656436, 41879076472, 41312643125, 0⟩, ⟨2, 227, 1, 4656437, 6000000, 0, 0, 0⟩]
private def mask_g13_5_11 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g13_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497467, 83620939, 28102521, 16760178499)
  | 2 => (419250, 68731286, 21795072, 13509976844)
  | 11 => (350493, 54231073, 17100304, 10067865977)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_11 : checkProfileCanon false 11 13 5 ivs_g13_5_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_11) (mask := mask_g13_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_2.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_11_2.symm | inr hi => subst hi; exact hst_g13_5_11_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_12_0 : statsWU 293 87 42 = (495489, 83039407, 27988184, 16589208091) := groupStats_293_87_42
private theorem hst_g13_5_12_11 : statsWU 272 75 38 = (349011, 53826487, 17026451, 9957413999) := groupStats_272_75_38
private def ivs_g13_5_12 : List AQInterval := [⟨0, 264, 3, 1546839, 2409049, 0, 0, 0⟩, ⟨11, 237, 2, 2409050, 3323195, 49609648131, 49020587764, 0⟩, ⟨11, 251, 2, 3323196, 4554783, 1463266574, 1065679836, 0⟩, ⟨11, 221, 1, 4554784, 6000000, 0, 0, 0⟩]
private def mask_g13_5_12 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495489, 83039407, 27988184, 16589208091)
  | 11 => (349011, 53826487, 17026451, 9957413999)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_12 : checkProfileCanon false 12 13 5 ivs_g13_5_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_12) (mask := mask_g13_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_12_0.symm | inr hi => subst hi; exact hst_g13_5_12_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_13_0 : statsWU 292 87 42 = (493511, 82459853, 27873847, 16419398769) := groupStats_292_87_42
private theorem hst_g13_5_13_11 : statsWU 271 75 38 = (347529, 53423383, 16952598, 9847769711) := groupStats_271_75_38
private def ivs_g13_5_13 : List AQInterval := [⟨0, 263, 3, 1677910, 2377912, 0, 0, 0⟩, ⟨11, 236, 2, 2377913, 3205548, 52584820231, 51832910447, 0⟩, ⟨11, 249, 2, 3205549, 4404301, 4429815933, 4033901091, 0⟩, ⟨11, 225, 1, 4404302, 6000000, 174469557952, 174258652856, 0⟩]
private def mask_g13_5_13 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (493511, 82459853, 27873847, 16419398769)
  | 11 => (347529, 53423383, 16952598, 9847769711)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_13 : checkProfileCanon false 13 13 5 ivs_g13_5_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_13) (mask := mask_g13_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_13_0.symm | inr hi => subst hi; exact hst_g13_5_13_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_14_0 : statsWU 291 87 42 = (491533, 81882277, 27759510, 16250746577) := groupStats_291_87_42
private theorem hst_g13_5_14_11 : statsWU 270 75 38 = (346047, 53021761, 16878745, 9738930149) := groupStats_270_75_38
private def ivs_g13_5_14 : List AQInterval := [⟨0, 263, 3, 1808981, 2344745, 0, 0, 0⟩, ⟨11, 236, 2, 2344746, 3085764, 66973775932, 65762564356, 0⟩, ⟨11, 247, 2, 3085765, 4235286, 9473432585, 9031809270, 0⟩, ⟨0, 276, 2, 4235287, 5564178, 35205639036, 34660553884, 0⟩, ⟨0, 281, 2, 5564179, 6000000, 0, 0, 0⟩]
private def mask_g13_5_14 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (491533, 81882277, 27759510, 16250746577)
  | 11 => (346047, 53021761, 16878745, 9738930149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_14 : checkProfileCanon false 14 13 5 ivs_g13_5_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_14) (mask := mask_g13_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_14_0.symm | inr hi => subst hi; exact hst_g13_5_14_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_15_0 : statsWU 290 87 42 = (489555, 81306679, 27645173, 16083247559) := groupStats_290_87_42
private theorem hst_g13_5_15_2 : statsWU 285 80 38 = (412542, 66802736, 21438820, 12955510334) := groupStats_285_80_38
private theorem hst_g13_5_15_11 : statsWU 269 75 38 = (344565, 52621621, 16804892, 9630892349) := groupStats_269_75_38
private def ivs_g13_5_15 : List AQInterval := [⟨0, 263, 3, 1940052, 2315192, 0, 0, 0⟩, ⟨11, 235, 2, 2315193, 2968604, 69223096559, 68141346145, 0⟩, ⟨11, 245, 2, 2968605, 4063872, 14304692217, 13809954094, 0⟩, ⟨2, 271, 2, 4063873, 5321853, 0, 0, 0⟩, ⟨2, 232, 1, 5321854, 6000000, 0, 0, 0⟩]
private def mask_g13_5_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g13_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (489555, 81306679, 27645173, 16083247559)
  | 2 => (412542, 66802736, 21438820, 12955510334)
  | 11 => (344565, 52621621, 16804892, 9630892349)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_15 : checkProfileCanon false 15 13 5 ivs_g13_5_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_15) (mask := mask_g13_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_2.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_15_2.symm | inr hi => subst hi; exact hst_g13_5_15_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_16_0 : statsWU 289 87 42 = (487577, 80733059, 27530836, 15916897759) := groupStats_289_87_42
private theorem hst_g13_5_16_2 : statsWU 284 80 38 = (410865, 66324791, 21349757, 12819296009) := groupStats_284_80_38
private theorem hst_g13_5_16_11 : statsWU 268 75 38 = (343083, 52222963, 16731039, 9523653347) := groupStats_268_75_38
private def ivs_g13_5_16 : List AQInterval := [⟨0, 266, 3, 2071123, 2314129, 0, 0, 0⟩, ⟨11, 234, 2, 2314130, 2867520, 67667885871, 66596161580, 0⟩, ⟨11, 244, 2, 2867521, 3913268, 26230890542, 25644016271, 0⟩, ⟨2, 269, 2, 3913269, 5146528, 13946905915, 13408480393, 0⟩, ⟨2, 238, 1, 5146529, 6000000, 255291514300, 255193431729, 0⟩]
private def mask_g13_5_16 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g13_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (487577, 80733059, 27530836, 15916897759)
  | 2 => (410865, 66324791, 21349757, 12819296009)
  | 11 => (343083, 52222963, 16731039, 9523653347)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_16 : checkProfileCanon false 16 13 5 ivs_g13_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_16) (mask := mask_g13_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_2.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_16_2.symm | inr hi => subst hi; exact hst_g13_5_16_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_17_0 : statsWU 288 87 42 = (485599, 80161417, 27416499, 15751693221) := groupStats_288_87_42
private theorem hst_g13_5_17_2 : statsWU 283 80 38 = (409188, 65848523, 21260694, 12684035897) := groupStats_283_80_38
private theorem hst_g13_5_17_11 : statsWU 267 75 38 = (341601, 51825787, 16657186, 9417210179) := groupStats_267_75_38
private def ivs_g13_5_17 : List AQInterval := [⟨0, 268, 3, 2202194, 2333995, 0, 0, 0⟩, ⟨11, 235, 2, 2333996, 2929667, 67829646489, 66674127523, 0⟩, ⟨11, 245, 2, 2929668, 3980113, 24023300958, 23530893395, 0⟩, ⟨2, 270, 2, 3980114, 5187586, 16004158028, 15448633383, 0⟩, ⟨2, 240, 1, 5187587, 6000000, 306005799815, 305768219731, 0⟩]
private def mask_g13_5_17 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g13_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (485599, 80161417, 27416499, 15751693221)
  | 2 => (409188, 65848523, 21260694, 12684035897)
  | 11 => (341601, 51825787, 16657186, 9417210179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_17 : checkProfileCanon false 17 13 5 ivs_g13_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_17) (mask := mask_g13_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_2.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_17_2.symm | inr hi => subst hi; exact hst_g13_5_17_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_18_0 : statsWU 287 87 42 = (483621, 79591753, 27302162, 15587629989) := groupStats_287_87_42
private theorem hst_g13_5_18_11 : statsWU 266 75 38 = (340119, 51430093, 16583333, 9311559881) := groupStats_266_75_38
private def ivs_g13_5_18 : List AQInterval := [⟨11, 238, 2, 2333265, 3123659, 69488509249, 68323202886, 0⟩, ⟨11, 248, 2, 3123660, 4192128, 18173885174, 17610599809, 0⟩, ⟨0, 274, 2, 4192129, 5391059, 30053664928, 29467983333, 0⟩, ⟨0, 283, 2, 5391060, 6000000, 0, 0, 0⟩]
private def mask_g13_5_18 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (483621, 79591753, 27302162, 15587629989)
  | 11 => (340119, 51430093, 16583333, 9311559881)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_18 : checkProfileCanon false 18 13 5 ivs_g13_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_18) (mask := mask_g13_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_18_0.symm | inr hi => subst hi; exact hst_g13_5_18_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_19_0 : statsWU 286 87 42 = (481643, 79024067, 27187825, 15424704107) := groupStats_286_87_42
private theorem hst_g13_5_19_11 : statsWU 265 75 38 = (338637, 51035881, 16509480, 9206699489) := groupStats_265_75_38
private def ivs_g13_5_19 : List AQInterval := [⟨11, 242, 2, 2464336, 3458335, 60223332227, 59223479051, 0⟩, ⟨11, 252, 2, 3458336, 4530643, 0, 0, 0⟩, ⟨0, 279, 2, 4530644, 5799403, 0, 0, 0⟩, ⟨0, 283, 2, 5799404, 6000000, 0, 0, 0⟩]
private def mask_g13_5_19 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (481643, 79024067, 27187825, 15424704107)
  | 11 => (338637, 51035881, 16509480, 9206699489)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_19 : checkProfileCanon false 19 13 5 ivs_g13_5_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_19) (mask := mask_g13_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_19_0.symm | inr hi => subst hi; exact hst_g13_5_19_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_20_0 : statsWU 285 87 42 = (479665, 78458359, 27073488, 15262911619) := groupStats_285_87_42
private theorem hst_g13_5_20_2 : statsWU 280 80 38 = (404157, 64429781, 20993505, 12283947299) := groupStats_280_80_38
private theorem hst_g13_5_20_11 : statsWU 264 75 38 = (337155, 50643151, 16435627, 9102626039) := groupStats_264_75_38
private def ivs_g13_5_20 : List AQInterval := [⟨11, 244, 2, 2595407, 3693944, 46785457988, 45973212505, 0⟩, ⟨2, 265, 2, 3693945, 4778457, 33867247632, 33275561519, 0⟩, ⟨0, 283, 2, 4778458, 6000000, 0, 0, 0⟩]
private def mask_g13_5_20 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g13_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (479665, 78458359, 27073488, 15262911619)
  | 2 => (404157, 64429781, 20993505, 12283947299)
  | 11 => (337155, 50643151, 16435627, 9102626039)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_20 : checkProfileCanon false 20 13 5 ivs_g13_5_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_20) (mask := mask_g13_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_2.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_20_2.symm | inr hi => subst hi; exact hst_g13_5_20_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_21_0 : statsWU 284 87 42 = (477687, 77894629, 26959151, 15102248569) := groupStats_284_87_42
private theorem hst_g13_5_21_2 : statsWU 279 80 38 = (402480, 63960221, 20904442, 12152470499) := groupStats_279_80_38
private theorem hst_g13_5_21_11 : statsWU 263 75 38 = (335673, 50251903, 16361774, 8999336567) := groupStats_263_75_38
private def ivs_g13_5_21 : List AQInterval := [⟨11, 246, 2, 2726478, 3888655, 36324542142, 35789956301, 0⟩, ⟨2, 267, 2, 3888656, 4992414, 2710120654, 2247162895, 0⟩, ⟨0, 283, 2, 4992415, 6000000, 0, 0, 0⟩]
private def mask_g13_5_21 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g13_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (477687, 77894629, 26959151, 15102248569)
  | 2 => (402480, 63960221, 20904442, 12152470499)
  | 11 => (335673, 50251903, 16361774, 8999336567)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_21 : checkProfileCanon false 21 13 5 ivs_g13_5_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_21) (mask := mask_g13_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_2.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_21_2.symm | inr hi => subst hi; exact hst_g13_5_21_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_22_0 : statsWU 283 87 42 = (475709, 77332877, 26844814, 14942711001) := groupStats_283_87_42
private theorem hst_g13_5_22_2 : statsWU 278 80 38 = (400803, 63492338, 20815379, 12021931142) := groupStats_278_80_38
private theorem hst_g13_5_22_11 : statsWU 262 75 38 = (334191, 49862137, 16287921, 8896828109) := groupStats_262_75_38
private def ivs_g13_5_22 : List AQInterval := [⟨11, 248, 2, 2857549, 4059635, 27553614796, 27056169884, 0⟩, ⟨2, 270, 2, 4059636, 5165256, 4971255093, 4501915996, 0⟩, ⟨0, 283, 2, 5165257, 6000000, 0, 0, 0⟩]
private def mask_g13_5_22 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g13_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (475709, 77332877, 26844814, 14942711001)
  | 2 => (400803, 63492338, 20815379, 12021931142)
  | 11 => (334191, 49862137, 16287921, 8896828109)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_22 : checkProfileCanon false 22 13 5 ivs_g13_5_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_22) (mask := mask_g13_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_2.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_22_2.symm | inr hi => subst hi; exact hst_g13_5_22_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_23_0 : statsWU 282 87 42 = (473731, 76773103, 26730477, 14784294959) := groupStats_282_87_42
private theorem hst_g13_5_23_2 : statsWU 277 80 38 = (399126, 63026132, 20726316, 11892325874) := groupStats_277_80_38
private theorem hst_g13_5_23_11 : statsWU 261 75 38 = (332709, 49473853, 16214068, 8795097701) := groupStats_261_75_38
private def ivs_g13_5_23 : List AQInterval := [⟨11, 250, 2, 2988620, 4214273, 19965001592, 19459202123, 0⟩, ⟨2, 272, 2, 4214274, 5287418, 0, 0, 0⟩, ⟨0, 283, 2, 5287419, 6000000, 0, 0, 0⟩]
private def mask_g13_5_23 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g13_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (473731, 76773103, 26730477, 14784294959)
  | 2 => (399126, 63026132, 20726316, 11892325874)
  | 11 => (332709, 49473853, 16214068, 8795097701)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_23 : checkProfileCanon false 23 13 5 ivs_g13_5_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_23) (mask := mask_g13_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_2.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_23_2.symm | inr hi => subst hi; exact hst_g13_5_23_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_24_0 : statsWU 281 87 42 = (471753, 76215307, 26616140, 14626996487) := groupStats_281_87_42
private theorem hst_g13_5_24_11 : statsWU 260 75 38 = (331227, 49087051, 16140215, 8694142379) := groupStats_260_75_38
private def ivs_g13_5_24 : List AQInterval := [⟨11, 252, 2, 3119691, 4356062, 13154138375, 12709459184, 0⟩, ⟨0, 276, 2, 4356063, 5455341, 32032066462, 31422650422, 0⟩, ⟨0, 284, 2, 5455342, 6000000, 0, 0, 0⟩]
private def mask_g13_5_24 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (471753, 76215307, 26616140, 14626996487)
  | 11 => (331227, 49087051, 16140215, 8694142379)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_24 : checkProfileCanon false 24 13 5 ivs_g13_5_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_24) (mask := mask_g13_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_24_0.symm | inr hi => subst hi; exact hst_g13_5_24_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_25_0 : statsWU 280 87 42 = (469775, 75659489, 26501803, 14470811629) := groupStats_280_87_42
private theorem hst_g13_5_25_11 : statsWU 259 75 38 = (329745, 48701731, 16066362, 8593959179) := groupStats_259_75_38
private def ivs_g13_5_25 : List AQInterval := [⟨11, 254, 2, 3250762, 4486290, 7035192485, 6596887428, 0⟩, ⟨0, 278, 2, 4486291, 5600186, 24153427997, 23512295405, 0⟩, ⟨0, 284, 2, 5600187, 6000000, 0, 0, 0⟩]
private def mask_g13_5_25 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (469775, 75659489, 26501803, 14470811629)
  | 11 => (329745, 48701731, 16066362, 8593959179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_25 : checkProfileCanon false 25 13 5 ivs_g13_5_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_25) (mask := mask_g13_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_25_0.symm | inr hi => subst hi; exact hst_g13_5_25_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_26_0 : statsWU 279 87 42 = (467797, 75105649, 26387466, 14315736429) := groupStats_279_87_42
private theorem hst_g13_5_26_11 : statsWU 258 75 38 = (328263, 48317893, 15992509, 8494545137) := groupStats_258_75_38
private def ivs_g13_5_26 : List AQInterval := [⟨11, 256, 2, 3381833, 4604650, 1454123474, 1061285239, 0⟩, ⟨0, 279, 2, 4604651, 5719998, 0, 0, 0⟩, ⟨0, 284, 2, 5719999, 6000000, 0, 0, 0⟩]
private def mask_g13_5_26 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (467797, 75105649, 26387466, 14315736429)
  | 11 => (328263, 48317893, 15992509, 8494545137)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_26 : checkProfileCanon false 26 13 5 ivs_g13_5_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_26) (mask := mask_g13_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_26_0.symm | inr hi => subst hi; exact hst_g13_5_26_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_27_0 : statsWU 278 87 42 = (465819, 74553787, 26273129, 14161766931) := groupStats_278_87_42
private theorem hst_g13_5_27_11 : statsWU 257 75 38 = (326781, 47935537, 15918656, 8395897289) := groupStats_257_75_38
private def ivs_g13_5_27 : List AQInterval := [⟨11, 258, 2, 3512904, 4656900, 0, 0, 0⟩, ⟨0, 280, 2, 4656901, 5772538, 1187455901, 644960302, 0⟩, ⟨0, 284, 2, 5772539, 6000000, 0, 0, 0⟩]
private def mask_g13_5_27 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (465819, 74553787, 26273129, 14161766931)
  | 11 => (326781, 47935537, 15918656, 8395897289)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_27 : checkProfileCanon false 27 13 5 ivs_g13_5_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_27) (mask := mask_g13_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_27_0.symm | inr hi => subst hi; exact hst_g13_5_27_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_28_0 : statsWU 277 87 42 = (463841, 74003903, 26158792, 14008899179) := groupStats_277_87_42
private theorem hst_g13_5_28_2 : statsWU 272 80 38 = (390741, 60720257, 20281001, 11258193479) := groupStats_272_80_38
private def ivs_g13_5_28 : List AQInterval := [⟨2, 269, 2, 3643975, 4799135, 57240418822, 56503880501, 0⟩, ⟨0, 282, 2, 4799136, 5883915, 0, 0, 0⟩, ⟨0, 285, 2, 5883916, 6000000, 0, 0, 0⟩]
private def mask_g13_5_28 (i : Nat) : Bool := (i == 0) || ((i == 2))
private def pSt_g13_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (463841, 74003903, 26158792, 14008899179)
  | 2 => (390741, 60720257, 20281001, 11258193479)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_28 : checkProfileCanon false 28 13 5 ivs_g13_5_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_28) (mask := mask_g13_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_2.symm)
    (by intro i hi; unfold mask_g13_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_28_0.symm | inr hi => subst hi; exact hst_g13_5_28_2.symm)
    (by decide +kernel)

private theorem hst_g13_5_29_0 : statsWU 276 87 42 = (461863, 73455997, 26044455, 13857129217) := groupStats_276_87_42
private theorem hst_g13_5_29_2 : statsWU 271 80 38 = (389064, 60264113, 20191938, 11134122311) := groupStats_271_80_38
private def ivs_g13_5_29 : List AQInterval := [⟨2, 270, 2, 3775046, 4959274, 32918216508, 32399891878, 0⟩, ⟨0, 284, 2, 4959275, 5985439, 0, 0, 0⟩, ⟨0, 285, 2, 5985440, 6000000, 0, 0, 0⟩]
private def mask_g13_5_29 (i : Nat) : Bool := (i == 0) || ((i == 2))
private def pSt_g13_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (461863, 73455997, 26044455, 13857129217)
  | 2 => (389064, 60264113, 20191938, 11134122311)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_29 : checkProfileCanon false 29 13 5 ivs_g13_5_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_29) (mask := mask_g13_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_2.symm)
    (by intro i hi; unfold mask_g13_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_29_0.symm | inr hi => subst hi; exact hst_g13_5_29_2.symm)
    (by decide +kernel)

private theorem hst_g13_5_30_0 : statsWU 275 87 42 = (459885, 72910069, 25930118, 13706453089) := groupStats_275_87_42
private def ivs_g13_5_30 : List AQInterval := [⟨0, 269, 2, 3906117, 4475432, 133363441576, 128157338270, 0⟩, ⟨0, 278, 2, 4475433, 5489024, 38521838934, 37882293758, 0⟩, ⟨0, 285, 2, 5489025, 6000000, 0, 0, 0⟩]
private def mask_g13_5_30 (i : Nat) : Bool := (i == 0)
private def pSt_g13_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (459885, 72910069, 25930118, 13706453089)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_30 : checkProfileCanon false 30 13 5 ivs_g13_5_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_30) (mask := mask_g13_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_0.symm)
    (by intro i hi; unfold mask_g13_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_30_0.symm)
    (by decide +kernel)

private theorem hst_g13_5_31_0 : statsWU 274 87 42 = (457907, 72366119, 25815781, 13556866839) := groupStats_274_87_42
private def ivs_g13_5_31 : List AQInterval := [⟨0, 274, 2, 4037188, 4964867, 101966129171, 100939489713, 0⟩, ⟨0, 285, 2, 4964868, 5970046, 11808767738, 11243656896, 0⟩, ⟨0, 285, 2, 5970047, 6000000, 0, 0, 0⟩]
private def mask_g13_5_31 (i : Nat) : Bool := (i == 0)
private def pSt_g13_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (457907, 72366119, 25815781, 13556866839)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_31 : checkProfileCanon false 31 13 5 ivs_g13_5_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_31) (mask := mask_g13_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_0.symm)
    (by intro i hi; unfold mask_g13_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_31_0.symm)
    (by decide +kernel)

private theorem hst_g13_5_32_0 : statsWU 273 87 42 = (455929, 71824147, 25701444, 13408366511) := groupStats_273_87_42
private def ivs_g13_5_32 : List AQInterval := [⟨0, 277, 2, 4168259, 5214692, 83118690682, 82264235274, 0⟩, ⟨0, 286, 2, 5214693, 6000000, 0, 0, 0⟩]
private def mask_g13_5_32 (i : Nat) : Bool := (i == 0)
private def pSt_g13_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (455929, 71824147, 25701444, 13408366511)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_32 : checkProfileCanon false 32 13 5 ivs_g13_5_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_32) (mask := mask_g13_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_0.symm)
    (by intro i hi; unfold mask_g13_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_32_0.symm)
    (by decide +kernel)

private theorem hst_g13_5_33_0 : statsWU 272 87 42 = (453951, 71284153, 25587107, 13260948149) := groupStats_272_87_42
private def ivs_g13_5_33 : List AQInterval := [⟨0, 280, 2, 4299330, 5422887, 70066609572, 69257270051, 0⟩, ⟨0, 286, 2, 5422888, 6000000, 0, 0, 0⟩]
private def mask_g13_5_33 (i : Nat) : Bool := (i == 0)
private def pSt_g13_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (453951, 71284153, 25587107, 13260948149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_33 : checkProfileCanon false 33 13 5 ivs_g13_5_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_33) (mask := mask_g13_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_0.symm)
    (by intro i hi; unfold mask_g13_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_33_0.symm)
    (by decide +kernel)

private theorem hst_g13_5_34_0 : statsWU 271 87 42 = (451973, 70746137, 25472770, 13114607797) := groupStats_271_87_42
private def ivs_g13_5_34 : List AQInterval := [⟨0, 282, 2, 4430401, 5603161, 49738063898, 49037077830, 0⟩, ⟨0, 286, 2, 5603162, 6000000, 0, 0, 0⟩]
private def mask_g13_5_34 (i : Nat) : Bool := (i == 0)
private def pSt_g13_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (451973, 70746137, 25472770, 13114607797)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_34 : checkProfileCanon false 34 13 5 ivs_g13_5_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_34) (mask := mask_g13_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_0.symm)
    (by intro i hi; unfold mask_g13_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_34_0.symm)
    (by decide +kernel)

private theorem hst_g13_5_35_0 : statsWU 270 87 42 = (449995, 70210099, 25358433, 12969341499) := groupStats_270_87_42
private def ivs_g13_5_35 : List AQInterval := [⟨0, 284, 2, 4561472, 5766901, 31783054082, 31168400835, 0⟩, ⟨0, 286, 2, 5766902, 6000000, 0, 0, 0⟩]
private def mask_g13_5_35 (i : Nat) : Bool := (i == 0)
private def pSt_g13_5_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (449995, 70210099, 25358433, 12969341499)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_35 : checkProfileCanon false 35 13 5 ivs_g13_5_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_35) (mask := mask_g13_5_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_0.symm)
    (by intro i hi; unfold mask_g13_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_35_0.symm)
    (by decide +kernel)

private theorem hst_g13_5_36_0 : statsWU 269 87 42 = (448017, 69676039, 25244096, 12825145299) := groupStats_269_87_42
private def ivs_g13_5_36 : List AQInterval := [⟨0, 285, 2, 4692543, 5915898, 5273493364, 4729224899, 0⟩, ⟨0, 287, 2, 5915899, 6000000, 0, 0, 0⟩]
private def mask_g13_5_36 (i : Nat) : Bool := (i == 0)
private def pSt_g13_5_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (448017, 69676039, 25244096, 12825145299)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_36 : checkProfileCanon false 36 13 5 ivs_g13_5_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_36) (mask := mask_g13_5_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_0.symm)
    (by intro i hi; unfold mask_g13_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_36_0.symm)
    (by decide +kernel)

private theorem hst_g13_5_37_0 : statsWU 268 87 42 = (446039, 69143957, 25129759, 12682015241) := groupStats_268_87_42
private def ivs_g13_5_37 : List AQInterval := [⟨0, 287, 2, 4823614, 6000000, 0, 0, 0⟩]
private def mask_g13_5_37 (i : Nat) : Bool := (i == 0)
private def pSt_g13_5_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (446039, 69143957, 25129759, 12682015241)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_37 : checkProfileCanon false 37 13 5 ivs_g13_5_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_37) (mask := mask_g13_5_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_0.symm)
    (by intro i hi; unfold mask_g13_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_37_0.symm)
    (by decide +kernel)

private theorem hst_g13_5_38_0 : statsWU 267 87 42 = (444061, 68613853, 25015422, 12539947369) := groupStats_267_87_42
private def ivs_g13_5_38 : List AQInterval := [⟨0, 288, 2, 4954685, 6000000, 0, 0, 0⟩]
private def mask_g13_5_38 (i : Nat) : Bool := (i == 0)
private def pSt_g13_5_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (444061, 68613853, 25015422, 12539947369)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_38 : checkProfileCanon false 38 13 5 ivs_g13_5_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_38) (mask := mask_g13_5_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_0.symm)
    (by intro i hi; unfold mask_g13_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_38_0.symm)
    (by decide +kernel)

private theorem hst_g13_5_39_0 : statsWU 266 87 42 = (442083, 68085727, 24901085, 12398937727) := groupStats_266_87_42
private def ivs_g13_5_39 : List AQInterval := [⟨0, 288, 2, 5085756, 6000000, 0, 0, 0⟩]
private def mask_g13_5_39 (i : Nat) : Bool := (i == 0)
private def pSt_g13_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (442083, 68085727, 24901085, 12398937727)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_39 : checkProfileCanon false 39 13 5 ivs_g13_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_39) (mask := mask_g13_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_0.symm)
    (by intro i hi; unfold mask_g13_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_39_0.symm)
    (by decide +kernel)

private theorem hst_g13_5_40_0 : statsWU 265 87 42 = (440105, 67559579, 24786748, 12258982359) := groupStats_265_87_42
private def ivs_g13_5_40 : List AQInterval := [⟨0, 289, 2, 5216827, 6000000, 0, 0, 0⟩]
private def mask_g13_5_40 (i : Nat) : Bool := (i == 0)
private def pSt_g13_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (440105, 67559579, 24786748, 12258982359)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_40 : checkProfileCanon false 40 13 5 ivs_g13_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_40) (mask := mask_g13_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_0.symm)
    (by intro i hi; unfold mask_g13_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_40_0.symm)
    (by decide +kernel)

private theorem hst_g13_5_41_0 : statsWU 264 87 42 = (438127, 67035409, 24672411, 12120077309) := groupStats_264_87_42
private theorem hst_g13_5_41_1 : statsWU 169 58 26 = (125631, 12370050, 4679748, 1435595238) := groupStats_169_58_26
private def ivs_g13_5_41 : List AQInterval := [⟨0, 290, 2, 5347898, 5977817, 0, 0, 0⟩, ⟨1, 184, 1, 5977818, 6000000, 9976644947, 9875546970, 0⟩]
private def mask_g13_5_41 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g13_5_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (438127, 67035409, 24672411, 12120077309)
  | 1 => (125631, 12370050, 4679748, 1435595238)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_41 : checkProfileCanon false 41 13 5 ivs_g13_5_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_41) (mask := mask_g13_5_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_1.symm)
    (by intro i hi; unfold mask_g13_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_41_0.symm | inr hi => subst hi; exact hst_g13_5_41_1.symm)
    (by decide +kernel)

theorem groupLo_13_5_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 13 5 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g13_5_8, hpr_g13_5_8⟩
  | 9 => exact ⟨ivs_g13_5_9, hpr_g13_5_9⟩
  | 10 => exact ⟨ivs_g13_5_10, hpr_g13_5_10⟩
  | 11 => exact ⟨ivs_g13_5_11, hpr_g13_5_11⟩
  | 12 => exact ⟨ivs_g13_5_12, hpr_g13_5_12⟩
  | 13 => exact ⟨ivs_g13_5_13, hpr_g13_5_13⟩
  | 14 => exact ⟨ivs_g13_5_14, hpr_g13_5_14⟩
  | 15 => exact ⟨ivs_g13_5_15, hpr_g13_5_15⟩
  | 16 => exact ⟨ivs_g13_5_16, hpr_g13_5_16⟩
  | 17 => exact ⟨ivs_g13_5_17, hpr_g13_5_17⟩
  | 18 => exact ⟨ivs_g13_5_18, hpr_g13_5_18⟩
  | 19 => exact ⟨ivs_g13_5_19, hpr_g13_5_19⟩
  | 20 => exact ⟨ivs_g13_5_20, hpr_g13_5_20⟩
  | 21 => exact ⟨ivs_g13_5_21, hpr_g13_5_21⟩
  | 22 => exact ⟨ivs_g13_5_22, hpr_g13_5_22⟩
  | 23 => exact ⟨ivs_g13_5_23, hpr_g13_5_23⟩
  | 24 => exact ⟨ivs_g13_5_24, hpr_g13_5_24⟩
  | 25 => exact ⟨ivs_g13_5_25, hpr_g13_5_25⟩
  | 26 => exact ⟨ivs_g13_5_26, hpr_g13_5_26⟩
  | 27 => exact ⟨ivs_g13_5_27, hpr_g13_5_27⟩
  | 28 => exact ⟨ivs_g13_5_28, hpr_g13_5_28⟩
  | 29 => exact ⟨ivs_g13_5_29, hpr_g13_5_29⟩
  | 30 => exact ⟨ivs_g13_5_30, hpr_g13_5_30⟩
  | 31 => exact ⟨ivs_g13_5_31, hpr_g13_5_31⟩
  | 32 => exact ⟨ivs_g13_5_32, hpr_g13_5_32⟩
  | 33 => exact ⟨ivs_g13_5_33, hpr_g13_5_33⟩
  | 34 => exact ⟨ivs_g13_5_34, hpr_g13_5_34⟩
  | 35 => exact ⟨ivs_g13_5_35, hpr_g13_5_35⟩
  | 36 => exact ⟨ivs_g13_5_36, hpr_g13_5_36⟩
  | 37 => exact ⟨ivs_g13_5_37, hpr_g13_5_37⟩
  | 38 => exact ⟨ivs_g13_5_38, hpr_g13_5_38⟩
  | 39 => exact ⟨ivs_g13_5_39, hpr_g13_5_39⟩
  | 40 => exact ⟨ivs_g13_5_40, hpr_g13_5_40⟩
  | 41 => exact ⟨ivs_g13_5_41, hpr_g13_5_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
