import ProximityPrize.SubmissionLower.AnchorRankGroup8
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
private abbrev pB_g13_5_14 := baseRank_66_31
private abbrev pT_g13_5_14 := tailRank_66_31
private theorem hpT_g13_5_14 : buildWUTables 66 31 = (pB_g13_5_14, pT_g13_5_14) := rank_eq_66_31
private def pTbl_g13_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 14 => (pB_g13_5_14, pT_g13_5_14)
  | 0 => (pB_g13_5_0, pT_g13_5_0)
  | 1 => (pB_g13_5_1, pT_g13_5_1)
  | 2 => (pB_g13_5_2, pT_g13_5_2)
  | 11 => (pB_g13_5_11, pT_g13_5_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g13_5_8_0 : statsWU 297 87 42 = (503401, 85377403, 28445532, 17280095799) := groupStats_297_87_42
private theorem hst_g13_5_8_11 : statsWU 276 75 38 = (354939, 55453723, 17321863, 10404097691) := groupStats_276_75_38
private def ivs_g13_5_8 : List AQInterval := [⟨0, 258, 3, 1022555, 2091145, 67803359120, 67222917727, 0⟩, ⟨0, 257, 3, 2091146, 2287338, 0, 0, 0⟩, ⟨11, 234, 2, 2287339, 3086231, 57669346374, 57398409357, 0⟩, ⟨11, 234, 2, 3086232, 3189359, 25983370545, 25728319086, 0⟩, ⟨11, 248, 2, 3189360, 4412783, 0, 0, 0⟩, ⟨11, 211, 1, 4412784, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_9 : List AQInterval := [⟨0, 256, 3, 1153626, 2236649, 0, 0, 0⟩, ⟨0, 259, 3, 2236650, 2346537, 0, 0, 0⟩, ⟨11, 237, 2, 2346538, 3291362, 60345334374, 60069102171, 0⟩, ⟨11, 236, 2, 3291363, 3387793, 17091370545, 16838084148, 0⟩, ⟨11, 251, 2, 3387794, 4589523, 0, 0, 0⟩, ⟨11, 212, 1, 4589524, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_10 : List AQInterval := [⟨0, 262, 3, 1284697, 2417467, 0, 0, 0⟩, ⟨11, 237, 2, 2417468, 3345987, 49653342366, 49382405349, 0⟩, ⟨11, 238, 2, 3345988, 3577734, 0, 0, 0⟩, ⟨2, 263, 2, 3577735, 4856500, 0, 0, 0⟩, ⟨2, 282, 2, 4856501, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_11 : List AQInterval := [⟨0, 264, 3, 1415768, 2425621, 0, 0, 0⟩, ⟨11, 237, 2, 2425622, 3330122, 49653342366, 49382405349, 0⟩, ⟨11, 238, 2, 3330123, 3559064, 0, 0, 0⟩, ⟨2, 262, 2, 3559065, 4741982, 0, 0, 0⟩, ⟨2, 227, 1, 4741983, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_12 : List AQInterval := [⟨0, 264, 3, 1546839, 2394146, 0, 0, 0⟩, ⟨11, 236, 2, 2394147, 3237263, 48777346374, 48508174419, 0⟩, ⟨11, 237, 2, 3237264, 3439322, 7393374588, 7143618315, 0⟩, ⟨11, 251, 2, 3439323, 4554291, 0, 0, 0⟩, ⟨11, 221, 1, 4554292, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_13 : List AQInterval := [⟨0, 263, 3, 1677910, 2363905, 0, 0, 0⟩, ⟨11, 236, 2, 2363906, 3154870, 59437338366, 59162871225, 0⟩, ⟨11, 236, 2, 3154871, 3299784, 27615362469, 27356780886, 0⟩, ⟨11, 236, 2, 3299785, 3311379, 17091370545, 16838084148, 0⟩, ⟨11, 249, 2, 3311380, 4418715, 0, 0, 0⟩, ⟨11, 226, 1, 4418716, 6000000, 190371680226, 190206941106, 0⟩]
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
private def ivs_g13_5_14 : List AQInterval := [⟨0, 262, 3, 1808981, 2329081, 0, 0, 0⟩, ⟨11, 235, 2, 2329082, 2978671, 69237334374, 68959337109, 0⟩, ⟨11, 236, 2, 2978672, 3290166, 17091370545, 16838084148, 0⟩, ⟨11, 247, 2, 3290167, 4272865, 0, 0, 0⟩, ⟨0, 275, 2, 4272866, 5574322, 0, 0, 0⟩, ⟨0, 276, 2, 5574323, 5649149, 0, 0, 0⟩, ⟨0, 281, 2, 5649150, 5997137, 0, 0, 0⟩, ⟨0, 282, 2, 5997138, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_15 : List AQInterval := [⟨0, 263, 3, 1940052, 2301184, 0, 0, 0⟩, ⟨11, 233, 2, 2301185, 2689044, 78121334374, 77841573635, 0⟩, ⟨11, 235, 2, 2689045, 3134356, 37335358437, 37073246730, 0⟩, ⟨11, 235, 2, 3134357, 3150656, 26795366505, 26538549984, 0⟩, ⟨11, 245, 2, 3150657, 4115955, 0, 0, 0⟩, ⟨2, 271, 2, 4115956, 5313656, 0, 0, 0⟩, ⟨2, 232, 1, 5313657, 6000000, 0, 0, 0⟩]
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
private theorem hst_g13_5_16_14 : statsWU 258 66 31 = (260352, 37769952, 11171488, 6612607968) := groupStats_258_66_31
private def ivs_g13_5_16 : List AQInterval := [⟨0, 266, 3, 2071123, 2302593, 0, 0, 0⟩, ⟨14, 235, 2, 2302594, 3724026, 0, 0, 0⟩, ⟨2, 264, 2, 3724027, 4835433, 0, 0, 0⟩, ⟨2, 246, 1, 4835434, 6000000, 387714813030, 387513085023, 0⟩]
private def mask_g13_5_16 (i : Nat) : Bool := (i == 0) || ((i == 2) || (((i == 14))))
private def pSt_g13_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (487577, 80733059, 27530836, 15916897759)
  | 2 => (410865, 66324791, 21349757, 12819296009)
  | 14 => (260352, 37769952, 11171488, 6612607968)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_16 : checkProfileCanon false 16 13 5 ivs_g13_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_16) (mask := mask_g13_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_2.symm | inr hi => subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_16_2.symm | inr hi => subst hi; exact hst_g13_5_16_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_17_0 : statsWU 288 87 42 = (485599, 80161417, 27416499, 15751693221) := groupStats_288_87_42
private theorem hst_g13_5_17_2 : statsWU 283 80 38 = (409188, 65848523, 21260694, 12684035897) := groupStats_283_80_38
private theorem hst_g13_5_17_14 : statsWU 257 66 31 = (259200, 37472736, 11121072, 6535926240) := groupStats_257_66_31
private def ivs_g13_5_17 : List AQInterval := [⟨0, 268, 3, 2202194, 2324159, 0, 0, 0⟩, ⟨14, 236, 2, 2324160, 3748848, 0, 0, 0⟩, ⟨2, 264, 2, 3748849, 4823473, 0, 0, 0⟩, ⟨2, 281, 2, 4823474, 5753833, 0, 0, 0⟩, ⟨2, 237, 1, 5753834, 6000000, 0, 0, 0⟩]
private def mask_g13_5_17 (i : Nat) : Bool := (i == 0) || ((i == 2) || (((i == 14))))
private def pSt_g13_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (485599, 80161417, 27416499, 15751693221)
  | 2 => (409188, 65848523, 21260694, 12684035897)
  | 14 => (259200, 37472736, 11121072, 6535926240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_17 : checkProfileCanon false 17 13 5 ivs_g13_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_17) (mask := mask_g13_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_5_2.symm | inr hi => subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_5_17_2.symm | inr hi => subst hi; exact hst_g13_5_17_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_18_0 : statsWU 287 87 42 = (483621, 79591753, 27302162, 15587629989) := groupStats_287_87_42
private theorem hst_g13_5_18_11 : statsWU 266 75 38 = (340119, 51430093, 16583333, 9311559881) := groupStats_266_75_38
private def ivs_g13_5_18 : List AQInterval := [⟨11, 237, 2, 2333265, 3023047, 70997326418, 70715821261, 0⟩, ⟨11, 238, 2, 3023048, 3417361, 18723362469, 18466545948, 0⟩, ⟨11, 248, 2, 3417362, 4287421, 0, 0, 0⟩, ⟨0, 274, 2, 4287422, 5443608, 0, 0, 0⟩, ⟨0, 283, 2, 5443609, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_19 : List AQInterval := [⟨11, 239, 2, 2464336, 3332423, 51433334374, 51158871203, 0⟩, ⟨11, 242, 2, 3332424, 3809775, 0, 0, 0⟩, ⟨11, 255, 2, 3809776, 4677909, 0, 0, 0⟩, ⟨0, 281, 2, 4677910, 5918348, 0, 0, 0⟩, ⟨0, 283, 2, 5918349, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_20 : List AQInterval := [⟨11, 243, 2, 2595407, 3646398, 44363326418, 44087108110, 0⟩, ⟨11, 244, 2, 3646399, 3962914, 0, 0, 0⟩, ⟨2, 265, 2, 3962915, 4859876, 0, 0, 0⟩, ⟨0, 283, 2, 4859877, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_21 : List AQInterval := [⟨11, 247, 2, 2726478, 3807768, 47995310635, 47712105524, 0⟩, ⟨11, 246, 2, 3807769, 4102390, 0, 0, 0⟩, ⟨2, 267, 2, 4102391, 4989170, 0, 0, 0⟩, ⟨0, 283, 2, 4989171, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_22 : List AQInterval := [⟨11, 249, 2, 2857549, 3981798, 39103310635, 38821870586, 0⟩, ⟨11, 248, 2, 3981799, 4228719, 0, 0, 0⟩, ⟨2, 270, 2, 4228720, 5171943, 0, 0, 0⟩, ⟨0, 283, 2, 5171944, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_23 : List AQInterval := [⟨11, 251, 2, 2988620, 4148753, 30211310635, 29931635648, 0⟩, ⟨11, 250, 2, 4148754, 4343847, 0, 0, 0⟩, ⟨2, 274, 2, 4343848, 5383480, 0, 0, 0⟩, ⟨0, 284, 2, 5383481, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_24 : List AQInterval := [⟨11, 253, 2, 3119691, 4309196, 21319310635, 21041400710, 0⟩, ⟨11, 252, 2, 4309197, 4446672, 0, 0, 0⟩, ⟨0, 276, 2, 4446673, 5522448, 0, 0, 0⟩, ⟨0, 284, 2, 5522449, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_25 : List AQInterval := [⟨11, 251, 2, 3250762, 4371951, 0, 0, 0⟩, ⟨11, 254, 2, 4371952, 4535391, 0, 0, 0⟩, ⟨0, 278, 2, 4535392, 5603407, 20223101395, 19863846170, 0⟩, ⟨0, 278, 2, 5603408, 5654331, 0, 0, 0⟩, ⟨0, 284, 2, 5654332, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_26 : List AQInterval := [⟨11, 255, 2, 3381833, 4561669, 0, 0, 0⟩, ⟨11, 256, 2, 4561670, 4602104, 0, 0, 0⟩, ⟨0, 279, 2, 4602105, 5647439, 22968696344, 22607095246, 0⟩, ⟨0, 284, 2, 5647440, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_27 : List AQInterval := [⟨11, 258, 2, 3512904, 4642449, 0, 0, 0⟩, ⟨0, 279, 2, 4642450, 5698400, 0, 0, 0⟩, ⟨0, 284, 2, 5698401, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_28 : List AQInterval := [⟨2, 268, 2, 3643975, 4769093, 51330406215, 51008905293, 0⟩, ⟨2, 269, 2, 4769094, 5028452, 0, 0, 0⟩, ⟨0, 285, 2, 5028453, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_29 : List AQInterval := [⟨2, 271, 2, 3775046, 4859029, 56770393112, 56443015399, 0⟩, ⟨2, 270, 2, 4859030, 5076762, 0, 0, 0⟩, ⟨0, 285, 2, 5076763, 6000000, 0, 0, 0⟩]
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
private theorem hst_g13_5_30_2 : statsWU 270 80 38 = (387387, 59809646, 20102875, 11010961754) := groupStats_270_80_38
private def ivs_g13_5_30 : List AQInterval := [⟨2, 273, 2, 3906117, 5021124, 40671193112, 40345812706, 0⟩, ⟨0, 285, 2, 5021125, 6000000, 0, 0, 0⟩]
private def mask_g13_5_30 (i : Nat) : Bool := (i == 0) || (((i == 2)))
private def pSt_g13_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (459885, 72910069, 25930118, 13706453089)
  | 2 => (387387, 59809646, 20102875, 11010961754)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_30 : checkProfileCanon false 30 13 5 ivs_g13_5_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_30) (mask := mask_g13_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_2.symm)
    (by intro i hi; unfold mask_g13_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_30_0.symm | inr hi => subst hi; exact hst_g13_5_30_2.symm)
    (by decide +kernel)

private theorem hst_g13_5_31_0 : statsWU 274 87 42 = (457907, 72366119, 25815781, 13556866839) := groupStats_274_87_42
private def ivs_g13_5_31 : List AQInterval := [⟨0, 274, 2, 4037188, 4793371, 127925471308, 127540909715, 0⟩, ⟨0, 274, 2, 4793372, 5265902, 0, 0, 0⟩, ⟨0, 285, 2, 5265903, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_32 : List AQInterval := [⟨0, 276, 2, 4168259, 5133811, 85695081276, 85319716188, 0⟩, ⟨0, 277, 2, 5133812, 5487821, 0, 0, 0⟩, ⟨0, 286, 2, 5487822, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_33 : List AQInterval := [⟨0, 279, 2, 4299330, 5363700, 69173476284, 68798179083, 0⟩, ⟨0, 280, 2, 5363701, 5684899, 0, 0, 0⟩, ⟨0, 286, 2, 5684900, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_34 : List AQInterval := [⟨0, 281, 2, 4430401, 5540517, 50184676284, 49811734881, 0⟩, ⟨0, 282, 2, 5540518, 5792002, 0, 0, 0⟩, ⟨0, 286, 2, 5792003, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_35 : List AQInterval := [⟨0, 283, 2, 4561472, 5710496, 31195876284, 30825290679, 0⟩, ⟨0, 284, 2, 5710497, 5888429, 0, 0, 0⟩, ⟨0, 287, 2, 5888430, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_36 : List AQInterval := [⟨0, 284, 2, 4692543, 5871846, 0, 0, 0⟩, ⟨0, 285, 2, 5871847, 5923121, 0, 0, 0⟩, ⟨0, 287, 2, 5923122, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_37 : List AQInterval := [⟨0, 287, 2, 4823614, 5996899, 0, 0, 0⟩, ⟨0, 288, 2, 5996900, 6000000, 0, 0, 0⟩]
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
private def ivs_g13_5_39 : List AQInterval := [⟨0, 289, 2, 5085756, 6000000, 0, 0, 0⟩]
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
private theorem hst_g13_5_40_1 : statsWU 170 58 26 = (126522, 12521520, 4713894, 1461345138) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 58 26 = (25839, 1043658, 855396, 45742158)) (by decide +kernel : tailPlate 58 26 = (891, 34146)) (by decide +kernel)
private def ivs_g13_5_40 : List AQInterval := [⟨0, 290, 2, 5216827, 5998873, 0, 0, 0⟩, ⟨1, 184, 1, 5998874, 6000000, 20038248584, 19975650418, 0⟩]
private def mask_g13_5_40 (i : Nat) : Bool := (i == 0) || (((i == 1)))
private def pSt_g13_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (440105, 67559579, 24786748, 12258982359)
  | 1 => (126522, 12521520, 4713894, 1461345138)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_40 : checkProfileCanon false 40 13 5 ivs_g13_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_40) (mask := mask_g13_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_1.symm)
    (by intro i hi; unfold mask_g13_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_40_0.symm | inr hi => subst hi; exact hst_g13_5_40_1.symm)
    (by decide +kernel)

private theorem hst_g13_5_41_0 : statsWU 264 87 42 = (438127, 67035409, 24672411, 12120077309) := groupStats_264_87_42
private theorem hst_g13_5_41_1 : statsWU 169 58 26 = (125631, 12370050, 4679748, 1435595238) := groupStats_169_58_26
private def ivs_g13_5_41 : List AQInterval := [⟨0, 289, 2, 5347898, 5945187, 0, 0, 0⟩, ⟨1, 184, 1, 5945188, 6000000, 19987048584, 19924456770, 0⟩]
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
