import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup7
import ProximityPrize.SubmissionLower.AnchorRankGroup9
import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private abbrev pB_g3_1_0 := baseRank_55_24
private abbrev pT_g3_1_0 := tailRank_55_24
private theorem hpT_g3_1_0 : buildWUTables 55 24 = (pB_g3_1_0, pT_g3_1_0) := rank_eq_55_24
private abbrev pB_g3_1_2 := baseRank_68_30
private abbrev pT_g3_1_2 := tailRank_68_30
private theorem hpT_g3_1_2 : buildWUTables 68 30 = (pB_g3_1_2, pT_g3_1_2) := rank_eq_68_30
private abbrev pB_g3_1_3 := baseRank_75_41
private abbrev pT_g3_1_3 := tailRank_75_41
private theorem hpT_g3_1_3 : buildWUTables 75 41 = (pB_g3_1_3, pT_g3_1_3) := rank_eq_75_41
private abbrev pB_g3_1_4 := baseRank_88_41
private abbrev pT_g3_1_4 := tailRank_88_41
private theorem hpT_g3_1_4 : buildWUTables 88 41 = (pB_g3_1_4, pT_g3_1_4) := rank_eq_88_41
private abbrev pB_g3_1_8 := baseRank_85_42
private abbrev pT_g3_1_8 := tailRank_85_42
private theorem hpT_g3_1_8 : buildWUTables 85 42 = (pB_g3_1_8, pT_g3_1_8) := rank_eq_85_42
private abbrev pB_g3_1_10 := baseRank_105_48
private abbrev pT_g3_1_10 := tailRank_105_48
private theorem hpT_g3_1_10 : buildWUTables 105 48 = (pB_g3_1_10, pT_g3_1_10) := rank_eq_105_48
private abbrev pB_g3_1_11 := baseRank_104_48
private abbrev pT_g3_1_11 := tailRank_104_48
private theorem hpT_g3_1_11 : buildWUTables 104 48 = (pB_g3_1_11, pT_g3_1_11) := rank_eq_104_48
private abbrev pB_g3_1_12 := baseRank_97_46
private abbrev pT_g3_1_12 := tailRank_97_46
private theorem hpT_g3_1_12 : buildWUTables 97 46 = (pB_g3_1_12, pT_g3_1_12) := rank_eq_97_46
private abbrev pB_g3_1_14 := baseRank_85_39
private abbrev pT_g3_1_14 := tailRank_85_39
private theorem hpT_g3_1_14 : buildWUTables 85 39 = (pB_g3_1_14, pT_g3_1_14) := rank_eq_85_39
private abbrev pB_g3_1_23 := baseRank_107_50
private abbrev pT_g3_1_23 := tailRank_107_50
private theorem hpT_g3_1_23 : buildWUTables 107 50 = (pB_g3_1_23, pT_g3_1_23) := rank_eq_107_50
private abbrev pB_g3_1_24 := baseRank_119_56
private abbrev pT_g3_1_24 := tailRank_119_56
private theorem hpT_g3_1_24 : buildWUTables 119 56 = (pB_g3_1_24, pT_g3_1_24) := rank_eq_119_56
private abbrev pB_g3_1_25 := baseRank_117_54
private abbrev pT_g3_1_25 := tailRank_117_54
private theorem hpT_g3_1_25 : buildWUTables 117 54 = (pB_g3_1_25, pT_g3_1_25) := rank_eq_117_54
private abbrev pB_g3_1_29 := baseRank_165_81
private abbrev pT_g3_1_29 := tailRank_165_81
private theorem hpT_g3_1_29 : buildWUTables 165 81 = (pB_g3_1_29, pT_g3_1_29) := rank_eq_165_81
private abbrev pB_g3_1_30 := baseRank_113_53
private abbrev pT_g3_1_30 := tailRank_113_53
private theorem hpT_g3_1_30 : buildWUTables 113 53 = (pB_g3_1_30, pT_g3_1_30) := rank_eq_113_53
private abbrev pB_g3_1_31 := baseRank_121_60
private abbrev pT_g3_1_31 := tailRank_121_60
private theorem hpT_g3_1_31 : buildWUTables 121 60 = (pB_g3_1_31, pT_g3_1_31) := rank_eq_121_60
private abbrev pB_g3_1_33 := baseRank_148_73
private abbrev pT_g3_1_33 := tailRank_148_73
private theorem hpT_g3_1_33 : buildWUTables 148 73 = (pB_g3_1_33, pT_g3_1_33) := rank_eq_148_73
private def pTbl_g3_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g3_1_0, pT_g3_1_0)
  | 2 => (pB_g3_1_2, pT_g3_1_2)
  | 3 => (pB_g3_1_3, pT_g3_1_3)
  | 4 => (pB_g3_1_4, pT_g3_1_4)
  | 8 => (pB_g3_1_8, pT_g3_1_8)
  | 10 => (pB_g3_1_10, pT_g3_1_10)
  | 11 => (pB_g3_1_11, pT_g3_1_11)
  | 12 => (pB_g3_1_12, pT_g3_1_12)
  | 14 => (pB_g3_1_14, pT_g3_1_14)
  | 23 => (pB_g3_1_23, pT_g3_1_23)
  | 24 => (pB_g3_1_24, pT_g3_1_24)
  | 25 => (pB_g3_1_25, pT_g3_1_25)
  | 29 => (pB_g3_1_29, pT_g3_1_29)
  | 30 => (pB_g3_1_30, pT_g3_1_30)
  | 31 => (pB_g3_1_31, pT_g3_1_31)
  | 33 => (pB_g3_1_33, pT_g3_1_33)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g3_1_2_14 : statsWU 297 85 39 = (480340, 81239500, 26461020, 16428996640) := groupStats_297_85_39
private def ivs_g3_1_2 : List AQInterval := [⟨14, 249, 14, 262139, 596412, 15708934197, 12776756383, 0⟩, ⟨14, 254, 11, 596413, 964952, 136187179632, 132951711952, 0⟩, ⟨14, 189, 0, 964953, 4490000, 0, 0, 0⟩]
private def mask_g3_1_2 (i : Nat) : Bool := (i == 14)
private def pSt_g3_1_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (480340, 81239500, 26461020, 16428996640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_2 : checkProfileCanon true 2 3 1 ivs_g3_1_2 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_2) (mask := mask_g3_1_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_14.symm)
    (by intro i hi; unfold mask_g3_1_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_2_14.symm)
    (by decide +kernel)

private theorem hst_g3_1_3_14 : statsWU 296 85 39 = (478460, 80681140, 26355120, 16263163720) := groupStats_296_85_39
private def ivs_g3_1_3 : List AQInterval := [⟨14, 257, 13, 393210, 754431, 44412829505, 41701612079, 0⟩, ⟨14, 265, 11, 754432, 1148638, 35567522815, 33317261260, 0⟩, ⟨14, 188, 0, 1148639, 4490000, 0, 0, 0⟩]
private def mask_g3_1_3 (i : Nat) : Bool := (i == 14)
private def pSt_g3_1_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (478460, 80681140, 26355120, 16263163720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_3 : checkProfileCanon true 3 3 1 ivs_g3_1_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_3) (mask := mask_g3_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_14.symm)
    (by intro i hi; unfold mask_g3_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_3_14.symm)
    (by decide +kernel)

private theorem hst_g3_1_4_3 : statsWU 270 75 41 = (346047, 53021761, 16878745, 9738930149) := groupStats_270_75_41
private theorem hst_g3_1_4_8 : statsWU 280 85 42 = (451242, 72464546, 24898720, 13846880124) := groupStats_280_85_42
private theorem hst_g3_1_4_24 : statsWU 409 119 56 = (1278624, 298401536, 98832300, 83120143904) := groupStats_409_119_56
private def ivs_g3_1_4 : List AQInterval := [⟨24, 361, 17, 524281, 897489, 70784836223, 61521937263, 0⟩, ⟨8, 257, 10, 897490, 1352262, 13220522237, 11309055425, 0⟩, ⟨3, 188, 0, 1352263, 4490000, 0, 0, 0⟩]
private def mask_g3_1_4 (i : Nat) : Bool := (i == 3) || ((i == 8) || ((i == 24)))
private def pSt_g3_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (346047, 53021761, 16878745, 9738930149)
  | 8 => (451242, 72464546, 24898720, 13846880124)
  | 24 => (1278624, 298401536, 98832300, 83120143904)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_4 : checkProfileCanon true 4 3 1 ivs_g3_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_4) (mask := mask_g3_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_8.symm | inr hi => subst hi; exact hpT_g3_1_24.symm)
    (by intro i hi; unfold mask_g3_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_4_8.symm | inr hi => subst hi; exact hst_g3_1_4_24.symm)
    (by decide +kernel)

private theorem hst_g3_1_5_3 : statsWU 269 75 41 = (344565, 52621621, 16804892, 9630892349) := groupStats_269_75_41
private theorem hst_g3_1_5_8 : statsWU 279 85 42 = (449350, 71934786, 24791822, 13698547324) := groupStats_279_85_42
private theorem hst_g3_1_5_24 : statsWU 408 119 56 = (1274976, 296909504, 98543956, 82509902816) := groupStats_408_119_56
private def ivs_g3_1_5 : List AQInterval := [⟨24, 368, 16, 655352, 994471, 326767163886, 317494815343, 0⟩, ⟨8, 255, 9, 994472, 1445949, 72956118850, 70022311809, 0⟩, ⟨3, 188, 0, 1445950, 4490000, 0, 0, 0⟩]
private def mask_g3_1_5 (i : Nat) : Bool := (i == 3) || ((i == 8) || ((i == 24)))
private def pSt_g3_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (344565, 52621621, 16804892, 9630892349)
  | 8 => (449350, 71934786, 24791822, 13698547324)
  | 24 => (1274976, 296909504, 98543956, 82509902816)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_5 : checkProfileCanon true 5 3 1 ivs_g3_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_5) (mask := mask_g3_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_8.symm | inr hi => subst hi; exact hpT_g3_1_24.symm)
    (by intro i hi; unfold mask_g3_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_5_8.symm | inr hi => subst hi; exact hst_g3_1_5_24.symm)
    (by decide +kernel)

private theorem hst_g3_1_6_3 : statsWU 268 75 41 = (343083, 52222963, 16731039, 9523653347) := groupStats_268_75_41
private theorem hst_g3_1_6_8 : statsWU 278 85 42 = (447458, 71406918, 24684924, 13551272152) := groupStats_278_85_42
private theorem hst_g3_1_6_23 : statsWU 363 107 50 = (918459, 190534147, 63767102, 47132878981) := groupStats_363_107_50
private def ivs_g3_1_6 : List AQInterval := [⟨23, 337, 14, 786423, 1141956, 105683748733, 99991368928, 0⟩, ⟨8, 264, 9, 1141957, 1635786, 27513473776, 25739756932, 0⟩, ⟨3, 188, 0, 1635787, 4490000, 0, 0, 0⟩]
private def mask_g3_1_6 (i : Nat) : Bool := (i == 3) || ((i == 8) || ((i == 23)))
private def pSt_g3_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (343083, 52222963, 16731039, 9523653347)
  | 8 => (447458, 71406918, 24684924, 13551272152)
  | 23 => (918459, 190534147, 63767102, 47132878981)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_6 : checkProfileCanon true 6 3 1 ivs_g3_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_6) (mask := mask_g3_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_8.symm | inr hi => subst hi; exact hpT_g3_1_23.symm)
    (by intro i hi; unfold mask_g3_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_6_8.symm | inr hi => subst hi; exact hst_g3_1_6_23.symm)
    (by decide +kernel)

private theorem hst_g3_1_7_4 : statsWU 267 88 41 = (451584, 69879768, 25679696, 12777885288) := groupStats_267_88_41
private theorem hst_g3_1_7_8 : statsWU 277 85 42 = (445566, 70880942, 24578026, 13405050824) := groupStats_277_85_42
private theorem hst_g3_1_7_24 : statsWU 406 119 56 = (1267680, 293936384, 97967268, 81298354592) := groupStats_406_119_56
private def ivs_g3_1_7 : List AQInterval := [⟨24, 386, 15, 917494, 1292025, 0, 0, 0⟩, ⟨8, 263, 8, 1292026, 1837296, 60053911261, 57924866457, 0⟩, ⟨4, 188, 0, 1837297, 4490000, 0, 0, 0⟩]
private def mask_g3_1_7 (i : Nat) : Bool := (i == 4) || ((i == 8) || ((i == 24)))
private def pSt_g3_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (451584, 69879768, 25679696, 12777885288)
  | 8 => (445566, 70880942, 24578026, 13405050824)
  | 24 => (1267680, 293936384, 97967268, 81298354592)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_7 : checkProfileCanon true 7 3 1 ivs_g3_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_7) (mask := mask_g3_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_8.symm | inr hi => subst hi; exact hpT_g3_1_24.symm)
    (by intro i hi; unfold mask_g3_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_7_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_7_8.symm | inr hi => subst hi; exact hst_g3_1_7_24.symm)
    (by decide +kernel)

private theorem hst_g3_1_8_8 : statsWU 276 85 42 = (443674, 70356858, 24471128, 13259879556) := groupStats_276_85_42
private theorem hst_g3_1_8_10 : statsWU 291 105 48 = (680659, 116220748, 46011343, 23260655936) := groupStats_291_105_48
private theorem hst_g3_1_8_29 : statsWU 492 165 81 = (2861185, 817824950, 306107722, 275597445310) := groupStats_492_165_81
private theorem hst_g3_1_8_33 : statsWU 484 148 73 = (2311464, 642262206, 222391497, 212076848714) := groupStats_484_148_73
private def ivs_g3_1_8 : List AQInterval := [⟨33, 463, 17, 1048565, 1106010, 551224474372, 530241693699, 0⟩, ⟨29, 478, 18, 1106011, 1437169, 123774975663, 101850647776, 0⟩, ⟨8, 271, 8, 1437170, 2018704, 27405176073, 25854028355, 0⟩, ⟨10, 222, 2, 2018705, 4490000, 0, 0, 0⟩]
private def mask_g3_1_8 (i : Nat) : Bool := (i == 8) || ((i == 10) || ((i == 29) || ((i == 33))))
private def pSt_g3_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (443674, 70356858, 24471128, 13259879556)
  | 10 => (680659, 116220748, 46011343, 23260655936)
  | 29 => (2861185, 817824950, 306107722, 275597445310)
  | 33 => (2311464, 642262206, 222391497, 212076848714)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_8 : checkProfileCanon true 8 3 1 ivs_g3_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_8) (mask := mask_g3_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_8.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_10.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_29.symm | inr hi => subst hi; exact hpT_g3_1_33.symm)
    (by intro i hi; unfold mask_g3_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_8_8.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_8_10.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_8_29.symm | inr hi => subst hi; exact hst_g3_1_8_33.symm)
    (by decide +kernel)

private theorem hst_g3_1_9_4 : statsWU 265 88 41 = (447552, 68805240, 25444314, 12491522568) := groupStats_265_88_41
private theorem hst_g3_1_9_8 : statsWU 275 85 42 = (441782, 69834666, 24364230, 13115754564) := groupStats_275_85_42
private theorem hst_g3_1_9_25 : statsWU 375 117 54 = (1117600, 241195680, 84665460, 61772687680) := groupStats_375_117_54
private theorem hst_g3_1_9_31 : statsWU 401 121 60 = (1291553, 296834052, 101586411, 81178326762) := groupStats_401_121_60
private def ivs_g3_1_9 : List AQInterval := [⟨31, 394, 14, 1179636, 1252495, 0, 0, 0⟩, ⟨25, 366, 13, 1252496, 1499319, 135902408483, 110082074901, 0⟩, ⟨8, 274, 8, 1499320, 2053854, 27935720155, 26343303481, 0⟩, ⟨4, 188, 0, 2053855, 4490000, 317774123798, 317848281115, 0⟩]
private def mask_g3_1_9 (i : Nat) : Bool := (i == 4) || ((i == 8) || ((i == 25) || ((i == 31))))
private def pSt_g3_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (447552, 68805240, 25444314, 12491522568)
  | 8 => (441782, 69834666, 24364230, 13115754564)
  | 25 => (1117600, 241195680, 84665460, 61772687680)
  | 31 => (1291553, 296834052, 101586411, 81178326762)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_9 : checkProfileCanon true 9 3 1 ivs_g3_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_9) (mask := mask_g3_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_8.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_25.symm | inr hi => subst hi; exact hpT_g3_1_31.symm)
    (by intro i hi; unfold mask_g3_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_9_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_9_8.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_9_25.symm | inr hi => subst hi; exact hst_g3_1_9_31.symm)
    (by decide +kernel)

private theorem hst_g3_1_10_0 : statsWU 170 55 24 = (114800, 11281600, 4051700, 1313504400) := groupStats_170_55_24
private theorem hst_g3_1_10_8 : statsWU 274 85 42 = (439890, 69314366, 24257332, 12972672064) := groupStats_274_85_42
private theorem hst_g3_1_10_30 : statsWU 360 113 53 = (1003023, 207968886, 73441044, 51147132624) := groupStats_360_113_53
private def ivs_g3_1_10 : List AQInterval := [⟨30, 361, 12, 1310707, 1649679, 51618359456, 46232222119, 0⟩, ⟨8, 269, 7, 1649680, 2259444, 61823177672, 59959649636, 0⟩, ⟨0, 115, 0, 2259445, 4490000, 219486244633, 219661676578, 0⟩]
private def mask_g3_1_10 (i : Nat) : Bool := (i == 0) || ((i == 8) || ((i == 30)))
private def pSt_g3_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (114800, 11281600, 4051700, 1313504400)
  | 8 => (439890, 69314366, 24257332, 12972672064)
  | 30 => (1003023, 207968886, 73441044, 51147132624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_10 : checkProfileCanon true 10 3 1 ivs_g3_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_10) (mask := mask_g3_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_8.symm | inr hi => subst hi; exact hpT_g3_1_30.symm)
    (by intro i hi; unfold mask_g3_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_10_8.symm | inr hi => subst hi; exact hst_g3_1_10_30.symm)
    (by decide +kernel)

private theorem hst_g3_1_11_4 : statsWU 263 88 41 = (443520, 67738776, 25208932, 12209441832) := groupStats_263_88_41
private theorem hst_g3_1_11_8 : statsWU 273 85 42 = (437998, 68795958, 24150434, 12830628272) := groupStats_273_85_42
private theorem hst_g3_1_11_11 : statsWU 293 104 48 = (675906, 115936499, 45311084, 23343317711) := groupStats_293_104_48
private def ivs_g3_1_11 : List AQInterval := [⟨11, 305, 10, 1441778, 1819446, 0, 0, 0⟩, ⟨8, 278, 7, 1819447, 2488714, 34894014050, 33512739275, 0⟩, ⟨4, 188, 0, 2488715, 4490000, 0, 0, 0⟩]
private def mask_g3_1_11 (i : Nat) : Bool := (i == 4) || ((i == 8) || ((i == 11)))
private def pSt_g3_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (443520, 67738776, 25208932, 12209441832)
  | 8 => (437998, 68795958, 24150434, 12830628272)
  | 11 => (675906, 115936499, 45311084, 23343317711)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_11 : checkProfileCanon true 11 3 1 ivs_g3_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_11) (mask := mask_g3_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_8.symm | inr hi => subst hi; exact hpT_g3_1_11.symm)
    (by intro i hi; unfold mask_g3_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_11_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_11_8.symm | inr hi => subst hi; exact hst_g3_1_11_11.symm)
    (by decide +kernel)

private theorem hst_g3_1_12_12 : statsWU 293 97 46 = (600002, 101950238, 37653768, 20458858420) := groupStats_293_97_46
private def ivs_g3_1_12 : List AQInterval := [⟨12, 304, 9, 1572849, 1957520, 90409170851, 87661371471, 0⟩, ⟨12, 298, 7, 1957521, 2616695, 149255845699, 146897237131, 0⟩, ⟨12, 194, 0, 2616696, 4490000, 1112602056836, 1114055258760, 0⟩]
private def mask_g3_1_12 (i : Nat) : Bool := (i == 12)
private def pSt_g3_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (600002, 101950238, 37653768, 20458858420)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_12 : checkProfileCanon true 12 3 1 ivs_g3_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_12) (mask := mask_g3_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_12.symm)
    (by intro i hi; unfold mask_g3_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_12_12.symm)
    (by decide +kernel)

private theorem hst_g3_1_13_2 : statsWU 197 68 30 = (198276, 22775948, 8652224, 3081067184) := groupStats_197_68_30
private def ivs_g3_1_13 : List AQInterval := [⟨2, 210, 6, 1703920, 2009331, 4970661445, 4426116345, 0⟩, ⟨2, 210, 5, 2009332, 2589628, 20667461954, 20211107660, 0⟩, ⟨2, 142, 0, 2589629, 4490000, 445728022995, 445720580511, 0⟩]
private def mask_g3_1_13 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198276, 22775948, 8652224, 3081067184)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_13 : checkProfileCanon true 13 3 1 ivs_g3_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_13) (mask := mask_g3_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_13_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_14_4 : statsWU 260 88 41 = (437472, 66154200, 24855859, 11794278888) := groupStats_260_88_41
private def ivs_g3_1_14 : List AQInterval := [⟨4, 271, 7, 1834991, 2161497, 36122140303, 34733335561, 0⟩, ⟨4, 273, 6, 2161498, 2685283, 58676659476, 57098545496, 0⟩, ⟨4, 221, 2, 2685284, 4490000, 327685867942, 327173509746, 0⟩]
private def mask_g3_1_14 (i : Nat) : Bool := (i == 4)
private def pSt_g3_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (437472, 66154200, 24855859, 11794278888)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_14 : checkProfileCanon true 14 3 1 ivs_g3_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_14) (mask := mask_g3_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_4.symm)
    (by intro i hi; unfold mask_g3_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_14_4.symm)
    (by decide +kernel)

private theorem hst_g3_1_15_4 : statsWU 259 88 41 = (435456, 65630040, 24738168, 11657997288) := groupStats_259_88_41
private def ivs_g3_1_15 : List AQInterval := [⟨4, 280, 7, 1966062, 2396095, 6347843142, 4950852075, 0⟩, ⟨4, 283, 6, 2396096, 2998279, 17356798528, 16111174530, 0⟩, ⟨4, 185, 0, 2998280, 4490000, 497502280425, 497507197236, 0⟩]
private def mask_g3_1_15 (i : Nat) : Bool := (i == 4)
private def pSt_g3_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (435456, 65630040, 24738168, 11657997288)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_15 : checkProfileCanon true 15 3 1 ivs_g3_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_15) (mask := mask_g3_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_4.symm)
    (by intro i hi; unfold mask_g3_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_15_4.symm)
    (by decide +kernel)

private theorem hst_g3_1_16_8 : statsWU 268 85 42 = (428538, 66232298, 23615944, 12135857492) := groupStats_268_85_42
private def ivs_g3_1_16 : List AQInterval := [⟨8, 287, 7, 2097133, 2535408, 11111558310, 9650338287, 0⟩, ⟨8, 273, 5, 2535409, 3450947, 58966099543, 57347596638, 0⟩, ⟨8, 174, 0, 3450948, 4490000, 0, 0, 0⟩]
private def mask_g3_1_16 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (428538, 66232298, 23615944, 12135857492)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_16 : checkProfileCanon true 16 3 1 ivs_g3_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_16) (mask := mask_g3_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_16_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_17_2 : statsWU 193 68 30 = (193440, 21830510, 8435100, 2896228010) := groupStats_193_68_30
private def ivs_g3_1_17 : List AQInterval := [⟨2, 220, 5, 2228204, 2801312, 4717589927, 4246395613, 0⟩, ⟨2, 197, 3, 2801313, 3814201, 101942353260, 101505670339, 0⟩, ⟨2, 125, 0, 3814202, 4490000, 0, 0, 0⟩]
private def mask_g3_1_17 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (193440, 21830510, 8435100, 2896228010)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_17 : checkProfileCanon true 17 3 1 ivs_g3_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_17) (mask := mask_g3_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_17_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_18_2 : statsWU 192 68 30 = (192231, 21597173, 8380819, 2851193969) := groupStats_192_68_30
private def ivs_g3_1_18 : List AQInterval := [⟨2, 225, 5, 2359275, 2886029, 0, 0, 0⟩, ⟨2, 199, 3, 2886030, 3923625, 94556675303, 93938126120, 0⟩, ⟨2, 126, 0, 3923626, 4490000, 0, 0, 0⟩]
private def mask_g3_1_18 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (192231, 21597173, 8380819, 2851193969)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_18 : checkProfileCanon true 18 3 1 ivs_g3_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_18) (mask := mask_g3_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_18_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_19_8 : statsWU 265 85 42 = (422862, 64716806, 23295250, 11731217344) := groupStats_265_85_42
private def ivs_g3_1_19 : List AQInterval := [⟨8, 288, 6, 2490346, 3119472, 1855168190, 706443486, 0⟩, ⟨8, 272, 4, 3119473, 4362195, 91730333288, 90551463675, 0⟩, ⟨8, 174, 0, 4362196, 4490000, 0, 0, 0⟩]
private def mask_g3_1_19 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (422862, 64716806, 23295250, 11731217344)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_19 : checkProfileCanon true 19 3 1 ivs_g3_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_19) (mask := mask_g3_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_19_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_20_8 : statsWU 264 85 42 = (420970, 64215426, 23188352, 11598351644) := groupStats_264_85_42
private def ivs_g3_1_20 : List AQInterval := [⟨8, 296, 6, 2621417, 3266908, 10430428700, 9147963920, 0⟩, ⟨8, 247, 3, 3266909, 4490000, 137027985570, 136416601088, 0⟩]
private def mask_g3_1_20 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (420970, 64215426, 23188352, 11598351644)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_20 : checkProfileCanon true 20 3 1 ivs_g3_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_20) (mask := mask_g3_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_20_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_21_8 : statsWU 263 85 42 = (419078, 63715938, 23081454, 11466486812) := groupStats_263_85_42
private def ivs_g3_1_21 : List AQInterval := [⟨8, 301, 6, 2752488, 3351621, 0, 0, 0⟩, ⟨8, 247, 3, 3351622, 4490000, 125422600914, 124748068823, 0⟩]
private def mask_g3_1_21 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (419078, 63715938, 23081454, 11466486812)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_21 : checkProfileCanon true 21 3 1 ivs_g3_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_21) (mask := mask_g3_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_21_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_22_8 : statsWU 262 85 42 = (417186, 63218342, 22974556, 11335619064) := groupStats_262_85_42
private def ivs_g3_1_22 : List AQInterval := [⟨8, 281, 5, 2883559, 3554513, 39853539135, 38614474597, 0⟩, ⟨8, 246, 3, 3554514, 4490000, 61453971005, 60980415257, 0⟩]
private def mask_g3_1_22 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (417186, 63218342, 22974556, 11335619064)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_22 : checkProfileCanon true 22 3 1 ivs_g3_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_22) (mask := mask_g3_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_22_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_23_8 : statsWU 261 85 42 = (415294, 62722638, 22867658, 11205744616) := groupStats_261_85_42
private def ivs_g3_1_23 : List AQInterval := [⟨8, 289, 5, 3014630, 3807563, 34063745209, 31183967096, 0⟩, ⟨8, 228, 2, 3807564, 4490000, 224686952066, 224110133294, 0⟩]
private def mask_g3_1_23 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (415294, 62722638, 22867658, 11205744616)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_23 : checkProfileCanon true 23 3 1 ivs_g3_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_23) (mask := mask_g3_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_23_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_24_8 : statsWU 260 85 42 = (413402, 62228826, 22760760, 11076859684) := groupStats_260_85_42
private def ivs_g3_1_24 : List AQInterval := [⟨8, 294, 5, 3145701, 4011668, 3873879090, 2257140907, 0⟩, ⟨8, 227, 2, 4011669, 4490000, 189985114200, 189659129885, 0⟩]
private def mask_g3_1_24 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (413402, 62228826, 22760760, 11076859684)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_24 : checkProfileCanon true 24 3 1 ivs_g3_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_24) (mask := mask_g3_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_24_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_25_8 : statsWU 259 85 42 = (411510, 61736906, 22653862, 10948960484) := groupStats_259_85_42
private def ivs_g3_1_25 : List AQInterval := [⟨8, 301, 5, 3276772, 4170490, 10753138497, 9721372024, 0⟩, ⟨8, 228, 2, 4170491, 4490000, 167210088306, 166903683865, 0⟩]
private def mask_g3_1_25 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (411510, 61736906, 22653862, 10948960484)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_25 : checkProfileCanon true 25 3 1 ivs_g3_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_25) (mask := mask_g3_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_25_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_26_8 : statsWU 258 85 42 = (409618, 61246878, 22546964, 10822043232) := groupStats_258_85_42
private def ivs_g3_1_26 : List AQInterval := [⟨8, 306, 5, 3407843, 4302077, 0, 0, 0⟩, ⟨8, 229, 2, 4302078, 4490000, 157984357668, 157683834926, 0⟩]
private def mask_g3_1_26 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (409618, 61246878, 22546964, 10822043232)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_26 : checkProfileCanon true 26 3 1 ivs_g3_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_26) (mask := mask_g3_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_26_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_27_8 : statsWU 257 85 42 = (407726, 60758742, 22440066, 10696104144) := groupStats_257_85_42
private def ivs_g3_1_27 : List AQInterval := [⟨8, 277, 4, 3538914, 4380536, 53657378719, 52767894929, 0⟩, ⟨8, 230, 2, 4380537, 4490000, 176327024142, 175780838319, 0⟩]
private def mask_g3_1_27 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (407726, 60758742, 22440066, 10696104144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_27 : checkProfileCanon true 27 3 1 ivs_g3_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_27) (mask := mask_g3_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_27_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_28_8 : statsWU 256 85 42 = (405834, 60272498, 22333168, 10571139436) := groupStats_256_85_42
private def ivs_g3_1_28 : List AQInterval := [⟨8, 279, 4, 3669985, 4490000, 17103373519, 16409687144, 0⟩]
private def mask_g3_1_28 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (405834, 60272498, 22333168, 10571139436)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_28 : checkProfileCanon true 28 3 1 ivs_g3_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_28) (mask := mask_g3_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_28_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_29_8 : statsWU 255 85 42 = (403942, 59788146, 22226270, 10447145324) := groupStats_255_85_42
private def ivs_g3_1_29 : List AQInterval := [⟨8, 279, 4, 3801056, 4490000, 0, 0, 0⟩]
private def mask_g3_1_29 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (403942, 59788146, 22226270, 10447145324)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_29 : checkProfileCanon true 29 3 1 ivs_g3_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_29) (mask := mask_g3_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_29_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_30_8 : statsWU 254 85 42 = (402050, 59305686, 22119372, 10324118024) := groupStats_254_85_42
private def ivs_g3_1_30 : List AQInterval := [⟨8, 280, 4, 3932127, 4490000, 0, 0, 0⟩]
private def mask_g3_1_30 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (402050, 59305686, 22119372, 10324118024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_30 : checkProfileCanon true 30 3 1 ivs_g3_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_30) (mask := mask_g3_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_30_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_31_8 : statsWU 253 85 42 = (400158, 58825118, 22012474, 10202053752) := groupStats_253_85_42
private def ivs_g3_1_31 : List AQInterval := [⟨8, 281, 4, 4063198, 4490000, 0, 0, 0⟩]
private def mask_g3_1_31 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (400158, 58825118, 22012474, 10202053752)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_31 : checkProfileCanon true 31 3 1 ivs_g3_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_31) (mask := mask_g3_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_31_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_32_8 : statsWU 252 85 42 = (398266, 58346442, 21905576, 10080948724) := groupStats_252_85_42
private def ivs_g3_1_32 : List AQInterval := [⟨8, 283, 4, 4194269, 4490000, 0, 0, 0⟩]
private def mask_g3_1_32 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (398266, 58346442, 21905576, 10080948724)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_32 : checkProfileCanon true 32 3 1 ivs_g3_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_32) (mask := mask_g3_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_32_8.symm)
    (by decide +kernel)

theorem groupHi_3_1_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 3 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact ⟨ivs_g3_1_2, hpr_g3_1_2⟩
  | 3 => exact ⟨ivs_g3_1_3, hpr_g3_1_3⟩
  | 4 => exact ⟨ivs_g3_1_4, hpr_g3_1_4⟩
  | 5 => exact ⟨ivs_g3_1_5, hpr_g3_1_5⟩
  | 6 => exact ⟨ivs_g3_1_6, hpr_g3_1_6⟩
  | 7 => exact ⟨ivs_g3_1_7, hpr_g3_1_7⟩
  | 8 => exact ⟨ivs_g3_1_8, hpr_g3_1_8⟩
  | 9 => exact ⟨ivs_g3_1_9, hpr_g3_1_9⟩
  | 10 => exact ⟨ivs_g3_1_10, hpr_g3_1_10⟩
  | 11 => exact ⟨ivs_g3_1_11, hpr_g3_1_11⟩
  | 12 => exact ⟨ivs_g3_1_12, hpr_g3_1_12⟩
  | 13 => exact ⟨ivs_g3_1_13, hpr_g3_1_13⟩
  | 14 => exact ⟨ivs_g3_1_14, hpr_g3_1_14⟩
  | 15 => exact ⟨ivs_g3_1_15, hpr_g3_1_15⟩
  | 16 => exact ⟨ivs_g3_1_16, hpr_g3_1_16⟩
  | 17 => exact ⟨ivs_g3_1_17, hpr_g3_1_17⟩
  | 18 => exact ⟨ivs_g3_1_18, hpr_g3_1_18⟩
  | 19 => exact ⟨ivs_g3_1_19, hpr_g3_1_19⟩
  | 20 => exact ⟨ivs_g3_1_20, hpr_g3_1_20⟩
  | 21 => exact ⟨ivs_g3_1_21, hpr_g3_1_21⟩
  | 22 => exact ⟨ivs_g3_1_22, hpr_g3_1_22⟩
  | 23 => exact ⟨ivs_g3_1_23, hpr_g3_1_23⟩
  | 24 => exact ⟨ivs_g3_1_24, hpr_g3_1_24⟩
  | 25 => exact ⟨ivs_g3_1_25, hpr_g3_1_25⟩
  | 26 => exact ⟨ivs_g3_1_26, hpr_g3_1_26⟩
  | 27 => exact ⟨ivs_g3_1_27, hpr_g3_1_27⟩
  | 28 => exact ⟨ivs_g3_1_28, hpr_g3_1_28⟩
  | 29 => exact ⟨ivs_g3_1_29, hpr_g3_1_29⟩
  | 30 => exact ⟨ivs_g3_1_30, hpr_g3_1_30⟩
  | 31 => exact ⟨ivs_g3_1_31, hpr_g3_1_31⟩
  | 32 => exact ⟨ivs_g3_1_32, hpr_g3_1_32⟩
  | _ + 33 => omega

private abbrev pB_g4_1_2 := baseRank_67_30
private abbrev pT_g4_1_2 := tailRank_67_30
private theorem hpT_g4_1_2 : buildWUTables 67 30 = (pB_g4_1_2, pT_g4_1_2) := rank_eq_67_30
private abbrev pB_g4_1_4 := baseRank_87_41
private abbrev pT_g4_1_4 := tailRank_87_41
private theorem hpT_g4_1_4 : buildWUTables 87 41 = (pB_g4_1_4, pT_g4_1_4) := rank_eq_87_41
private abbrev pB_g4_1_8 := baseRank_84_42
private abbrev pT_g4_1_8 := tailRank_84_42
private theorem hpT_g4_1_8 : buildWUTables 84 42 = (pB_g4_1_8, pT_g4_1_8) := rank_eq_84_42
private abbrev pB_g4_1_13 := baseRank_89_42
private abbrev pT_g4_1_13 := tailRank_89_42
private theorem hpT_g4_1_13 : buildWUTables 89 42 = (pB_g4_1_13, pT_g4_1_13) := rank_eq_89_42
private abbrev pB_g4_1_14 := baseRank_84_39
private abbrev pT_g4_1_14 := tailRank_84_39
private theorem hpT_g4_1_14 : buildWUTables 84 39 = (pB_g4_1_14, pT_g4_1_14) := rank_eq_84_39
private abbrev pB_g4_1_16 := baseRank_104_52
private abbrev pT_g4_1_16 := tailRank_104_52
private theorem hpT_g4_1_16 : buildWUTables 104 52 = (pB_g4_1_16, pT_g4_1_16) := rank_eq_104_52
private def pTbl_g4_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (pB_g4_1_2, pT_g4_1_2)
  | 4 => (pB_g4_1_4, pT_g4_1_4)
  | 8 => (pB_g4_1_8, pT_g4_1_8)
  | 13 => (pB_g4_1_13, pT_g4_1_13)
  | 14 => (pB_g4_1_14, pT_g4_1_14)
  | 16 => (pB_g4_1_16, pT_g4_1_16)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g4_1_3_8 : statsWU 281 84 42 = (443760, 71382494, 24208828, 13680636362) := groupStats_281_84_42
private def ivs_g4_1_3 : List AQInterval := [⟨8, 240, 10, 389483, 890810, 3520331199, 1528671617, 0⟩, ⟨8, 248, 8, 890811, 1504361, 22844619935, 21284231863, 0⟩, ⟨8, 174, 0, 1504362, 4490000, 0, 0, 0⟩]
private def mask_g4_1_3 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (443760, 71382494, 24208828, 13680636362)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_3 : checkProfileCanon true 3 4 1 ivs_g4_1_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_3) (mask := mask_g4_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_3_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_4_13 : statsWU 296 89 42 = (521160, 88370504, 30077898, 17843330912) := groupStats_296_89_42
private def ivs_g4_1_4 : List AQInterval := [⟨13, 255, 10, 520554, 952348, 65966654919, 55597728910, 0⟩, ⟨13, 260, 8, 952349, 1472581, 137426332075, 134786215994, 0⟩, ⟨13, 190, 0, 1472582, 4490000, 0, 0, 0⟩]
private def mask_g4_1_4 (i : Nat) : Bool := (i == 13)
private def pSt_g4_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (521160, 88370504, 30077898, 17843330912)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_4 : checkProfileCanon true 4 4 1 ivs_g4_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_4) (mask := mask_g4_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_13.symm)
    (by intro i hi; unfold mask_g4_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_4_13.symm)
    (by decide +kernel)

private theorem hst_g4_1_5_8 : statsWU 279 84 42 = (440062, 70345205, 24002342, 13389675873) := groupStats_279_84_42
private def ivs_g4_1_5 : List AQInterval := [⟨8, 248, 9, 651625, 1157513, 15868054004, 14015415316, 0⟩, ⟨8, 252, 7, 1157514, 1833721, 49553743778, 47377862953, 0⟩, ⟨8, 174, 0, 1833722, 4490000, 0, 0, 0⟩]
private def mask_g4_1_5 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (440062, 70345205, 24002342, 13389675873)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_5 : checkProfileCanon true 5 4 1 ivs_g4_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_5) (mask := mask_g4_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_5_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_6_8 : statsWU 278 84 42 = (438213, 69829334, 23899099, 13245747864) := groupStats_278_84_42
private def ivs_g4_1_6 : List AQInterval := [⟨8, 252, 9, 782696, 933389, 0, 0, 0⟩, ⟨8, 248, 8, 933390, 1407117, 26328315080, 24765257000, 0⟩, ⟨8, 226, 4, 1407118, 2267656, 220907366200, 220030732362, 0⟩, ⟨8, 174, 0, 2267657, 4490000, 0, 0, 0⟩]
private def mask_g4_1_6 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (438213, 69829334, 23899099, 13245747864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_6 : checkProfileCanon true 6 4 1 ivs_g4_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_6) (mask := mask_g4_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_6_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_7_13 : statsWU 293 89 42 = (514968, 86543864, 29712054, 17304467984) := groupStats_293_89_42
private def ivs_g4_1_7 : List AQInterval := [⟨13, 274, 9, 913767, 1411789, 29826369041, 27713261263, 0⟩, ⟨13, 273, 7, 1411790, 2055912, 85868209121, 83860392654, 0⟩, ⟨13, 187, 0, 2055913, 4490000, 0, 0, 0⟩]
private def mask_g4_1_7 (i : Nat) : Bool := (i == 13)
private def pSt_g4_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (514968, 86543864, 29712054, 17304467984)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_7 : checkProfileCanon true 7 4 1 ivs_g4_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_7) (mask := mask_g4_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_13.symm)
    (by intro i hi; unfold mask_g4_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_7_13.symm)
    (by decide +kernel)

private theorem hst_g4_1_8_8 : statsWU 276 84 42 = (434515, 68803139, 23692613, 12960977827) := groupStats_276_84_42
private def ivs_g4_1_8 : List AQInterval := [⟨8, 259, 8, 1044838, 1554915, 10110842006, 8307367260, 0⟩, ⟨8, 257, 6, 1554916, 2329403, 50898885186, 49493210200, 0⟩, ⟨8, 174, 0, 2329404, 4490000, 0, 0, 0⟩]
private def mask_g4_1_8 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (434515, 68803139, 23692613, 12960977827)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_8 : checkProfileCanon true 8 4 1 ivs_g4_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_8) (mask := mask_g4_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_8_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_9_14 : statsWU 290 84 39 = (458160, 75769820, 24953020, 14968583540) := groupStats_290_84_39
private def ivs_g4_1_9 : List AQInterval := [⟨14, 276, 8, 1175909, 1659482, 24542770465, 22812900028, 0⟩, ⟨14, 271, 6, 1659483, 2337738, 172282138484, 170055462097, 0⟩, ⟨14, 189, 0, 2337739, 4490000, 0, 0, 0⟩]
private def mask_g4_1_9 (i : Nat) : Bool := (i == 14)
private def pSt_g4_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (458160, 75769820, 24953020, 14968583540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_9 : checkProfileCanon true 9 4 1 ivs_g4_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_9) (mask := mask_g4_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_14.symm)
    (by intro i hi; unfold mask_g4_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_9_14.symm)
    (by decide +kernel)

private theorem hst_g4_1_10_13 : statsWU 290 89 42 = (508776, 84735800, 29346210, 16776509168) := groupStats_290_89_42
private def ivs_g4_1_10 : List AQInterval := [⟨13, 284, 8, 1306980, 1808553, 32770240326, 30864340664, 0⟩, ⟨13, 278, 6, 1808554, 2544535, 168612242800, 166336379466, 0⟩, ⟨13, 188, 0, 2544536, 4490000, 0, 0, 0⟩]
private def mask_g4_1_10 (i : Nat) : Bool := (i == 13)
private def pSt_g4_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (508776, 84735800, 29346210, 16776509168)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_10 : checkProfileCanon true 10 4 1 ivs_g4_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_10) (mask := mask_g4_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_13.symm)
    (by intro i hi; unfold mask_g4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_10_13.symm)
    (by decide +kernel)

private theorem hst_g4_1_11_16 : statsWU 339 104 52 = (808992, 157500630, 54643212, 36443859258) := groupStats_339_104_52
private def ivs_g4_1_11 : List AQInterval := [⟨16, 338, 9, 1438051, 1851961, 0, 0, 0⟩, ⟨16, 341, 8, 1851962, 2280943, 0, 0, 0⟩, ⟨16, 315, 5, 2280944, 2926033, 580441087472, 574267700071, 0⟩, ⟨16, 222, 0, 2926034, 4490000, 0, 0, 0⟩]
private def mask_g4_1_11 (i : Nat) : Bool := (i == 16)
private def pSt_g4_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (808992, 157500630, 54643212, 36443859258)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_11 : checkProfileCanon true 11 4 1 ivs_g4_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_11) (mask := mask_g4_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_16.symm)
    (by intro i hi; unfold mask_g4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_11_16.symm)
    (by decide +kernel)

private theorem hst_g4_1_12_8 : statsWU 272 84 42 = (427119, 66772937, 23279641, 12403678133) := groupStats_272_84_42
private def ivs_g4_1_12 : List AQInterval := [⟨8, 271, 7, 1569122, 2056132, 2763514948, 1214551789, 0⟩, ⟨8, 260, 5, 2056133, 2940726, 62345881034, 61044164157, 0⟩, ⟨8, 174, 0, 2940727, 4490000, 0, 0, 0⟩]
private def mask_g4_1_12 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (427119, 66772937, 23279641, 12403678133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_12 : checkProfileCanon true 12 4 1 ivs_g4_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_12) (mask := mask_g4_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_12_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_13_13 : statsWU 287 89 42 = (502584, 82946312, 28980366, 16259343008) := groupStats_287_89_42
private def ivs_g4_1_13 : List AQInterval := [⟨13, 289, 7, 1700193, 2228342, 69304488648, 67589054683, 0⟩, ⟨13, 276, 5, 2228343, 3058709, 190093450030, 187188196991, 0⟩, ⟨13, 188, 0, 3058710, 4490000, 0, 0, 0⟩]
private def mask_g4_1_13 (i : Nat) : Bool := (i == 13)
private def pSt_g4_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (502584, 82946312, 28980366, 16259343008)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_13 : checkProfileCanon true 13 4 1 ivs_g4_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_13) (mask := mask_g4_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_13.symm)
    (by intro i hi; unfold mask_g4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_13_13.symm)
    (by decide +kernel)

private theorem hst_g4_1_14_13 : statsWU 286 89 42 = (500520, 82353944, 28858418, 16089333392) := groupStats_286_89_42
private def ivs_g4_1_14 : List AQInterval := [⟨13, 296, 7, 1831264, 2407695, 1596692810, 0, 0⟩, ⟨13, 284, 5, 2407696, 3334074, 166620059645, 163628766416, 0⟩, ⟨13, 186, 0, 3334075, 4490000, 0, 0, 0⟩]
private def mask_g4_1_14 (i : Nat) : Bool := (i == 13)
private def pSt_g4_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (500520, 82353944, 28858418, 16089333392)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_14 : checkProfileCanon true 14 4 1 ivs_g4_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_14) (mask := mask_g4_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_13.symm)
    (by intro i hi; unfold mask_g4_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_14_13.symm)
    (by decide +kernel)

private theorem hst_g4_1_15_4 : statsWU 259 87 41 = (427371, 64313249, 24026688, 11417974939) := groupStats_259_87_41
private def ivs_g4_1_15 : List AQInterval := [⟨4, 267, 6, 1962335, 2391980, 17865954223, 16670716050, 0⟩, ⟨4, 267, 5, 2391981, 3050692, 31184586215, 30207633871, 0⟩, ⟨4, 205, 1, 3050693, 4490000, 390000735652, 389764024394, 0⟩]
private def mask_g4_1_15 (i : Nat) : Bool := (i == 4)
private def pSt_g4_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (427371, 64313249, 24026688, 11417974939)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_15 : checkProfileCanon true 15 4 1 ivs_g4_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_15) (mask := mask_g4_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_4.symm)
    (by intro i hi; unfold mask_g4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_15_4.symm)
    (by decide +kernel)

private theorem hst_g4_1_16_8 : statsWU 268 84 42 = (419723, 64772319, 22866669, 11862501719) := groupStats_268_84_42
private def ivs_g4_1_16 : List AQInterval := [⟨8, 279, 6, 2093406, 2714410, 5937388460, 4629403749, 0⟩, ⟨8, 263, 4, 2714411, 3888757, 89199650479, 87376796448, 0⟩, ⟨8, 174, 0, 3888758, 4490000, 0, 0, 0⟩]
private def mask_g4_1_16 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (419723, 64772319, 22866669, 11862501719)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_16 : checkProfileCanon true 16 4 1 ivs_g4_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_16) (mask := mask_g4_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_16_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_17_8 : statsWU 267 84 42 = (417874, 64276787, 22763426, 11729699143) := groupStats_267_84_42
private def ivs_g4_1_17 : List AQInterval := [⟨8, 283, 6, 2224477, 2340318, 0, 0, 0⟩, ⟨8, 264, 5, 2340319, 2932369, 41329863191, 40136638147, 0⟩, ⟨8, 270, 4, 2932370, 4233758, 59366452075, 58314670982, 0⟩, ⟨8, 174, 0, 4233759, 4490000, 0, 0, 0⟩]
private def mask_g4_1_17 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (417874, 64276787, 22763426, 11729699143)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_17 : checkProfileCanon true 17 4 1 ivs_g4_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_17) (mask := mask_g4_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_17_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_18_2 : statsWU 192 67 30 = (187891, 21066763, 8085699, 2779108739) := groupStats_192_67_30
private def ivs_g4_1_18 : List AQInterval := [⟨2, 207, 4, 2355548, 2969938, 28148209807, 27778257063, 0⟩, ⟨2, 203, 3, 2969939, 4090322, 51574001004, 51186208744, 0⟩, ⟨2, 127, 0, 4090323, 4490000, 0, 0, 0⟩]
private def mask_g4_1_18 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (187891, 21066763, 8085699, 2779108739)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_18 : checkProfileCanon true 18 4 1 ivs_g4_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_18) (mask := mask_g4_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_18_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_19_2 : statsWU 191 67 30 = (186713, 20840587, 8033526, 2735682947) := groupStats_191_67_30
private def ivs_g4_1_19 : List AQInterval := [⟨2, 212, 4, 2486619, 3187242, 6239267371, 5869433015, 0⟩, ⟨2, 208, 3, 3187243, 4409685, 22589851052, 22318496981, 0⟩, ⟨2, 124, 0, 4409686, 4490000, 0, 0, 0⟩]
private def mask_g4_1_19 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (186713, 20840587, 8033526, 2735682947)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_19 : checkProfileCanon true 19 4 1 ivs_g4_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_19) (mask := mask_g4_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_19_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_20_8 : statsWU 264 84 42 = (412327, 62801285, 22453697, 11337211913) := groupStats_264_84_42
private def ivs_g4_1_20 : List AQInterval := [⟨8, 280, 5, 2617690, 3368149, 35269052437, 33429079654, 0⟩, ⟨8, 247, 3, 3368150, 4490000, 47831667383, 47322544392, 0⟩]
private def mask_g4_1_20 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (412327, 62801285, 22453697, 11337211913)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_20 : checkProfileCanon true 20 4 1 ivs_g4_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_20) (mask := mask_g4_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_20_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_21_8 : statsWU 263 84 42 = (410478, 62313149, 22350454, 11208344009) := groupStats_263_84_42
private def ivs_g4_1_21 : List AQInterval := [⟨8, 287, 5, 2748761, 3584739, 20430272106, 19388504750, 0⟩, ⟨8, 247, 3, 3584740, 4490000, 567610792, 131670488, 0⟩]
private def mask_g4_1_21 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (410478, 62313149, 22350454, 11208344009)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_21 : checkProfileCanon true 21 4 1 ivs_g4_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_21) (mask := mask_g4_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_21_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_22_8 : statsWU 262 84 42 = (408629, 61826862, 22247211, 11080450528) := groupStats_262_84_42
private def ivs_g4_1_22 : List AQInterval := [⟨8, 292, 5, 2879832, 3749896, 0, 0, 0⟩, ⟨8, 228, 2, 3749897, 4490000, 195521540846, 194994145234, 0⟩]
private def mask_g4_1_22 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (408629, 61826862, 22247211, 11080450528)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_22 : checkProfileCanon true 22 4 1 ivs_g4_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_22) (mask := mask_g4_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_22_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_23_8 : statsWU 261 84 42 = (406780, 61342424, 22143968, 10953527772) := groupStats_261_84_42
private def ivs_g4_1_23 : List AQInterval := [⟨8, 296, 5, 3010903, 3745412, 0, 0, 0⟩, ⟨8, 248, 3, 3745413, 4490000, 0, 0, 0⟩]
private def mask_g4_1_23 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (406780, 61342424, 22143968, 10953527772)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_23 : checkProfileCanon true 23 4 1 ivs_g4_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_23) (mask := mask_g4_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_23_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_24_2 : statsWU 186 67 30 = (180823, 19727377, 7772661, 2525274477) := groupStats_186_67_30
private def ivs_g4_1_24 : List AQInterval := [⟨2, 206, 3, 3141974, 4067183, 48267379233, 47623073814, 0⟩, ⟨2, 182, 2, 4067184, 4490000, 0, 0, 0⟩]
private def mask_g4_1_24 (i : Nat) : Bool := (i == 2)
private def pSt_g4_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (180823, 19727377, 7772661, 2525274477)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_24 : checkProfileCanon true 24 4 1 ivs_g4_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_24) (mask := mask_g4_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_2.symm)
    (by intro i hi; unfold mask_g4_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_24_2.symm)
    (by decide +kernel)

private theorem hst_g4_1_25_8 : statsWU 259 84 42 = (403082, 60379095, 21937482, 10702579643) := groupStats_259_84_42
private def ivs_g4_1_25 : List AQInterval := [⟨8, 274, 4, 3273045, 4105666, 54323018652, 53247424851, 0⟩, ⟨8, 231, 2, 4105667, 4490000, 176304765487, 175722421553, 0⟩]
private def mask_g4_1_25 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (403082, 60379095, 21937482, 10702579643)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_25 : checkProfileCanon true 25 4 1 ivs_g4_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_25) (mask := mask_g4_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_25_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_26_8 : statsWU 258 84 42 = (401233, 59900204, 21834239, 10578546874) := groupStats_258_84_42
private def ivs_g4_1_26 : List AQInterval := [⟨8, 281, 4, 3404116, 4410033, 40415906220, 39385818554, 0⟩, ⟨8, 229, 2, 4410034, 4490000, 135935888135, 135623153803, 0⟩]
private def mask_g4_1_26 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (401233, 59900204, 21834239, 10578546874)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_26 : checkProfileCanon true 26 4 1 ivs_g4_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_26) (mask := mask_g4_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_26_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_27_8 : statsWU 257 84 42 = (399384, 59423162, 21730996, 10455470038) := groupStats_257_84_42
private def ivs_g4_1_27 : List AQInterval := [⟨8, 282, 4, 3535187, 4490000, 2734216768, 1970867362, 0⟩]
private def mask_g4_1_27 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (399384, 59423162, 21730996, 10455470038)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_27 : checkProfileCanon true 27 4 1 ivs_g4_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_27) (mask := mask_g4_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_27_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_28_8 : statsWU 256 84 42 = (397535, 58947969, 21627753, 10333345437) := groupStats_256_84_42
private def ivs_g4_1_28 : List AQInterval := [⟨8, 283, 4, 3666258, 4490000, 0, 0, 0⟩]
private def mask_g4_1_28 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (397535, 58947969, 21627753, 10333345437)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_28 : checkProfileCanon true 28 4 1 ivs_g4_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_28) (mask := mask_g4_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_28_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_29_8 : statsWU 255 84 42 = (395686, 58474625, 21524510, 10212169373) := groupStats_255_84_42
private def ivs_g4_1_29 : List AQInterval := [⟨8, 284, 4, 3797329, 4490000, 0, 0, 0⟩]
private def mask_g4_1_29 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (395686, 58474625, 21524510, 10212169373)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_29 : checkProfileCanon true 29 4 1 ivs_g4_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_29) (mask := mask_g4_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_29_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_30_8 : statsWU 254 84 42 = (393837, 58003130, 21421267, 10091938148) := groupStats_254_84_42
private def ivs_g4_1_30 : List AQInterval := [⟨8, 285, 4, 3928400, 4490000, 0, 0, 0⟩]
private def mask_g4_1_30 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (393837, 58003130, 21421267, 10091938148)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_30 : checkProfileCanon true 30 4 1 ivs_g4_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_30) (mask := mask_g4_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_30_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_31_8 : statsWU 253 84 42 = (391988, 57533484, 21318024, 9972648064) := groupStats_253_84_42
private def ivs_g4_1_31 : List AQInterval := [⟨8, 287, 4, 4059471, 4490000, 0, 0, 0⟩]
private def mask_g4_1_31 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391988, 57533484, 21318024, 9972648064)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_31 : checkProfileCanon true 31 4 1 ivs_g4_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_31) (mask := mask_g4_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_31_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_32_8 : statsWU 252 84 42 = (390139, 57065687, 21214781, 9854295423) := groupStats_252_84_42
private def ivs_g4_1_32 : List AQInterval := [⟨8, 290, 4, 4190542, 4490000, 0, 0, 0⟩]
private def mask_g4_1_32 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (390139, 57065687, 21214781, 9854295423)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_32 : checkProfileCanon true 32 4 1 ivs_g4_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_32) (mask := mask_g4_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_32_8.symm)
    (by decide +kernel)

theorem groupHi_4_1_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 4 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_g4_1_3, hpr_g4_1_3⟩
  | 4 => exact ⟨ivs_g4_1_4, hpr_g4_1_4⟩
  | 5 => exact ⟨ivs_g4_1_5, hpr_g4_1_5⟩
  | 6 => exact ⟨ivs_g4_1_6, hpr_g4_1_6⟩
  | 7 => exact ⟨ivs_g4_1_7, hpr_g4_1_7⟩
  | 8 => exact ⟨ivs_g4_1_8, hpr_g4_1_8⟩
  | 9 => exact ⟨ivs_g4_1_9, hpr_g4_1_9⟩
  | 10 => exact ⟨ivs_g4_1_10, hpr_g4_1_10⟩
  | 11 => exact ⟨ivs_g4_1_11, hpr_g4_1_11⟩
  | 12 => exact ⟨ivs_g4_1_12, hpr_g4_1_12⟩
  | 13 => exact ⟨ivs_g4_1_13, hpr_g4_1_13⟩
  | 14 => exact ⟨ivs_g4_1_14, hpr_g4_1_14⟩
  | 15 => exact ⟨ivs_g4_1_15, hpr_g4_1_15⟩
  | 16 => exact ⟨ivs_g4_1_16, hpr_g4_1_16⟩
  | 17 => exact ⟨ivs_g4_1_17, hpr_g4_1_17⟩
  | 18 => exact ⟨ivs_g4_1_18, hpr_g4_1_18⟩
  | 19 => exact ⟨ivs_g4_1_19, hpr_g4_1_19⟩
  | 20 => exact ⟨ivs_g4_1_20, hpr_g4_1_20⟩
  | 21 => exact ⟨ivs_g4_1_21, hpr_g4_1_21⟩
  | 22 => exact ⟨ivs_g4_1_22, hpr_g4_1_22⟩
  | 23 => exact ⟨ivs_g4_1_23, hpr_g4_1_23⟩
  | 24 => exact ⟨ivs_g4_1_24, hpr_g4_1_24⟩
  | 25 => exact ⟨ivs_g4_1_25, hpr_g4_1_25⟩
  | 26 => exact ⟨ivs_g4_1_26, hpr_g4_1_26⟩
  | 27 => exact ⟨ivs_g4_1_27, hpr_g4_1_27⟩
  | 28 => exact ⟨ivs_g4_1_28, hpr_g4_1_28⟩
  | 29 => exact ⟨ivs_g4_1_29, hpr_g4_1_29⟩
  | 30 => exact ⟨ivs_g4_1_30, hpr_g4_1_30⟩
  | 31 => exact ⟨ivs_g4_1_31, hpr_g4_1_31⟩
  | 32 => exact ⟨ivs_g4_1_32, hpr_g4_1_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
