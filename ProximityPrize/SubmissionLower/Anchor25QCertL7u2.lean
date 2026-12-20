import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup46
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

private abbrev pB_g7_2_0 := baseRank_64_30
private abbrev pT_g7_2_0 := tailRank_64_30
private theorem hpT_g7_2_0 : buildWUTables 64 30 = (pB_g7_2_0, pT_g7_2_0) := rank_eq_64_30
private abbrev pB_g7_2_1 := baseRank_66_34
private abbrev pT_g7_2_1 := tailRank_66_34
private theorem hpT_g7_2_1 : buildWUTables 66 34 = (pB_g7_2_1, pT_g7_2_1) := rank_eq_66_34
private abbrev pB_g7_2_4 := baseRank_67_34
private abbrev pT_g7_2_4 := tailRank_67_34
private theorem hpT_g7_2_4 : buildWUTables 67 34 = (pB_g7_2_4, pT_g7_2_4) := rank_eq_67_34
private abbrev pB_g7_2_5 := baseRank_81_41
private abbrev pT_g7_2_5 := tailRank_81_41
private theorem hpT_g7_2_5 : buildWUTables 81 41 = (pB_g7_2_5, pT_g7_2_5) := rank_eq_81_41
private abbrev pB_g7_2_6 := baseRank_70_36
private abbrev pT_g7_2_6 := tailRank_70_36
private theorem hpT_g7_2_6 : buildWUTables 70 36 = (pB_g7_2_6, pT_g7_2_6) := rank_eq_70_36
private abbrev pB_g7_2_7 := baseRank_61_29
private abbrev pT_g7_2_7 := tailRank_61_29
private theorem hpT_g7_2_7 : buildWUTables 61 29 = (pB_g7_2_7, pT_g7_2_7) := rank_eq_61_29
private abbrev pB_g7_2_11 := baseRank_111_55
private abbrev pT_g7_2_11 := tailRank_111_55
private theorem hpT_g7_2_11 : buildWUTables 111 55 = (pB_g7_2_11, pT_g7_2_11) := rank_eq_111_55
private abbrev pB_g7_2_12 := baseRank_111_55
private abbrev pT_g7_2_12 := tailRank_111_55
private theorem hpT_g7_2_12 : buildWUTables 111 55 = (pB_g7_2_12, pT_g7_2_12) := rank_eq_111_55
private abbrev pB_g7_2_13 := baseRank_73_34
private abbrev pT_g7_2_13 := tailRank_73_34
private theorem hpT_g7_2_13 : buildWUTables 73 34 = (pB_g7_2_13, pT_g7_2_13) := rank_eq_73_34
private abbrev pB_g7_2_14 := baseRank_72_34
private abbrev pT_g7_2_14 := tailRank_72_34
private theorem hpT_g7_2_14 : buildWUTables 72 34 = (pB_g7_2_14, pT_g7_2_14) := rank_eq_72_34
private abbrev pB_g7_2_15 := baseRank_58_27
private abbrev pT_g7_2_15 := tailRank_58_27
private theorem hpT_g7_2_15 : buildWUTables 58 27 = (pB_g7_2_15, pT_g7_2_15) := rank_eq_58_27
private abbrev pB_g7_2_17 := baseRank_62_29
private abbrev pT_g7_2_17 := tailRank_62_29
private theorem hpT_g7_2_17 : buildWUTables 62 29 = (pB_g7_2_17, pT_g7_2_17) := rank_eq_62_29
private abbrev pB_g7_2_18 := baseRank_59_28
private abbrev pT_g7_2_18 := tailRank_59_28
private theorem hpT_g7_2_18 : buildWUTables 59 28 = (pB_g7_2_18, pT_g7_2_18) := rank_eq_59_28
private abbrev pB_g7_2_19 := baseRank_77_36
private abbrev pT_g7_2_19 := tailRank_77_36
private theorem hpT_g7_2_19 : buildWUTables 77 36 = (pB_g7_2_19, pT_g7_2_19) := rank_eq_77_36
private abbrev pB_g7_2_20 := baseRank_76_36
private abbrev pT_g7_2_20 := tailRank_76_36
private theorem hpT_g7_2_20 : buildWUTables 76 36 = (pB_g7_2_20, pT_g7_2_20) := rank_eq_76_36
private abbrev pB_g7_2_36 := baseRank_93_45
private abbrev pT_g7_2_36 := tailRank_93_45
private theorem hpT_g7_2_36 : buildWUTables 93 45 = (pB_g7_2_36, pT_g7_2_36) := rank_eq_93_45
private abbrev pB_g7_2_51 := baseRank_86_41
private abbrev pT_g7_2_51 := tailRank_86_41
private theorem hpT_g7_2_51 : buildWUTables 86 41 = (pB_g7_2_51, pT_g7_2_51) := rank_eq_86_41
private abbrev pB_g7_2_54 := baseRank_84_41
private abbrev pT_g7_2_54 := tailRank_84_41
private theorem hpT_g7_2_54 : buildWUTables 84 41 = (pB_g7_2_54, pT_g7_2_54) := rank_eq_84_41
private abbrev pB_g7_2_55 := baseRank_64_29
private abbrev pT_g7_2_55 := tailRank_64_29
private theorem hpT_g7_2_55 : buildWUTables 64 29 = (pB_g7_2_55, pT_g7_2_55) := rank_eq_64_29
private abbrev pB_g7_2_58 := baseRank_84_40
private abbrev pT_g7_2_58 := tailRank_84_40
private theorem hpT_g7_2_58 : buildWUTables 84 40 = (pB_g7_2_58, pT_g7_2_58) := rank_eq_84_40
private def pTbl_g7_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g7_2_0, pT_g7_2_0)
  | 1 => (pB_g7_2_1, pT_g7_2_1)
  | 4 => (pB_g7_2_4, pT_g7_2_4)
  | 5 => (pB_g7_2_5, pT_g7_2_5)
  | 6 => (pB_g7_2_6, pT_g7_2_6)
  | 7 => (pB_g7_2_7, pT_g7_2_7)
  | 11 => (pB_g7_2_11, pT_g7_2_11)
  | 12 => (pB_g7_2_12, pT_g7_2_12)
  | 13 => (pB_g7_2_13, pT_g7_2_13)
  | 14 => (pB_g7_2_14, pT_g7_2_14)
  | 15 => (pB_g7_2_15, pT_g7_2_15)
  | 17 => (pB_g7_2_17, pT_g7_2_17)
  | 18 => (pB_g7_2_18, pT_g7_2_18)
  | 19 => (pB_g7_2_19, pT_g7_2_19)
  | 20 => (pB_g7_2_20, pT_g7_2_20)
  | 36 => (pB_g7_2_36, pT_g7_2_36)
  | 51 => (pB_g7_2_51, pT_g7_2_51)
  | 54 => (pB_g7_2_54, pT_g7_2_54)
  | 55 => (pB_g7_2_55, pT_g7_2_55)
  | 58 => (pB_g7_2_58, pT_g7_2_58)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g7_2_5_14 : statsWU 269 72 34 = (319410, 48553960, 14945840, 8874639410) := groupStats_269_72_34
private def ivs_g7_2_5 : List AQInterval := [⟨14, 234, 5, 644948, 1225460, 0, 0, 0⟩, ⟨14, 229, 4, 1225461, 1510693, 44321350895, 43177405502, 0⟩, ⟨14, 237, 4, 1510694, 1899223, 13497148925, 12603869395, 0⟩, ⟨14, 247, 4, 1899224, 2281693, 0, 0, 0⟩, ⟨14, 230, 2, 2281694, 6000000, 0, 0, 0⟩]
private def mask_g7_2_5 (i : Nat) : Bool := (i == 14)
private def pSt_g7_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (319410, 48553960, 14945840, 8874639410)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_5 : checkProfileCanon false 5 7 2 ivs_g7_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_5) (mask := mask_g7_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_14.symm)
    (by intro i hi; unfold mask_g7_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_5_14.symm)
    (by decide +kernel)

private theorem hst_g7_2_6_14 : statsWU 268 72 34 = (318045, 48186775, 14880635, 8775866645) := groupStats_268_72_34
private def ivs_g7_2_6 : List AQInterval := [⟨14, 234, 5, 776019, 1209478, 0, 0, 0⟩, ⟨14, 229, 4, 1209479, 1471226, 61223590259, 57649996416, 0⟩, ⟨14, 236, 4, 1471227, 1844965, 20239805188, 19365521770, 0⟩, ⟨14, 246, 4, 1844966, 2223319, 9073108447, 8334889156, 0⟩, ⟨14, 226, 2, 2223320, 3423850, 228006496141, 227595638376, 0⟩, ⟨14, 232, 2, 3423851, 6000000, 0, 0, 0⟩]
private def mask_g7_2_6 (i : Nat) : Bool := (i == 14)
private def pSt_g7_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (318045, 48186775, 14880635, 8775866645)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_6 : checkProfileCanon false 6 7 2 ivs_g7_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_6) (mask := mask_g7_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_14.symm)
    (by intro i hi; unfold mask_g7_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_6_14.symm)
    (by decide +kernel)

private theorem hst_g7_2_7_5 : statsWU 277 81 41 = (408975, 64677746, 21522417, 12209407630) := groupStats_277_81_41
private theorem hst_g7_2_7_51 : statsWU 293 86 41 = (484932, 81156397, 27071233, 16206078553) := groupStats_293_86_41
private def ivs_g7_2_7 : List AQInterval := [⟨5, 245, 5, 907090, 1406397, 17291476259, 15696760109, 0⟩, ⟨51, 263, 5, 1406398, 1687904, 17352701804, 15931498226, 0⟩, ⟨51, 271, 5, 1687905, 1922324, 0, 0, 0⟩, ⟨5, 253, 4, 1922325, 2209763, 32298062588, 31096859502, 0⟩, ⟨5, 261, 4, 2209764, 2547668, 12079167422, 11097342634, 0⟩, ⟨5, 238, 2, 2547669, 6000000, 0, 0, 0⟩]
private def mask_g7_2_7 (i : Nat) : Bool := (i == 5) || ((i == 51))
private def pSt_g7_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (408975, 64677746, 21522417, 12209407630)
  | 51 => (484932, 81156397, 27071233, 16206078553)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_7 : checkProfileCanon false 7 7 2 ivs_g7_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_7) (mask := mask_g7_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => subst hi; exact hpT_g7_2_51.symm)
    (by intro i hi; unfold mask_g7_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_7_5.symm | inr hi => subst hi; exact hst_g7_2_7_51.symm)
    (by decide +kernel)

private theorem hst_g7_2_8_5 : statsWU 276 81 41 = (407253, 64200752, 21429716, 12077280292) := groupStats_276_81_41
private theorem hst_g7_2_8_36 : statsWU 297 93 45 = (566881, 96937778, 34188649, 19670874384) := groupStats_297_93_45
private theorem hst_g7_2_8_51 : statsWU 292 86 41 = (483000, 80590321, 26960892, 16040218285) := groupStats_292_86_41
private def ivs_g7_2_8 : List AQInterval := [⟨5, 250, 5, 1038161, 1520885, 5168276043, 3988169283, 0⟩, ⟨51, 266, 5, 1520886, 1784301, 0, 0, 0⟩, ⟨36, 276, 5, 1784302, 2005523, 8127937303, 6472856212, 0⟩, ⟨5, 255, 4, 2005524, 2299699, 20857370292, 19506043581, 0⟩, ⟨5, 263, 4, 2299700, 2634070, 0, 0, 0⟩, ⟨5, 222, 1, 2634071, 6000000, 441531738563, 441144856965, 0⟩]
private def mask_g7_2_8 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g7_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (407253, 64200752, 21429716, 12077280292)
  | 36 => (566881, 96937778, 34188649, 19670874384)
  | 51 => (483000, 80590321, 26960892, 16040218285)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_8 : checkProfileCanon false 8 7 2 ivs_g7_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_8) (mask := mask_g7_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_36.symm | inr hi => subst hi; exact hpT_g7_2_51.symm)
    (by intro i hi; unfold mask_g7_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_8_36.symm | inr hi => subst hi; exact hst_g7_2_8_51.symm)
    (by decide +kernel)

private theorem hst_g7_2_9_1 : statsWU 260 66 34 = (263568, 38501447, 11331826, 6791284695) := groupStats_260_66_34
private theorem hst_g7_2_9_5 : statsWU 275 81 41 = (405531, 63725480, 21337015, 11946105220) := groupStats_275_81_41
private theorem hst_g7_2_9_14 : statsWU 265 72 34 = (313950, 47093410, 14685020, 8483935460) := groupStats_265_72_34
private theorem hst_g7_2_9_15 : statsWU 214 58 27 = (166656, 20181280, 6268388, 2936829728) := groupStats_214_58_27
private theorem hst_g7_2_9_17 : statsWU 230 62 29 = (204000, 26534705, 8208410, 4148829005) := groupStats_230_62_29
private def ivs_g7_2_9 : List AQInterval := [⟨1, 234, 4, 1169232, 1750996, 2212026045, 1601200846, 0⟩, ⟨14, 243, 4, 1750997, 2109102, 4914492325, 4169367313, 0⟩, ⟨15, 201, 3, 2109103, 2488440, 2717604220, 2412575501, 0⟩, ⟨17, 219, 3, 2488441, 2907889, 685214233, 317602783, 0⟩, ⟨5, 241, 2, 2907890, 6000000, 0, 0, 0⟩]
private def mask_g7_2_9 (i : Nat) : Bool := (i == 1) || ((i == 5) || ((i == 14) || ((i == 15) || ((i == 17)))))
private def pSt_g7_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (263568, 38501447, 11331826, 6791284695)
  | 5 => (405531, 63725480, 21337015, 11946105220)
  | 14 => (313950, 47093410, 14685020, 8483935460)
  | 15 => (166656, 20181280, 6268388, 2936829728)
  | 17 => (204000, 26534705, 8208410, 4148829005)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_9 : checkProfileCanon false 9 7 2 ivs_g7_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_9) (mask := mask_g7_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_15.symm | inr hi => subst hi; exact hpT_g7_2_17.symm)
    (by intro i hi; unfold mask_g7_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_9_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_9_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_9_15.symm | inr hi => subst hi; exact hst_g7_2_9_17.symm)
    (by decide +kernel)

private theorem hst_g7_2_10_5 : statsWU 274 81 41 = (403809, 63251930, 21244314, 11815878970) := groupStats_274_81_41
private theorem hst_g7_2_10_6 : statsWU 259 70 36 = (291600, 42725340, 13281030, 7521697260) := groupStats_259_70_36
private theorem hst_g7_2_10_7 : statsWU 207 61 29 = (175725, 20785380, 6945835, 2934434250) := groupStats_207_61_29
private theorem hst_g7_2_10_14 : statsWU 264 72 34 = (312585, 46731685, 14619815, 8388078335) := groupStats_264_72_34
private theorem hst_g7_2_10_17 : statsWU 229 62 29 = (202980, 26300105, 8166495, 4094871005) := groupStats_229_62_29
private theorem hst_g7_2_10_20 : statsWU 213 76 36 = (266992, 33314837, 13081498, 4879914423) := groupStats_213_76_36
private def ivs_g7_2_10 : List AQInterval := [⟨6, 235, 4, 1300303, 1847587, 15544504936, 14842966546, 0⟩, ⟨14, 245, 4, 1847588, 2173827, 0, 0, 0⟩, ⟨7, 197, 3, 2173828, 2520587, 2730499213, 2406224473, 0⟩, ⟨17, 219, 3, 2520588, 2896977, 0, 0, 0⟩, ⟨20, 197, 2, 2896978, 3851321, 137434155485, 137117804504, 0⟩, ⟨5, 243, 2, 3851322, 6000000, 0, 0, 0⟩]
private def mask_g7_2_10 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 7) || ((i == 14) || ((i == 17) || ((i == 20))))))
private def pSt_g7_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (403809, 63251930, 21244314, 11815878970)
  | 6 => (291600, 42725340, 13281030, 7521697260)
  | 7 => (175725, 20785380, 6945835, 2934434250)
  | 14 => (312585, 46731685, 14619815, 8388078335)
  | 17 => (202980, 26300105, 8166495, 4094871005)
  | 20 => (266992, 33314837, 13081498, 4879914423)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_10 : checkProfileCanon false 10 7 2 ivs_g7_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_10) (mask := mask_g7_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_17.symm | inr hi => subst hi; exact hpT_g7_2_20.symm)
    (by intro i hi; unfold mask_g7_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_10_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_10_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_10_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_10_17.symm | inr hi => subst hi; exact hst_g7_2_10_20.symm)
    (by decide +kernel)

private theorem hst_g7_2_11_5 : statsWU 273 81 41 = (402087, 62780102, 21151613, 11686598098) := groupStats_273_81_41
private theorem hst_g7_2_11_6 : statsWU 258 70 36 = (290304, 42389676, 13220760, 7434760284) := groupStats_258_70_36
private theorem hst_g7_2_11_7 : statsWU 206 61 29 = (174735, 20580450, 6905780, 2892013740) := groupStats_206_61_29
private theorem hst_g7_2_11_15 : statsWU 212 58 27 = (164864, 19798688, 6199536, 2855145888) := groupStats_212_58_27
private theorem hst_g7_2_11_17 : statsWU 228 62 29 = (201960, 26066525, 8124580, 4041381185) := groupStats_228_62_29
private theorem hst_g7_2_11_18 : statsWU 180 59 28 = (140592, 14654976, 5356590, 1807373264) := groupStats_180_59_28
private def ivs_g7_2_11 : List AQInterval := [⟨6, 238, 4, 1431374, 1955961, 4131875570, 3267860562, 0⟩, ⟨15, 197, 3, 1955962, 2243028, 7917343187, 7523358810, 0⟩, ⟨7, 198, 3, 2243029, 2567838, 0, 0, 0⟩, ⟨17, 220, 3, 2567839, 2928101, 0, 0, 0⟩, ⟨18, 173, 2, 2928102, 3513263, 32288971652, 32033347513, 0⟩, ⟨5, 244, 2, 3513264, 6000000, 0, 0, 0⟩]
private def mask_g7_2_11 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 7) || ((i == 15) || ((i == 17) || ((i == 18))))))
private def pSt_g7_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (402087, 62780102, 21151613, 11686598098)
  | 6 => (290304, 42389676, 13220760, 7434760284)
  | 7 => (174735, 20580450, 6905780, 2892013740)
  | 15 => (164864, 19798688, 6199536, 2855145888)
  | 17 => (201960, 26066525, 8124580, 4041381185)
  | 18 => (140592, 14654976, 5356590, 1807373264)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_11 : checkProfileCanon false 11 7 2 ivs_g7_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_11) (mask := mask_g7_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_15.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_17.symm | inr hi => subst hi; exact hpT_g7_2_18.symm)
    (by intro i hi; unfold mask_g7_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_11_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_11_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_11_15.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_11_17.symm | inr hi => subst hi; exact hst_g7_2_11_18.symm)
    (by decide +kernel)

private theorem hst_g7_2_12_4 : statsWU 247 67 34 = (255255, 35681555, 11122930, 5991770785) := groupStats_247_67_34
private theorem hst_g7_2_12_5 : statsWU 272 81 41 = (400365, 62309996, 21058912, 11558259160) := groupStats_272_81_41
private theorem hst_g7_2_12_7 : statsWU 205 61 29 = (173745, 20376510, 6865725, 2850002100) := groupStats_205_61_29
private theorem hst_g7_2_12_14 : statsWU 262 72 34 = (309855, 46012330, 14489405, 8198527610) := groupStats_262_72_34
private theorem hst_g7_2_12_19 : statsWU 255 77 36 = (337995, 49398034, 16856423, 8595916294) := groupStats_255_77_36
private theorem hst_g7_2_12_20 : statsWU 211 76 36 = (263958, 32670112, 12928466, 4742909602) := groupStats_211_76_36
private def ivs_g7_2_12 : List AQInterval := [⟨14, 243, 4, 1562445, 2024641, 23398663379, 22465390183, 0⟩, ⟨19, 243, 4, 2024642, 2290032, 11147916865, 10320519156, 0⟩, ⟨7, 199, 3, 2290033, 2602431, 0, 0, 0⟩, ⟨4, 234, 3, 2602432, 2935179, 18716759556, 18151267890, 0⟩, ⟨20, 216, 3, 2935180, 3455661, 7496755357, 6802566461, 0⟩, ⟨5, 245, 2, 3455662, 6000000, 0, 0, 0⟩]
private def mask_g7_2_12 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 7) || ((i == 14) || ((i == 19) || ((i == 20))))))
private def pSt_g7_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (255255, 35681555, 11122930, 5991770785)
  | 5 => (400365, 62309996, 21058912, 11558259160)
  | 7 => (173745, 20376510, 6865725, 2850002100)
  | 14 => (309855, 46012330, 14489405, 8198527610)
  | 19 => (337995, 49398034, 16856423, 8595916294)
  | 20 => (263958, 32670112, 12928466, 4742909602)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_12 : checkProfileCanon false 12 7 2 ivs_g7_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_12) (mask := mask_g7_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_19.symm | inr hi => subst hi; exact hpT_g7_2_20.symm)
    (by intro i hi; unfold mask_g7_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_12_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_12_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_12_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_12_19.symm | inr hi => subst hi; exact hst_g7_2_12_20.symm)
    (by decide +kernel)

private theorem hst_g7_2_13_5 : statsWU 271 81 41 = (398643, 61841612, 20966211, 11430858712) := groupStats_271_81_41
private theorem hst_g7_2_13_13 : statsWU 204 73 34 = (235900, 28202300, 11088210, 3957396800) := groupStats_204_73_34
private theorem hst_g7_2_13_14 : statsWU 261 72 34 = (308490, 45654700, 14424200, 8104828550) := groupStats_261_72_34
private theorem hst_g7_2_13_17 : statsWU 226 62 29 = (199920, 25602425, 8040750, 3935797925) := groupStats_226_62_29
private theorem hst_g7_2_13_19 : statsWU 254 77 36 = (336441, 49001764, 16777058, 8494867444) := groupStats_254_77_36
private theorem hst_g7_2_13_20 : statsWU 210 76 36 = (262441, 32350025, 12851950, 4675371245) := groupStats_210_76_36
private def ivs_g7_2_13 : List AQInterval := [⟨14, 246, 4, 1693516, 2150092, 8622614608, 7877043213, 0⟩, ⟨19, 246, 4, 2150093, 2405910, 0, 0, 0⟩, ⟨17, 216, 3, 2405911, 2699170, 3960118895, 3563208755, 0⟩, ⟨13, 206, 3, 2699171, 3058751, 14627865935, 14216578329, 0⟩, ⟨20, 218, 3, 3058752, 3565220, 0, 0, 0⟩, ⟨5, 247, 2, 3565221, 6000000, 0, 0, 0⟩]
private def mask_g7_2_13 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 14) || ((i == 17) || ((i == 19) || ((i == 20))))))
private def pSt_g7_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (398643, 61841612, 20966211, 11430858712)
  | 13 => (235900, 28202300, 11088210, 3957396800)
  | 14 => (308490, 45654700, 14424200, 8104828550)
  | 17 => (199920, 25602425, 8040750, 3935797925)
  | 19 => (336441, 49001764, 16777058, 8494867444)
  | 20 => (262441, 32350025, 12851950, 4675371245)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_13 : checkProfileCanon false 13 7 2 ivs_g7_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_13) (mask := mask_g7_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_19.symm | inr hi => subst hi; exact hpT_g7_2_20.symm)
    (by intro i hi; unfold mask_g7_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_13_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_13_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_13_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_13_19.symm | inr hi => subst hi; exact hst_g7_2_13_20.symm)
    (by decide +kernel)

private theorem hst_g7_2_14_0 : statsWU 177 64 30 = (158410, 16455110, 6523640, 2005032260) := groupStats_177_64_30
private theorem hst_g7_2_14_5 : statsWU 270 81 41 = (396921, 61374950, 20873510, 11304393310) := groupStats_270_81_41
private theorem hst_g7_2_14_13 : statsWU 203 73 34 = (234500, 27916700, 11020450, 3899134400) := groupStats_203_73_34
private theorem hst_g7_2_14_14 : statsWU 260 72 34 = (307125, 45298435, 14358995, 8011843385) := groupStats_260_72_34
private theorem hst_g7_2_14_20 : statsWU 209 76 36 = (260924, 32031455, 12775434, 4608471545) := groupStats_209_76_36
private theorem hst_g7_2_14_51 : statsWU 286 86 41 = (471408, 77234437, 26298846, 15068656057) := groupStats_286_86_41
private def ivs_g7_2_14 : List AQInterval := [⟨14, 249, 4, 1824587, 2225863, 0, 0, 0⟩, ⟨5, 260, 4, 2225864, 2477657, 3835440258, 2850466069, 0⟩, ⟨51, 277, 4, 2477658, 2744511, 25357996871, 24217942314, 0⟩, ⟨13, 206, 3, 2744512, 3085303, 0, 0, 0⟩, ⟨20, 219, 3, 3085304, 3590633, 3860774012, 3407168433, 0⟩, ⟨0, 160, 1, 3590634, 6000000, 106687960240, 106588143157, 0⟩]
private def mask_g7_2_14 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 14) || ((i == 20) || ((i == 51))))))
private def pSt_g7_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (158410, 16455110, 6523640, 2005032260)
  | 5 => (396921, 61374950, 20873510, 11304393310)
  | 13 => (234500, 27916700, 11020450, 3899134400)
  | 14 => (307125, 45298435, 14358995, 8011843385)
  | 20 => (260924, 32031455, 12775434, 4608471545)
  | 51 => (471408, 77234437, 26298846, 15068656057)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_14 : checkProfileCanon false 14 7 2 ivs_g7_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_14) (mask := mask_g7_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_20.symm | inr hi => subst hi; exact hpT_g7_2_51.symm)
    (by intro i hi; unfold mask_g7_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_14_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_14_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_14_20.symm | inr hi => subst hi; exact hst_g7_2_14_51.symm)
    (by decide +kernel)

private theorem hst_g7_2_15_5 : statsWU 269 81 41 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_41
private theorem hst_g7_2_15_13 : statsWU 202 73 34 = (233100, 27632500, 10952690, 3841441800) := groupStats_202_73_34
private theorem hst_g7_2_15_19 : statsWU 252 77 36 = (333333, 48213886, 16618328, 8295139594) := groupStats_252_77_36
private theorem hst_g7_2_15_20 : statsWU 208 76 36 = (259407, 31714402, 12698918, 4542207468) := groupStats_208_76_36
private theorem hst_g7_2_15_51 : statsWU 285 86 41 = (469476, 76681885, 26188505, 14910626185) := groupStats_285_86_41
private def ivs_g7_2_15 : List AQInterval := [⟨19, 245, 4, 1955658, 2292788, 16419573816, 15596587229, 0⟩, ⟨5, 262, 4, 2292789, 2548259, 1710206932, 679877063, 0⟩, ⟨51, 279, 4, 2548260, 2812330, 27293491043, 25680513980, 0⟩, ⟨13, 208, 3, 2812331, 3162649, 7117632298, 6280909069, 0⟩, ⟨20, 220, 3, 3162650, 3636586, 0, 0, 0⟩, ⟨20, 206, 2, 3636587, 4668341, 78455687321, 78137605482, 0⟩, ⟨5, 250, 2, 4668342, 6000000, 0, 0, 0⟩]
private def mask_g7_2_15 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 19) || ((i == 20) || ((i == 51)))))
private def pSt_g7_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (395199, 60910010, 20780809, 11178859510)
  | 13 => (233100, 27632500, 10952690, 3841441800)
  | 19 => (333333, 48213886, 16618328, 8295139594)
  | 20 => (259407, 31714402, 12698918, 4542207468)
  | 51 => (469476, 76681885, 26188505, 14910626185)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_15 : checkProfileCanon false 15 7 2 ivs_g7_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_15) (mask := mask_g7_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_20.symm | inr hi => subst hi; exact hpT_g7_2_51.symm)
    (by intro i hi; unfold mask_g7_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_15_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_15_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_15_20.symm | inr hi => subst hi; exact hst_g7_2_15_51.symm)
    (by decide +kernel)

private theorem hst_g7_2_16_0 : statsWU 175 64 30 = (156240, 16072105, 6431570, 1937431335) := groupStats_175_64_30
private theorem hst_g7_2_16_5 : statsWU 268 81 41 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_41
private theorem hst_g7_2_16_18 : statsWU 175 59 28 = (135952, 13829056, 5175050, 1660350224) := groupStats_175_59_28
private theorem hst_g7_2_16_20 : statsWU 207 76 36 = (257890, 31398866, 12622402, 4476575980) := groupStats_207_76_36
private theorem hst_g7_2_16_51 : statsWU 284 86 41 = (467544, 76131265, 26078164, 14753699485) := groupStats_284_86_41
private def ivs_g7_2_16 : List AQInterval := [⟨5, 260, 4, 2086729, 2424748, 22972019314, 21102517439, 0⟩, ⟨5, 265, 4, 2424749, 2638119, 0, 0, 0⟩, ⟨51, 281, 4, 2638120, 2908721, 8703650456, 6144486868, 0⟩, ⟨20, 214, 3, 2908722, 3294670, 9169238178, 8722341173, 0⟩, ⟨18, 177, 2, 3294671, 3858694, 14708208848, 14502316950, 0⟩, ⟨0, 162, 1, 3858695, 5896150, 114928651419, 114777229902, 0⟩, ⟨5, 251, 2, 5896151, 6000000, 0, 0, 0⟩]
private def mask_g7_2_16 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 18) || ((i == 20) || ((i == 51)))))
private def pSt_g7_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (156240, 16072105, 6431570, 1937431335)
  | 5 => (393477, 60446792, 20688108, 11054253868)
  | 18 => (135952, 13829056, 5175050, 1660350224)
  | 20 => (257890, 31398866, 12622402, 4476575980)
  | 51 => (467544, 76131265, 26078164, 14753699485)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_16 : checkProfileCanon false 16 7 2 ivs_g7_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_16) (mask := mask_g7_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_18.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_20.symm | inr hi => subst hi; exact hpT_g7_2_51.symm)
    (by intro i hi; unfold mask_g7_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_16_18.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_16_20.symm | inr hi => subst hi; exact hst_g7_2_16_51.symm)
    (by decide +kernel)

private theorem hst_g7_2_17_0 : statsWU 174 64 30 = (155155, 15882230, 6385535, 1904203210) := groupStats_174_64_30
private theorem hst_g7_2_17_5 : statsWU 267 81 41 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_41
private theorem hst_g7_2_17_20 : statsWU 206 76 36 = (256373, 31084847, 12545886, 4411574047) := groupStats_206_76_36
private theorem hst_g7_2_17_36 : statsWU 288 93 45 = (546595, 90993980, 32934850, 17929206330) := groupStats_288_93_45
private theorem hst_g7_2_17_51 : statsWU 283 86 41 = (465612, 75582577, 25967823, 14597872093) := groupStats_283_86_41
private def ivs_g7_2_17 : List AQInterval := [⟨5, 264, 4, 2217800, 2567165, 9324105386, 8357548363, 0⟩, ⟨51, 279, 4, 2567166, 2803674, 21533744668, 19843433567, 0⟩, ⟨36, 288, 4, 2803675, 3093351, 19160536007, 17840187745, 0⟩, ⟨20, 218, 3, 3093352, 3518381, 0, 0, 0⟩, ⟨0, 181, 2, 3518382, 4289641, 13789462539, 13510280057, 0⟩, ⟨5, 253, 2, 4289642, 6000000, 0, 0, 0⟩]
private def mask_g7_2_17 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20) || ((i == 36) || ((i == 51)))))
private def pSt_g7_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (155155, 15882230, 6385535, 1904203210)
  | 5 => (391755, 59985296, 20595407, 10930572940)
  | 20 => (256373, 31084847, 12545886, 4411574047)
  | 36 => (546595, 90993980, 32934850, 17929206330)
  | 51 => (465612, 75582577, 25967823, 14597872093)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_17 : checkProfileCanon false 17 7 2 ivs_g7_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_17) (mask := mask_g7_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_36.symm | inr hi => subst hi; exact hpT_g7_2_51.symm)
    (by intro i hi; unfold mask_g7_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_17_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_17_36.symm | inr hi => subst hi; exact hst_g7_2_17_51.symm)
    (by decide +kernel)

private theorem hst_g7_2_18_0 : statsWU 173 64 30 = (154070, 15693440, 6339500, 1871353750) := groupStats_173_64_30
private theorem hst_g7_2_18_5 : statsWU 266 81 41 = (390033, 59525522, 20502706, 10807813282) := groupStats_266_81_41
private theorem hst_g7_2_18_20 : statsWU 205 76 36 = (254856, 30772345, 12469370, 4347198635) := groupStats_205_76_36
private theorem hst_g7_2_18_36 : statsWU 287 93 45 = (544341, 90344828, 32795539, 17742250554) := groupStats_287_93_45
private theorem hst_g7_2_18_51 : statsWU 282 86 41 = (463680, 75035821, 25857482, 14443140145) := groupStats_282_86_41
private def ivs_g7_2_18 : List AQInterval := [⟨5, 267, 4, 2348871, 2636132, 0, 0, 0⟩, ⟨51, 281, 4, 2636133, 2871153, 20160743482, 17657593519, 0⟩, ⟨36, 290, 4, 2871154, 3169986, 18499518135, 17158827284, 0⟩, ⟨20, 219, 3, 3169987, 3550822, 0, 0, 0⟩, ⟨0, 181, 2, 3550823, 4300322, 10067068824, 9848860939, 0⟩, ⟨36, 273, 2, 4300323, 5525098, 310599145913, 309843552413, 0⟩, ⟨5, 254, 2, 5525099, 6000000, 0, 0, 0⟩]
private def mask_g7_2_18 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20) || ((i == 36) || ((i == 51)))))
private def pSt_g7_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (154070, 15693440, 6339500, 1871353750)
  | 5 => (390033, 59525522, 20502706, 10807813282)
  | 20 => (254856, 30772345, 12469370, 4347198635)
  | 36 => (544341, 90344828, 32795539, 17742250554)
  | 51 => (463680, 75035821, 25857482, 14443140145)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_18 : checkProfileCanon false 18 7 2 ivs_g7_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_18) (mask := mask_g7_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_36.symm | inr hi => subst hi; exact hpT_g7_2_51.symm)
    (by intro i hi; unfold mask_g7_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_18_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_18_36.symm | inr hi => subst hi; exact hst_g7_2_18_51.symm)
    (by decide +kernel)

private theorem hst_g7_2_19_0 : statsWU 172 64 30 = (152985, 15505735, 6293465, 1838880785) := groupStats_172_64_30
private theorem hst_g7_2_19_19 : statsWU 248 77 36 = (327117, 46656778, 16300868, 7905076270) := groupStats_248_77_36
private theorem hst_g7_2_19_36 : statsWU 286 93 45 = (542087, 89697930, 32656228, 17556590828) := groupStats_286_93_45
private theorem hst_g7_2_19_51 : statsWU 281 86 41 = (461748, 74490997, 25747141, 14289499777) := groupStats_281_86_41
private def ivs_g7_2_19 : List AQInterval := [⟨51, 279, 4, 2479942, 2751051, 39453020589, 33381542794, 0⟩, ⟨51, 284, 4, 2751052, 2992705, 6808291196, 5647092397, 0⟩, ⟨36, 293, 4, 2992706, 3305109, 0, 0, 0⟩, ⟨19, 252, 3, 3305110, 3702905, 24910316092, 23578460559, 0⟩, ⟨0, 184, 2, 3702906, 4542813, 6809570510, 6617157324, 0⟩, ⟨36, 272, 2, 4542814, 6000000, 121894957607, 121181006237, 0⟩]
private def mask_g7_2_19 (i : Nat) : Bool := (i == 0) || ((i == 19) || ((i == 36) || ((i == 51))))
private def pSt_g7_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (152985, 15505735, 6293465, 1838880785)
  | 19 => (327117, 46656778, 16300868, 7905076270)
  | 36 => (542087, 89697930, 32656228, 17556590828)
  | 51 => (461748, 74490997, 25747141, 14289499777)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_19 : checkProfileCanon false 19 7 2 ivs_g7_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_19) (mask := mask_g7_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_36.symm | inr hi => subst hi; exact hpT_g7_2_51.symm)
    (by intro i hi; unfold mask_g7_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_19_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_19_36.symm | inr hi => subst hi; exact hst_g7_2_19_51.symm)
    (by decide +kernel)

private theorem hst_g7_2_20_0 : statsWU 171 64 30 = (151900, 15319115, 6247430, 1806782145) := groupStats_171_64_30
private theorem hst_g7_2_20_5 : statsWU 264 81 41 = (386589, 58611140, 20317304, 10565044000) := groupStats_264_81_41
private theorem hst_g7_2_20_20 : statsWU 203 76 36 = (251822, 30151892, 12316338, 4220315238) := groupStats_203_76_36
private theorem hst_g7_2_20_36 : statsWU 285 93 45 = (539833, 89053286, 32516917, 17372222644) := groupStats_285_93_45
private theorem hst_g7_2_20_51 : statsWU 280 86 41 = (459816, 73948105, 25636800, 14136947125) := groupStats_280_86_41
private def ivs_g7_2_20 : List AQInterval := [⟨51, 283, 4, 2611013, 2919296, 19240782452, 17212571247, 0⟩, ⟨36, 292, 4, 2919297, 3220686, 28486656880, 27120869687, 0⟩, ⟨20, 220, 3, 3220687, 3560428, 0, 0, 0⟩, ⟨0, 181, 2, 3560429, 4261854, 12565126125, 12346042614, 0⟩, ⟨0, 193, 2, 4261855, 5159714, 0, 0, 0⟩, ⟨5, 257, 2, 5159715, 6000000, 0, 0, 0⟩]
private def mask_g7_2_20 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20) || ((i == 36) || ((i == 51)))))
private def pSt_g7_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (151900, 15319115, 6247430, 1806782145)
  | 5 => (386589, 58611140, 20317304, 10565044000)
  | 20 => (251822, 30151892, 12316338, 4220315238)
  | 36 => (539833, 89053286, 32516917, 17372222644)
  | 51 => (459816, 73948105, 25636800, 14136947125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_20 : checkProfileCanon false 20 7 2 ivs_g7_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_20) (mask := mask_g7_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_36.symm | inr hi => subst hi; exact hpT_g7_2_51.symm)
    (by intro i hi; unfold mask_g7_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_20_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_20_36.symm | inr hi => subst hi; exact hst_g7_2_20_51.symm)
    (by decide +kernel)

private theorem hst_g7_2_21_0 : statsWU 170 64 30 = (150815, 15133580, 6201395, 1775055660) := groupStats_170_64_30
private theorem hst_g7_2_21_19 : statsWU 246 77 36 = (324009, 45887548, 16142138, 7714691068) := groupStats_246_77_36
private theorem hst_g7_2_21_36 : statsWU 284 93 45 = (537579, 88410896, 32377606, 17189141494) := groupStats_284_93_45
private def ivs_g7_2_21 : List AQInterval := [⟨36, 289, 4, 2742084, 3047500, 54390886480, 52420370467, 0⟩, ⟨36, 295, 4, 3047501, 3365455, 0, 0, 0⟩, ⟨19, 253, 3, 3365456, 3731070, 25185483490, 24013391671, 0⟩, ⟨0, 184, 2, 3731071, 4525798, 5864073418, 5672664134, 0⟩, ⟨0, 163, 1, 4525799, 6000000, 88836308410, 88674366739, 0⟩]
private def mask_g7_2_21 (i : Nat) : Bool := (i == 0) || ((i == 19) || ((i == 36)))
private def pSt_g7_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (150815, 15133580, 6201395, 1775055660)
  | 19 => (324009, 45887548, 16142138, 7714691068)
  | 36 => (537579, 88410896, 32377606, 17189141494)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_21 : checkProfileCanon false 21 7 2 ivs_g7_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_21) (mask := mask_g7_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_19.symm | inr hi => subst hi; exact hpT_g7_2_36.symm)
    (by intro i hi; unfold mask_g7_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_21_19.symm | inr hi => subst hi; exact hst_g7_2_21_36.symm)
    (by decide +kernel)

private theorem hst_g7_2_22_0 : statsWU 169 64 30 = (149730, 14949130, 6155360, 1743699160) := groupStats_169_64_30
private theorem hst_g7_2_22_13 : statsWU 195 73 34 = (223300, 25682300, 10478370, 3453312800) := groupStats_195_73_34
private theorem hst_g7_2_22_20 : statsWU 201 76 36 = (248788, 29537507, 12163306, 4095901517) := groupStats_201_76_36
private theorem hst_g7_2_22_36 : statsWU 283 93 45 = (535325, 87770760, 32238295, 17007342870) := groupStats_283_93_45
private def ivs_g7_2_22 : List AQInterval := [⟨36, 294, 4, 2873155, 3270982, 27583464393, 26236534226, 0⟩, ⟨20, 220, 3, 3270983, 3511751, 0, 0, 0⟩, ⟨0, 180, 2, 3511752, 4035009, 26204971199, 25641158901, 0⟩, ⟨13, 206, 2, 4035010, 4908846, 42102920272, 41641934980, 0⟩, ⟨36, 279, 2, 4908847, 6000000, 242474336062, 241754685148, 0⟩]
private def mask_g7_2_22 (i : Nat) : Bool := (i == 0) || ((i == 13) || ((i == 20) || ((i == 36))))
private def pSt_g7_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (149730, 14949130, 6155360, 1743699160)
  | 13 => (223300, 25682300, 10478370, 3453312800)
  | 20 => (248788, 29537507, 12163306, 4095901517)
  | 36 => (535325, 87770760, 32238295, 17007342870)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_22 : checkProfileCanon false 22 7 2 ivs_g7_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_22) (mask := mask_g7_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_20.symm | inr hi => subst hi; exact hpT_g7_2_36.symm)
    (by intro i hi; unfold mask_g7_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_22_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_22_20.symm | inr hi => subst hi; exact hst_g7_2_22_36.symm)
    (by decide +kernel)

private theorem hst_g7_2_23_0 : statsWU 168 64 30 = (148645, 14765765, 6109325, 1712710475) := groupStats_168_64_30
private theorem hst_g7_2_23_5 : statsWU 261 81 41 = (381423, 57252482, 20039201, 10207713502) := groupStats_261_81_41
private theorem hst_g7_2_23_19 : statsWU 244 77 36 = (320901, 45124534, 15983408, 7527370354) := groupStats_244_77_36
private theorem hst_g7_2_23_36 : statsWU 282 93 45 = (533071, 87132878, 32098984, 16826822264) := groupStats_282_93_45
private def ivs_g7_2_23 : List AQInterval := [⟨36, 298, 4, 3004226, 3433609, 5038911795, 3706196133, 0⟩, ⟨19, 254, 3, 3433610, 3752513, 25127073768, 24273793776, 0⟩, ⟨0, 184, 2, 3752514, 4494747, 6681104075, 6436541557, 0⟩, ⟨0, 196, 2, 4494748, 5269640, 0, 0, 0⟩, ⟨5, 263, 2, 5269641, 6000000, 0, 0, 0⟩]
private def mask_g7_2_23 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 19) || ((i == 36))))
private def pSt_g7_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (148645, 14765765, 6109325, 1712710475)
  | 5 => (381423, 57252482, 20039201, 10207713502)
  | 19 => (320901, 45124534, 15983408, 7527370354)
  | 36 => (533071, 87132878, 32098984, 16826822264)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_23 : checkProfileCanon false 23 7 2 ivs_g7_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_23) (mask := mask_g7_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_19.symm | inr hi => subst hi; exact hpT_g7_2_36.symm)
    (by intro i hi; unfold mask_g7_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_23_19.symm | inr hi => subst hi; exact hst_g7_2_23_36.symm)
    (by decide +kernel)

private theorem hst_g7_2_24_0 : statsWU 167 64 30 = (147560, 14583485, 6063290, 1682087435) := groupStats_167_64_30
private theorem hst_g7_2_24_5 : statsWU 260 81 41 = (379701, 56803040, 19946500, 10090409140) := groupStats_260_81_41
private theorem hst_g7_2_24_13 : statsWU 193 73 34 = (220500, 25137700, 10342850, 3347387400) := groupStats_193_73_34
private theorem hst_g7_2_24_36 : statsWU 281 93 45 = (530817, 86497250, 31959673, 16647575168) := groupStats_281_93_45
private theorem hst_g7_2_24_54 : statsWU 250 84 41 = (386232, 56105126, 20990739, 9615171874) := groupStats_250_84_41
private def ivs_g7_2_24 : List AQInterval := [⟨36, 301, 4, 3135297, 3486703, 0, 0, 0⟩, ⟨54, 260, 3, 3486704, 3789863, 59335619608, 57712270427, 0⟩, ⟨0, 184, 2, 3789864, 4511302, 1898012307, 1709559243, 0⟩, ⟨13, 213, 2, 4511303, 5638880, 78737891, 0, 0⟩, ⟨5, 263, 2, 5638881, 6000000, 0, 0, 0⟩]
private def mask_g7_2_24 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 36) || ((i == 54)))))
private def pSt_g7_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (147560, 14583485, 6063290, 1682087435)
  | 5 => (379701, 56803040, 19946500, 10090409140)
  | 13 => (220500, 25137700, 10342850, 3347387400)
  | 36 => (530817, 86497250, 31959673, 16647575168)
  | 54 => (386232, 56105126, 20990739, 9615171874)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_24 : checkProfileCanon false 24 7 2 ivs_g7_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_24) (mask := mask_g7_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_36.symm | inr hi => subst hi; exact hpT_g7_2_54.symm)
    (by intro i hi; unfold mask_g7_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_24_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_24_36.symm | inr hi => subst hi; exact hst_g7_2_24_54.symm)
    (by decide +kernel)

private theorem hst_g7_2_25_0 : statsWU 166 64 30 = (146475, 14402290, 6017255, 1651827870) := groupStats_166_64_30
private theorem hst_g7_2_25_5 : statsWU 259 81 41 = (377979, 56355320, 19853799, 9974001940) := groupStats_259_81_41
private theorem hst_g7_2_25_13 : statsWU 192 73 34 = (219100, 24867500, 10275090, 3295238800) := groupStats_192_73_34
private theorem hst_g7_2_25_19 : statsWU 242 77 36 = (317793, 44367736, 15824678, 7343089264) := groupStats_242_77_36
private theorem hst_g7_2_25_36 : statsWU 280 93 45 = (528563, 85863876, 31820362, 16469597074) := groupStats_280_93_45
private def ivs_g7_2_25 : List AQInterval := [⟨36, 300, 4, 3266368, 3454193, 0, 0, 0⟩, ⟨19, 253, 3, 3454194, 3677691, 17222737216, 16338055628, 0⟩, ⟨0, 182, 2, 3677692, 4267735, 12174692455, 11945782939, 0⟩, ⟨13, 209, 2, 4267736, 5245977, 18161411899, 17840583935, 0⟩, ⟨36, 317, 3, 5245978, 5765064, 0, 0, 0⟩, ⟨5, 265, 2, 5765065, 6000000, 0, 0, 0⟩]
private def mask_g7_2_25 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 19) || ((i == 36)))))
private def pSt_g7_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (146475, 14402290, 6017255, 1651827870)
  | 5 => (377979, 56355320, 19853799, 9974001940)
  | 13 => (219100, 24867500, 10275090, 3295238800)
  | 19 => (317793, 44367736, 15824678, 7343089264)
  | 36 => (528563, 85863876, 31820362, 16469597074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_25 : checkProfileCanon false 25 7 2 ivs_g7_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_25) (mask := mask_g7_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_19.symm | inr hi => subst hi; exact hpT_g7_2_36.symm)
    (by intro i hi; unfold mask_g7_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_25_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_25_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_25_19.symm | inr hi => subst hi; exact hst_g7_2_25_36.symm)
    (by decide +kernel)

private theorem hst_g7_2_26_5 : statsWU 258 81 41 = (376257, 55909322, 19761098, 9858488458) := groupStats_258_81_41
private theorem hst_g7_2_26_11 : statsWU 277 111 55 = (710220, 117225136, 50740032, 22466399900) := groupStats_277_111_55
private theorem hst_g7_2_26_12 : statsWU 249 111 55 = (620844, 93674560, 44141104, 16254991340) := groupStats_249_111_55
private theorem hst_g7_2_26_36 : statsWU 279 93 45 = (526309, 85232756, 31681051, 16292883474) := groupStats_279_93_45
private def ivs_g7_2_26 : List AQInterval := [⟨11, 310, 4, 3397439, 4075740, 21454350838, 19802240347, 0⟩, ⟨12, 276, 3, 4075741, 5032562, 34960821256, 33794528178, 0⟩, ⟨36, 313, 3, 5032563, 5620885, 0, 0, 0⟩, ⟨5, 267, 2, 5620886, 6000000, 39524301093, 39051257867, 0⟩]
private def mask_g7_2_26 (i : Nat) : Bool := (i == 5) || ((i == 11) || ((i == 12) || ((i == 36))))
private def pSt_g7_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (376257, 55909322, 19761098, 9858488458)
  | 11 => (710220, 117225136, 50740032, 22466399900)
  | 12 => (620844, 93674560, 44141104, 16254991340)
  | 36 => (526309, 85232756, 31681051, 16292883474)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_26 : checkProfileCanon false 26 7 2 ivs_g7_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_26) (mask := mask_g7_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_12.symm | inr hi => subst hi; exact hpT_g7_2_36.symm)
    (by intro i hi; unfold mask_g7_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_26_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_26_12.symm | inr hi => subst hi; exact hst_g7_2_26_36.symm)
    (by decide +kernel)

private theorem hst_g7_2_27_0 : statsWU 164 64 30 = (144305, 14043155, 5925185, 1592390485) := groupStats_164_64_30
private theorem hst_g7_2_27_5 : statsWU 257 81 41 = (374535, 55465046, 19668397, 9743865250) := groupStats_257_81_41
private theorem hst_g7_2_27_13 : statsWU 190 73 34 = (216300, 24331300, 10139570, 3192555800) := groupStats_190_73_34
private theorem hst_g7_2_27_36 : statsWU 278 93 45 = (524055, 84603890, 31541740, 16117429860) := groupStats_278_93_45
private theorem hst_g7_2_27_54 : statsWU 247 84 41 = (380688, 54724670, 20681262, 9271434634) := groupStats_247_84_41
private def ivs_g7_2_27 : List AQInterval := [⟨54, 261, 3, 3528510, 3790472, 62295684157, 59938741181, 0⟩, ⟨0, 184, 2, 3790473, 4404549, 9658064581, 9402325684, 0⟩, ⟨13, 211, 2, 4404550, 5416038, 10443399679, 10126857298, 0⟩, ⟨36, 319, 3, 5416039, 5805182, 0, 0, 0⟩, ⟨5, 268, 2, 5805183, 6000000, 22888959911, 22426602491, 0⟩]
private def mask_g7_2_27 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 36) || ((i == 54)))))
private def pSt_g7_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (144305, 14043155, 5925185, 1592390485)
  | 5 => (374535, 55465046, 19668397, 9743865250)
  | 13 => (216300, 24331300, 10139570, 3192555800)
  | 36 => (524055, 84603890, 31541740, 16117429860)
  | 54 => (380688, 54724670, 20681262, 9271434634)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_27 : checkProfileCanon false 27 7 2 ivs_g7_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_27) (mask := mask_g7_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_36.symm | inr hi => subst hi; exact hpT_g7_2_54.symm)
    (by intro i hi; unfold mask_g7_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_27_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_27_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_27_36.symm | inr hi => subst hi; exact hst_g7_2_27_54.symm)
    (by decide +kernel)

private theorem hst_g7_2_28_0 : statsWU 163 64 30 = (143220, 13865215, 5879150, 1563208325) := groupStats_163_64_30
private theorem hst_g7_2_28_5 : statsWU 256 81 41 = (372813, 55022492, 19575696, 9630128872) := groupStats_256_81_41
private theorem hst_g7_2_28_36 : statsWU 277 93 45 = (521801, 83977278, 31402429, 15943231724) := groupStats_277_93_45
private theorem hst_g7_2_28_54 : statsWU 246 84 41 = (378840, 54268214, 20578103, 9158690002) := groupStats_246_84_41
private def ivs_g7_2_28 : List AQInterval := [⟨54, 265, 3, 3659581, 4111628, 28452141971, 26874358780, 0⟩, ⟨0, 190, 2, 4111629, 4860722, 1781211660, 1595208596, 0⟩, ⟨36, 310, 3, 4860723, 5491129, 0, 0, 0⟩, ⟨36, 320, 3, 5491130, 5817255, 0, 0, 0⟩, ⟨5, 268, 2, 5817256, 6000000, 33641153920, 33082351089, 0⟩]
private def mask_g7_2_28 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 36) || ((i == 54))))
private def pSt_g7_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (143220, 13865215, 5879150, 1563208325)
  | 5 => (372813, 55022492, 19575696, 9630128872)
  | 36 => (521801, 83977278, 31402429, 15943231724)
  | 54 => (378840, 54268214, 20578103, 9158690002)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_28 : checkProfileCanon false 28 7 2 ivs_g7_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_28) (mask := mask_g7_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_36.symm | inr hi => subst hi; exact hpT_g7_2_54.symm)
    (by intro i hi; unfold mask_g7_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_28_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_28_36.symm | inr hi => subst hi; exact hst_g7_2_28_54.symm)
    (by decide +kernel)

private theorem hst_g7_2_29_5 : statsWU 255 81 41 = (371091, 54581660, 19482995, 9517275880) := groupStats_255_81_41
private theorem hst_g7_2_29_36 : statsWU 276 93 45 = (519547, 83352920, 31263118, 15770284558) := groupStats_276_93_45
private theorem hst_g7_2_29_55 : statsWU 181 64 29 = (162000, 17154270, 6661290, 2134961010) := groupStats_181_64_29
private def ivs_g7_2_29 : List AQInterval := [⟨5, 272, 3, 3790652, 4004432, 21553712821, 20547814914, 0⟩, ⟨5, 276, 3, 4004433, 4258181, 0, 0, 0⟩, ⟨55, 203, 2, 4258182, 4777385, 7492176653, 7213537317, 0⟩, ⟨36, 308, 3, 4777386, 5402388, 0, 0, 0⟩, ⟨36, 319, 3, 5402389, 5787520, 0, 0, 0⟩, ⟨5, 268, 2, 5787521, 6000000, 43908135510, 43270113131, 0⟩]
private def mask_g7_2_29 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g7_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371091, 54581660, 19482995, 9517275880)
  | 36 => (519547, 83352920, 31263118, 15770284558)
  | 55 => (162000, 17154270, 6661290, 2134961010)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_29 : checkProfileCanon false 29 7 2 ivs_g7_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_29) (mask := mask_g7_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_36.symm | inr hi => subst hi; exact hpT_g7_2_55.symm)
    (by intro i hi; unfold mask_g7_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_29_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_29_36.symm | inr hi => subst hi; exact hst_g7_2_29_55.symm)
    (by decide +kernel)

private theorem hst_g7_2_30_5 : statsWU 254 81 41 = (369369, 54142550, 19390294, 9405302830) := groupStats_254_81_41
private theorem hst_g7_2_30_36 : statsWU 275 93 45 = (517293, 82730816, 31123807, 15598583854) := groupStats_275_93_45
private theorem hst_g7_2_30_55 : statsWU 180 64 29 = (160920, 16958790, 6615565, 2099579130) := groupStats_180_64_29
private def ivs_g7_2_30 : List AQInterval := [⟨5, 275, 3, 3921723, 4189836, 5457680992, 4728430156, 0⟩, ⟨55, 202, 2, 4189837, 4644764, 14563945308, 14110347605, 0⟩, ⟨36, 305, 3, 4644765, 5260034, 0, 0, 0⟩, ⟨36, 317, 3, 5260035, 5731448, 0, 0, 0⟩, ⟨5, 269, 2, 5731449, 6000000, 51035143708, 50403950728, 0⟩]
private def mask_g7_2_30 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g7_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369369, 54142550, 19390294, 9405302830)
  | 36 => (517293, 82730816, 31123807, 15598583854)
  | 55 => (160920, 16958790, 6615565, 2099579130)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_30 : checkProfileCanon false 30 7 2 ivs_g7_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_30) (mask := mask_g7_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_36.symm | inr hi => subst hi; exact hpT_g7_2_55.symm)
    (by intro i hi; unfold mask_g7_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_30_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_30_36.symm | inr hi => subst hi; exact hst_g7_2_30_55.symm)
    (by decide +kernel)

private theorem hst_g7_2_31_5 : statsWU 253 81 41 = (367647, 53705162, 19297593, 9294206278) := groupStats_253_81_41
private theorem hst_g7_2_31_36 : statsWU 274 93 45 = (515039, 82110966, 30984496, 15428125104) := groupStats_274_93_45
private theorem hst_g7_2_31_55 : statsWU 179 64 29 = (159840, 16764390, 6569840, 2064587130) := groupStats_179_64_29
private def ivs_g7_2_31 : List AQInterval := [⟨5, 278, 3, 4052794, 4317662, 0, 0, 0⟩, ⟨55, 204, 2, 4317663, 4838395, 7017140034, 6716744021, 0⟩, ⟨36, 309, 3, 4838396, 5433624, 0, 0, 0⟩, ⟨36, 319, 3, 5433625, 5767767, 0, 0, 0⟩, ⟨5, 269, 2, 5767768, 6000000, 47491229878, 46844415927, 0⟩]
private def mask_g7_2_31 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g7_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (367647, 53705162, 19297593, 9294206278)
  | 36 => (515039, 82110966, 30984496, 15428125104)
  | 55 => (159840, 16764390, 6569840, 2064587130)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_31 : checkProfileCanon false 31 7 2 ivs_g7_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_31) (mask := mask_g7_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_2_36.symm | inr hi => subst hi; exact hpT_g7_2_55.symm)
    (by intro i hi; unfold mask_g7_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_31_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_2_31_36.symm | inr hi => subst hi; exact hst_g7_2_31_55.symm)
    (by decide +kernel)

private theorem hst_g7_2_32_5 : statsWU 252 81 41 = (365925, 53269496, 19204892, 9183982780) := groupStats_252_81_41
private theorem hst_g7_2_32_36 : statsWU 273 93 45 = (512785, 81493370, 30845185, 15258903800) := groupStats_273_93_45
private def ivs_g7_2_32 : List AQInterval := [⟨36, 296, 3, 4183865, 4635111, 75441756051, 73420439833, 0⟩, ⟨36, 305, 3, 4635112, 5243037, 3754213891, 2741326103, 0⟩, ⟨36, 316, 3, 5243038, 5685752, 0, 0, 0⟩, ⟨5, 269, 2, 5685753, 6000000, 69802516266, 68949152822, 0⟩]
private def mask_g7_2_32 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g7_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (365925, 53269496, 19204892, 9183982780)
  | 36 => (512785, 81493370, 30845185, 15258903800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_32 : checkProfileCanon false 32 7 2 ivs_g7_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_32) (mask := mask_g7_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => subst hi; exact hpT_g7_2_36.symm)
    (by intro i hi; unfold mask_g7_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_32_5.symm | inr hi => subst hi; exact hst_g7_2_32_36.symm)
    (by decide +kernel)

private theorem hst_g7_2_33_5 : statsWU 251 81 41 = (364203, 52835552, 19112191, 9074628892) := groupStats_251_81_41
private theorem hst_g7_2_33_36 : statsWU 272 93 45 = (510531, 80878028, 30705874, 15090915434) := groupStats_272_93_45
private def ivs_g7_2_33 : List AQInterval := [⟨36, 300, 3, 4314936, 4876745, 56353856853, 54641246357, 0⟩, ⟨36, 310, 3, 4876746, 5462389, 0, 0, 0⟩, ⟨36, 319, 3, 5462390, 5742597, 0, 0, 0⟩, ⟨5, 269, 2, 5742598, 6000000, 59867266003, 58891155321, 0⟩]
private def mask_g7_2_33 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g7_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (364203, 52835552, 19112191, 9074628892)
  | 36 => (510531, 80878028, 30705874, 15090915434)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_33 : checkProfileCanon false 33 7 2 ivs_g7_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_33) (mask := mask_g7_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => subst hi; exact hpT_g7_2_36.symm)
    (by intro i hi; unfold mask_g7_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_33_5.symm | inr hi => subst hi; exact hst_g7_2_33_36.symm)
    (by decide +kernel)

private theorem hst_g7_2_34_5 : statsWU 250 81 41 = (362481, 52403330, 19019490, 8966141170) := groupStats_250_81_41
private theorem hst_g7_2_34_36 : statsWU 271 93 45 = (508277, 80264940, 30566563, 14924155498) := groupStats_271_93_45
private def ivs_g7_2_34 : List AQInterval := [⟨36, 304, 3, 4446007, 5086525, 43764959906, 42481835161, 0⟩, ⟨36, 314, 3, 5086526, 5601907, 0, 0, 0⟩, ⟨36, 320, 3, 5601908, 5728459, 0, 0, 0⟩, ⟨5, 269, 2, 5728460, 6000000, 67699305562, 66760022720, 0⟩]
private def mask_g7_2_34 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g7_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (362481, 52403330, 19019490, 8966141170)
  | 36 => (508277, 80264940, 30566563, 14924155498)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_34 : checkProfileCanon false 34 7 2 ivs_g7_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_34) (mask := mask_g7_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_5.symm | inr hi => subst hi; exact hpT_g7_2_36.symm)
    (by intro i hi; unfold mask_g7_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_34_5.symm | inr hi => subst hi; exact hst_g7_2_34_36.symm)
    (by decide +kernel)

private theorem hst_g7_2_35_0 : statsWU 156 64 30 = (135625, 12650015, 5556905, 1368745945) := groupStats_156_64_30
private theorem hst_g7_2_35_13 : statsWU 182 73 34 = (205100, 22242500, 9597490, 2802935800) := groupStats_182_73_34
private def ivs_g7_2_35 : List AQInterval := [⟨13, 216, 2, 4577078, 5681040, 8301111195, 8017186995, 0⟩, ⟨0, 165, 1, 5681041, 6000000, 45373868777, 45181677705, 0⟩]
private def mask_g7_2_35 (i : Nat) : Bool := (i == 0) || ((i == 13))
private def pSt_g7_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (135625, 12650015, 5556905, 1368745945)
  | 13 => (205100, 22242500, 9597490, 2802935800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_35 : checkProfileCanon false 35 7 2 ivs_g7_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_35) (mask := mask_g7_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => subst hi; exact hpT_g7_2_13.symm)
    (by intro i hi; unfold mask_g7_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_35_0.symm | inr hi => subst hi; exact hst_g7_2_35_13.symm)
    (by decide +kernel)

private theorem hst_g7_2_36_36 : statsWU 269 93 45 = (503769, 79045526, 30287941, 14594302884) := groupStats_269_93_45
private theorem hst_g7_2_36_58 : statsWU 238 84 40 = (363465, 50600355, 19703780, 8275725975) := groupStats_238_84_40
private def ivs_g7_2_36 : List AQInterval := [⟨36, 310, 3, 4708149, 5432396, 4386123592, 3387622781, 0⟩, ⟨58, 261, 2, 5432397, 6000000, 78270723638, 77421968103, 0⟩]
private def mask_g7_2_36 (i : Nat) : Bool := (i == 36) || ((i == 58))
private def pSt_g7_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (503769, 79045526, 30287941, 14594302884)
  | 58 => (363465, 50600355, 19703780, 8275725975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_36 : checkProfileCanon false 36 7 2 ivs_g7_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_36) (mask := mask_g7_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_36.symm | inr hi => subst hi; exact hpT_g7_2_58.symm)
    (by intro i hi; unfold mask_g7_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_36_36.symm | inr hi => subst hi; exact hst_g7_2_36_58.symm)
    (by decide +kernel)

private theorem hst_g7_2_37_36 : statsWU 268 93 45 = (501515, 78439200, 30148630, 14431201190) := groupStats_268_93_45
private theorem hst_g7_2_37_58 : statsWU 237 84 40 = (361620, 50161245, 19600870, 8171217795) := groupStats_237_84_40
private def ivs_g7_2_37 : List AQInterval := [⟨36, 313, 3, 4839220, 5538691, 0, 0, 0⟩, ⟨58, 260, 2, 5538692, 6000000, 46740006562, 46053902932, 0⟩]
private def mask_g7_2_37 (i : Nat) : Bool := (i == 36) || ((i == 58))
private def pSt_g7_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (501515, 78439200, 30148630, 14431201190)
  | 58 => (361620, 50161245, 19600870, 8171217795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_37 : checkProfileCanon false 37 7 2 ivs_g7_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_37) (mask := mask_g7_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_36.symm | inr hi => subst hi; exact hpT_g7_2_58.symm)
    (by intro i hi; unfold mask_g7_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_37_36.symm | inr hi => subst hi; exact hst_g7_2_37_58.symm)
    (by decide +kernel)

private theorem hst_g7_2_38_36 : statsWU 267 93 45 = (499261, 77835128, 30009319, 14269309894) := groupStats_267_93_45
private theorem hst_g7_2_38_58 : statsWU 236 84 40 = (359775, 49723980, 19497960, 8067585990) := groupStats_236_84_40
private def ivs_g7_2_38 : List AQInterval := [⟨36, 316, 3, 4970291, 5607597, 0, 0, 0⟩, ⟨58, 260, 2, 5607598, 6000000, 35752119650, 35176977984, 0⟩]
private def mask_g7_2_38 (i : Nat) : Bool := (i == 36) || ((i == 58))
private def pSt_g7_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (499261, 77835128, 30009319, 14269309894)
  | 58 => (359775, 49723980, 19497960, 8067585990)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_38 : checkProfileCanon false 38 7 2 ivs_g7_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_38) (mask := mask_g7_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_36.symm | inr hi => subst hi; exact hpT_g7_2_58.symm)
    (by intro i hi; unfold mask_g7_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_38_36.symm | inr hi => subst hi; exact hst_g7_2_38_58.symm)
    (by decide +kernel)

private theorem hst_g7_2_39_36 : statsWU 266 93 45 = (497007, 77233310, 29870008, 14108624488) := groupStats_266_93_45
private theorem hst_g7_2_39_58 : statsWU 235 84 40 = (357930, 49288560, 19395050, 7964826870) := groupStats_235_84_40
private def ivs_g7_2_39 : List AQInterval := [⟨36, 317, 3, 5101362, 5597620, 0, 0, 0⟩, ⟨58, 260, 2, 5597621, 6000000, 37952751250, 37378890219, 0⟩]
private def mask_g7_2_39 (i : Nat) : Bool := (i == 36) || ((i == 58))
private def pSt_g7_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (497007, 77233310, 29870008, 14108624488)
  | 58 => (357930, 49288560, 19395050, 7964826870)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_39 : checkProfileCanon false 39 7 2 ivs_g7_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_39) (mask := mask_g7_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_36.symm | inr hi => subst hi; exact hpT_g7_2_58.symm)
    (by intro i hi; unfold mask_g7_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_39_36.symm | inr hi => subst hi; exact hst_g7_2_39_58.symm)
    (by decide +kernel)

private theorem hst_g7_2_40_13 : statsWU 177 73 34 = (198100, 20982500, 9258690, 2576121800) := groupStats_177_73_34
private def ivs_g7_2_40 : List AQInterval := [⟨13, 223, 2, 5232433, 6000000, 0, 0, 0⟩]
private def mask_g7_2_40 (i : Nat) : Bool := (i == 13)
private def pSt_g7_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (198100, 20982500, 9258690, 2576121800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_40 : checkProfileCanon false 40 7 2 ivs_g7_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_40) (mask := mask_g7_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_13.symm)
    (by intro i hi; unfold mask_g7_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_40_13.symm)
    (by decide +kernel)

private theorem hst_g7_2_41_13 : statsWU 176 73 34 = (196700, 20734700, 9190930, 2532261200) := groupStats_176_73_34
private def ivs_g7_2_41 : List AQInterval := [⟨13, 223, 2, 5363504, 6000000, 0, 0, 0⟩]
private def mask_g7_2_41 (i : Nat) : Bool := (i == 13)
private def pSt_g7_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (196700, 20734700, 9190930, 2532261200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_41 : checkProfileCanon false 41 7 2 ivs_g7_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_41) (mask := mask_g7_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_13.symm)
    (by intro i hi; unfold mask_g7_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_41_13.symm)
    (by decide +kernel)

theorem groupLo_7_2_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 7 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g7_2_5, hpr_g7_2_5⟩
  | 6 => exact ⟨ivs_g7_2_6, hpr_g7_2_6⟩
  | 7 => exact ⟨ivs_g7_2_7, hpr_g7_2_7⟩
  | 8 => exact ⟨ivs_g7_2_8, hpr_g7_2_8⟩
  | 9 => exact ⟨ivs_g7_2_9, hpr_g7_2_9⟩
  | 10 => exact ⟨ivs_g7_2_10, hpr_g7_2_10⟩
  | 11 => exact ⟨ivs_g7_2_11, hpr_g7_2_11⟩
  | 12 => exact ⟨ivs_g7_2_12, hpr_g7_2_12⟩
  | 13 => exact ⟨ivs_g7_2_13, hpr_g7_2_13⟩
  | 14 => exact ⟨ivs_g7_2_14, hpr_g7_2_14⟩
  | 15 => exact ⟨ivs_g7_2_15, hpr_g7_2_15⟩
  | 16 => exact ⟨ivs_g7_2_16, hpr_g7_2_16⟩
  | 17 => exact ⟨ivs_g7_2_17, hpr_g7_2_17⟩
  | 18 => exact ⟨ivs_g7_2_18, hpr_g7_2_18⟩
  | 19 => exact ⟨ivs_g7_2_19, hpr_g7_2_19⟩
  | 20 => exact ⟨ivs_g7_2_20, hpr_g7_2_20⟩
  | 21 => exact ⟨ivs_g7_2_21, hpr_g7_2_21⟩
  | 22 => exact ⟨ivs_g7_2_22, hpr_g7_2_22⟩
  | 23 => exact ⟨ivs_g7_2_23, hpr_g7_2_23⟩
  | 24 => exact ⟨ivs_g7_2_24, hpr_g7_2_24⟩
  | 25 => exact ⟨ivs_g7_2_25, hpr_g7_2_25⟩
  | 26 => exact ⟨ivs_g7_2_26, hpr_g7_2_26⟩
  | 27 => exact ⟨ivs_g7_2_27, hpr_g7_2_27⟩
  | 28 => exact ⟨ivs_g7_2_28, hpr_g7_2_28⟩
  | 29 => exact ⟨ivs_g7_2_29, hpr_g7_2_29⟩
  | 30 => exact ⟨ivs_g7_2_30, hpr_g7_2_30⟩
  | 31 => exact ⟨ivs_g7_2_31, hpr_g7_2_31⟩
  | 32 => exact ⟨ivs_g7_2_32, hpr_g7_2_32⟩
  | 33 => exact ⟨ivs_g7_2_33, hpr_g7_2_33⟩
  | 34 => exact ⟨ivs_g7_2_34, hpr_g7_2_34⟩
  | 35 => exact ⟨ivs_g7_2_35, hpr_g7_2_35⟩
  | 36 => exact ⟨ivs_g7_2_36, hpr_g7_2_36⟩
  | 37 => exact ⟨ivs_g7_2_37, hpr_g7_2_37⟩
  | 38 => exact ⟨ivs_g7_2_38, hpr_g7_2_38⟩
  | 39 => exact ⟨ivs_g7_2_39, hpr_g7_2_39⟩
  | 40 => exact ⟨ivs_g7_2_40, hpr_g7_2_40⟩
  | 41 => exact ⟨ivs_g7_2_41, hpr_g7_2_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
