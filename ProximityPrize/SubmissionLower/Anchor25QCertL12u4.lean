import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup48
import ProximityPrize.SubmissionLower.AnchorRankGroup7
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

private abbrev pB_g12_4_1 := baseRank_61_32
private abbrev pT_g12_4_1 := tailRank_61_32
private theorem hpT_g12_4_1 : buildWUTables 61 32 = (pB_g12_4_1, pT_g12_4_1) := rank_eq_61_32
private abbrev pB_g12_4_2 := baseRank_58_30
private abbrev pT_g12_4_2 := tailRank_58_30
private theorem hpT_g12_4_2 : buildWUTables 58 30 = (pB_g12_4_2, pT_g12_4_2) := rank_eq_58_30
private abbrev pB_g12_4_3 := baseRank_43_21
private abbrev pT_g12_4_3 := tailRank_43_21
private theorem hpT_g12_4_3 : buildWUTables 43 21 = (pB_g12_4_3, pT_g12_4_3) := rank_eq_43_21
private abbrev pB_g12_4_4 := baseRank_62_32
private abbrev pT_g12_4_4 := tailRank_62_32
private theorem hpT_g12_4_4 : buildWUTables 62 32 = (pB_g12_4_4, pT_g12_4_4) := rank_eq_62_32
private abbrev pB_g12_4_5 := baseRank_76_39
private abbrev pT_g12_4_5 := tailRank_76_39
private theorem hpT_g12_4_5 : buildWUTables 76 39 = (pB_g12_4_5, pT_g12_4_5) := rank_eq_76_39
private abbrev pB_g12_4_6 := baseRank_65_34
private abbrev pT_g12_4_6 := tailRank_65_34
private theorem hpT_g12_4_6 : buildWUTables 65 34 = (pB_g12_4_6, pT_g12_4_6) := rank_eq_65_34
private abbrev pB_g12_4_14 := baseRank_67_32
private abbrev pT_g12_4_14 := tailRank_67_32
private theorem hpT_g12_4_14 : buildWUTables 67 32 = (pB_g12_4_14, pT_g12_4_14) := rank_eq_67_32
private abbrev pB_g12_4_19 := baseRank_72_34
private abbrev pT_g12_4_19 := tailRank_72_34
private theorem hpT_g12_4_19 : buildWUTables 72 34 = (pB_g12_4_19, pT_g12_4_19) := rank_eq_72_34
private abbrev pB_g12_4_36 := baseRank_88_43
private abbrev pT_g12_4_36 := tailRank_88_43
private theorem hpT_g12_4_36 : buildWUTables 88 43 = (pB_g12_4_36, pT_g12_4_36) := rank_eq_88_43
private abbrev pB_g12_4_51 := baseRank_81_39
private abbrev pT_g12_4_51 := tailRank_81_39
private theorem hpT_g12_4_51 : buildWUTables 81 39 = (pB_g12_4_51, pT_g12_4_51) := rank_eq_81_39
private abbrev pB_g12_4_54 := baseRank_79_39
private abbrev pT_g12_4_54 := tailRank_79_39
private theorem hpT_g12_4_54 : buildWUTables 79 39 = (pB_g12_4_54, pT_g12_4_54) := rank_eq_79_39
private def pTbl_g12_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 1 => (pB_g12_4_1, pT_g12_4_1)
  | 2 => (pB_g12_4_2, pT_g12_4_2)
  | 3 => (pB_g12_4_3, pT_g12_4_3)
  | 4 => (pB_g12_4_4, pT_g12_4_4)
  | 5 => (pB_g12_4_5, pT_g12_4_5)
  | 6 => (pB_g12_4_6, pT_g12_4_6)
  | 14 => (pB_g12_4_14, pT_g12_4_14)
  | 19 => (pB_g12_4_19, pT_g12_4_19)
  | 36 => (pB_g12_4_36, pT_g12_4_36)
  | 51 => (pB_g12_4_51, pT_g12_4_51)
  | 54 => (pB_g12_4_54, pT_g12_4_54)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g12_4_8_5 : statsWU 276 76 39 = (363519, 56879823, 17973943, 10676280771) := groupStats_276_76_39
private theorem hst_g12_4_8_36 : statsWU 297 88 43 = (514096, 87311818, 29385928, 17679093014) := groupStats_297_88_43
private theorem hst_g12_4_8_51 : statsWU 292 81 39 = (434300, 71955340, 22872280, 14291290800) := groupStats_292_81_39
private def ivs_g12_4_8 : List AQInterval := [⟨51, 253, 3, 1025156, 2132135, 29025996093, 27957296246, 0⟩, ⟨36, 265, 3, 2132136, 2662411, 14177961417, 13163835418, 0⟩, ⟨36, 273, 3, 2662412, 2948007, 0, 0, 0⟩, ⟨5, 243, 2, 2948008, 3619564, 74033502864, 73336738926, 0⟩, ⟨5, 220, 1, 3619565, 6000000, 0, 0, 0⟩]
private def mask_g12_4_8 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (363519, 56879823, 17973943, 10676280771)
  | 36 => (514096, 87311818, 29385928, 17679093014)
  | 51 => (434300, 71955340, 22872280, 14291290800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_8 : checkProfileCanon false 8 12 4 ivs_g12_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_8) (mask := mask_g12_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_36.symm | inr hi => subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_8_36.symm | inr hi => subst hi; exact hst_g12_4_8_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_9_5 : statsWU 275 76 39 = (361998, 56460027, 17897126, 10560417075) := groupStats_275_76_39
private theorem hst_g12_4_9_36 : statsWU 296 88 43 = (512072, 86710690, 29267546, 17500557998) := groupStats_296_88_43
private theorem hst_g12_4_9_51 : statsWU 291 81 39 = (432580, 71453100, 22779740, 14144636720) := groupStats_291_81_39
private def ivs_g12_4_9 : List AQInterval := [⟨51, 255, 3, 1156227, 2255801, 12449974177, 11510977503, 0⟩, ⟨36, 267, 3, 2255802, 2767146, 0, 0, 0⟩, ⟨36, 274, 3, 2767147, 2944483, 0, 0, 0⟩, ⟨5, 242, 2, 2944484, 3398667, 86989077783, 85392952347, 0⟩, ⟨51, 261, 2, 3398668, 4286667, 103600106859, 102819625383, 0⟩, ⟨5, 214, 1, 4286668, 6000000, 0, 0, 0⟩]
private def mask_g12_4_9 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (361998, 56460027, 17897126, 10560417075)
  | 36 => (512072, 86710690, 29267546, 17500557998)
  | 51 => (432580, 71453100, 22779740, 14144636720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_9 : checkProfileCanon false 9 12 4 ivs_g12_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_9) (mask := mask_g12_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_36.symm | inr hi => subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_9_36.symm | inr hi => subst hi; exact hst_g12_4_9_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_10_2 : statsWU 249 58 30 = (198900, 27579675, 7523905, 4648626675) := groupStats_249_58_30
private theorem hst_g12_4_10_3 : statsWU 181 43 21 = (81213, 8201501, 2271940, 1005997069) := groupStats_181_43_21
private theorem hst_g12_4_10_5 : statsWU 274 76 39 = (360477, 56041752, 17820309, 10445391450) := groupStats_274_76_39
private theorem hst_g12_4_10_6 : statsWU 259 65 34 = (255255, 37098556, 10808787, 6516585724) := groupStats_259_65_34
private def ivs_g12_4_10 : List AQInterval := [⟨2, 215, 2, 1287298, 2616269, 14161205713, 13823412565, 0⟩, ⟨6, 231, 2, 2616270, 3583740, 2728937132, 2332367745, 0⟩, ⟨3, 161, 1, 3583741, 4838341, 14255210812, 14191888950, 0⟩, ⟨5, 213, 1, 4838342, 6000000, 0, 0, 0⟩]
private def mask_g12_4_10 (i : Nat) : Bool := (i == 2) || ((i == 3) || ((i == 5) || ((i == 6))))
private def pSt_g12_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198900, 27579675, 7523905, 4648626675)
  | 3 => (81213, 8201501, 2271940, 1005997069)
  | 5 => (360477, 56041752, 17820309, 10445391450)
  | 6 => (255255, 37098556, 10808787, 6516585724)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_10 : checkProfileCanon false 10 12 4 ivs_g12_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_10) (mask := mask_g12_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => subst hi; exact hpT_g12_4_6.symm)
    (by intro i hi; unfold mask_g12_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_10_5.symm | inr hi => subst hi; exact hst_g12_4_10_6.symm)
    (by decide +kernel)

private theorem hst_g12_4_11_2 : statsWU 248 58 30 = (198000, 27355575, 7489250, 4592825775) := groupStats_248_58_30
private theorem hst_g12_4_11_3 : statsWU 180 43 21 = (80707, 8109915, 2257519, 989420003) := groupStats_180_43_21
private theorem hst_g12_4_11_5 : statsWU 273 76 39 = (358956, 55624998, 17743492, 10331200854) := groupStats_273_76_39
private theorem hst_g12_4_11_14 : statsWU 263 67 32 = (273834, 40477932, 11939554, 7222938426) := groupStats_263_67_32
private def ivs_g12_4_11 : List AQInterval := [⟨2, 216, 2, 1418369, 2726031, 7107895410, 6804301258, 0⟩, ⟨14, 235, 2, 2726032, 3652039, 18472729563, 18012211233, 0⟩, ⟨3, 161, 1, 3652040, 4746039, 14697490079, 14633196314, 0⟩, ⟨5, 215, 1, 4746040, 6000000, 0, 0, 0⟩]
private def mask_g12_4_11 (i : Nat) : Bool := (i == 2) || ((i == 3) || ((i == 5) || ((i == 14))))
private def pSt_g12_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198000, 27355575, 7489250, 4592825775)
  | 3 => (80707, 8109915, 2257519, 989420003)
  | 5 => (358956, 55624998, 17743492, 10331200854)
  | 14 => (273834, 40477932, 11939554, 7222938426)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_11 : checkProfileCanon false 11 12 4 ivs_g12_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_11) (mask := mask_g12_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => subst hi; exact hpT_g12_4_14.symm)
    (by intro i hi; unfold mask_g12_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_11_5.symm | inr hi => subst hi; exact hst_g12_4_11_14.symm)
    (by decide +kernel)

private theorem hst_g12_4_12_2 : statsWU 247 58 30 = (197100, 27132375, 7454595, 4537472175) := groupStats_247_58_30
private theorem hst_g12_4_12_3 : statsWU 179 43 21 = (80201, 8018835, 2243098, 973025603) := groupStats_179_43_21
private theorem hst_g12_4_12_5 : statsWU 272 76 39 = (357435, 55209765, 17666675, 10217842245) := groupStats_272_76_39
private theorem hst_g12_4_12_14 : statsWU 262 67 32 = (272646, 40165488, 11886732, 7140765654) := groupStats_262_67_32
private def ivs_g12_4_12 : List AQInterval := [⟨2, 217, 2, 1549440, 2821223, 737906982, 463403795, 0⟩, ⟨14, 236, 2, 2821224, 3739402, 12433768818, 11954282237, 0⟩, ⟨3, 161, 1, 3739403, 4694706, 14030436025, 13957531883, 0⟩, ⟨5, 218, 1, 4694707, 6000000, 0, 0, 0⟩]
private def mask_g12_4_12 (i : Nat) : Bool := (i == 2) || ((i == 3) || ((i == 5) || ((i == 14))))
private def pSt_g12_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (197100, 27132375, 7454595, 4537472175)
  | 3 => (80201, 8018835, 2243098, 973025603)
  | 5 => (357435, 55209765, 17666675, 10217842245)
  | 14 => (272646, 40165488, 11886732, 7140765654)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_12 : checkProfileCanon false 12 12 4 ivs_g12_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_12) (mask := mask_g12_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => subst hi; exact hpT_g12_4_14.symm)
    (by intro i hi; unfold mask_g12_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_12_5.symm | inr hi => subst hi; exact hst_g12_4_12_14.symm)
    (by decide +kernel)

private theorem hst_g12_4_13_1 : statsWU 256 61 32 = (224688, 32104592, 8935936, 5566370912) := groupStats_256_61_32
private theorem hst_g12_4_13_5 : statsWU 271 76 39 = (355914, 54796053, 17589858, 10105312581) := groupStats_271_76_39
private theorem hst_g12_4_13_14 : statsWU 261 67 32 = (271458, 39854232, 11833910, 7059216582) := groupStats_261_67_32
private theorem hst_g12_4_13_19 : statsWU 254 72 34 = (298935, 43189510, 13967765, 7468771310) := groupStats_254_72_34
private def ivs_g12_4_13 : List AQInterval := [⟨1, 225, 2, 1680511, 2901137, 19147488951, 18719193829, 0⟩, ⟨14, 237, 2, 2901138, 3806501, 9814619994, 9398100251, 0⟩, ⟨19, 243, 2, 3806502, 4660460, 0, 0, 0⟩, ⟨5, 222, 1, 4660461, 6000000, 0, 0, 0⟩]
private def mask_g12_4_13 (i : Nat) : Bool := (i == 1) || ((i == 5) || ((i == 14) || ((i == 19))))
private def pSt_g12_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (224688, 32104592, 8935936, 5566370912)
  | 5 => (355914, 54796053, 17589858, 10105312581)
  | 14 => (271458, 39854232, 11833910, 7059216582)
  | 19 => (298935, 43189510, 13967765, 7468771310)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_13 : checkProfileCanon false 13 12 4 ivs_g12_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_13) (mask := mask_g12_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_14.symm | inr hi => subst hi; exact hpT_g12_4_19.symm)
    (by intro i hi; unfold mask_g12_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_13_14.symm | inr hi => subst hi; exact hst_g12_4_13_19.symm)
    (by decide +kernel)

private theorem hst_g12_4_14_1 : statsWU 255 61 32 = (223696, 31850640, 8895760, 5501359200) := groupStats_255_61_32
private theorem hst_g12_4_14_5 : statsWU 270 76 39 = (354393, 54383862, 17513041, 9993608820) := groupStats_270_76_39
private theorem hst_g12_4_14_14 : statsWU 260 67 32 = (270270, 39544164, 11781088, 6978288834) := groupStats_260_67_32
private def ivs_g12_4_14 : List AQInterval := [⟨1, 226, 2, 1811582, 3012332, 11198385073, 10815500768, 0⟩, ⟨14, 238, 2, 3012333, 3901034, 1515727395, 1143199166, 0⟩, ⟨5, 256, 2, 3901035, 4731884, 11018188521, 10530804633, 0⟩, ⟨5, 225, 1, 4731885, 6000000, 0, 0, 0⟩]
private def mask_g12_4_14 (i : Nat) : Bool := (i == 1) || ((i == 5) || ((i == 14)))
private def pSt_g12_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (223696, 31850640, 8895760, 5501359200)
  | 5 => (354393, 54383862, 17513041, 9993608820)
  | 14 => (270270, 39544164, 11781088, 6978288834)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_14 : checkProfileCanon false 14 12 4 ivs_g12_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_14) (mask := mask_g12_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => subst hi; exact hpT_g12_4_14.symm)
    (by intro i hi; unfold mask_g12_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_14_5.symm | inr hi => subst hi; exact hst_g12_4_14_14.symm)
    (by decide +kernel)

private theorem hst_g12_4_15_1 : statsWU 254 61 32 = (222704, 31597680, 8855584, 5436854400) := groupStats_254_61_32
private theorem hst_g12_4_15_5 : statsWU 269 76 39 = (352872, 53973192, 17436224, 9882727920) := groupStats_269_76_39
private theorem hst_g12_4_15_14 : statsWU 259 67 32 = (269082, 39235284, 11728266, 6897980034) := groupStats_259_67_32
private def ivs_g12_4_15 : List AQInterval := [⟨1, 228, 2, 1942653, 3119559, 7954531836, 7610044340, 0⟩, ⟨14, 240, 2, 3119560, 3985568, 6009098173, 5562817741, 0⟩, ⟨5, 257, 2, 3985569, 4806006, 6168689512, 5593784482, 0⟩, ⟨5, 229, 1, 4806007, 6000000, 154491089269, 154286330227, 0⟩]
private def mask_g12_4_15 (i : Nat) : Bool := (i == 1) || ((i == 5) || ((i == 14)))
private def pSt_g12_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (222704, 31597680, 8855584, 5436854400)
  | 5 => (352872, 53973192, 17436224, 9882727920)
  | 14 => (269082, 39235284, 11728266, 6897980034)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_15 : checkProfileCanon false 15 12 4 ivs_g12_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_15) (mask := mask_g12_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => subst hi; exact hpT_g12_4_14.symm)
    (by intro i hi; unfold mask_g12_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_15_5.symm | inr hi => subst hi; exact hst_g12_4_15_14.symm)
    (by decide +kernel)

private theorem hst_g12_4_16_1 : statsWU 253 61 32 = (221712, 31345712, 8815408, 5372854528) := groupStats_253_61_32
private theorem hst_g12_4_16_5 : statsWU 268 76 39 = (351351, 53564043, 17359407, 9772666839) := groupStats_268_76_39
private theorem hst_g12_4_16_14 : statsWU 258 67 32 = (267894, 38927592, 11675444, 6818287806) := groupStats_258_67_32
private def ivs_g12_4_16 : List AQInterval := [⟨1, 230, 2, 2073724, 3214986, 5088201101, 4741808031, 0⟩, ⟨14, 241, 2, 3214987, 4057581, 1324313575, 952798139, 0⟩, ⟨5, 258, 2, 4057582, 4863842, 4821174868, 4218191136, 0⟩, ⟨5, 232, 1, 4863843, 6000000, 220952048376, 220661879620, 0⟩]
private def mask_g12_4_16 (i : Nat) : Bool := (i == 1) || ((i == 5) || ((i == 14)))
private def pSt_g12_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (221712, 31345712, 8815408, 5372854528)
  | 5 => (351351, 53564043, 17359407, 9772666839)
  | 14 => (267894, 38927592, 11675444, 6818287806)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_16 : checkProfileCanon false 16 12 4 ivs_g12_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_16) (mask := mask_g12_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => subst hi; exact hpT_g12_4_14.symm)
    (by intro i hi; unfold mask_g12_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_16_5.symm | inr hi => subst hi; exact hst_g12_4_16_14.symm)
    (by decide +kernel)

private theorem hst_g12_4_17_4 : statsWU 242 62 32 = (217088, 29545216, 8763328, 4852561664) := groupStats_242_62_32
private theorem hst_g12_4_17_5 : statsWU 267 76 39 = (349830, 53156415, 17282590, 9663422535) := groupStats_267_76_39
private theorem hst_g12_4_17_14 : statsWU 257 67 32 = (266706, 38621088, 11622622, 6739209774) := groupStats_257_67_32
private theorem hst_g12_4_17_36 : statsWU 288 88 43 = (495880, 81974530, 28320490, 16115146190) := groupStats_288_88_43
private theorem hst_g12_4_17_54 : statsWU 257 79 39 = (358340, 52899840, 18364720, 9283775140) := groupStats_257_79_39
private def ivs_g12_4_17 : List AQInterval := [⟨4, 223, 2, 2204795, 3301253, 257077694, 0, 0⟩, ⟨14, 242, 2, 3301254, 4105633, 0, 0, 0⟩, ⟨54, 250, 2, 4105634, 4892121, 0, 0, 0⟩, ⟨36, 282, 2, 4892122, 5913231, 11658797660, 10981791745, 0⟩, ⟨5, 222, 1, 5913232, 6000000, 0, 0, 0⟩]
private def mask_g12_4_17 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 14) || ((i == 36) || ((i == 54)))))
private def pSt_g12_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (217088, 29545216, 8763328, 4852561664)
  | 5 => (349830, 53156415, 17282590, 9663422535)
  | 14 => (266706, 38621088, 11622622, 6739209774)
  | 36 => (495880, 81974530, 28320490, 16115146190)
  | 54 => (358340, 52899840, 18364720, 9283775140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_17 : checkProfileCanon false 17 12 4 ivs_g12_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_17) (mask := mask_g12_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_36.symm | inr hi => subst hi; exact hpT_g12_4_54.symm)
    (by intro i hi; unfold mask_g12_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_17_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_17_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_17_36.symm | inr hi => subst hi; exact hst_g12_4_17_54.symm)
    (by decide +kernel)

private theorem hst_g12_4_18_5 : statsWU 266 76 39 = (348309, 52750308, 17205773, 9554991966) := groupStats_266_76_39
private theorem hst_g12_4_18_6 : statsWU 251 65 34 = (246279, 34805188, 10421323, 5930583076) := groupStats_251_65_34
private theorem hst_g12_4_18_19 : statsWU 249 72 34 = (292110, 41469610, 13641740, 7035342860) := groupStats_249_72_34
private theorem hst_g12_4_18_36 : statsWU 287 88 43 = (493856, 81391618, 28202108, 15947267534) := groupStats_287_88_43
private theorem hst_g12_4_18_54 : statsWU 256 79 39 = (356700, 52478360, 18278620, 9175454780) := groupStats_256_79_39
private def ivs_g12_4_18 : List AQInterval := [⟨6, 231, 2, 2335866, 3392676, 18122172298, 17693655148, 0⟩, ⟨19, 237, 2, 3392677, 4143693, 19361305360, 18698841675, 0⟩, ⟨54, 251, 2, 4143694, 4929496, 5719240717, 5224262313, 0⟩, ⟨36, 283, 2, 4929497, 5885423, 29486594344, 28814856730, 0⟩, ⟨5, 224, 1, 5885424, 6000000, 0, 0, 0⟩]
private def mask_g12_4_18 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 19) || ((i == 36) || ((i == 54)))))
private def pSt_g12_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348309, 52750308, 17205773, 9554991966)
  | 6 => (246279, 34805188, 10421323, 5930583076)
  | 19 => (292110, 41469610, 13641740, 7035342860)
  | 36 => (493856, 81391618, 28202108, 15947267534)
  | 54 => (356700, 52478360, 18278620, 9175454780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_18 : checkProfileCanon false 18 12 4 ivs_g12_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_18) (mask := mask_g12_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_36.symm | inr hi => subst hi; exact hpT_g12_4_54.symm)
    (by intro i hi; unfold mask_g12_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_18_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_18_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_18_36.symm | inr hi => subst hi; exact hst_g12_4_18_54.symm)
    (by decide +kernel)

private theorem hst_g12_4_19_6 : statsWU 250 65 34 = (245157, 34523566, 10372890, 5859895954) := groupStats_250_65_34
private theorem hst_g12_4_19_19 : statsWU 248 72 34 = (290745, 41129725, 13576535, 6950711495) := groupStats_248_72_34
private theorem hst_g12_4_19_36 : statsWU 286 88 43 = (491832, 80810730, 28083726, 15780552678) := groupStats_286_88_43
private theorem hst_g12_4_19_54 : statsWU 255 79 39 = (355060, 52058520, 18192520, 9067975740) := groupStats_255_79_39
private def ivs_g12_4_19 : List AQInterval := [⟨6, 233, 2, 2466937, 3506980, 13839622051, 13391031245, 0⟩, ⟨19, 238, 2, 3506981, 4272963, 5645076338, 5235321590, 0⟩, ⟨54, 253, 2, 4272964, 5060660, 2828570513, 2192212103, 0⟩, ⟨36, 284, 2, 5060661, 6000000, 5568845460, 4905049902, 0⟩]
private def mask_g12_4_19 (i : Nat) : Bool := (i == 6) || ((i == 19) || ((i == 36) || ((i == 54))))
private def pSt_g12_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (245157, 34523566, 10372890, 5859895954)
  | 19 => (290745, 41129725, 13576535, 6950711495)
  | 36 => (491832, 80810730, 28083726, 15780552678)
  | 54 => (355060, 52058520, 18192520, 9067975740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_19 : checkProfileCanon false 19 12 4 ivs_g12_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_19) (mask := mask_g12_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_36.symm | inr hi => subst hi; exact hpT_g12_4_54.symm)
    (by intro i hi; unfold mask_g12_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_19_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_19_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_19_36.symm | inr hi => subst hi; exact hst_g12_4_19_54.symm)
    (by decide +kernel)

private theorem hst_g12_4_20_6 : statsWU 249 65 34 = (244035, 34243066, 10324457, 5789770954) := groupStats_249_65_34
private theorem hst_g12_4_20_19 : statsWU 247 72 34 = (289380, 40791205, 13511330, 6866758535) := groupStats_247_72_34
private theorem hst_g12_4_20_36 : statsWU 285 88 43 = (489808, 80231866, 27965344, 15614997574) := groupStats_285_88_43
private theorem hst_g12_4_20_54 : statsWU 254 79 39 = (353420, 51640320, 18106420, 8961334740) := groupStats_254_79_39
private def ivs_g12_4_20 : List AQInterval := [⟨6, 234, 2, 2598008, 3616270, 5101940005, 4709027301, 0⟩, ⟨19, 239, 2, 3616271, 4349264, 0, 0, 0⟩, ⟨54, 254, 2, 4349265, 5121537, 243776213, 0, 0⟩, ⟨36, 284, 2, 5121538, 6000000, 0, 0, 0⟩]
private def mask_g12_4_20 (i : Nat) : Bool := (i == 6) || ((i == 19) || ((i == 36) || ((i == 54))))
private def pSt_g12_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (244035, 34243066, 10324457, 5789770954)
  | 19 => (289380, 40791205, 13511330, 6866758535)
  | 36 => (489808, 80231866, 27965344, 15614997574)
  | 54 => (353420, 51640320, 18106420, 8961334740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_20 : checkProfileCanon false 20 12 4 ivs_g12_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_20) (mask := mask_g12_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_36.symm | inr hi => subst hi; exact hpT_g12_4_54.symm)
    (by intro i hi; unfold mask_g12_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_20_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_20_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_20_36.symm | inr hi => subst hi; exact hst_g12_4_20_54.symm)
    (by decide +kernel)

private theorem hst_g12_4_21_6 : statsWU 248 65 34 = (242913, 33963688, 10276024, 5720205832) := groupStats_248_65_34
private theorem hst_g12_4_21_19 : statsWU 246 72 34 = (288015, 40454050, 13446125, 6783481250) := groupStats_246_72_34
private theorem hst_g12_4_21_36 : statsWU 284 88 43 = (487784, 79655026, 27846962, 15450598174) := groupStats_284_88_43
private theorem hst_g12_4_21_51 : statsWU 279 81 39 = (411940, 65560380, 21669260, 12462019200) := groupStats_279_81_39
private def ivs_g12_4_21 : List AQInterval := [⟨6, 236, 2, 2729079, 3713664, 1594793058, 1247774603, 0⟩, ⟨19, 241, 2, 3713665, 4434489, 4583230608, 4169248534, 0⟩, ⟨51, 272, 2, 4434490, 5192036, 16428931864, 15777906044, 0⟩, ⟨36, 284, 2, 5192037, 6000000, 0, 0, 0⟩]
private def mask_g12_4_21 (i : Nat) : Bool := (i == 6) || ((i == 19) || ((i == 36) || ((i == 51))))
private def pSt_g12_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (242913, 33963688, 10276024, 5720205832)
  | 19 => (288015, 40454050, 13446125, 6783481250)
  | 36 => (487784, 79655026, 27846962, 15450598174)
  | 51 => (411940, 65560380, 21669260, 12462019200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_21 : checkProfileCanon false 21 12 4 ivs_g12_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_21) (mask := mask_g12_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_36.symm | inr hi => subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_21_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_21_36.symm | inr hi => subst hi; exact hst_g12_4_21_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_22_5 : statsWU 262 76 39 = (342225, 51141090, 16898505, 9129346200) := groupStats_262_76_39
private theorem hst_g12_4_22_14 : statsWU 252 67 32 = (260766, 37106388, 11358512, 6352949394) := groupStats_252_67_32
private theorem hst_g12_4_22_36 : statsWU 283 88 43 = (485760, 79080210, 27728580, 15287350430) := groupStats_283_88_43
private theorem hst_g12_4_22_51 : statsWU 278 81 39 = (410220, 65080500, 21576720, 12328132680) := groupStats_278_81_39
private def ivs_g12_4_22 : List AQInterval := [⟨14, 240, 2, 2860150, 3786268, 20466322452, 19976297238, 0⟩, ⟨5, 253, 2, 3786269, 4466227, 13687648343, 13118310333, 0⟩, ⟨51, 273, 2, 4466228, 5227779, 23454172863, 22792440019, 0⟩, ⟨36, 284, 2, 5227780, 6000000, 0, 0, 0⟩]
private def mask_g12_4_22 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 36) || ((i == 51))))
private def pSt_g12_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342225, 51141090, 16898505, 9129346200)
  | 14 => (260766, 37106388, 11358512, 6352949394)
  | 36 => (485760, 79080210, 27728580, 15287350430)
  | 51 => (410220, 65080500, 21576720, 12328132680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_22 : checkProfileCanon false 22 12 4 ivs_g12_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_22) (mask := mask_g12_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_36.symm | inr hi => subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_22_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_22_36.symm | inr hi => subst hi; exact hst_g12_4_22_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_23_5 : statsWU 261 76 39 = (340704, 50742588, 16821688, 9024938676) := groupStats_261_76_39
private theorem hst_g12_4_23_14 : statsWU 251 67 32 = (259578, 36807012, 11305690, 6277506642) := groupStats_251_67_32
private theorem hst_g12_4_23_36 : statsWU 282 88 43 = (483736, 78507418, 27610198, 15125250294) := groupStats_282_88_43
private theorem hst_g12_4_23_51 : statsWU 277 81 39 = (408500, 64602340, 21484180, 12195204200) := groupStats_277_81_39
private def ivs_g12_4_23 : List AQInterval := [⟨14, 241, 2, 2991221, 3908075, 10412912461, 9988696287, 0⟩, ⟨5, 255, 2, 3908076, 4606785, 10745482943, 10258807342, 0⟩, ⟨51, 275, 2, 4606786, 5385768, 15239967391, 14517688492, 0⟩, ⟨36, 284, 2, 5385769, 6000000, 0, 0, 0⟩]
private def mask_g12_4_23 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 36) || ((i == 51))))
private def pSt_g12_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340704, 50742588, 16821688, 9024938676)
  | 14 => (259578, 36807012, 11305690, 6277506642)
  | 36 => (483736, 78507418, 27610198, 15125250294)
  | 51 => (408500, 64602340, 21484180, 12195204200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_23 : checkProfileCanon false 23 12 4 ivs_g12_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_23) (mask := mask_g12_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_36.symm | inr hi => subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_23_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_23_36.symm | inr hi => subst hi; exact hst_g12_4_23_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_24_5 : statsWU 260 76 39 = (339183, 50345607, 16744871, 8921326635) := groupStats_260_76_39
private theorem hst_g12_4_24_14 : statsWU 250 67 32 = (258390, 36508824, 11252868, 6202661454) := groupStats_250_67_32
private theorem hst_g12_4_24_36 : statsWU 281 88 43 = (481712, 77936650, 27491816, 14964293718) := groupStats_281_88_43
private theorem hst_g12_4_24_51 : statsWU 276 81 39 = (406780, 64125900, 21391640, 12063230320) := groupStats_276_81_39
private def ivs_g12_4_24 : List AQInterval := [⟨14, 243, 2, 3122292, 4019976, 5843476732, 5472251587, 0⟩, ⟨5, 256, 2, 4019977, 4707207, 0, 0, 0⟩, ⟨51, 276, 2, 4707208, 5485178, 4082250191, 3403655157, 0⟩, ⟨36, 284, 2, 5485179, 6000000, 0, 0, 0⟩]
private def mask_g12_4_24 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 36) || ((i == 51))))
private def pSt_g12_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (339183, 50345607, 16744871, 8921326635)
  | 14 => (258390, 36508824, 11252868, 6202661454)
  | 36 => (481712, 77936650, 27491816, 14964293718)
  | 51 => (406780, 64125900, 21391640, 12063230320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_24 : checkProfileCanon false 24 12 4 ivs_g12_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_24) (mask := mask_g12_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_36.symm | inr hi => subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_24_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_24_36.symm | inr hi => subst hi; exact hst_g12_4_24_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_25_5 : statsWU 259 76 39 = (337662, 49950147, 16668054, 8818507035) := groupStats_259_76_39
private theorem hst_g12_4_25_14 : statsWU 249 67 32 = (257202, 36211824, 11200046, 6128411454) := groupStats_249_67_32
private theorem hst_g12_4_25_36 : statsWU 280 88 43 = (479688, 77367906, 27373434, 14804476654) := groupStats_280_88_43
private def ivs_g12_4_25 : List AQInterval := [⟨14, 244, 2, 3253363, 4089870, 0, 0, 0⟩, ⟨5, 257, 2, 4089871, 4761296, 0, 0, 0⟩, ⟨36, 279, 2, 4761297, 5527338, 37458540697, 36622470206, 0⟩, ⟨36, 284, 2, 5527339, 6000000, 0, 0, 0⟩]
private def mask_g12_4_25 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 36)))
private def pSt_g12_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (337662, 49950147, 16668054, 8818507035)
  | 14 => (257202, 36211824, 11200046, 6128411454)
  | 36 => (479688, 77367906, 27373434, 14804476654)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_25 : checkProfileCanon false 25 12 4 ivs_g12_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_25) (mask := mask_g12_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_14.symm | inr hi => subst hi; exact hpT_g12_4_36.symm)
    (by intro i hi; unfold mask_g12_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_25_14.symm | inr hi => subst hi; exact hst_g12_4_25_36.symm)
    (by decide +kernel)

private theorem hst_g12_4_26_5 : statsWU 258 76 39 = (336141, 49556208, 16591237, 8716476834) := groupStats_258_76_39
private theorem hst_g12_4_26_36 : statsWU 279 88 43 = (477664, 76801186, 27255052, 14645795054) := groupStats_279_88_43
private theorem hst_g12_4_26_51 : statsWU 274 81 39 = (403340, 63178180, 21206560, 11802132600) := groupStats_274_81_39
private def ivs_g12_4_26 : List AQInterval := [⟨5, 248, 2, 3384434, 3790044, 62377084616, 55538946316, 0⟩, ⟨5, 253, 2, 3790045, 4412616, 18648195063, 18076799762, 0⟩, ⟨51, 272, 2, 4412617, 5085713, 34012483779, 33167309183, 0⟩, ⟨36, 284, 2, 5085714, 5969166, 9682132538, 9016753499, 0⟩, ⟨36, 285, 2, 5969167, 6000000, 0, 0, 0⟩]
private def mask_g12_4_26 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (336141, 49556208, 16591237, 8716476834)
  | 36 => (477664, 76801186, 27255052, 14645795054)
  | 51 => (403340, 63178180, 21206560, 11802132600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_26 : checkProfileCanon false 26 12 4 ivs_g12_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_26) (mask := mask_g12_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_36.symm | inr hi => subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_26_36.symm | inr hi => subst hi; exact hst_g12_4_26_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_27_5 : statsWU 257 76 39 = (334620, 49163790, 16514420, 8615232990) := groupStats_257_76_39
private theorem hst_g12_4_27_36 : statsWU 278 88 43 = (475640, 76236490, 27136670, 14488244870) := groupStats_278_88_43
private def ivs_g12_4_27 : List AQInterval := [⟨5, 251, 2, 3515505, 4132288, 43378900020, 42551705813, 0⟩, ⟨5, 258, 2, 4132289, 4781774, 4548101624, 3888296764, 0⟩, ⟨36, 279, 2, 4781775, 5519770, 35224672957, 34380104619, 0⟩, ⟨36, 285, 2, 5519771, 6000000, 0, 0, 0⟩]
private def mask_g12_4_27 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g12_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334620, 49163790, 16514420, 8615232990)
  | 36 => (475640, 76236490, 27136670, 14488244870)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_27 : checkProfileCanon false 27 12 4 ivs_g12_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_27) (mask := mask_g12_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => subst hi; exact hpT_g12_4_36.symm)
    (by intro i hi; unfold mask_g12_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_27_5.symm | inr hi => subst hi; exact hst_g12_4_27_36.symm)
    (by decide +kernel)

private theorem hst_g12_4_28_5 : statsWU 256 76 39 = (333099, 48772893, 16437603, 8514772461) := groupStats_256_76_39
private theorem hst_g12_4_28_36 : statsWU 277 88 43 = (473616, 75673818, 27018288, 14331822054) := groupStats_277_88_43
private theorem hst_g12_4_28_51 : statsWU 272 81 39 = (399900, 62237340, 21021480, 11544812000) := groupStats_272_81_39
private def ivs_g12_4_28 : List AQInterval := [⟨5, 254, 2, 3646576, 4359487, 35230255460, 34551444514, 0⟩, ⟨51, 271, 2, 4359488, 4983357, 39028147058, 38233890302, 0⟩, ⟨36, 283, 2, 4983358, 5799318, 34623287913, 33578967559, 0⟩, ⟨36, 285, 2, 5799319, 6000000, 0, 0, 0⟩]
private def mask_g12_4_28 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333099, 48772893, 16437603, 8514772461)
  | 36 => (473616, 75673818, 27018288, 14331822054)
  | 51 => (399900, 62237340, 21021480, 11544812000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_28 : checkProfileCanon false 28 12 4 ivs_g12_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_28) (mask := mask_g12_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_36.symm | inr hi => subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_28_36.symm | inr hi => subst hi; exact hst_g12_4_28_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_29_5 : statsWU 255 76 39 = (331578, 48383517, 16360786, 8415092205) := groupStats_255_76_39
private theorem hst_g12_4_29_36 : statsWU 276 88 43 = (471592, 75113170, 26899906, 14176522558) := groupStats_276_88_43
private theorem hst_g12_4_29_51 : statsWU 271 81 39 = (398180, 61769500, 20928940, 11417559520) := groupStats_271_81_39
private def ivs_g12_4_29 : List AQInterval := [⟨5, 256, 2, 3777647, 4536509, 24168841530, 23598979943, 0⟩, ⟨51, 273, 2, 4536510, 5201006, 17440918103, 16757169119, 0⟩, ⟨36, 285, 2, 5201007, 6000000, 0, 0, 0⟩]
private def mask_g12_4_29 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331578, 48383517, 16360786, 8415092205)
  | 36 => (471592, 75113170, 26899906, 14176522558)
  | 51 => (398180, 61769500, 20928940, 11417559520)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_29 : checkProfileCanon false 29 12 4 ivs_g12_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_29) (mask := mask_g12_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_36.symm | inr hi => subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_29_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_29_36.symm | inr hi => subst hi; exact hst_g12_4_29_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_30_5 : statsWU 254 76 39 = (330057, 47995662, 16283969, 8316189180) := groupStats_254_76_39
private theorem hst_g12_4_30_36 : statsWU 275 88 43 = (469568, 74554546, 26781524, 14022342334) := groupStats_275_88_43
private theorem hst_g12_4_30_51 : statsWU 270 81 39 = (396460, 61303380, 20836400, 11291241000) := groupStats_270_81_39
private def ivs_g12_4_30 : List AQInterval := [⟨5, 258, 2, 3908718, 4689240, 15157016131, 14599889663, 0⟩, ⟨51, 275, 2, 4689241, 5373231, 5521846067, 4947576724, 0⟩, ⟨36, 285, 2, 5373232, 6000000, 0, 0, 0⟩]
private def mask_g12_4_30 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (330057, 47995662, 16283969, 8316189180)
  | 36 => (469568, 74554546, 26781524, 14022342334)
  | 51 => (396460, 61303380, 20836400, 11291241000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_30 : checkProfileCanon false 30 12 4 ivs_g12_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_30) (mask := mask_g12_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_36.symm | inr hi => subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_30_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_30_36.symm | inr hi => subst hi; exact hst_g12_4_30_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_31_5 : statsWU 253 76 39 = (328536, 47609328, 16207152, 8218060344) := groupStats_253_76_39
private theorem hst_g12_4_31_36 : statsWU 274 88 43 = (467544, 73997946, 26663142, 13869277334) := groupStats_274_88_43
private theorem hst_g12_4_31_51 : statsWU 269 81 39 = (394740, 60838980, 20743860, 11165853000) := groupStats_269_81_39
private def ivs_g12_4_31 : List AQInterval := [⟨5, 259, 2, 4039789, 4811798, 2089563844, 1605336423, 0⟩, ⟨51, 277, 2, 4811799, 5493629, 4911346564, 4170419433, 0⟩, ⟨36, 285, 2, 5493630, 6000000, 0, 0, 0⟩]
private def mask_g12_4_31 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328536, 47609328, 16207152, 8218060344)
  | 36 => (467544, 73997946, 26663142, 13869277334)
  | 51 => (394740, 60838980, 20743860, 11165853000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_31 : checkProfileCanon false 31 12 4 ivs_g12_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_31) (mask := mask_g12_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_36.symm | inr hi => subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_31_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_31_36.symm | inr hi => subst hi; exact hst_g12_4_31_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_32_5 : statsWU 252 76 39 = (327015, 47224515, 16130335, 8120702655) := groupStats_252_76_39
private theorem hst_g12_4_32_36 : statsWU 273 88 43 = (465520, 73443370, 26544760, 13717323510) := groupStats_273_88_43
private def ivs_g12_4_32 : List AQInterval := [⟨5, 262, 2, 4170860, 4914803, 2702814759, 2221480636, 0⟩, ⟨36, 281, 2, 4914804, 5645051, 32042823270, 31099465119, 0⟩, ⟨36, 285, 2, 5645052, 6000000, 0, 0, 0⟩]
private def mask_g12_4_32 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g12_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (327015, 47224515, 16130335, 8120702655)
  | 36 => (465520, 73443370, 26544760, 13717323510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_32 : checkProfileCanon false 32 12 4 ivs_g12_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_32) (mask := mask_g12_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => subst hi; exact hpT_g12_4_36.symm)
    (by intro i hi; unfold mask_g12_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_32_5.symm | inr hi => subst hi; exact hst_g12_4_32_36.symm)
    (by decide +kernel)

private theorem hst_g12_4_33_5 : statsWU 251 76 39 = (325494, 46841223, 16053518, 8024113071) := groupStats_251_76_39
private theorem hst_g12_4_33_36 : statsWU 272 88 43 = (463496, 72890818, 26426378, 13566476814) := groupStats_272_88_43
private def ivs_g12_4_33 : List AQInterval := [⟨5, 264, 2, 4301931, 4942301, 0, 0, 0⟩, ⟨36, 281, 2, 4942302, 5666018, 23943104370, 23191954470, 0⟩, ⟨36, 285, 2, 5666019, 6000000, 0, 0, 0⟩]
private def mask_g12_4_33 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g12_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (325494, 46841223, 16053518, 8024113071)
  | 36 => (463496, 72890818, 26426378, 13566476814)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_33 : checkProfileCanon false 33 12 4 ivs_g12_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_33) (mask := mask_g12_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_5.symm | inr hi => subst hi; exact hpT_g12_4_36.symm)
    (by intro i hi; unfold mask_g12_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_33_5.symm | inr hi => subst hi; exact hst_g12_4_33_36.symm)
    (by decide +kernel)

private theorem hst_g12_4_34_36 : statsWU 271 88 43 = (461472, 72340290, 26307996, 13416733198) := groupStats_271_88_43
private theorem hst_g12_4_34_51 : statsWU 266 81 39 = (389580, 59456100, 20466240, 10795237720) := groupStats_266_81_39
private def ivs_g12_4_34 : List AQInterval := [⟨51, 274, 2, 4433002, 5126482, 36421226222, 35549471928, 0⟩, ⟨36, 284, 2, 5126483, 5913448, 12025719303, 11358477571, 0⟩, ⟨36, 285, 2, 5913449, 6000000, 0, 0, 0⟩]
private def mask_g12_4_34 (i : Nat) : Bool := (i == 36) || ((i == 51))
private def pSt_g12_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (461472, 72340290, 26307996, 13416733198)
  | 51 => (389580, 59456100, 20466240, 10795237720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_34 : checkProfileCanon false 34 12 4 ivs_g12_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_34) (mask := mask_g12_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_36.symm | inr hi => subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_34_36.symm | inr hi => subst hi; exact hst_g12_4_34_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_35_36 : statsWU 270 88 43 = (459448, 71791786, 26189614, 13268088614) := groupStats_270_88_43
private theorem hst_g12_4_35_51 : statsWU 265 81 39 = (387860, 58998580, 20373700, 10673537400) := groupStats_265_81_39
private def ivs_g12_4_35 : List AQInterval := [⟨51, 276, 2, 4564073, 5304193, 23951129132, 23136396760, 0⟩, ⟨36, 285, 2, 5304194, 6000000, 0, 0, 0⟩]
private def mask_g12_4_35 (i : Nat) : Bool := (i == 36) || ((i == 51))
private def pSt_g12_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (459448, 71791786, 26189614, 13268088614)
  | 51 => (387860, 58998580, 20373700, 10673537400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_35 : checkProfileCanon false 35 12 4 ivs_g12_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_35) (mask := mask_g12_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_36.symm | inr hi => subst hi; exact hpT_g12_4_51.symm)
    (by intro i hi; unfold mask_g12_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_35_36.symm | inr hi => subst hi; exact hst_g12_4_35_51.symm)
    (by decide +kernel)

private theorem hst_g12_4_36_36 : statsWU 269 88 43 = (457424, 71245306, 26071232, 13120539014) := groupStats_269_88_43
private def ivs_g12_4_36 : List AQInterval := [⟨36, 279, 2, 4695144, 5278554, 72763972352, 70998752349, 0⟩, ⟨36, 285, 2, 5278555, 6000000, 0, 0, 0⟩]
private def mask_g12_4_36 (i : Nat) : Bool := (i == 36)
private def pSt_g12_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (457424, 71245306, 26071232, 13120539014)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_36 : checkProfileCanon false 36 12 4 ivs_g12_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_36) (mask := mask_g12_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_36.symm)
    (by intro i hi; unfold mask_g12_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_36_36.symm)
    (by decide +kernel)

private theorem hst_g12_4_37_36 : statsWU 268 88 43 = (455400, 70700850, 25952850, 12974080350) := groupStats_268_88_43
private def ivs_g12_4_37 : List AQInterval := [⟨36, 282, 2, 4826215, 5571279, 54168977897, 52880431269, 0⟩, ⟨36, 286, 2, 5571280, 6000000, 0, 0, 0⟩]
private def mask_g12_4_37 (i : Nat) : Bool := (i == 36)
private def pSt_g12_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (455400, 70700850, 25952850, 12974080350)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_37 : checkProfileCanon false 37 12 4 ivs_g12_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_37) (mask := mask_g12_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_36.symm)
    (by intro i hi; unfold mask_g12_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_37_36.symm)
    (by decide +kernel)

private theorem hst_g12_4_38_36 : statsWU 267 88 43 = (453376, 70158418, 25834468, 12828708574) := groupStats_267_88_43
private def ivs_g12_4_38 : List AQInterval := [⟨36, 285, 2, 4957286, 5798225, 43478351293, 42476051299, 0⟩, ⟨36, 286, 2, 5798226, 6000000, 0, 0, 0⟩]
private def mask_g12_4_38 (i : Nat) : Bool := (i == 36)
private def pSt_g12_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (453376, 70158418, 25834468, 12828708574)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_38 : checkProfileCanon false 38 12 4 ivs_g12_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_38) (mask := mask_g12_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_36.symm)
    (by intro i hi; unfold mask_g12_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_38_36.symm)
    (by decide +kernel)

private theorem hst_g12_4_39_36 : statsWU 266 88 43 = (451352, 69618010, 25716086, 12684419638) := groupStats_266_88_43
private def ivs_g12_4_39 : List AQInterval := [⟨36, 287, 2, 5088357, 5993733, 26519424098, 25579191961, 0⟩, ⟨36, 286, 2, 5993734, 6000000, 0, 0, 0⟩]
private def mask_g12_4_39 (i : Nat) : Bool := (i == 36)
private def pSt_g12_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (451352, 69618010, 25716086, 12684419638)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_39 : checkProfileCanon false 39 12 4 ivs_g12_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_39) (mask := mask_g12_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_36.symm)
    (by intro i hi; unfold mask_g12_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_39_36.symm)
    (by decide +kernel)

private theorem hst_g12_4_40_36 : statsWU 265 88 43 = (449328, 69079626, 25597704, 12541209494) := groupStats_265_88_43
private def ivs_g12_4_40 : List AQInterval := [⟨36, 286, 2, 5219428, 6000000, 0, 0, 0⟩]
private def mask_g12_4_40 (i : Nat) : Bool := (i == 36)
private def pSt_g12_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (449328, 69079626, 25597704, 12541209494)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_40 : checkProfileCanon false 40 12 4 ivs_g12_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_40) (mask := mask_g12_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_36.symm)
    (by intro i hi; unfold mask_g12_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_40_36.symm)
    (by decide +kernel)

private theorem hst_g12_4_41_36 : statsWU 264 88 43 = (447304, 68543266, 25479322, 12399074094) := groupStats_264_88_43
private def ivs_g12_4_41 : List AQInterval := [⟨36, 286, 2, 5350499, 6000000, 0, 0, 0⟩]
private def mask_g12_4_41 (i : Nat) : Bool := (i == 36)
private def pSt_g12_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (447304, 68543266, 25479322, 12399074094)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_41 : checkProfileCanon false 41 12 4 ivs_g12_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_41) (mask := mask_g12_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_36.symm)
    (by intro i hi; unfold mask_g12_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_41_36.symm)
    (by decide +kernel)

theorem groupLo_12_4_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 12 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g12_4_8, hpr_g12_4_8⟩
  | 9 => exact ⟨ivs_g12_4_9, hpr_g12_4_9⟩
  | 10 => exact ⟨ivs_g12_4_10, hpr_g12_4_10⟩
  | 11 => exact ⟨ivs_g12_4_11, hpr_g12_4_11⟩
  | 12 => exact ⟨ivs_g12_4_12, hpr_g12_4_12⟩
  | 13 => exact ⟨ivs_g12_4_13, hpr_g12_4_13⟩
  | 14 => exact ⟨ivs_g12_4_14, hpr_g12_4_14⟩
  | 15 => exact ⟨ivs_g12_4_15, hpr_g12_4_15⟩
  | 16 => exact ⟨ivs_g12_4_16, hpr_g12_4_16⟩
  | 17 => exact ⟨ivs_g12_4_17, hpr_g12_4_17⟩
  | 18 => exact ⟨ivs_g12_4_18, hpr_g12_4_18⟩
  | 19 => exact ⟨ivs_g12_4_19, hpr_g12_4_19⟩
  | 20 => exact ⟨ivs_g12_4_20, hpr_g12_4_20⟩
  | 21 => exact ⟨ivs_g12_4_21, hpr_g12_4_21⟩
  | 22 => exact ⟨ivs_g12_4_22, hpr_g12_4_22⟩
  | 23 => exact ⟨ivs_g12_4_23, hpr_g12_4_23⟩
  | 24 => exact ⟨ivs_g12_4_24, hpr_g12_4_24⟩
  | 25 => exact ⟨ivs_g12_4_25, hpr_g12_4_25⟩
  | 26 => exact ⟨ivs_g12_4_26, hpr_g12_4_26⟩
  | 27 => exact ⟨ivs_g12_4_27, hpr_g12_4_27⟩
  | 28 => exact ⟨ivs_g12_4_28, hpr_g12_4_28⟩
  | 29 => exact ⟨ivs_g12_4_29, hpr_g12_4_29⟩
  | 30 => exact ⟨ivs_g12_4_30, hpr_g12_4_30⟩
  | 31 => exact ⟨ivs_g12_4_31, hpr_g12_4_31⟩
  | 32 => exact ⟨ivs_g12_4_32, hpr_g12_4_32⟩
  | 33 => exact ⟨ivs_g12_4_33, hpr_g12_4_33⟩
  | 34 => exact ⟨ivs_g12_4_34, hpr_g12_4_34⟩
  | 35 => exact ⟨ivs_g12_4_35, hpr_g12_4_35⟩
  | 36 => exact ⟨ivs_g12_4_36, hpr_g12_4_36⟩
  | 37 => exact ⟨ivs_g12_4_37, hpr_g12_4_37⟩
  | 38 => exact ⟨ivs_g12_4_38, hpr_g12_4_38⟩
  | 39 => exact ⟨ivs_g12_4_39, hpr_g12_4_39⟩
  | 40 => exact ⟨ivs_g12_4_40, hpr_g12_4_40⟩
  | 41 => exact ⟨ivs_g12_4_41, hpr_g12_4_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
