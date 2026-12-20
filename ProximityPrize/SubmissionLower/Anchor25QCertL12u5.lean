import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup9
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

private abbrev pB_g12_5_1 := baseRank_61_31
private abbrev pT_g12_5_1 := tailRank_61_31
private theorem hpT_g12_5_1 : buildWUTables 61 31 = (pB_g12_5_1, pT_g12_5_1) := rank_eq_61_31
private abbrev pB_g12_5_2 := baseRank_58_29
private abbrev pT_g12_5_2 := tailRank_58_29
private theorem hpT_g12_5_2 : buildWUTables 58 29 = (pB_g12_5_2, pT_g12_5_2) := rank_eq_58_29
private abbrev pB_g12_5_3 := baseRank_43_20
private abbrev pT_g12_5_3 := tailRank_43_20
private theorem hpT_g12_5_3 : buildWUTables 43 20 = (pB_g12_5_3, pT_g12_5_3) := rank_eq_43_20
private abbrev pB_g12_5_4 := baseRank_62_31
private abbrev pT_g12_5_4 := tailRank_62_31
private theorem hpT_g12_5_4 : buildWUTables 62 31 = (pB_g12_5_4, pT_g12_5_4) := rank_eq_62_31
private abbrev pB_g12_5_5 := baseRank_76_38
private abbrev pT_g12_5_5 := tailRank_76_38
private theorem hpT_g12_5_5 : buildWUTables 76 38 = (pB_g12_5_5, pT_g12_5_5) := rank_eq_76_38
private abbrev pB_g12_5_6 := baseRank_65_33
private abbrev pT_g12_5_6 := tailRank_65_33
private theorem hpT_g12_5_6 : buildWUTables 65 33 = (pB_g12_5_6, pT_g12_5_6) := rank_eq_65_33
private abbrev pB_g12_5_14 := baseRank_67_31
private abbrev pT_g12_5_14 := tailRank_67_31
private theorem hpT_g12_5_14 : buildWUTables 67 31 = (pB_g12_5_14, pT_g12_5_14) := rank_eq_67_31
private abbrev pB_g12_5_17 := baseRank_57_26
private abbrev pT_g12_5_17 := tailRank_57_26
private theorem hpT_g12_5_17 : buildWUTables 57 26 = (pB_g12_5_17, pT_g12_5_17) := rank_eq_57_26
private abbrev pB_g12_5_19 := baseRank_72_33
private abbrev pT_g12_5_19 := tailRank_72_33
private theorem hpT_g12_5_19 : buildWUTables 72 33 = (pB_g12_5_19, pT_g12_5_19) := rank_eq_72_33
private abbrev pB_g12_5_36 := baseRank_88_42
private abbrev pT_g12_5_36 := tailRank_88_42
private theorem hpT_g12_5_36 : buildWUTables 88 42 = (pB_g12_5_36, pT_g12_5_36) := rank_eq_88_42
private abbrev pB_g12_5_51 := baseRank_81_38
private abbrev pT_g12_5_51 := tailRank_81_38
private theorem hpT_g12_5_51 : buildWUTables 81 38 = (pB_g12_5_51, pT_g12_5_51) := rank_eq_81_38
private abbrev pB_g12_5_54 := baseRank_79_38
private abbrev pT_g12_5_54 := tailRank_79_38
private theorem hpT_g12_5_54 : buildWUTables 79 38 = (pB_g12_5_54, pT_g12_5_54) := rank_eq_79_38
private def pTbl_g12_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 1 => (pB_g12_5_1, pT_g12_5_1)
  | 2 => (pB_g12_5_2, pT_g12_5_2)
  | 3 => (pB_g12_5_3, pT_g12_5_3)
  | 4 => (pB_g12_5_4, pT_g12_5_4)
  | 5 => (pB_g12_5_5, pT_g12_5_5)
  | 6 => (pB_g12_5_6, pT_g12_5_6)
  | 14 => (pB_g12_5_14, pT_g12_5_14)
  | 17 => (pB_g12_5_17, pT_g12_5_17)
  | 19 => (pB_g12_5_19, pT_g12_5_19)
  | 36 => (pB_g12_5_36, pT_g12_5_36)
  | 51 => (pB_g12_5_51, pT_g12_5_51)
  | 54 => (pB_g12_5_54, pT_g12_5_54)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g12_5_7_5 : statsWU 277 76 38 = (365040, 57301140, 18050760, 10792985580) := groupStats_277_76_38
private theorem hst_g12_5_7_36 : statsWU 298 88 42 = (515355, 87784156, 29437757, 17832317752) := groupStats_298_88_42
private theorem hst_g12_5_7_51 : statsWU 293 81 38 = (435006, 72290218, 22884212, 14405326364) := groupStats_293_81_38
private def ivs_g12_5_7 : List AQInterval := [⟨51, 251, 3, 894085, 2017841, 34870075717, 33907120092, 0⟩, ⟨36, 262, 3, 2017842, 2551177, 0, 0, 0⟩, ⟨36, 272, 3, 2551178, 2904462, 0, 0, 0⟩, ⟨5, 243, 2, 2904463, 3688948, 70946209442, 70361199051, 0⟩, ⟨5, 214, 1, 3688949, 6000000, 0, 0, 0⟩]
private def mask_g12_5_7 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_5_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (365040, 57301140, 18050760, 10792985580)
  | 36 => (515355, 87784156, 29437757, 17832317752)
  | 51 => (435006, 72290218, 22884212, 14405326364)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_7 : checkProfileCanon false 7 12 5 ivs_g12_5_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_7) (mask := mask_g12_5_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_36.symm | inr hi => subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_7_36.symm | inr hi => subst hi; exact hst_g12_5_7_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_8_5 : statsWU 276 76 38 = (363519, 56879823, 17973943, 10676280771) := groupStats_276_76_38
private theorem hst_g12_5_8_36 : statsWU 297 88 42 = (513334, 87181898, 29319636, 17652844868) := groupStats_297_88_42
private theorem hst_g12_5_8_51 : statsWU 292 81 38 = (433290, 71787430, 22791990, 14258009480) := groupStats_292_81_38
private def ivs_g12_5_8 : List AQInterval := [⟨51, 253, 3, 1025156, 2145107, 17853788593, 16929792535, 0⟩, ⟨36, 265, 3, 2145108, 2676059, 0, 0, 0⟩, ⟨36, 273, 3, 2676060, 2909378, 0, 0, 0⟩, ⟨5, 242, 2, 2909379, 3524520, 75847955446, 74736674969, 0⟩, ⟨5, 223, 1, 3524521, 6000000, 217567329442, 217289730320, 0⟩]
private def mask_g12_5_8 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (363519, 56879823, 17973943, 10676280771)
  | 36 => (513334, 87181898, 29319636, 17652844868)
  | 51 => (433290, 71787430, 22791990, 14258009480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_8 : checkProfileCanon false 8 12 5 ivs_g12_5_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_8) (mask := mask_g12_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_36.symm | inr hi => subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_8_36.symm | inr hi => subst hi; exact hst_g12_5_8_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_9_2 : statsWU 250 58 29 = (199800, 27804675, 7558560, 4704876675) := groupStats_250_58_29
private theorem hst_g12_5_9_5 : statsWU 275 76 38 = (361998, 56460027, 17897126, 10560417075) := groupStats_275_76_38
private theorem hst_g12_5_9_6 : statsWU 260 65 33 = (256377, 37390276, 10857220, 6592432924) := groupStats_260_65_33
private theorem hst_g12_5_9_17 : statsWU 230 57 26 = (174960, 22550544, 6471378, 3517131744) := groupStats_230_57_26
private def ivs_g12_5_9 : List AQInterval := [⟨2, 213, 2, 1156227, 2502577, 17520348914, 17189772742, 0⟩, ⟨6, 230, 2, 2502578, 3481106, 11534169807, 11128460514, 0⟩, ⟨17, 195, 1, 3481107, 5412514, 99310528201, 99170679579, 0⟩, ⟨5, 275, 2, 5412515, 6000000, 0, 0, 0⟩]
private def mask_g12_5_9 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 17))))
private def pSt_g12_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (199800, 27804675, 7558560, 4704876675)
  | 5 => (361998, 56460027, 17897126, 10560417075)
  | 6 => (256377, 37390276, 10857220, 6592432924)
  | 17 => (174960, 22550544, 6471378, 3517131744)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_9 : checkProfileCanon false 9 12 5 ivs_g12_5_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_9) (mask := mask_g12_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_6.symm | inr hi => subst hi; exact hpT_g12_5_17.symm)
    (by intro i hi; unfold mask_g12_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_9_6.symm | inr hi => subst hi; exact hst_g12_5_9_17.symm)
    (by decide +kernel)

private theorem hst_g12_5_10_2 : statsWU 249 58 29 = (198900, 27579675, 7523905, 4648626675) := groupStats_249_58_29
private theorem hst_g12_5_10_3 : statsWU 181 43 20 = (80892, 8169000, 2258298, 1002017268) := groupStats_181_43_20
private theorem hst_g12_5_10_5 : statsWU 274 76 38 = (360477, 56041752, 17820309, 10445391450) := groupStats_274_76_38
private theorem hst_g12_5_10_6 : statsWU 259 65 33 = (255255, 37098556, 10808787, 6516585724) := groupStats_259_65_33
private def ivs_g12_5_10 : List AQInterval := [⟨2, 215, 2, 1287298, 2616269, 14161205713, 13823412565, 0⟩, ⟨6, 231, 2, 2616270, 3583740, 2728937132, 2332367745, 0⟩, ⟨3, 161, 1, 3583741, 4833571, 13053287396, 12990215824, 0⟩, ⟨5, 213, 1, 4833572, 6000000, 0, 0, 0⟩]
private def mask_g12_5_10 (i : Nat) : Bool := (i == 2) || ((i == 3) || ((i == 5) || ((i == 6))))
private def pSt_g12_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198900, 27579675, 7523905, 4648626675)
  | 3 => (80892, 8169000, 2258298, 1002017268)
  | 5 => (360477, 56041752, 17820309, 10445391450)
  | 6 => (255255, 37098556, 10808787, 6516585724)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_10 : checkProfileCanon false 10 12 5 ivs_g12_5_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_10) (mask := mask_g12_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => subst hi; exact hpT_g12_5_6.symm)
    (by intro i hi; unfold mask_g12_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_10_5.symm | inr hi => subst hi; exact hst_g12_5_10_6.symm)
    (by decide +kernel)

private theorem hst_g12_5_11_2 : statsWU 248 58 29 = (198000, 27355575, 7489250, 4592825775) := groupStats_248_58_29
private theorem hst_g12_5_11_3 : statsWU 180 43 20 = (80388, 8077776, 2243962, 985505724) := groupStats_180_43_20
private theorem hst_g12_5_11_5 : statsWU 273 76 38 = (358956, 55624998, 17743492, 10331200854) := groupStats_273_76_38
private theorem hst_g12_5_11_14 : statsWU 263 67 31 = (272912, 40341248, 11879168, 7198592720) := groupStats_263_67_31
private def ivs_g12_5_11 : List AQInterval := [⟨2, 216, 2, 1418369, 2726031, 7107895410, 6804301258, 0⟩, ⟨14, 235, 2, 2726032, 3660369, 11535605802, 11118414648, 0⟩, ⟨3, 161, 1, 3660370, 4753383, 13119466029, 13055566400, 0⟩, ⟨5, 215, 1, 4753384, 6000000, 0, 0, 0⟩]
private def mask_g12_5_11 (i : Nat) : Bool := (i == 2) || ((i == 3) || ((i == 5) || ((i == 14))))
private def pSt_g12_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198000, 27355575, 7489250, 4592825775)
  | 3 => (80388, 8077776, 2243962, 985505724)
  | 5 => (358956, 55624998, 17743492, 10331200854)
  | 14 => (272912, 40341248, 11879168, 7198592720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_11 : checkProfileCanon false 11 12 5 ivs_g12_5_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_11) (mask := mask_g12_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_11_5.symm | inr hi => subst hi; exact hst_g12_5_11_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_12_2 : statsWU 247 58 29 = (197100, 27132375, 7454595, 4537472175) := groupStats_247_58_29
private theorem hst_g12_5_12_3 : statsWU 179 43 20 = (79884, 7987056, 2229626, 969176124) := groupStats_179_43_20
private theorem hst_g12_5_12_5 : statsWU 272 76 38 = (357435, 55209765, 17666675, 10217842245) := groupStats_272_76_38
private theorem hst_g12_5_12_14 : statsWU 262 67 31 = (271728, 40029856, 11826608, 7116696624) := groupStats_262_67_31
private def ivs_g12_5_12 : List AQInterval := [⟨2, 217, 2, 1549440, 2821223, 737906982, 463403795, 0⟩, ⟨14, 236, 2, 2821224, 3745825, 5730754690, 5357290141, 0⟩, ⟨3, 161, 1, 3745826, 4710626, 12334019650, 12261379633, 0⟩, ⟨5, 218, 1, 4710627, 6000000, 0, 0, 0⟩]
private def mask_g12_5_12 (i : Nat) : Bool := (i == 2) || ((i == 3) || ((i == 5) || ((i == 14))))
private def pSt_g12_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (197100, 27132375, 7454595, 4537472175)
  | 3 => (79884, 7987056, 2229626, 969176124)
  | 5 => (357435, 55209765, 17666675, 10217842245)
  | 14 => (271728, 40029856, 11826608, 7116696624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_12 : checkProfileCanon false 12 12 5 ivs_g12_5_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_12) (mask := mask_g12_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_12_5.symm | inr hi => subst hi; exact hst_g12_5_12_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_13_1 : statsWU 256 61 31 = (224688, 32104592, 8935936, 5566370912) := groupStats_256_61_31
private theorem hst_g12_5_13_3 : statsWU 178 43 20 = (79380, 7896840, 2215290, 953027460) := groupStats_178_43_20
private theorem hst_g12_5_13_5 : statsWU 271 76 38 = (355914, 54796053, 17589858, 10105312581) := groupStats_271_76_38
private theorem hst_g12_5_13_14 : statsWU 261 67 31 = (270544, 39719648, 11774048, 7035422128) := groupStats_261_67_31
private def ivs_g12_5_13 : List AQInterval := [⟨1, 225, 2, 1680511, 2901137, 19147488951, 18719193829, 0⟩, ⟨14, 237, 2, 2901138, 3810133, 3350969557, 2977880121, 0⟩, ⟨3, 161, 1, 3810134, 4647502, 12310352231, 12224938697, 0⟩, ⟨5, 222, 1, 4647503, 6000000, 0, 0, 0⟩]
private def mask_g12_5_13 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 5) || ((i == 14))))
private def pSt_g12_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (224688, 32104592, 8935936, 5566370912)
  | 3 => (79380, 7896840, 2215290, 953027460)
  | 5 => (355914, 54796053, 17589858, 10105312581)
  | 14 => (270544, 39719648, 11774048, 7035422128)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_13 : checkProfileCanon false 13 12 5 ivs_g12_5_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_13) (mask := mask_g12_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_13_5.symm | inr hi => subst hi; exact hst_g12_5_13_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_14_1 : statsWU 255 61 31 = (223696, 31850640, 8895760, 5501359200) := groupStats_255_61_31
private theorem hst_g12_5_14_5 : statsWU 270 76 38 = (354393, 54383862, 17513041, 9993608820) := groupStats_270_76_38
private theorem hst_g12_5_14_14 : statsWU 260 67 31 = (269360, 39410624, 11721488, 6954766864) := groupStats_260_67_31
private def ivs_g12_5_14 : List AQInterval := [⟨1, 226, 2, 1811582, 3012332, 11198385073, 10815500768, 0⟩, ⟨14, 239, 2, 3012333, 3898137, 7060380566, 6687442515, 0⟩, ⟨5, 256, 2, 3898138, 4728945, 11733908435, 11246434107, 0⟩, ⟨5, 226, 1, 4728946, 6000000, 0, 0, 0⟩]
private def mask_g12_5_14 (i : Nat) : Bool := (i == 1) || ((i == 5) || ((i == 14)))
private def pSt_g12_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (223696, 31850640, 8895760, 5501359200)
  | 5 => (354393, 54383862, 17513041, 9993608820)
  | 14 => (269360, 39410624, 11721488, 6954766864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_14 : checkProfileCanon false 14 12 5 ivs_g12_5_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_14) (mask := mask_g12_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_14_5.symm | inr hi => subst hi; exact hst_g12_5_14_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_15_1 : statsWU 254 61 31 = (222704, 31597680, 8855584, 5436854400) := groupStats_254_61_31
private theorem hst_g12_5_15_5 : statsWU 269 76 38 = (352872, 53973192, 17436224, 9882727920) := groupStats_269_76_38
private theorem hst_g12_5_15_14 : statsWU 259 67 31 = (268176, 39102784, 11668928, 6874728464) := groupStats_259_67_31
private def ivs_g12_5_15 : List AQInterval := [⟨1, 228, 2, 1942653, 3119559, 7954531836, 7610044340, 0⟩, ⟨14, 240, 2, 3119560, 3986663, 0, 0, 0⟩, ⟨5, 257, 2, 3986664, 4807864, 5803658618, 5228488001, 0⟩, ⟨5, 229, 1, 4807865, 6000000, 143503076355, 143305419324, 0⟩]
private def mask_g12_5_15 (i : Nat) : Bool := (i == 1) || ((i == 5) || ((i == 14)))
private def pSt_g12_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (222704, 31597680, 8855584, 5436854400)
  | 5 => (352872, 53973192, 17436224, 9882727920)
  | 14 => (268176, 39102784, 11668928, 6874728464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_15 : checkProfileCanon false 15 12 5 ivs_g12_5_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_15) (mask := mask_g12_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_15_5.symm | inr hi => subst hi; exact hst_g12_5_15_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_16_1 : statsWU 253 61 31 = (221712, 31345712, 8815408, 5372854528) := groupStats_253_61_31
private theorem hst_g12_5_16_5 : statsWU 268 76 38 = (351351, 53564043, 17359407, 9772666839) := groupStats_268_76_38
private theorem hst_g12_5_16_14 : statsWU 258 67 31 = (266992, 38796128, 11616368, 6795304560) := groupStats_258_67_31
private def ivs_g12_5_16 : List AQInterval := [⟨1, 230, 2, 2073724, 3214986, 5088201101, 4741808031, 0⟩, ⟨14, 241, 2, 3214987, 4028145, 0, 0, 0⟩, ⟨5, 257, 2, 4028146, 4827838, 0, 0, 0⟩, ⟨5, 233, 1, 4827839, 6000000, 233341548179, 233044845138, 0⟩]
private def mask_g12_5_16 (i : Nat) : Bool := (i == 1) || ((i == 5) || ((i == 14)))
private def pSt_g12_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (221712, 31345712, 8815408, 5372854528)
  | 5 => (351351, 53564043, 17359407, 9772666839)
  | 14 => (266992, 38796128, 11616368, 6795304560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_16 : checkProfileCanon false 16 12 5 ivs_g12_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_16) (mask := mask_g12_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_16_5.symm | inr hi => subst hi; exact hst_g12_5_16_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_17_4 : statsWU 242 62 31 = (217088, 29545216, 8763328, 4852561664) := groupStats_242_62_31
private theorem hst_g12_5_17_5 : statsWU 267 76 38 = (349830, 53156415, 17282590, 9663422535) := groupStats_267_76_38
private theorem hst_g12_5_17_19 : statsWU 250 72 33 = (292400, 41657140, 13631705, 7094532140) := groupStats_250_72_33
private theorem hst_g12_5_17_36 : statsWU 288 88 42 = (495145, 81852521, 28256547, 16091216147) := groupStats_288_88_42
private def ivs_g12_5_17 : List AQInterval := [⟨4, 223, 2, 2204795, 3301253, 257077694, 0, 0⟩, ⟨19, 236, 2, 3301254, 4073903, 16709219740, 16211797692, 0⟩, ⟨5, 258, 2, 4073904, 4873258, 1724738759, 1239765800, 0⟩, ⟨36, 282, 2, 4873259, 5871762, 16784995248, 16108442890, 0⟩, ⟨5, 222, 1, 5871763, 6000000, 0, 0, 0⟩]
private def mask_g12_5_17 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 19) || ((i == 36))))
private def pSt_g12_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (217088, 29545216, 8763328, 4852561664)
  | 5 => (349830, 53156415, 17282590, 9663422535)
  | 19 => (292400, 41657140, 13631705, 7094532140)
  | 36 => (495145, 81852521, 28256547, 16091216147)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_17 : checkProfileCanon false 17 12 5 ivs_g12_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_17) (mask := mask_g12_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_19.symm | inr hi => subst hi; exact hpT_g12_5_36.symm)
    (by intro i hi; unfold mask_g12_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_17_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_17_19.symm | inr hi => subst hi; exact hst_g12_5_17_36.symm)
    (by decide +kernel)

private theorem hst_g12_5_18_5 : statsWU 266 76 38 = (348309, 52750308, 17205773, 9554991966) := groupStats_266_76_38
private theorem hst_g12_5_18_6 : statsWU 251 65 33 = (246279, 34805188, 10421323, 5930583076) := groupStats_251_65_33
private theorem hst_g12_5_18_19 : statsWU 249 72 33 = (291040, 41317140, 13566850, 7009532140) := groupStats_249_72_33
private theorem hst_g12_5_18_36 : statsWU 287 88 42 = (493124, 81270473, 28138426, 15923586323) := groupStats_287_88_42
private theorem hst_g12_5_18_54 : statsWU 256 79 38 = (356265, 52414089, 18244473, 9164243907) := groupStats_256_79_38
private def ivs_g12_5_18 : List AQInterval := [⟨6, 231, 2, 2335866, 3392676, 18122172298, 17693655148, 0⟩, ⟨19, 237, 2, 3392677, 4166913, 9609001525, 9138965197, 0⟩, ⟨54, 251, 2, 4166914, 4939901, 0, 0, 0⟩, ⟨36, 283, 2, 4939902, 5898031, 21130009049, 20459608224, 0⟩, ⟨5, 224, 1, 5898032, 6000000, 0, 0, 0⟩]
private def mask_g12_5_18 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 19) || ((i == 36) || ((i == 54)))))
private def pSt_g12_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348309, 52750308, 17205773, 9554991966)
  | 6 => (246279, 34805188, 10421323, 5930583076)
  | 19 => (291040, 41317140, 13566850, 7009532140)
  | 36 => (493124, 81270473, 28138426, 15923586323)
  | 54 => (356265, 52414089, 18244473, 9164243907)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_18 : checkProfileCanon false 18 12 5 ivs_g12_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_18) (mask := mask_g12_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_36.symm | inr hi => subst hi; exact hpT_g12_5_54.symm)
    (by intro i hi; unfold mask_g12_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_18_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_18_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_18_36.symm | inr hi => subst hi; exact hst_g12_5_18_54.symm)
    (by decide +kernel)

private theorem hst_g12_5_19_6 : statsWU 250 65 33 = (245157, 34523566, 10372890, 5859895954) := groupStats_250_65_33
private theorem hst_g12_5_19_19 : statsWU 248 72 33 = (289680, 40978500, 13501995, 6925210780) := groupStats_248_72_33
private theorem hst_g12_5_19_36 : statsWU 286 88 42 = (491103, 80690446, 28020305, 15757118574) := groupStats_286_88_42
private theorem hst_g12_5_19_54 : statsWU 255 79 38 = (354627, 51994761, 18158530, 9056895939) := groupStats_255_79_38
private def ivs_g12_5_19 : List AQInterval := [⟨6, 233, 2, 2466937, 3506980, 13839622051, 13391031245, 0⟩, ⟨19, 238, 2, 3506981, 4266900, 0, 0, 0⟩, ⟨54, 253, 2, 4266901, 5046294, 2698958986, 2198934704, 0⟩, ⟨36, 284, 2, 5046295, 6000000, 5413157883, 4749785762, 0⟩]
private def mask_g12_5_19 (i : Nat) : Bool := (i == 6) || ((i == 19) || ((i == 36) || ((i == 54))))
private def pSt_g12_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (245157, 34523566, 10372890, 5859895954)
  | 19 => (289680, 40978500, 13501995, 6925210780)
  | 36 => (491103, 80690446, 28020305, 15757118574)
  | 54 => (354627, 51994761, 18158530, 9056895939)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_19 : checkProfileCanon false 19 12 5 ivs_g12_5_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_19) (mask := mask_g12_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_36.symm | inr hi => subst hi; exact hpT_g12_5_54.symm)
    (by intro i hi; unfold mask_g12_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_19_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_19_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_19_36.symm | inr hi => subst hi; exact hst_g12_5_19_54.symm)
    (by decide +kernel)

private theorem hst_g12_5_20_6 : statsWU 249 65 33 = (244035, 34243066, 10324457, 5789770954) := groupStats_249_65_33
private theorem hst_g12_5_20_19 : statsWU 247 72 33 = (288320, 40641220, 13437140, 6841565340) := groupStats_247_72_33
private theorem hst_g12_5_20_36 : statsWU 285 88 42 = (489082, 80112440, 27902184, 15591808858) := groupStats_285_88_42
private theorem hst_g12_5_20_51 : statsWU 280 81 38 = (412698, 65887822, 21685326, 12567526400) := groupStats_280_81_38
private def ivs_g12_5_20 : List AQInterval := [⟨6, 234, 2, 2598008, 3616270, 5101940005, 4709027301, 0⟩, ⟨19, 240, 2, 3616271, 4360371, 3106837535, 2695130254, 0⟩, ⟨51, 272, 2, 4360372, 5131734, 28621342290, 27826970790, 0⟩, ⟨36, 284, 2, 5131735, 6000000, 0, 0, 0⟩]
private def mask_g12_5_20 (i : Nat) : Bool := (i == 6) || ((i == 19) || ((i == 36) || ((i == 51))))
private def pSt_g12_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (244035, 34243066, 10324457, 5789770954)
  | 19 => (288320, 40641220, 13437140, 6841565340)
  | 36 => (489082, 80112440, 27902184, 15591808858)
  | 51 => (412698, 65887822, 21685326, 12567526400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_20 : checkProfileCanon false 20 12 5 ivs_g12_5_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_20) (mask := mask_g12_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_36.symm | inr hi => subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_20_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_20_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_20_36.symm | inr hi => subst hi; exact hst_g12_5_20_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_21_6 : statsWU 248 65 33 = (242913, 33963688, 10276024, 5720205832) := groupStats_248_65_33
private theorem hst_g12_5_21_19 : statsWU 246 72 33 = (286960, 40305300, 13372285, 6758593100) := groupStats_246_72_33
private theorem hst_g12_5_21_36 : statsWU 284 88 42 = (487061, 79536455, 27784063, 15427653133) := groupStats_284_88_42
private theorem hst_g12_5_21_51 : statsWU 279 81 38 = (410982, 65407342, 21593104, 12432992000) := groupStats_279_81_38
private def ivs_g12_5_21 : List AQInterval := [⟨6, 236, 2, 2729079, 3713664, 1594793058, 1247774603, 0⟩, ⟨19, 241, 2, 3713665, 4417023, 0, 0, 0⟩, ⟨51, 272, 2, 4417024, 5183912, 13622425817, 12975721776, 0⟩, ⟨36, 284, 2, 5183913, 6000000, 0, 0, 0⟩]
private def mask_g12_5_21 (i : Nat) : Bool := (i == 6) || ((i == 19) || ((i == 36) || ((i == 51))))
private def pSt_g12_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (242913, 33963688, 10276024, 5720205832)
  | 19 => (286960, 40305300, 13372285, 6758593100)
  | 36 => (487061, 79536455, 27784063, 15427653133)
  | 51 => (410982, 65407342, 21593104, 12432992000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_21 : checkProfileCanon false 21 12 5 ivs_g12_5_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_21) (mask := mask_g12_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_36.symm | inr hi => subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_21_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_21_36.symm | inr hi => subst hi; exact hst_g12_5_21_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_22_5 : statsWU 262 76 38 = (342225, 51141090, 16898505, 9129346200) := groupStats_262_76_38
private theorem hst_g12_5_22_14 : statsWU 252 67 31 = (259888, 36981056, 11301008, 6331532944) := groupStats_252_67_31
private theorem hst_g12_5_22_36 : statsWU 283 88 42 = (485040, 78962491, 27665942, 15264647357) := groupStats_283_88_42
private theorem hst_g12_5_22_51 : statsWU 278 81 38 = (409266, 64928578, 21500882, 12299416844) := groupStats_278_81_38
private def ivs_g12_5_22 : List AQInterval := [⟨14, 240, 2, 2860150, 3815719, 12443807368, 11990517598, 0⟩, ⟨5, 254, 2, 3815720, 4507228, 19609464367, 19029075984, 0⟩, ⟨51, 274, 2, 4507229, 5278425, 21099144034, 20424670557, 0⟩, ⟨36, 284, 2, 5278426, 6000000, 0, 0, 0⟩]
private def mask_g12_5_22 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 36) || ((i == 51))))
private def pSt_g12_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342225, 51141090, 16898505, 9129346200)
  | 14 => (259888, 36981056, 11301008, 6331532944)
  | 36 => (485040, 78962491, 27665942, 15264647357)
  | 51 => (409266, 64928578, 21500882, 12299416844)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_22 : checkProfileCanon false 22 12 5 ivs_g12_5_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_22) (mask := mask_g12_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_36.symm | inr hi => subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_22_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_22_36.symm | inr hi => subst hi; exact hst_g12_5_22_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_23_5 : statsWU 261 76 38 = (340704, 50742588, 16821688, 9024938676) := groupStats_261_76_38
private theorem hst_g12_5_23_14 : statsWU 251 67 31 = (258704, 36682688, 11248448, 6256344208) := groupStats_251_67_31
private theorem hst_g12_5_23_36 : statsWU 282 88 42 = (483019, 78390548, 27547821, 15102787488) := groupStats_282_88_42
private theorem hst_g12_5_23_51 : statsWU 277 81 38 = (407550, 64451530, 21408660, 12166797500) := groupStats_277_81_38
private def ivs_g12_5_23 : List AQInterval := [⟨14, 241, 2, 2991221, 3920484, 3466149679, 3043379653, 0⟩, ⟨5, 255, 2, 3920485, 4617948, 7842549478, 7356234011, 0⟩, ⟨51, 275, 2, 4617949, 5398864, 5576640093, 5004985247, 0⟩, ⟨36, 285, 2, 5398865, 6000000, 0, 0, 0⟩]
private def mask_g12_5_23 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 36) || ((i == 51))))
private def pSt_g12_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340704, 50742588, 16821688, 9024938676)
  | 14 => (258704, 36682688, 11248448, 6256344208)
  | 36 => (483019, 78390548, 27547821, 15102787488)
  | 51 => (407550, 64451530, 21408660, 12166797500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_23 : checkProfileCanon false 23 12 5 ivs_g12_5_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_23) (mask := mask_g12_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_36.symm | inr hi => subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_23_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_23_36.symm | inr hi => subst hi; exact hst_g12_5_23_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_24_5 : statsWU 260 76 38 = (339183, 50345607, 16744871, 8921326635) := groupStats_260_76_38
private theorem hst_g12_5_24_14 : statsWU 250 67 31 = (257520, 36385504, 11195888, 6181751024) := groupStats_250_67_31
private theorem hst_g12_5_24_36 : statsWU 281 88 42 = (480998, 77820626, 27429700, 14942069484) := groupStats_281_88_42
private def ivs_g12_5_24 : List AQInterval := [⟨14, 243, 2, 3122292, 4014889, 0, 0, 0⟩, ⟨5, 256, 2, 4014890, 4707207, 0, 0, 0⟩, ⟨36, 279, 2, 4707208, 5479410, 49420238440, 48500202961, 0⟩, ⟨36, 285, 2, 5479411, 6000000, 0, 0, 0⟩]
private def mask_g12_5_24 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 36)))
private def pSt_g12_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (339183, 50345607, 16744871, 8921326635)
  | 14 => (257520, 36385504, 11195888, 6181751024)
  | 36 => (480998, 77820626, 27429700, 14942069484)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_24 : checkProfileCanon false 24 12 5 ivs_g12_5_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_24) (mask := mask_g12_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_14.symm | inr hi => subst hi; exact hpT_g12_5_36.symm)
    (by intro i hi; unfold mask_g12_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_24_14.symm | inr hi => subst hi; exact hst_g12_5_24_36.symm)
    (by decide +kernel)

private theorem hst_g12_5_25_5 : statsWU 259 76 38 = (337662, 49950147, 16668054, 8818507035) := groupStats_259_76_38
private theorem hst_g12_5_25_14 : statsWU 249 67 31 = (256336, 36089504, 11143328, 6107751024) := groupStats_249_67_31
private theorem hst_g12_5_25_36 : statsWU 280 88 42 = (478977, 77252725, 27311579, 14782489303) := groupStats_280_88_42
private def ivs_g12_5_25 : List AQInterval := [⟨14, 245, 2, 3253363, 4048491, 0, 0, 0⟩, ⟨5, 257, 2, 4048492, 4715417, 9422112881, 8822030445, 0⟩, ⟨36, 279, 2, 4715418, 5474916, 48776948335, 47849837392, 0⟩, ⟨36, 285, 2, 5474917, 6000000, 0, 0, 0⟩]
private def mask_g12_5_25 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 36)))
private def pSt_g12_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (337662, 49950147, 16668054, 8818507035)
  | 14 => (256336, 36089504, 11143328, 6107751024)
  | 36 => (478977, 77252725, 27311579, 14782489303)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_25 : checkProfileCanon false 25 12 5 ivs_g12_5_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_25) (mask := mask_g12_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_14.symm | inr hi => subst hi; exact hpT_g12_5_36.symm)
    (by intro i hi; unfold mask_g12_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_25_14.symm | inr hi => subst hi; exact hst_g12_5_25_36.symm)
    (by decide +kernel)

private theorem hst_g12_5_26_5 : statsWU 258 76 38 = (336141, 49556208, 16591237, 8716476834) := groupStats_258_76_38
private theorem hst_g12_5_26_36 : statsWU 279 88 42 = (476956, 76686845, 27193458, 14624042903) := groupStats_279_88_42
private theorem hst_g12_5_26_51 : statsWU 274 81 38 = (402402, 63030682, 21131994, 11774640020) := groupStats_274_81_38
private def ivs_g12_5_26 : List AQInterval := [⟨5, 248, 2, 3384434, 3790044, 62377084616, 55538946316, 0⟩, ⟨5, 253, 2, 3790045, 4412616, 18648195063, 18076799762, 0⟩, ⟨51, 272, 2, 4412617, 5109252, 24508426135, 23665229942, 0⟩, ⟨36, 285, 2, 5109253, 5996924, 16157074089, 15334694683, 0⟩, ⟨36, 285, 2, 5996925, 6000000, 0, 0, 0⟩]
private def mask_g12_5_26 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (336141, 49556208, 16591237, 8716476834)
  | 36 => (476956, 76686845, 27193458, 14624042903)
  | 51 => (402402, 63030682, 21131994, 11774640020)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_26 : checkProfileCanon false 26 12 5 ivs_g12_5_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_26) (mask := mask_g12_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_36.symm | inr hi => subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_26_36.symm | inr hi => subst hi; exact hst_g12_5_26_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_27_5 : statsWU 257 76 38 = (334620, 49163790, 16514420, 8615232990) := groupStats_257_76_38
private theorem hst_g12_5_27_36 : statsWU 278 88 42 = (474935, 76122986, 27075337, 14466726242) := groupStats_278_88_42
private def ivs_g12_5_27 : List AQInterval := [⟨5, 251, 2, 3515505, 4132288, 43378900020, 42551705813, 0⟩, ⟨5, 258, 2, 4132289, 4781774, 4548101624, 3888296764, 0⟩, ⟨36, 280, 2, 4781775, 5539490, 46885951453, 45724011358, 0⟩, ⟨36, 285, 2, 5539491, 6000000, 0, 0, 0⟩]
private def mask_g12_5_27 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g12_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334620, 49163790, 16514420, 8615232990)
  | 36 => (474935, 76122986, 27075337, 14466726242)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_27 : checkProfileCanon false 27 12 5 ivs_g12_5_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_27) (mask := mask_g12_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => subst hi; exact hpT_g12_5_36.symm)
    (by intro i hi; unfold mask_g12_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_27_5.symm | inr hi => subst hi; exact hst_g12_5_27_36.symm)
    (by decide +kernel)

private theorem hst_g12_5_28_5 : statsWU 256 76 38 = (333099, 48772893, 16437603, 8514772461) := groupStats_256_76_38
private theorem hst_g12_5_28_36 : statsWU 277 88 42 = (472914, 75561148, 26957216, 14310535278) := groupStats_277_88_42
private theorem hst_g12_5_28_51 : statsWU 272 81 38 = (398970, 62092030, 20947550, 11517917840) := groupStats_272_81_38
private def ivs_g12_5_28 : List AQInterval := [⟨5, 254, 2, 3646576, 4359487, 35230255460, 34551444514, 0⟩, ⟨51, 271, 2, 4359488, 5002832, 30103614943, 29311215855, 0⟩, ⟨36, 283, 2, 5002833, 5837259, 20601325026, 19829293370, 0⟩, ⟨36, 285, 2, 5837260, 6000000, 0, 0, 0⟩]
private def mask_g12_5_28 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333099, 48772893, 16437603, 8514772461)
  | 36 => (472914, 75561148, 26957216, 14310535278)
  | 51 => (398970, 62092030, 20947550, 11517917840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_28 : checkProfileCanon false 28 12 5 ivs_g12_5_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_28) (mask := mask_g12_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_36.symm | inr hi => subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_28_36.symm | inr hi => subst hi; exact hst_g12_5_28_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_29_5 : statsWU 255 76 38 = (331578, 48383517, 16360786, 8415092205) := groupStats_255_76_38
private theorem hst_g12_5_29_36 : statsWU 276 88 42 = (470893, 75001331, 26839095, 14155465969) := groupStats_276_88_42
private theorem hst_g12_5_29_51 : statsWU 271 81 38 = (397254, 61625278, 20855328, 11390961296) := groupStats_271_81_38
private def ivs_g12_5_29 : List AQInterval := [⟨5, 256, 2, 3777647, 4536509, 24168841530, 23598979943, 0⟩, ⟨51, 273, 2, 4536510, 5211499, 9751729950, 9069581568, 0⟩, ⟨36, 285, 2, 5211500, 6000000, 0, 0, 0⟩]
private def mask_g12_5_29 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331578, 48383517, 16360786, 8415092205)
  | 36 => (470893, 75001331, 26839095, 14155465969)
  | 51 => (397254, 61625278, 20855328, 11390961296)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_29 : checkProfileCanon false 29 12 5 ivs_g12_5_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_29) (mask := mask_g12_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_36.symm | inr hi => subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_29_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_29_36.symm | inr hi => subst hi; exact hst_g12_5_29_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_30_5 : statsWU 254 76 38 = (330057, 47995662, 16283969, 8316189180) := groupStats_254_76_38
private theorem hst_g12_5_30_36 : statsWU 275 88 42 = (468872, 74443535, 26720974, 14001514273) := groupStats_275_88_42
private theorem hst_g12_5_30_51 : statsWU 270 81 38 = (395538, 61160242, 20763106, 11264936540) := groupStats_270_81_38
private def ivs_g12_5_30 : List AQInterval := [⟨5, 258, 2, 3908718, 4689240, 15157016131, 14599889663, 0⟩, ⟨51, 275, 2, 4689241, 5368917, 0, 0, 0⟩, ⟨36, 285, 2, 5368918, 6000000, 0, 0, 0⟩]
private def mask_g12_5_30 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (330057, 47995662, 16283969, 8316189180)
  | 36 => (468872, 74443535, 26720974, 14001514273)
  | 51 => (395538, 61160242, 20763106, 11264936540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_30 : checkProfileCanon false 30 12 5 ivs_g12_5_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_30) (mask := mask_g12_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_36.symm | inr hi => subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_30_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_30_36.symm | inr hi => subst hi; exact hst_g12_5_30_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_31_5 : statsWU 253 76 38 = (328536, 47609328, 16207152, 8218060344) := groupStats_253_76_38
private theorem hst_g12_5_31_36 : statsWU 274 88 42 = (466851, 73887760, 26602853, 13848676148) := groupStats_274_88_42
private def ivs_g12_5_31 : List AQInterval := [⟨5, 259, 2, 4039789, 4811798, 2089563844, 1605336423, 0⟩, ⟨36, 280, 2, 4811799, 5514815, 45854792033, 44617728566, 0⟩, ⟨36, 285, 2, 5514816, 6000000, 0, 0, 0⟩]
private def mask_g12_5_31 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g12_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328536, 47609328, 16207152, 8218060344)
  | 36 => (466851, 73887760, 26602853, 13848676148)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_31 : checkProfileCanon false 31 12 5 ivs_g12_5_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_31) (mask := mask_g12_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => subst hi; exact hpT_g12_5_36.symm)
    (by intro i hi; unfold mask_g12_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_31_5.symm | inr hi => subst hi; exact hst_g12_5_31_36.symm)
    (by decide +kernel)

private theorem hst_g12_5_32_5 : statsWU 252 76 38 = (327015, 47224515, 16130335, 8120702655) := groupStats_252_76_38
private theorem hst_g12_5_32_36 : statsWU 273 88 42 = (464830, 73334006, 26484732, 13696947552) := groupStats_273_88_42
private def ivs_g12_5_32 : List AQInterval := [⟨5, 262, 2, 4170860, 4914803, 2702814759, 2221480636, 0⟩, ⟨36, 281, 2, 4914804, 5656364, 25458422519, 24516434962, 0⟩, ⟨36, 285, 2, 5656365, 6000000, 0, 0, 0⟩]
private def mask_g12_5_32 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g12_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (327015, 47224515, 16130335, 8120702655)
  | 36 => (464830, 73334006, 26484732, 13696947552)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_32 : checkProfileCanon false 32 12 5 ivs_g12_5_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_32) (mask := mask_g12_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_5.symm | inr hi => subst hi; exact hpT_g12_5_36.symm)
    (by intro i hi; unfold mask_g12_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_32_5.symm | inr hi => subst hi; exact hst_g12_5_32_36.symm)
    (by decide +kernel)

private theorem hst_g12_5_33_36 : statsWU 272 88 42 = (462809, 72782273, 26366611, 13546324443) := groupStats_272_88_42
private theorem hst_g12_5_33_51 : statsWU 267 81 38 = (390390, 59775430, 20486440, 10892418680) := groupStats_267_81_38
private def ivs_g12_5_33 : List AQInterval := [⟨51, 272, 2, 4301931, 4971684, 40085026853, 38948038966, 0⟩, ⟨36, 282, 2, 4971685, 5725369, 24350999376, 23589630900, 0⟩, ⟨36, 285, 2, 5725370, 6000000, 0, 0, 0⟩]
private def mask_g12_5_33 (i : Nat) : Bool := (i == 36) || ((i == 51))
private def pSt_g12_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (462809, 72782273, 26366611, 13546324443)
  | 51 => (390390, 59775430, 20486440, 10892418680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_33 : checkProfileCanon false 33 12 5 ivs_g12_5_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_33) (mask := mask_g12_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_36.symm | inr hi => subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_33_36.symm | inr hi => subst hi; exact hst_g12_5_33_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_34_36 : statsWU 271 88 42 = (460788, 72232561, 26248490, 13396802779) := groupStats_271_88_42
private theorem hst_g12_5_34_51 : statsWU 266 81 38 = (388674, 59317258, 20394218, 10770086756) := groupStats_266_81_38
private def ivs_g12_5_34 : List AQInterval := [⟨51, 274, 2, 4433002, 5158538, 26615972572, 25746259372, 0⟩, ⟨36, 285, 2, 5158539, 5953241, 14707999705, 13846374837, 0⟩, ⟨36, 285, 2, 5953242, 6000000, 0, 0, 0⟩]
private def mask_g12_5_34 (i : Nat) : Bool := (i == 36) || ((i == 51))
private def pSt_g12_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (460788, 72232561, 26248490, 13396802779)
  | 51 => (388674, 59317258, 20394218, 10770086756)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_34 : checkProfileCanon false 34 12 5 ivs_g12_5_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_34) (mask := mask_g12_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_36.symm | inr hi => subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_34_36.symm | inr hi => subst hi; exact hst_g12_5_34_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_35_36 : statsWU 270 88 42 = (458767, 71684870, 26130369, 13248378518) := groupStats_270_88_42
private theorem hst_g12_5_35_51 : statsWU 265 81 38 = (386958, 58860802, 20301996, 10648669460) := groupStats_265_81_38
private def ivs_g12_5_35 : List AQInterval := [⟨51, 276, 2, 4564073, 5320638, 15856843266, 15160992854, 0⟩, ⟨36, 286, 2, 5320639, 6000000, 0, 0, 0⟩]
private def mask_g12_5_35 (i : Nat) : Bool := (i == 36) || ((i == 51))
private def pSt_g12_5_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (458767, 71684870, 26130369, 13248378518)
  | 51 => (386958, 58860802, 20301996, 10648669460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_35 : checkProfileCanon false 35 12 5 ivs_g12_5_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_35) (mask := mask_g12_5_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_36.symm | inr hi => subst hi; exact hpT_g12_5_51.symm)
    (by intro i hi; unfold mask_g12_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_35_36.symm | inr hi => subst hi; exact hst_g12_5_35_51.symm)
    (by decide +kernel)

private theorem hst_g12_5_36_36 : statsWU 269 88 42 = (456746, 71139200, 26012248, 13101047618) := groupStats_269_88_42
private def ivs_g12_5_36 : List AQInterval := [⟨36, 279, 2, 4695144, 5331509, 60723659229, 59217878915, 0⟩, ⟨36, 286, 2, 5331510, 6000000, 0, 0, 0⟩]
private def mask_g12_5_36 (i : Nat) : Bool := (i == 36)
private def pSt_g12_5_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (456746, 71139200, 26012248, 13101047618)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_36 : checkProfileCanon false 36 12 5 ivs_g12_5_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_36) (mask := mask_g12_5_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_36.symm)
    (by intro i hi; unfold mask_g12_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_36_36.symm)
    (by decide +kernel)

private theorem hst_g12_5_37_36 : statsWU 268 88 42 = (454725, 70595551, 25894127, 12954806037) := groupStats_268_88_42
private def ivs_g12_5_37 : List AQInterval := [⟨36, 282, 2, 4826215, 5602904, 45197662316, 43910983166, 0⟩, ⟨36, 286, 2, 5602905, 6000000, 0, 0, 0⟩]
private def mask_g12_5_37 (i : Nat) : Bool := (i == 36)
private def pSt_g12_5_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (454725, 70595551, 25894127, 12954806037)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_37 : checkProfileCanon false 37 12 5 ivs_g12_5_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_37) (mask := mask_g12_5_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_36.symm)
    (by intro i hi; unfold mask_g12_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_37_36.symm)
    (by decide +kernel)

private theorem hst_g12_5_38_36 : statsWU 267 88 42 = (452704, 70053923, 25776006, 12809649733) := groupStats_267_88_42
private def ivs_g12_5_38 : List AQInterval := [⟨36, 285, 2, 4957286, 5816341, 36505263113, 35504414652, 0⟩, ⟨36, 286, 2, 5816342, 6000000, 0, 0, 0⟩]
private def mask_g12_5_38 (i : Nat) : Bool := (i == 36)
private def pSt_g12_5_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (452704, 70053923, 25776006, 12809649733)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_38 : checkProfileCanon false 38 12 5 ivs_g12_5_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_38) (mask := mask_g12_5_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_36.symm)
    (by intro i hi; unfold mask_g12_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_38_36.symm)
    (by decide +kernel)

private theorem hst_g12_5_39_36 : statsWU 266 88 42 = (450683, 69514316, 25657885, 12665574664) := groupStats_266_88_42
private def ivs_g12_5_39 : List AQInterval := [⟨36, 287, 2, 5088357, 6000000, 20617915563, 19809191991, 0⟩]
private def mask_g12_5_39 (i : Nat) : Bool := (i == 36)
private def pSt_g12_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (450683, 69514316, 25657885, 12665574664)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_39 : checkProfileCanon false 39 12 5 ivs_g12_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_39) (mask := mask_g12_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_36.symm)
    (by intro i hi; unfold mask_g12_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_39_36.symm)
    (by decide +kernel)

private theorem hst_g12_5_40_36 : statsWU 265 88 42 = (448662, 68976730, 25539764, 12522576788) := groupStats_265_88_42
private def ivs_g12_5_40 : List AQInterval := [⟨36, 286, 2, 5219428, 6000000, 0, 0, 0⟩]
private def mask_g12_5_40 (i : Nat) : Bool := (i == 36)
private def pSt_g12_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (448662, 68976730, 25539764, 12522576788)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_40 : checkProfileCanon false 40 12 5 ivs_g12_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_40) (mask := mask_g12_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_36.symm)
    (by intro i hi; unfold mask_g12_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_40_36.symm)
    (by decide +kernel)

private theorem hst_g12_5_41_36 : statsWU 264 88 42 = (446641, 68441165, 25421643, 12380652063) := groupStats_264_88_42
private def ivs_g12_5_41 : List AQInterval := [⟨36, 286, 2, 5350499, 6000000, 0, 0, 0⟩]
private def mask_g12_5_41 (i : Nat) : Bool := (i == 36)
private def pSt_g12_5_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (446641, 68441165, 25421643, 12380652063)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_41 : checkProfileCanon false 41 12 5 ivs_g12_5_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_41) (mask := mask_g12_5_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_36.symm)
    (by intro i hi; unfold mask_g12_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_41_36.symm)
    (by decide +kernel)

theorem groupLo_12_5_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 12 5 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g12_5_7, hpr_g12_5_7⟩
  | 8 => exact ⟨ivs_g12_5_8, hpr_g12_5_8⟩
  | 9 => exact ⟨ivs_g12_5_9, hpr_g12_5_9⟩
  | 10 => exact ⟨ivs_g12_5_10, hpr_g12_5_10⟩
  | 11 => exact ⟨ivs_g12_5_11, hpr_g12_5_11⟩
  | 12 => exact ⟨ivs_g12_5_12, hpr_g12_5_12⟩
  | 13 => exact ⟨ivs_g12_5_13, hpr_g12_5_13⟩
  | 14 => exact ⟨ivs_g12_5_14, hpr_g12_5_14⟩
  | 15 => exact ⟨ivs_g12_5_15, hpr_g12_5_15⟩
  | 16 => exact ⟨ivs_g12_5_16, hpr_g12_5_16⟩
  | 17 => exact ⟨ivs_g12_5_17, hpr_g12_5_17⟩
  | 18 => exact ⟨ivs_g12_5_18, hpr_g12_5_18⟩
  | 19 => exact ⟨ivs_g12_5_19, hpr_g12_5_19⟩
  | 20 => exact ⟨ivs_g12_5_20, hpr_g12_5_20⟩
  | 21 => exact ⟨ivs_g12_5_21, hpr_g12_5_21⟩
  | 22 => exact ⟨ivs_g12_5_22, hpr_g12_5_22⟩
  | 23 => exact ⟨ivs_g12_5_23, hpr_g12_5_23⟩
  | 24 => exact ⟨ivs_g12_5_24, hpr_g12_5_24⟩
  | 25 => exact ⟨ivs_g12_5_25, hpr_g12_5_25⟩
  | 26 => exact ⟨ivs_g12_5_26, hpr_g12_5_26⟩
  | 27 => exact ⟨ivs_g12_5_27, hpr_g12_5_27⟩
  | 28 => exact ⟨ivs_g12_5_28, hpr_g12_5_28⟩
  | 29 => exact ⟨ivs_g12_5_29, hpr_g12_5_29⟩
  | 30 => exact ⟨ivs_g12_5_30, hpr_g12_5_30⟩
  | 31 => exact ⟨ivs_g12_5_31, hpr_g12_5_31⟩
  | 32 => exact ⟨ivs_g12_5_32, hpr_g12_5_32⟩
  | 33 => exact ⟨ivs_g12_5_33, hpr_g12_5_33⟩
  | 34 => exact ⟨ivs_g12_5_34, hpr_g12_5_34⟩
  | 35 => exact ⟨ivs_g12_5_35, hpr_g12_5_35⟩
  | 36 => exact ⟨ivs_g12_5_36, hpr_g12_5_36⟩
  | 37 => exact ⟨ivs_g12_5_37, hpr_g12_5_37⟩
  | 38 => exact ⟨ivs_g12_5_38, hpr_g12_5_38⟩
  | 39 => exact ⟨ivs_g12_5_39, hpr_g12_5_39⟩
  | 40 => exact ⟨ivs_g12_5_40, hpr_g12_5_40⟩
  | 41 => exact ⟨ivs_g12_5_41, hpr_g12_5_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
