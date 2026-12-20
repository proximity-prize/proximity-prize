import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup47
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

private abbrev pB_g12_2_1 := baseRank_61_34
private abbrev pT_g12_2_1 := tailRank_61_34
private theorem hpT_g12_2_1 : buildWUTables 61 34 = (pB_g12_2_1, pT_g12_2_1) := rank_eq_61_34
private abbrev pB_g12_2_2 := baseRank_58_32
private abbrev pT_g12_2_2 := tailRank_58_32
private theorem hpT_g12_2_2 : buildWUTables 58 32 = (pB_g12_2_2, pT_g12_2_2) := rank_eq_58_32
private abbrev pB_g12_2_3 := baseRank_43_23
private abbrev pT_g12_2_3 := tailRank_43_23
private theorem hpT_g12_2_3 : buildWUTables 43 23 = (pB_g12_2_3, pT_g12_2_3) := rank_eq_43_23
private abbrev pB_g12_2_4 := baseRank_62_34
private abbrev pT_g12_2_4 := tailRank_62_34
private theorem hpT_g12_2_4 : buildWUTables 62 34 = (pB_g12_2_4, pT_g12_2_4) := rank_eq_62_34
private abbrev pB_g12_2_5 := baseRank_76_41
private abbrev pT_g12_2_5 := tailRank_76_41
private theorem hpT_g12_2_5 : buildWUTables 76 41 = (pB_g12_2_5, pT_g12_2_5) := rank_eq_76_41
private abbrev pB_g12_2_6 := baseRank_65_36
private abbrev pT_g12_2_6 := tailRank_65_36
private theorem hpT_g12_2_6 : buildWUTables 65 36 = (pB_g12_2_6, pT_g12_2_6) := rank_eq_65_36
private abbrev pB_g12_2_14 := baseRank_67_34
private abbrev pT_g12_2_14 := tailRank_67_34
private theorem hpT_g12_2_14 : buildWUTables 67 34 = (pB_g12_2_14, pT_g12_2_14) := rank_eq_67_34
private abbrev pB_g12_2_19 := baseRank_72_36
private abbrev pT_g12_2_19 := tailRank_72_36
private theorem hpT_g12_2_19 : buildWUTables 72 36 = (pB_g12_2_19, pT_g12_2_19) := rank_eq_72_36
private abbrev pB_g12_2_36 := baseRank_88_45
private abbrev pT_g12_2_36 := tailRank_88_45
private theorem hpT_g12_2_36 : buildWUTables 88 45 = (pB_g12_2_36, pT_g12_2_36) := rank_eq_88_45
private abbrev pB_g12_2_51 := baseRank_81_41
private abbrev pT_g12_2_51 := tailRank_81_41
private theorem hpT_g12_2_51 : buildWUTables 81 41 = (pB_g12_2_51, pT_g12_2_51) := rank_eq_81_41
private abbrev pB_g12_2_54 := baseRank_79_41
private abbrev pT_g12_2_54 := tailRank_79_41
private theorem hpT_g12_2_54 : buildWUTables 79 41 = (pB_g12_2_54, pT_g12_2_54) := rank_eq_79_41
private def pTbl_g12_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 1 => (pB_g12_2_1, pT_g12_2_1)
  | 2 => (pB_g12_2_2, pT_g12_2_2)
  | 3 => (pB_g12_2_3, pT_g12_2_3)
  | 4 => (pB_g12_2_4, pT_g12_2_4)
  | 5 => (pB_g12_2_5, pT_g12_2_5)
  | 6 => (pB_g12_2_6, pT_g12_2_6)
  | 14 => (pB_g12_2_14, pT_g12_2_14)
  | 19 => (pB_g12_2_19, pT_g12_2_19)
  | 36 => (pB_g12_2_36, pT_g12_2_36)
  | 51 => (pB_g12_2_51, pT_g12_2_51)
  | 54 => (pB_g12_2_54, pT_g12_2_54)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g12_2_10_2 : statsWU 249 58 32 = (198900, 27579675, 7523905, 4648626675) := groupStats_249_58_32
private theorem hst_g12_2_10_3 : statsWU 181 43 23 = (81213, 8201501, 2271940, 1005997069) := groupStats_181_43_23
private theorem hst_g12_2_10_5 : statsWU 274 76 41 = (360477, 56041752, 17820309, 10445391450) := groupStats_274_76_41
private theorem hst_g12_2_10_6 : statsWU 259 65 36 = (255255, 37098556, 10808787, 6516585724) := groupStats_259_65_36
private def ivs_g12_2_10 : List AQInterval := [⟨2, 215, 2, 1287298, 2616269, 14161205713, 13823412565, 0⟩, ⟨6, 231, 2, 2616270, 3583740, 2728937132, 2332367745, 0⟩, ⟨3, 161, 1, 3583741, 4838341, 14255210812, 14191888950, 0⟩, ⟨5, 213, 1, 4838342, 6000000, 0, 0, 0⟩]
private def mask_g12_2_10 (i : Nat) : Bool := (i == 2) || ((i == 3) || ((i == 5) || ((i == 6))))
private def pSt_g12_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198900, 27579675, 7523905, 4648626675)
  | 3 => (81213, 8201501, 2271940, 1005997069)
  | 5 => (360477, 56041752, 17820309, 10445391450)
  | 6 => (255255, 37098556, 10808787, 6516585724)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_10 : checkProfileCanon false 10 12 2 ivs_g12_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_10) (mask := mask_g12_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_5.symm | inr hi => subst hi; exact hpT_g12_2_6.symm)
    (by intro i hi; unfold mask_g12_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_10_5.symm | inr hi => subst hi; exact hst_g12_2_10_6.symm)
    (by decide +kernel)

private theorem hst_g12_2_11_2 : statsWU 248 58 32 = (198000, 27355575, 7489250, 4592825775) := groupStats_248_58_32
private theorem hst_g12_2_11_3 : statsWU 180 43 23 = (80707, 8109915, 2257519, 989420003) := groupStats_180_43_23
private theorem hst_g12_2_11_5 : statsWU 273 76 41 = (358956, 55624998, 17743492, 10331200854) := groupStats_273_76_41
private theorem hst_g12_2_11_6 : statsWU 258 65 36 = (254133, 36807958, 10760354, 6441320842) := groupStats_258_65_36
private def ivs_g12_2_11 : List AQInterval := [⟨2, 216, 2, 1418369, 2726031, 7107895410, 6804301258, 0⟩, ⟨6, 232, 2, 2726032, 3646703, 0, 0, 0⟩, ⟨3, 161, 1, 3646704, 4733465, 15030550204, 14955504215, 0⟩, ⟨5, 215, 1, 4733466, 6000000, 0, 0, 0⟩]
private def mask_g12_2_11 (i : Nat) : Bool := (i == 2) || ((i == 3) || ((i == 5) || ((i == 6))))
private def pSt_g12_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198000, 27355575, 7489250, 4592825775)
  | 3 => (80707, 8109915, 2257519, 989420003)
  | 5 => (358956, 55624998, 17743492, 10331200854)
  | 6 => (254133, 36807958, 10760354, 6441320842)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_11 : checkProfileCanon false 11 12 2 ivs_g12_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_11) (mask := mask_g12_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_5.symm | inr hi => subst hi; exact hpT_g12_2_6.symm)
    (by intro i hi; unfold mask_g12_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_11_5.symm | inr hi => subst hi; exact hst_g12_2_11_6.symm)
    (by decide +kernel)

private theorem hst_g12_2_12_2 : statsWU 247 58 32 = (197100, 27132375, 7454595, 4537472175) := groupStats_247_58_32
private theorem hst_g12_2_12_3 : statsWU 179 43 23 = (80201, 8018835, 2243098, 973025603) := groupStats_179_43_23
private theorem hst_g12_2_12_5 : statsWU 272 76 41 = (357435, 55209765, 17666675, 10217842245) := groupStats_272_76_41
private theorem hst_g12_2_12_14 : statsWU 262 67 34 = (273105, 40233305, 11917255, 7152800235) := groupStats_262_67_34
private def ivs_g12_2_12 : List AQInterval := [⟨2, 217, 2, 1549440, 2821223, 737906982, 463403795, 0⟩, ⟨14, 236, 2, 2821224, 3731136, 16260606762, 15780323519, 0⟩, ⟨3, 161, 1, 3731137, 4682330, 14416635145, 14343760883, 0⟩, ⟨5, 218, 1, 4682331, 6000000, 0, 0, 0⟩]
private def mask_g12_2_12 (i : Nat) : Bool := (i == 2) || ((i == 3) || ((i == 5) || ((i == 14))))
private def pSt_g12_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (197100, 27132375, 7454595, 4537472175)
  | 3 => (80201, 8018835, 2243098, 973025603)
  | 5 => (357435, 55209765, 17666675, 10217842245)
  | 14 => (273105, 40233305, 11917255, 7152800235)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_12 : checkProfileCanon false 12 12 2 ivs_g12_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_12) (mask := mask_g12_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_5.symm | inr hi => subst hi; exact hpT_g12_2_14.symm)
    (by intro i hi; unfold mask_g12_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_12_5.symm | inr hi => subst hi; exact hst_g12_2_12_14.symm)
    (by decide +kernel)

private theorem hst_g12_2_13_1 : statsWU 256 61 34 = (224688, 32104592, 8935936, 5566370912) := groupStats_256_61_34
private theorem hst_g12_2_13_5 : statsWU 271 76 41 = (355914, 54796053, 17589858, 10105312581) := groupStats_271_76_41
private theorem hst_g12_2_13_14 : statsWU 261 67 34 = (271915, 39921525, 11864300, 7071113875) := groupStats_261_67_34
private theorem hst_g12_2_13_19 : statsWU 254 72 36 = (299811, 43316529, 14030178, 7490690219) := groupStats_254_72_36
private def ivs_g12_2_13 : List AQInterval := [⟨1, 225, 2, 1680511, 2901137, 19147488951, 18719193829, 0⟩, ⟨14, 237, 2, 2901138, 3803609, 13142427742, 12725215250, 0⟩, ⟨19, 243, 2, 3803610, 4693211, 0, 0, 0⟩, ⟨5, 222, 1, 4693212, 6000000, 0, 0, 0⟩]
private def mask_g12_2_13 (i : Nat) : Bool := (i == 1) || ((i == 5) || ((i == 14) || ((i == 19))))
private def pSt_g12_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (224688, 32104592, 8935936, 5566370912)
  | 5 => (355914, 54796053, 17589858, 10105312581)
  | 14 => (271915, 39921525, 11864300, 7071113875)
  | 19 => (299811, 43316529, 14030178, 7490690219)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_13 : checkProfileCanon false 13 12 2 ivs_g12_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_13) (mask := mask_g12_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_14.symm | inr hi => subst hi; exact hpT_g12_2_19.symm)
    (by intro i hi; unfold mask_g12_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_13_14.symm | inr hi => subst hi; exact hst_g12_2_13_19.symm)
    (by decide +kernel)

private theorem hst_g12_2_14_1 : statsWU 255 61 34 = (223696, 31850640, 8895760, 5501359200) := groupStats_255_61_34
private theorem hst_g12_2_14_5 : statsWU 270 76 41 = (354393, 54383862, 17513041, 9993608820) := groupStats_270_76_41
private theorem hst_g12_2_14_14 : statsWU 260 67 34 = (270725, 39610935, 11811345, 6990049885) := groupStats_260_67_34
private theorem hst_g12_2_14_19 : statsWU 253 72 36 = (298442, 42968803, 13964688, 7402367815) := groupStats_253_72_36
private def ivs_g12_2_14 : List AQInterval := [⟨1, 226, 2, 1811582, 3012332, 11198385073, 10815500768, 0⟩, ⟨14, 238, 2, 3012333, 3901673, 4492652304, 4119504376, 0⟩, ⟨19, 244, 2, 3901674, 4735172, 0, 0, 0⟩, ⟨5, 225, 1, 4735173, 6000000, 0, 0, 0⟩]
private def mask_g12_2_14 (i : Nat) : Bool := (i == 1) || ((i == 5) || ((i == 14) || ((i == 19))))
private def pSt_g12_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (223696, 31850640, 8895760, 5501359200)
  | 5 => (354393, 54383862, 17513041, 9993608820)
  | 14 => (270725, 39610935, 11811345, 6990049885)
  | 19 => (298442, 42968803, 13964688, 7402367815)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_14 : checkProfileCanon false 14 12 2 ivs_g12_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_14) (mask := mask_g12_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_14.symm | inr hi => subst hi; exact hpT_g12_2_19.symm)
    (by intro i hi; unfold mask_g12_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_14_14.symm | inr hi => subst hi; exact hst_g12_2_14_19.symm)
    (by decide +kernel)

private theorem hst_g12_2_15_1 : statsWU 254 61 34 = (222704, 31597680, 8855584, 5436854400) := groupStats_254_61_34
private theorem hst_g12_2_15_5 : statsWU 269 76 41 = (352872, 53973192, 17436224, 9882727920) := groupStats_269_76_41
private theorem hst_g12_2_15_14 : statsWU 259 67 34 = (269535, 39301535, 11758390, 6909605885) := groupStats_259_67_34
private def ivs_g12_2_15 : List AQInterval := [⟨1, 228, 2, 1942653, 3119559, 7954531836, 7610044340, 0⟩, ⟨14, 240, 2, 3119560, 3980349, 9545133138, 9098116419, 0⟩, ⟨5, 257, 2, 3980350, 4797505, 7873730718, 7300066236, 0⟩, ⟨5, 229, 1, 4797506, 6000000, 190943303574, 190715303446, 0⟩]
private def mask_g12_2_15 (i : Nat) : Bool := (i == 1) || ((i == 5) || ((i == 14)))
private def pSt_g12_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (222704, 31597680, 8855584, 5436854400)
  | 5 => (352872, 53973192, 17436224, 9882727920)
  | 14 => (269535, 39301535, 11758390, 6909605885)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_15 : checkProfileCanon false 15 12 2 ivs_g12_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_15) (mask := mask_g12_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_5.symm | inr hi => subst hi; exact hpT_g12_2_14.symm)
    (by intro i hi; unfold mask_g12_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_15_5.symm | inr hi => subst hi; exact hst_g12_2_15_14.symm)
    (by decide +kernel)

private theorem hst_g12_2_16_1 : statsWU 253 61 34 = (221712, 31345712, 8815408, 5372854528) := groupStats_253_61_34
private theorem hst_g12_2_16_5 : statsWU 268 76 41 = (351351, 53564043, 17359407, 9772666839) := groupStats_268_76_41
private theorem hst_g12_2_16_14 : statsWU 258 67 34 = (268345, 38993325, 11705435, 6829779495) := groupStats_258_67_34
private def ivs_g12_2_16 : List AQInterval := [⟨1, 230, 2, 2073724, 3214986, 5088201101, 4741808031, 0⟩, ⟨14, 241, 2, 3214987, 4058479, 4272547658, 3900418363, 0⟩, ⟨5, 258, 2, 4058480, 4865877, 4466810347, 3863428559, 0⟩, ⟨5, 232, 1, 4865878, 6000000, 219388088215, 219098166161, 0⟩]
private def mask_g12_2_16 (i : Nat) : Bool := (i == 1) || ((i == 5) || ((i == 14)))
private def pSt_g12_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (221712, 31345712, 8815408, 5372854528)
  | 5 => (351351, 53564043, 17359407, 9772666839)
  | 14 => (268345, 38993325, 11705435, 6829779495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_16 : checkProfileCanon false 16 12 2 ivs_g12_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_16) (mask := mask_g12_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_5.symm | inr hi => subst hi; exact hpT_g12_2_14.symm)
    (by intro i hi; unfold mask_g12_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_16_5.symm | inr hi => subst hi; exact hst_g12_2_16_14.symm)
    (by decide +kernel)

private theorem hst_g12_2_17_4 : statsWU 242 62 34 = (217088, 29545216, 8763328, 4852561664) := groupStats_242_62_34
private theorem hst_g12_2_17_5 : statsWU 267 76 41 = (349830, 53156415, 17282590, 9663422535) := groupStats_267_76_41
private theorem hst_g12_2_17_14 : statsWU 257 67 34 = (267155, 38686305, 11652480, 6750568335) := groupStats_257_67_34
private theorem hst_g12_2_17_36 : statsWU 288 88 45 = (496125, 82015200, 28342050, 16123122900) := groupStats_288_88_45
private theorem hst_g12_2_17_54 : statsWU 257 79 41 = (358340, 52899840, 18364720, 9283775140) := groupStats_257_79_41
private def ivs_g12_2_17 : List AQInterval := [⟨4, 223, 2, 2204795, 3301253, 257077694, 0, 0⟩, ⟨14, 242, 2, 3301254, 4114789, 2075389430, 1706116929, 0⟩, ⟨54, 251, 2, 4114790, 4910607, 12085436274, 11589922821, 0⟩, ⟨36, 282, 2, 4910608, 5962038, 2206574237, 1529847448, 0⟩, ⟨5, 222, 1, 5962039, 6000000, 0, 0, 0⟩]
private def mask_g12_2_17 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 14) || ((i == 36) || ((i == 54)))))
private def pSt_g12_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (217088, 29545216, 8763328, 4852561664)
  | 5 => (349830, 53156415, 17282590, 9663422535)
  | 14 => (267155, 38686305, 11652480, 6750568335)
  | 36 => (496125, 82015200, 28342050, 16123122900)
  | 54 => (358340, 52899840, 18364720, 9283775140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_17 : checkProfileCanon false 17 12 2 ivs_g12_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_17) (mask := mask_g12_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_36.symm | inr hi => subst hi; exact hpT_g12_2_54.symm)
    (by intro i hi; unfold mask_g12_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_17_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_17_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_17_36.symm | inr hi => subst hi; exact hst_g12_2_17_54.symm)
    (by decide +kernel)

private theorem hst_g12_2_18_5 : statsWU 266 76 41 = (348309, 52750308, 17205773, 9554991966) := groupStats_266_76_41
private theorem hst_g12_2_18_6 : statsWU 251 65 36 = (246279, 34805188, 10421323, 5930583076) := groupStats_251_65_36
private theorem hst_g12_2_18_14 : statsWU 256 67 34 = (265965, 38380475, 11599525, 6671970025) := groupStats_256_67_34
private theorem hst_g12_2_18_36 : statsWU 287 88 45 = (494100, 81432000, 28223580, 15955161300) := groupStats_287_88_45
private theorem hst_g12_2_18_54 : statsWU 256 79 41 = (356700, 52478360, 18278620, 9175454780) := groupStats_256_79_41
private def ivs_g12_2_18 : List AQInterval := [⟨6, 231, 2, 2335866, 3392676, 18122172298, 17693655148, 0⟩, ⟨14, 243, 2, 3392677, 4167222, 0, 0, 0⟩, ⟨54, 251, 2, 4167223, 4953221, 0, 0, 0⟩, ⟨36, 283, 2, 4953222, 5914366, 22482590874, 21811363650, 0⟩, ⟨5, 224, 1, 5914367, 6000000, 0, 0, 0⟩]
private def mask_g12_2_18 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 14) || ((i == 36) || ((i == 54)))))
private def pSt_g12_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348309, 52750308, 17205773, 9554991966)
  | 6 => (246279, 34805188, 10421323, 5930583076)
  | 14 => (265965, 38380475, 11599525, 6671970025)
  | 36 => (494100, 81432000, 28223580, 15955161300)
  | 54 => (356700, 52478360, 18278620, 9175454780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_18 : checkProfileCanon false 18 12 2 ivs_g12_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_18) (mask := mask_g12_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_36.symm | inr hi => subst hi; exact hpT_g12_2_54.symm)
    (by intro i hi; unfold mask_g12_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_18_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_18_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_18_36.symm | inr hi => subst hi; exact hst_g12_2_18_54.symm)
    (by decide +kernel)

private theorem hst_g12_2_19_6 : statsWU 250 65 36 = (245157, 34523566, 10372890, 5859895954) := groupStats_250_65_36
private theorem hst_g12_2_19_19 : statsWU 248 72 36 = (291597, 41250708, 13637238, 6971112280) := groupStats_248_72_36
private theorem hst_g12_2_19_36 : statsWU 286 88 45 = (492075, 80850825, 28105110, 15788364075) := groupStats_286_88_45
private theorem hst_g12_2_19_54 : statsWU 255 79 41 = (355060, 52058520, 18192520, 9067975740) := groupStats_255_79_41
private def ivs_g12_2_19 : List AQInterval := [⟨6, 233, 2, 2466937, 3506980, 13839622051, 13391031245, 0⟩, ⟨19, 238, 2, 3506981, 4265577, 12204492044, 11698606238, 0⟩, ⟨54, 253, 2, 4265578, 5040240, 6541067433, 5909285121, 0⟩, ⟨36, 284, 2, 5040241, 6000000, 13394270310, 12729395111, 0⟩]
private def mask_g12_2_19 (i : Nat) : Bool := (i == 6) || ((i == 19) || ((i == 36) || ((i == 54))))
private def pSt_g12_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (245157, 34523566, 10372890, 5859895954)
  | 19 => (291597, 41250708, 13637238, 6971112280)
  | 36 => (492075, 80850825, 28105110, 15788364075)
  | 54 => (355060, 52058520, 18192520, 9067975740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_19 : checkProfileCanon false 19 12 2 ivs_g12_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_19) (mask := mask_g12_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_36.symm | inr hi => subst hi; exact hpT_g12_2_54.symm)
    (by intro i hi; unfold mask_g12_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_19_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_19_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_19_36.symm | inr hi => subst hi; exact hst_g12_2_19_54.symm)
    (by decide +kernel)

private theorem hst_g12_2_20_6 : statsWU 249 65 36 = (244035, 34243066, 10324457, 5789770954) := groupStats_249_65_36
private theorem hst_g12_2_20_19 : statsWU 247 72 36 = (290228, 40911196, 13571748, 6886913304) := groupStats_247_72_36
private theorem hst_g12_2_20_36 : statsWU 285 88 45 = (490050, 80271675, 27986640, 15622727175) := groupStats_285_88_45
private theorem hst_g12_2_20_51 : statsWU 280 81 41 = (414141, 66119060, 21800520, 12611537680) := groupStats_280_81_41
private def ivs_g12_2_20 : List AQInterval := [⟨6, 234, 2, 2598008, 3616270, 5101940005, 4709027301, 0⟩, ⟨19, 239, 2, 3616271, 4373631, 1334668365, 923628122, 0⟩, ⟨51, 272, 2, 4373632, 5125261, 37207854037, 36400833620, 0⟩, ⟨36, 284, 2, 5125262, 6000000, 0, 0, 0⟩]
private def mask_g12_2_20 (i : Nat) : Bool := (i == 6) || ((i == 19) || ((i == 36) || ((i == 51))))
private def pSt_g12_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (244035, 34243066, 10324457, 5789770954)
  | 19 => (290228, 40911196, 13571748, 6886913304)
  | 36 => (490050, 80271675, 27986640, 15622727175)
  | 51 => (414141, 66119060, 21800520, 12611537680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_20 : checkProfileCanon false 20 12 2 ivs_g12_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_20) (mask := mask_g12_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_36.symm | inr hi => subst hi; exact hpT_g12_2_51.symm)
    (by intro i hi; unfold mask_g12_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_20_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_20_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_20_36.symm | inr hi => subst hi; exact hst_g12_2_20_51.symm)
    (by decide +kernel)

private theorem hst_g12_2_21_6 : statsWU 248 65 36 = (242913, 33963688, 10276024, 5720205832) := groupStats_248_65_36
private theorem hst_g12_2_21_19 : statsWU 246 72 36 = (288859, 40573053, 13506258, 6803391983) := groupStats_246_72_36
private theorem hst_g12_2_21_36 : statsWU 284 88 45 = (488025, 79694550, 27868170, 15458246550) := groupStats_284_88_45
private theorem hst_g12_2_21_51 : statsWU 279 81 41 = (412419, 65636900, 21707819, 12476532880) := groupStats_279_81_41
private def ivs_g12_2_21 : List AQInterval := [⟨6, 236, 2, 2729079, 3713664, 1594793058, 1247774603, 0⟩, ⟨19, 240, 2, 3713665, 4433389, 0, 0, 0⟩, ⟨51, 272, 2, 4433390, 5187982, 20260298108, 19608719809, 0⟩, ⟨36, 284, 2, 5187983, 6000000, 0, 0, 0⟩]
private def mask_g12_2_21 (i : Nat) : Bool := (i == 6) || ((i == 19) || ((i == 36) || ((i == 51))))
private def pSt_g12_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (242913, 33963688, 10276024, 5720205832)
  | 19 => (288859, 40573053, 13506258, 6803391983)
  | 36 => (488025, 79694550, 27868170, 15458246550)
  | 51 => (412419, 65636900, 21707819, 12476532880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_21 : checkProfileCanon false 21 12 2 ivs_g12_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_21) (mask := mask_g12_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_36.symm | inr hi => subst hi; exact hpT_g12_2_51.symm)
    (by intro i hi; unfold mask_g12_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_21_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_21_36.symm | inr hi => subst hi; exact hst_g12_2_21_51.symm)
    (by decide +kernel)

private theorem hst_g12_2_22_14 : statsWU 252 67 34 = (261205, 37169055, 11387705, 6363657685) := groupStats_252_67_34
private theorem hst_g12_2_22_19 : statsWU 245 72 36 = (287490, 40236279, 13440768, 6720545579) := groupStats_245_72_36
private theorem hst_g12_2_22_36 : statsWU 283 88 45 = (486000, 79119450, 27749700, 15294918150) := groupStats_283_88_45
private theorem hst_g12_2_22_51 : statsWU 278 81 41 = (410697, 65156462, 21615118, 12342490678) := groupStats_278_81_41
private def ivs_g12_2_22 : List AQInterval := [⟨14, 239, 2, 2860150, 3773859, 19182817381, 18691681155, 0⟩, ⟨19, 241, 2, 3773860, 4482142, 0, 0, 0⟩, ⟨51, 273, 2, 4482143, 5241797, 22543783490, 21877783836, 0⟩, ⟨36, 284, 2, 5241798, 6000000, 0, 0, 0⟩]
private def mask_g12_2_22 (i : Nat) : Bool := (i == 14) || ((i == 19) || ((i == 36) || ((i == 51))))
private def pSt_g12_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261205, 37169055, 11387705, 6363657685)
  | 19 => (287490, 40236279, 13440768, 6720545579)
  | 36 => (486000, 79119450, 27749700, 15294918150)
  | 51 => (410697, 65156462, 21615118, 12342490678)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_22 : checkProfileCanon false 22 12 2 ivs_g12_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_22) (mask := mask_g12_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_36.symm | inr hi => subst hi; exact hpT_g12_2_51.symm)
    (by intro i hi; unfold mask_g12_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_22_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_22_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_22_36.symm | inr hi => subst hi; exact hst_g12_2_22_51.symm)
    (by decide +kernel)

private theorem hst_g12_2_23_5 : statsWU 261 76 41 = (340704, 50742588, 16821688, 9024938676) := groupStats_261_76_41
private theorem hst_g12_2_23_14 : statsWU 251 67 34 = (260015, 36869175, 11334750, 6288087925) := groupStats_251_67_34
private theorem hst_g12_2_23_36 : statsWU 282 88 45 = (483975, 78546375, 27631230, 15132737925) := groupStats_282_88_45
private theorem hst_g12_2_23_51 : statsWU 277 81 41 = (408975, 64677746, 21522417, 12209407630) := groupStats_277_81_41
private def ivs_g12_2_23 : List AQInterval := [⟨14, 241, 2, 2991221, 3902874, 13793887911, 13368967892, 0⟩, ⟨5, 255, 2, 3902875, 4602531, 11907727298, 11420907510, 0⟩, ⟨51, 275, 2, 4602532, 5367149, 21580862605, 20724275732, 0⟩, ⟨36, 284, 2, 5367150, 6000000, 0, 0, 0⟩]
private def mask_g12_2_23 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 36) || ((i == 51))))
private def pSt_g12_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340704, 50742588, 16821688, 9024938676)
  | 14 => (260015, 36869175, 11334750, 6288087925)
  | 36 => (483975, 78546375, 27631230, 15132737925)
  | 51 => (408975, 64677746, 21522417, 12209407630)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_23 : checkProfileCanon false 23 12 2 ivs_g12_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_23) (mask := mask_g12_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_36.symm | inr hi => subst hi; exact hpT_g12_2_51.symm)
    (by intro i hi; unfold mask_g12_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_23_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_23_36.symm | inr hi => subst hi; exact hst_g12_2_23_51.symm)
    (by decide +kernel)

private theorem hst_g12_2_24_5 : statsWU 260 76 41 = (339183, 50345607, 16744871, 8921326635) := groupStats_260_76_41
private theorem hst_g12_2_24_14 : statsWU 250 67 34 = (258825, 36570485, 11281795, 6213116735) := groupStats_250_67_34
private theorem hst_g12_2_24_36 : statsWU 281 88 45 = (481950, 77975325, 27512760, 14971701825) := groupStats_281_88_45
private theorem hst_g12_2_24_51 : statsWU 276 81 41 = (407253, 64200752, 21429716, 12077280292) := groupStats_276_81_41
private def ivs_g12_2_24 : List AQInterval := [⟨14, 243, 2, 3122292, 4021295, 8813726698, 8429253878, 0⟩, ⟨5, 256, 2, 4021296, 4707207, 0, 0, 0⟩, ⟨51, 276, 2, 4707208, 5481454, 7744899446, 7065541968, 0⟩, ⟨36, 284, 2, 5481455, 6000000, 0, 0, 0⟩]
private def mask_g12_2_24 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 36) || ((i == 51))))
private def pSt_g12_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (339183, 50345607, 16744871, 8921326635)
  | 14 => (258825, 36570485, 11281795, 6213116735)
  | 36 => (481950, 77975325, 27512760, 14971701825)
  | 51 => (407253, 64200752, 21429716, 12077280292)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_24 : checkProfileCanon false 24 12 2 ivs_g12_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_24) (mask := mask_g12_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_36.symm | inr hi => subst hi; exact hpT_g12_2_51.symm)
    (by intro i hi; unfold mask_g12_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_24_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_24_36.symm | inr hi => subst hi; exact hst_g12_2_24_51.symm)
    (by decide +kernel)

private theorem hst_g12_2_25_5 : statsWU 259 76 41 = (337662, 49950147, 16668054, 8818507035) := groupStats_259_76_41
private theorem hst_g12_2_25_14 : statsWU 249 67 34 = (257635, 36272985, 11228840, 6138741735) := groupStats_249_67_34
private theorem hst_g12_2_25_36 : statsWU 280 88 45 = (479925, 77406300, 27394290, 14811805800) := groupStats_280_88_45
private def ivs_g12_2_25 : List AQInterval := [⟨14, 244, 2, 3253363, 4120000, 70738033, 0, 0⟩, ⟨5, 258, 2, 4120001, 4784983, 6799123690, 6151518351, 0⟩, ⟨36, 280, 2, 4784984, 5563525, 48628081345, 47458667356, 0⟩, ⟨36, 284, 2, 5563526, 6000000, 0, 0, 0⟩]
private def mask_g12_2_25 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 36)))
private def pSt_g12_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (337662, 49950147, 16668054, 8818507035)
  | 14 => (257635, 36272985, 11228840, 6138741735)
  | 36 => (479925, 77406300, 27394290, 14811805800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_25 : checkProfileCanon false 25 12 2 ivs_g12_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_25) (mask := mask_g12_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_14.symm | inr hi => subst hi; exact hpT_g12_2_36.symm)
    (by intro i hi; unfold mask_g12_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_25_14.symm | inr hi => subst hi; exact hst_g12_2_25_36.symm)
    (by decide +kernel)

private theorem hst_g12_2_26_5 : statsWU 258 76 41 = (336141, 49556208, 16591237, 8716476834) := groupStats_258_76_41
private theorem hst_g12_2_26_36 : statsWU 279 88 45 = (477900, 76839300, 27275820, 14653045800) := groupStats_279_88_45
private theorem hst_g12_2_26_51 : statsWU 274 81 41 = (403809, 63251930, 21244314, 11815878970) := groupStats_274_81_41
private def ivs_g12_2_26 : List AQInterval := [⟨5, 248, 2, 3384434, 3790044, 62377084616, 55538946316, 0⟩, ⟨5, 253, 2, 3790045, 4412616, 18648195063, 18076799762, 0⟩, ⟨51, 272, 2, 4412617, 5075738, 38572060159, 37725936407, 0⟩, ⟨36, 284, 2, 5075739, 5960938, 14205510115, 13539493238, 0⟩, ⟨36, 284, 2, 5960939, 6000000, 0, 0, 0⟩]
private def mask_g12_2_26 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (336141, 49556208, 16591237, 8716476834)
  | 36 => (477900, 76839300, 27275820, 14653045800)
  | 51 => (403809, 63251930, 21244314, 11815878970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_26 : checkProfileCanon false 26 12 2 ivs_g12_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_26) (mask := mask_g12_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_36.symm | inr hi => subst hi; exact hpT_g12_2_51.symm)
    (by intro i hi; unfold mask_g12_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_26_36.symm | inr hi => subst hi; exact hst_g12_2_26_51.symm)
    (by decide +kernel)

private theorem hst_g12_2_27_5 : statsWU 257 76 41 = (334620, 49163790, 16514420, 8615232990) := groupStats_257_76_41
private theorem hst_g12_2_27_36 : statsWU 278 88 45 = (475875, 76274325, 27157350, 14495417775) := groupStats_278_88_45
private def ivs_g12_2_27 : List AQInterval := [⟨5, 251, 2, 3515505, 4132288, 43378900020, 42551705813, 0⟩, ⟨5, 258, 2, 4132289, 4781774, 4548101624, 3888296764, 0⟩, ⟨36, 279, 2, 4781775, 5517506, 37135685676, 36290719573, 0⟩, ⟨36, 285, 2, 5517507, 6000000, 0, 0, 0⟩]
private def mask_g12_2_27 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g12_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334620, 49163790, 16514420, 8615232990)
  | 36 => (475875, 76274325, 27157350, 14495417775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_27 : checkProfileCanon false 27 12 2 ivs_g12_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_27) (mask := mask_g12_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_5.symm | inr hi => subst hi; exact hpT_g12_2_36.symm)
    (by intro i hi; unfold mask_g12_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_27_5.symm | inr hi => subst hi; exact hst_g12_2_27_36.symm)
    (by decide +kernel)

private theorem hst_g12_2_28_5 : statsWU 256 76 41 = (333099, 48772893, 16437603, 8514772461) := groupStats_256_76_41
private theorem hst_g12_2_28_36 : statsWU 277 88 45 = (473850, 75711375, 27038880, 14338917675) := groupStats_277_88_45
private theorem hst_g12_2_28_51 : statsWU 272 81 41 = (400365, 62309996, 21058912, 11558259160) := groupStats_272_81_41
private def ivs_g12_2_28 : List AQInterval := [⟨5, 254, 2, 3646576, 4359487, 35230255460, 34551444514, 0⟩, ⟨51, 270, 2, 4359488, 4953803, 29769772272, 28979980362, 0⟩, ⟨36, 282, 2, 4953804, 5766784, 26778547583, 26021272790, 0⟩, ⟨36, 285, 2, 5766785, 6000000, 0, 0, 0⟩]
private def mask_g12_2_28 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333099, 48772893, 16437603, 8514772461)
  | 36 => (473850, 75711375, 27038880, 14338917675)
  | 51 => (400365, 62309996, 21058912, 11558259160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_28 : checkProfileCanon false 28 12 2 ivs_g12_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_28) (mask := mask_g12_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_36.symm | inr hi => subst hi; exact hpT_g12_2_51.symm)
    (by intro i hi; unfold mask_g12_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_28_36.symm | inr hi => subst hi; exact hst_g12_2_28_51.symm)
    (by decide +kernel)

private theorem hst_g12_2_29_5 : statsWU 255 76 41 = (331578, 48383517, 16360786, 8415092205) := groupStats_255_76_41
private theorem hst_g12_2_29_36 : statsWU 276 88 45 = (471825, 75150450, 26920410, 14183541450) := groupStats_276_88_45
private theorem hst_g12_2_29_51 : statsWU 271 81 41 = (398643, 61841612, 20966211, 11430858712) := groupStats_271_81_41
private def ivs_g12_2_29 : List AQInterval := [⟨5, 256, 2, 3777647, 4536509, 24168841530, 23598979943, 0⟩, ⟨51, 273, 2, 4536510, 5196930, 21128801126, 20444284451, 0⟩, ⟨36, 285, 2, 5196931, 6000000, 0, 0, 0⟩]
private def mask_g12_2_29 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331578, 48383517, 16360786, 8415092205)
  | 36 => (471825, 75150450, 26920410, 14183541450)
  | 51 => (398643, 61841612, 20966211, 11430858712)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_29 : checkProfileCanon false 29 12 2 ivs_g12_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_29) (mask := mask_g12_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_36.symm | inr hi => subst hi; exact hpT_g12_2_51.symm)
    (by intro i hi; unfold mask_g12_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_29_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_29_36.symm | inr hi => subst hi; exact hst_g12_2_29_51.symm)
    (by decide +kernel)

private theorem hst_g12_2_30_5 : statsWU 254 76 41 = (330057, 47995662, 16283969, 8316189180) := groupStats_254_76_41
private theorem hst_g12_2_30_36 : statsWU 275 88 45 = (469800, 74591550, 26801940, 14029285050) := groupStats_275_88_45
private theorem hst_g12_2_30_51 : statsWU 270 81 41 = (396921, 61374950, 20873510, 11304393310) := groupStats_270_81_41
private def ivs_g12_2_30 : List AQInterval := [⟨5, 258, 2, 3908718, 4689240, 15157016131, 14599889663, 0⟩, ⟨51, 275, 2, 4689241, 5370873, 8967775671, 8295681955, 0⟩, ⟨36, 285, 2, 5370874, 6000000, 0, 0, 0⟩]
private def mask_g12_2_30 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (330057, 47995662, 16283969, 8316189180)
  | 36 => (469800, 74591550, 26801940, 14029285050)
  | 51 => (396921, 61374950, 20873510, 11304393310)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_30 : checkProfileCanon false 30 12 2 ivs_g12_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_30) (mask := mask_g12_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_2_36.symm | inr hi => subst hi; exact hpT_g12_2_51.symm)
    (by intro i hi; unfold mask_g12_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_30_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_2_30_36.symm | inr hi => subst hi; exact hst_g12_2_30_51.symm)
    (by decide +kernel)

private theorem hst_g12_2_31_5 : statsWU 253 76 41 = (328536, 47609328, 16207152, 8218060344) := groupStats_253_76_41
private theorem hst_g12_2_31_36 : statsWU 274 88 45 = (467775, 74034675, 26683470, 13876144425) := groupStats_274_88_45
private def ivs_g12_2_31 : List AQInterval := [⟨5, 259, 2, 4039789, 4811798, 2089563844, 1605336423, 0⟩, ⟨36, 279, 2, 4811799, 5489263, 36834584875, 35974794155, 0⟩, ⟨36, 285, 2, 5489264, 6000000, 0, 0, 0⟩]
private def mask_g12_2_31 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g12_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328536, 47609328, 16207152, 8218060344)
  | 36 => (467775, 74034675, 26683470, 13876144425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_31 : checkProfileCanon false 31 12 2 ivs_g12_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_31) (mask := mask_g12_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_5.symm | inr hi => subst hi; exact hpT_g12_2_36.symm)
    (by intro i hi; unfold mask_g12_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_31_5.symm | inr hi => subst hi; exact hst_g12_2_31_36.symm)
    (by decide +kernel)

private theorem hst_g12_2_32_5 : statsWU 252 76 41 = (327015, 47224515, 16130335, 8120702655) := groupStats_252_76_41
private theorem hst_g12_2_32_36 : statsWU 273 88 45 = (465750, 73479825, 26565000, 13724115525) := groupStats_273_88_45
private def ivs_g12_2_32 : List AQInterval := [⟨5, 262, 2, 4170860, 4914803, 2702814759, 2221480636, 0⟩, ⟨36, 281, 2, 4914804, 5641764, 34142941174, 33199145860, 0⟩, ⟨36, 285, 2, 5641765, 6000000, 0, 0, 0⟩]
private def mask_g12_2_32 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g12_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (327015, 47224515, 16130335, 8120702655)
  | 36 => (465750, 73479825, 26565000, 13724115525)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_32 : checkProfileCanon false 32 12 2 ivs_g12_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_32) (mask := mask_g12_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_5.symm | inr hi => subst hi; exact hpT_g12_2_36.symm)
    (by intro i hi; unfold mask_g12_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_32_5.symm | inr hi => subst hi; exact hst_g12_2_32_36.symm)
    (by decide +kernel)

private theorem hst_g12_2_33_5 : statsWU 251 76 41 = (325494, 46841223, 16053518, 8024113071) := groupStats_251_76_41
private theorem hst_g12_2_33_36 : statsWU 272 88 45 = (463725, 72927000, 26446530, 13573194300) := groupStats_272_88_45
private def ivs_g12_2_33 : List AQInterval := [⟨5, 264, 2, 4301931, 4942301, 0, 0, 0⟩, ⟨36, 281, 2, 4942302, 5665154, 25636369965, 24884867620, 0⟩, ⟨36, 285, 2, 5665155, 6000000, 0, 0, 0⟩]
private def mask_g12_2_33 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g12_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (325494, 46841223, 16053518, 8024113071)
  | 36 => (463725, 72927000, 26446530, 13573194300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_33 : checkProfileCanon false 33 12 2 ivs_g12_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_33) (mask := mask_g12_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_5.symm | inr hi => subst hi; exact hpT_g12_2_36.symm)
    (by intro i hi; unfold mask_g12_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_33_5.symm | inr hi => subst hi; exact hst_g12_2_33_36.symm)
    (by decide +kernel)

private theorem hst_g12_2_34_36 : statsWU 271 88 45 = (461700, 72376200, 26328060, 13423376700) := groupStats_271_88_45
private theorem hst_g12_2_34_51 : statsWU 266 81 41 = (390033, 59525522, 20502706, 10807813282) := groupStats_266_81_41
private def ivs_g12_2_34 : List AQInterval := [⟨51, 274, 2, 4433002, 5111890, 41113671439, 40240940334, 0⟩, ⟨36, 284, 2, 5111891, 5890521, 19478705054, 18654731934, 0⟩, ⟨36, 285, 2, 5890522, 6000000, 0, 0, 0⟩]
private def mask_g12_2_34 (i : Nat) : Bool := (i == 36) || ((i == 51))
private def pSt_g12_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (461700, 72376200, 26328060, 13423376700)
  | 51 => (390033, 59525522, 20502706, 10807813282)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_34 : checkProfileCanon false 34 12 2 ivs_g12_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_34) (mask := mask_g12_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_36.symm | inr hi => subst hi; exact hpT_g12_2_51.symm)
    (by intro i hi; unfold mask_g12_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_34_36.symm | inr hi => subst hi; exact hst_g12_2_34_51.symm)
    (by decide +kernel)

private theorem hst_g12_2_35_36 : statsWU 270 88 45 = (459675, 71827425, 26209590, 13274658675) := groupStats_270_88_45
private theorem hst_g12_2_35_51 : statsWU 265 81 41 = (388311, 59067470, 20410005, 10685971450) := groupStats_265_81_41
private def ivs_g12_2_35 : List AQInterval := [⟨51, 276, 2, 4564073, 5291856, 28356812971, 27541163530, 0⟩, ⟨36, 285, 2, 5291857, 6000000, 0, 0, 0⟩]
private def mask_g12_2_35 (i : Nat) : Bool := (i == 36) || ((i == 51))
private def pSt_g12_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (459675, 71827425, 26209590, 13274658675)
  | 51 => (388311, 59067470, 20410005, 10685971450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_35 : checkProfileCanon false 35 12 2 ivs_g12_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_35) (mask := mask_g12_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_2_36.symm | inr hi => subst hi; exact hpT_g12_2_51.symm)
    (by intro i hi; unfold mask_g12_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_2_35_36.symm | inr hi => subst hi; exact hst_g12_2_35_51.symm)
    (by decide +kernel)

private theorem hst_g12_2_36_36 : statsWU 269 88 45 = (457650, 71280675, 26091120, 13127036175) := groupStats_269_88_45
private def ivs_g12_2_36 : List AQInterval := [⟨36, 279, 2, 4695144, 5262187, 76673394742, 74907360939, 0⟩, ⟨36, 285, 2, 5262188, 6000000, 0, 0, 0⟩]
private def mask_g12_2_36 (i : Nat) : Bool := (i == 36)
private def pSt_g12_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (457650, 71280675, 26091120, 13127036175)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_36 : checkProfileCanon false 36 12 2 ivs_g12_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_36) (mask := mask_g12_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_2_36.symm)
    (by intro i hi; unfold mask_g12_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_2_36_36.symm)
    (by decide +kernel)

private theorem hst_g12_2_37_36 : statsWU 268 88 45 = (455625, 70735950, 25972650, 12980505150) := groupStats_268_88_45
private def ivs_g12_2_37 : List AQInterval := [⟨36, 282, 2, 4826215, 5560908, 57018728163, 55729588317, 0⟩, ⟨36, 285, 2, 5560909, 6000000, 0, 0, 0⟩]
private def mask_g12_2_37 (i : Nat) : Bool := (i == 36)
private def pSt_g12_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (455625, 70735950, 25972650, 12980505150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_37 : checkProfileCanon false 37 12 2 ivs_g12_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_37) (mask := mask_g12_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_2_36.symm)
    (by intro i hi; unfold mask_g12_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_2_37_36.symm)
    (by decide +kernel)

private theorem hst_g12_2_38_36 : statsWU 267 88 45 = (453600, 70193250, 25854180, 12835061550) := groupStats_267_88_45
private def ivs_g12_2_38 : List AQInterval := [⟨36, 285, 2, 4957286, 5793114, 45690844740, 44688084180, 0⟩, ⟨36, 286, 2, 5793115, 6000000, 0, 0, 0⟩]
private def mask_g12_2_38 (i : Nat) : Bool := (i == 36)
private def pSt_g12_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (453600, 70193250, 25854180, 12835061550)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_38 : checkProfileCanon false 38 12 2 ivs_g12_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_38) (mask := mask_g12_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_2_36.symm)
    (by intro i hi; unfold mask_g12_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_2_38_36.symm)
    (by decide +kernel)

private theorem hst_g12_2_39_36 : statsWU 266 88 45 = (451575, 69652575, 25735710, 12690701325) := groupStats_266_88_45
private def ivs_g12_2_39 : List AQInterval := [⟨36, 287, 2, 5088357, 5989144, 28613001537, 27672333610, 0⟩, ⟨36, 286, 2, 5989145, 6000000, 0, 0, 0⟩]
private def mask_g12_2_39 (i : Nat) : Bool := (i == 36)
private def pSt_g12_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (451575, 69652575, 25735710, 12690701325)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_39 : checkProfileCanon false 39 12 2 ivs_g12_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_39) (mask := mask_g12_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_2_36.symm)
    (by intro i hi; unfold mask_g12_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_2_39_36.symm)
    (by decide +kernel)

private theorem hst_g12_2_40_36 : statsWU 265 88 45 = (449550, 69113925, 25617240, 12547420425) := groupStats_265_88_45
private def ivs_g12_2_40 : List AQInterval := [⟨36, 286, 2, 5219428, 6000000, 0, 0, 0⟩]
private def mask_g12_2_40 (i : Nat) : Bool := (i == 36)
private def pSt_g12_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (449550, 69113925, 25617240, 12547420425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_40 : checkProfileCanon false 40 12 2 ivs_g12_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_40) (mask := mask_g12_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_2_36.symm)
    (by intro i hi; unfold mask_g12_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_2_40_36.symm)
    (by decide +kernel)

private theorem hst_g12_2_41_36 : statsWU 264 88 45 = (447525, 68577300, 25498770, 12405214800) := groupStats_264_88_45
private def ivs_g12_2_41 : List AQInterval := [⟨36, 286, 2, 5350499, 6000000, 0, 0, 0⟩]
private def mask_g12_2_41 (i : Nat) : Bool := (i == 36)
private def pSt_g12_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (447525, 68577300, 25498770, 12405214800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_2_41 : checkProfileCanon false 41 12 2 ivs_g12_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_2) (ySt := yStLit) (pSt := pSt_g12_2_41) (mask := mask_g12_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_2_36.symm)
    (by intro i hi; unfold mask_g12_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_2_41_36.symm)
    (by decide +kernel)

theorem groupLo_12_2_ok (d : Nat) (hd1 : 10 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 12 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
  | 9 => omega
  | 10 => exact ⟨ivs_g12_2_10, hpr_g12_2_10⟩
  | 11 => exact ⟨ivs_g12_2_11, hpr_g12_2_11⟩
  | 12 => exact ⟨ivs_g12_2_12, hpr_g12_2_12⟩
  | 13 => exact ⟨ivs_g12_2_13, hpr_g12_2_13⟩
  | 14 => exact ⟨ivs_g12_2_14, hpr_g12_2_14⟩
  | 15 => exact ⟨ivs_g12_2_15, hpr_g12_2_15⟩
  | 16 => exact ⟨ivs_g12_2_16, hpr_g12_2_16⟩
  | 17 => exact ⟨ivs_g12_2_17, hpr_g12_2_17⟩
  | 18 => exact ⟨ivs_g12_2_18, hpr_g12_2_18⟩
  | 19 => exact ⟨ivs_g12_2_19, hpr_g12_2_19⟩
  | 20 => exact ⟨ivs_g12_2_20, hpr_g12_2_20⟩
  | 21 => exact ⟨ivs_g12_2_21, hpr_g12_2_21⟩
  | 22 => exact ⟨ivs_g12_2_22, hpr_g12_2_22⟩
  | 23 => exact ⟨ivs_g12_2_23, hpr_g12_2_23⟩
  | 24 => exact ⟨ivs_g12_2_24, hpr_g12_2_24⟩
  | 25 => exact ⟨ivs_g12_2_25, hpr_g12_2_25⟩
  | 26 => exact ⟨ivs_g12_2_26, hpr_g12_2_26⟩
  | 27 => exact ⟨ivs_g12_2_27, hpr_g12_2_27⟩
  | 28 => exact ⟨ivs_g12_2_28, hpr_g12_2_28⟩
  | 29 => exact ⟨ivs_g12_2_29, hpr_g12_2_29⟩
  | 30 => exact ⟨ivs_g12_2_30, hpr_g12_2_30⟩
  | 31 => exact ⟨ivs_g12_2_31, hpr_g12_2_31⟩
  | 32 => exact ⟨ivs_g12_2_32, hpr_g12_2_32⟩
  | 33 => exact ⟨ivs_g12_2_33, hpr_g12_2_33⟩
  | 34 => exact ⟨ivs_g12_2_34, hpr_g12_2_34⟩
  | 35 => exact ⟨ivs_g12_2_35, hpr_g12_2_35⟩
  | 36 => exact ⟨ivs_g12_2_36, hpr_g12_2_36⟩
  | 37 => exact ⟨ivs_g12_2_37, hpr_g12_2_37⟩
  | 38 => exact ⟨ivs_g12_2_38, hpr_g12_2_38⟩
  | 39 => exact ⟨ivs_g12_2_39, hpr_g12_2_39⟩
  | 40 => exact ⟨ivs_g12_2_40, hpr_g12_2_40⟩
  | 41 => exact ⟨ivs_g12_2_41, hpr_g12_2_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
