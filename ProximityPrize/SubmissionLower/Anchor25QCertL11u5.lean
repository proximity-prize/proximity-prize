import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup45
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

private abbrev pB_g11_5_2 := baseRank_59_29
private abbrev pT_g11_5_2 := tailRank_59_29
private theorem hpT_g11_5_2 : buildWUTables 59 29 = (pB_g11_5_2, pT_g11_5_2) := rank_eq_59_29
private abbrev pB_g11_5_4 := baseRank_63_31
private abbrev pT_g11_5_4 := tailRank_63_31
private theorem hpT_g11_5_4 : buildWUTables 63 31 = (pB_g11_5_4, pT_g11_5_4) := rank_eq_63_31
private abbrev pB_g11_5_5 := baseRank_77_38
private abbrev pT_g11_5_5 := tailRank_77_38
private theorem hpT_g11_5_5 : buildWUTables 77 38 = (pB_g11_5_5, pT_g11_5_5) := rank_eq_77_38
private abbrev pB_g11_5_6 := baseRank_66_33
private abbrev pT_g11_5_6 := tailRank_66_33
private theorem hpT_g11_5_6 : buildWUTables 66 33 = (pB_g11_5_6, pT_g11_5_6) := rank_eq_66_33
private abbrev pB_g11_5_14 := baseRank_68_31
private abbrev pT_g11_5_14 := tailRank_68_31
private theorem hpT_g11_5_14 : buildWUTables 68 31 = (pB_g11_5_14, pT_g11_5_14) := rank_eq_68_31
private abbrev pB_g11_5_15 := baseRank_54_24
private abbrev pT_g11_5_15 := tailRank_54_24
private theorem hpT_g11_5_15 : buildWUTables 54 24 = (pB_g11_5_15, pT_g11_5_15) := rank_eq_54_24
private abbrev pB_g11_5_17 := baseRank_58_26
private abbrev pT_g11_5_17 := tailRank_58_26
private theorem hpT_g11_5_17 : buildWUTables 58 26 = (pB_g11_5_17, pT_g11_5_17) := rank_eq_58_26
private abbrev pB_g11_5_19 := baseRank_73_33
private abbrev pT_g11_5_19 := tailRank_73_33
private theorem hpT_g11_5_19 : buildWUTables 73 33 = (pB_g11_5_19, pT_g11_5_19) := rank_eq_73_33
private abbrev pB_g11_5_36 := baseRank_89_42
private abbrev pT_g11_5_36 := tailRank_89_42
private theorem hpT_g11_5_36 : buildWUTables 89 42 = (pB_g11_5_36, pT_g11_5_36) := rank_eq_89_42
private abbrev pB_g11_5_40 := baseRank_63_29
private abbrev pT_g11_5_40 := tailRank_63_29
private theorem hpT_g11_5_40 : buildWUTables 63 29 = (pB_g11_5_40, pT_g11_5_40) := rank_eq_63_29
private abbrev pB_g11_5_51 := baseRank_82_38
private abbrev pT_g11_5_51 := tailRank_82_38
private theorem hpT_g11_5_51 : buildWUTables 82 38 = (pB_g11_5_51, pT_g11_5_51) := rank_eq_82_38
private abbrev pB_g11_5_54 := baseRank_80_38
private abbrev pT_g11_5_54 := tailRank_80_38
private theorem hpT_g11_5_54 : buildWUTables 80 38 = (pB_g11_5_54, pT_g11_5_54) := rank_eq_80_38
private def pTbl_g11_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (pB_g11_5_2, pT_g11_5_2)
  | 4 => (pB_g11_5_4, pT_g11_5_4)
  | 5 => (pB_g11_5_5, pT_g11_5_5)
  | 6 => (pB_g11_5_6, pT_g11_5_6)
  | 14 => (pB_g11_5_14, pT_g11_5_14)
  | 15 => (pB_g11_5_15, pT_g11_5_15)
  | 17 => (pB_g11_5_17, pT_g11_5_17)
  | 19 => (pB_g11_5_19, pT_g11_5_19)
  | 36 => (pB_g11_5_36, pT_g11_5_36)
  | 40 => (pB_g11_5_40, pT_g11_5_40)
  | 51 => (pB_g11_5_51, pT_g11_5_51)
  | 54 => (pB_g11_5_54, pT_g11_5_54)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g11_5_6_5 : statsWU 278 77 38 = (375180, 59169500, 18791240, 11188592480) := groupStats_278_77_38
private theorem hst_g11_5_6_36 : statsWU 299 89 42 = (527352, 90215720, 30443742, 18393209408) := groupStats_299_89_42
private theorem hst_g11_5_6_51 : statsWU 294 82 38 = (445770, 74407320, 23718370, 14882213970) := groupStats_294_82_38
private def ivs_g11_5_6 : List AQInterval := [⟨5, 233, 3, 765615, 1664305, 63253213852, 62004510461, 0⟩, ⟨51, 253, 3, 1664306, 2299771, 29737354609, 28722683851, 0⟩, ⟨36, 266, 3, 2299772, 2826774, 25764034897, 24483283429, 0⟩, ⟨51, 254, 2, 2826775, 3890840, 172969698037, 172352838491, 0⟩, ⟨5, 258, 2, 3890841, 6000000, 0, 0, 0⟩]
private def mask_g11_5_6 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_5_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (375180, 59169500, 18791240, 11188592480)
  | 36 => (527352, 90215720, 30443742, 18393209408)
  | 51 => (445770, 74407320, 23718370, 14882213970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_6 : checkProfileCanon false 6 11 5 ivs_g11_5_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_6) (mask := mask_g11_5_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_36.symm | inr hi => subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_6_36.symm | inr hi => subst hi; exact hst_g11_5_6_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_7_5 : statsWU 277 77 38 = (373620, 58735820, 18711420, 11068029440) := groupStats_277_77_38
private theorem hst_g11_5_7_36 : statsWU 298 89 42 = (525288, 89598584, 30321794, 18208685744) := groupStats_298_89_42
private theorem hst_g11_5_7_51 : statsWU 293 82 38 = (444015, 73891350, 23622950, 14730518790) := groupStats_293_82_38
private def ivs_g11_5_7 : List AQInterval := [⟨5, 236, 3, 896686, 1835135, 49035395580, 47971086340, 0⟩, ⟨51, 256, 3, 1835136, 2474072, 10588594587, 9582371928, 0⟩, ⟨36, 269, 3, 2474073, 3010612, 0, 0, 0⟩, ⟨51, 256, 2, 3010613, 4071695, 155111797641, 154498147959, 0⟩, ⟨5, 260, 2, 4071696, 6000000, 0, 0, 0⟩]
private def mask_g11_5_7 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_5_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (373620, 58735820, 18711420, 11068029440)
  | 36 => (525288, 89598584, 30321794, 18208685744)
  | 51 => (444015, 73891350, 23622950, 14730518790)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_7 : checkProfileCanon false 7 11 5 ivs_g11_5_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_7) (mask := mask_g11_5_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_36.symm | inr hi => subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_7_36.symm | inr hi => subst hi; exact hst_g11_5_7_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_8_5 : statsWU 276 77 38 = (372060, 58303700, 18631600, 10948332200) := groupStats_276_77_38
private theorem hst_g11_5_8_36 : statsWU 297 89 42 = (523224, 88983512, 30199846, 18025394288) := groupStats_297_89_42
private theorem hst_g11_5_8_51 : statsWU 292 82 38 = (442260, 73377135, 23527530, 14579853795) := groupStats_292_82_38
private def ivs_g11_5_8 : List AQInterval := [⟨5, 239, 3, 1027757, 1987125, 37067993609, 36146397417, 0⟩, ⟨51, 259, 3, 1987126, 2620633, 2387823587, 1535315407, 0⟩, ⟨36, 272, 3, 2620634, 3146139, 0, 0, 0⟩, ⟨51, 257, 2, 3146140, 4086543, 150751743387, 150143301073, 0⟩, ⟨5, 261, 2, 4086544, 6000000, 0, 0, 0⟩]
private def mask_g11_5_8 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (372060, 58303700, 18631600, 10948332200)
  | 36 => (523224, 88983512, 30199846, 18025394288)
  | 51 => (442260, 73377135, 23527530, 14579853795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_8 : checkProfileCanon false 8 11 5 ivs_g11_5_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_8) (mask := mask_g11_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_36.symm | inr hi => subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_8_36.symm | inr hi => subst hi; exact hst_g11_5_8_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_9_5 : statsWU 275 77 38 = (370500, 57873140, 18551780, 10829497640) := groupStats_275_77_38
private theorem hst_g11_5_9_36 : statsWU 296 89 42 = (521160, 88370504, 30077898, 17843330912) := groupStats_296_89_42
private theorem hst_g11_5_9_51 : statsWU 291 82 38 = (440505, 72864675, 23432110, 14430215475) := groupStats_291_82_38
private def ivs_g11_5_9 : List AQInterval := [⟨5, 242, 3, 1158828, 2123807, 26589166782, 25781856022, 0⟩, ⟨51, 261, 3, 2123808, 2699402, 0, 0, 0⟩, ⟨36, 274, 3, 2699403, 3223122, 2043320234, 1024786645, 0⟩, ⟨5, 246, 2, 3223123, 3990562, 93080393108, 92415860385, 0⟩, ⟨5, 263, 2, 3990563, 6000000, 0, 0, 0⟩]
private def mask_g11_5_9 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (370500, 57873140, 18551780, 10829497640)
  | 36 => (521160, 88370504, 30077898, 17843330912)
  | 51 => (440505, 72864675, 23432110, 14430215475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_9 : checkProfileCanon false 9 11 5 ivs_g11_5_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_9) (mask := mask_g11_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_36.symm | inr hi => subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_9_36.symm | inr hi => subst hi; exact hst_g11_5_9_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_10_5 : statsWU 274 77 38 = (368940, 57444140, 18471960, 10711522640) := groupStats_274_77_38
private theorem hst_g11_5_10_36 : statsWU 295 89 42 = (519096, 87759560, 29955950, 17662491488) := groupStats_295_89_42
private theorem hst_g11_5_10_51 : statsWU 290 82 38 = (438750, 72353970, 23336690, 14281600320) := groupStats_290_82_38
private def ivs_g11_5_10 : List AQInterval := [⟨5, 244, 3, 1289899, 2251273, 11224280371, 10509005669, 0⟩, ⟨51, 264, 3, 2251274, 2788421, 4177889625, 3324576246, 0⟩, ⟨36, 275, 3, 2788422, 3259579, 0, 0, 0⟩, ⟨5, 244, 2, 3259580, 3668682, 98876125578, 97988233621, 0⟩, ⟨5, 225, 1, 3668683, 6000000, 285417364530, 285110097861, 0⟩]
private def mask_g11_5_10 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (368940, 57444140, 18471960, 10711522640)
  | 36 => (519096, 87759560, 29955950, 17662491488)
  | 51 => (438750, 72353970, 23336690, 14281600320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_10 : checkProfileCanon false 10 11 5 ivs_g11_5_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_10) (mask := mask_g11_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_36.symm | inr hi => subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_10_36.symm | inr hi => subst hi; exact hst_g11_5_10_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_11_5 : statsWU 273 77 38 = (367380, 57016700, 18392140, 10594404080) := groupStats_273_77_38
private theorem hst_g11_5_11_36 : statsWU 294 89 42 = (517032, 87150680, 29834002, 17482871888) := groupStats_294_89_42
private theorem hst_g11_5_11_51 : statsWU 289 82 38 = (436995, 71845020, 23241270, 14134004820) := groupStats_289_82_38
private def ivs_g11_5_11 : List AQInterval := [⟨5, 246, 3, 1420970, 2345565, 0, 0, 0⟩, ⟨51, 265, 3, 2345566, 2824647, 0, 0, 0⟩, ⟨36, 276, 3, 2824648, 3291486, 0, 0, 0⟩, ⟨36, 282, 3, 3291487, 3447446, 0, 0, 0⟩, ⟨5, 248, 2, 3447447, 4044226, 88074338641, 87153358489, 0⟩, ⟨5, 220, 1, 4044227, 6000000, 0, 0, 0⟩]
private def mask_g11_5_11 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (367380, 57016700, 18392140, 10594404080)
  | 36 => (517032, 87150680, 29834002, 17482871888)
  | 51 => (436995, 71845020, 23241270, 14134004820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_11 : checkProfileCanon false 11 11 5 ivs_g11_5_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_11) (mask := mask_g11_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_36.symm | inr hi => subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_11_36.symm | inr hi => subst hi; exact hst_g11_5_11_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_12_2 : statsWU 247 59 29 = (203205, 28021055, 7814790, 4688130155) := groupStats_247_59_29
private theorem hst_g11_5_12_5 : statsWU 272 77 38 = (365820, 56590820, 18312320, 10478138840) := groupStats_272_77_38
private theorem hst_g11_5_12_6 : statsWU 257 66 33 = (260100, 37603235, 11179795, 6558645475) := groupStats_257_66_33
private theorem hst_g11_5_12_15 : statsWU 211 54 24 = (143375, 17010475, 5008325, 2436527925) := groupStats_211_54_24
private def ivs_g11_5_12 : List AQInterval := [⟨15, 189, 2, 1552041, 2565704, 609717081, 379488756, 0⟩, ⟨2, 222, 2, 2565705, 3356868, 0, 0, 0⟩, ⟨6, 238, 2, 3356869, 4210235, 674791640, 325636248, 0⟩, ⟨5, 222, 1, 4210236, 6000000, 0, 0, 0⟩]
private def mask_g11_5_12 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 15))))
private def pSt_g11_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (203205, 28021055, 7814790, 4688130155)
  | 5 => (365820, 56590820, 18312320, 10478138840)
  | 6 => (260100, 37603235, 11179795, 6558645475)
  | 15 => (143375, 17010475, 5008325, 2436527925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_12 : checkProfileCanon false 12 11 5 ivs_g11_5_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_12) (mask := mask_g11_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_6.symm | inr hi => subst hi; exact hpT_g11_5_15.symm)
    (by intro i hi; unfold mask_g11_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_12_6.symm | inr hi => subst hi; exact hst_g11_5_12_15.symm)
    (by decide +kernel)

private theorem hst_g11_5_13_4 : statsWU 246 63 31 = (227568, 31482176, 9334160, 5255954704) := groupStats_246_63_31
private theorem hst_g11_5_13_5 : statsWU 271 77 38 = (364260, 56166500, 18232500, 10362723800) := groupStats_271_77_38
private theorem hst_g11_5_13_14 : statsWU 261 68 31 = (277248, 40769136, 12229920, 7224520784) := groupStats_261_68_31
private theorem hst_g11_5_13_15 : statsWU 210 54 24 = (142600, 16846950, 4980700, 2402024150) := groupStats_210_54_24
private def ivs_g11_5_13 : List AQInterval := [⟨15, 191, 2, 1683112, 2626198, 0, 0, 0⟩, ⟨4, 222, 2, 2626199, 3393822, 18956013602, 18557934998, 0⟩, ⟨14, 242, 2, 3393823, 4224556, 17424972965, 16991755204, 0⟩, ⟨5, 227, 1, 4224557, 6000000, 269324298590, 269034563849, 0⟩]
private def mask_g11_5_13 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 14) || ((i == 15))))
private def pSt_g11_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (227568, 31482176, 9334160, 5255954704)
  | 5 => (364260, 56166500, 18232500, 10362723800)
  | 14 => (277248, 40769136, 12229920, 7224520784)
  | 15 => (142600, 16846950, 4980700, 2402024150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_13 : checkProfileCanon false 13 11 5 ivs_g11_5_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_13) (mask := mask_g11_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_14.symm | inr hi => subst hi; exact hpT_g11_5_15.symm)
    (by intro i hi; unfold mask_g11_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_13_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_13_14.symm | inr hi => subst hi; exact hst_g11_5_13_15.symm)
    (by decide +kernel)

private theorem hst_g11_5_14_4 : statsWU 245 63 31 = (226512, 31222400, 9289984, 5192049808) := groupStats_245_63_31
private theorem hst_g11_5_14_5 : statsWU 270 77 38 = (362700, 55743740, 18152680, 10248155840) := groupStats_270_77_38
private theorem hst_g11_5_14_14 : statsWU 260 68 31 = (276032, 40451760, 12175184, 7141685648) := groupStats_260_68_31
private theorem hst_g11_5_14_17 : statsWU 225 58 26 = (175527, 22224510, 6591924, 3394886418) := groupStats_225_58_26
private def ivs_g11_5_14 : List AQInterval := [⟨17, 202, 2, 1814183, 2746290, 17070106840, 16695572673, 0⟩, ⟨4, 223, 2, 2746291, 3502924, 9542399263, 9193467181, 0⟩, ⟨14, 243, 2, 3502925, 4328918, 8173988033, 7751928817, 0⟩, ⟨5, 231, 1, 4328919, 6000000, 276455356284, 276142533092, 0⟩]
private def mask_g11_5_14 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 14) || ((i == 17))))
private def pSt_g11_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (226512, 31222400, 9289984, 5192049808)
  | 5 => (362700, 55743740, 18152680, 10248155840)
  | 14 => (276032, 40451760, 12175184, 7141685648)
  | 17 => (175527, 22224510, 6591924, 3394886418)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_14 : checkProfileCanon false 14 11 5 ivs_g11_5_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_14) (mask := mask_g11_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_14.symm | inr hi => subst hi; exact hpT_g11_5_17.symm)
    (by intro i hi; unfold mask_g11_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_14_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_14_14.symm | inr hi => subst hi; exact hst_g11_5_14_17.symm)
    (by decide +kernel)

private theorem hst_g11_5_15_4 : statsWU 244 63 31 = (225456, 30963680, 9245808, 5128663408) := groupStats_244_63_31
private theorem hst_g11_5_15_5 : statsWU 269 77 38 = (361140, 55322540, 18072860, 10134431840) := groupStats_269_77_38
private theorem hst_g11_5_15_17 : statsWU 224 58 26 = (174636, 22024035, 6557778, 3349779543) := groupStats_224_58_26
private theorem hst_g11_5_15_19 : statsWU 252 73 33 = (301801, 43370128, 14249128, 7446853944) := groupStats_252_73_33
private theorem hst_g11_5_15_36 : statsWU 290 89 42 = (508776, 84735800, 29346210, 16776509168) := groupStats_290_89_42
private def ivs_g11_5_15 : List AQInterval := [⟨17, 204, 2, 1945254, 2876933, 12921928301, 12600273863, 0⟩, ⟨4, 225, 2, 2876934, 3626218, 8240825492, 7878449585, 0⟩, ⟨19, 239, 2, 3626219, 4439117, 23636032856, 23075479481, 0⟩, ⟨36, 275, 2, 4439118, 5548202, 63450415752, 62754130948, 0⟩, ⟨5, 273, 2, 5548203, 6000000, 0, 0, 0⟩]
private def mask_g11_5_15 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 17) || ((i == 19) || ((i == 36)))))
private def pSt_g11_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (225456, 30963680, 9245808, 5128663408)
  | 5 => (361140, 55322540, 18072860, 10134431840)
  | 17 => (174636, 22024035, 6557778, 3349779543)
  | 19 => (301801, 43370128, 14249128, 7446853944)
  | 36 => (508776, 84735800, 29346210, 16776509168)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_15 : checkProfileCanon false 15 11 5 ivs_g11_5_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_15) (mask := mask_g11_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_19.symm | inr hi => subst hi; exact hpT_g11_5_36.symm)
    (by intro i hi; unfold mask_g11_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_15_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_15_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_15_19.symm | inr hi => subst hi; exact hst_g11_5_15_36.symm)
    (by decide +kernel)

private theorem hst_g11_5_16_4 : statsWU 243 63 31 = (224400, 30706016, 9201632, 5065793392) := groupStats_243_63_31
private theorem hst_g11_5_16_5 : statsWU 268 77 38 = (359580, 54902900, 17993040, 10021548680) := groupStats_268_77_38
private theorem hst_g11_5_16_17 : statsWU 223 58 26 = (173745, 21824451, 6523632, 3305072727) := groupStats_223_58_26
private theorem hst_g11_5_16_19 : statsWU 251 73 33 = (300407, 43018840, 14181791, 7358329368) := groupStats_251_73_33
private theorem hst_g11_5_16_36 : statsWU 289 89 42 = (506712, 84137240, 29224262, 16602926768) := groupStats_289_89_42
private def ivs_g11_5_16 : List AQInterval := [⟨17, 206, 2, 2076325, 2995032, 9171329816, 8891339513, 0⟩, ⟨4, 226, 2, 2995033, 3722862, 23502597, 0, 0⟩, ⟨19, 240, 2, 3722863, 4544580, 14302900681, 13833782022, 0⟩, ⟨36, 277, 2, 4544581, 5525753, 89272897146, 88579935631, 0⟩, ⟨5, 276, 2, 5525754, 6000000, 0, 0, 0⟩]
private def mask_g11_5_16 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 17) || ((i == 19) || ((i == 36)))))
private def pSt_g11_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (224400, 30706016, 9201632, 5065793392)
  | 5 => (359580, 54902900, 17993040, 10021548680)
  | 17 => (173745, 21824451, 6523632, 3305072727)
  | 19 => (300407, 43018840, 14181791, 7358329368)
  | 36 => (506712, 84137240, 29224262, 16602926768)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_16 : checkProfileCanon false 16 11 5 ivs_g11_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_16) (mask := mask_g11_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_19.symm | inr hi => subst hi; exact hpT_g11_5_36.symm)
    (by intro i hi; unfold mask_g11_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_16_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_16_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_16_19.symm | inr hi => subst hi; exact hst_g11_5_16_36.symm)
    (by decide +kernel)

private theorem hst_g11_5_17_5 : statsWU 267 77 38 = (358020, 54484820, 17913220, 9909503240) := groupStats_267_77_38
private theorem hst_g11_5_17_6 : statsWU 252 66 33 = (254320, 36129335, 10926410, 6182789415) := groupStats_252_66_33
private theorem hst_g11_5_17_17 : statsWU 222 58 26 = (172854, 21625758, 6489486, 3260764188) := groupStats_222_58_26
private theorem hst_g11_5_17_19 : statsWU 250 73 33 = (299013, 42668946, 14114454, 7270505974) := groupStats_250_73_33
private theorem hst_g11_5_17_36 : statsWU 288 89 42 = (504648, 83540744, 29102314, 16430539424) := groupStats_288_89_42
private def ivs_g11_5_17 : List AQInterval := [⟨17, 207, 2, 2207396, 3102289, 2390786617, 2144257006, 0⟩, ⟨6, 234, 2, 3102290, 3798812, 18173715003, 17689992603, 0⟩, ⟨19, 241, 2, 3798813, 4622280, 10483676638, 9999315765, 0⟩, ⟨36, 278, 2, 4622281, 5521542, 96866308193, 95987738938, 0⟩, ⟨5, 221, 1, 5521543, 6000000, 0, 0, 0⟩]
private def mask_g11_5_17 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 17) || ((i == 19) || ((i == 36)))))
private def pSt_g11_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (358020, 54484820, 17913220, 9909503240)
  | 6 => (254320, 36129335, 10926410, 6182789415)
  | 17 => (172854, 21625758, 6489486, 3260764188)
  | 19 => (299013, 42668946, 14114454, 7270505974)
  | 36 => (504648, 83540744, 29102314, 16430539424)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_17 : checkProfileCanon false 17 11 5 ivs_g11_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_17) (mask := mask_g11_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_19.symm | inr hi => subst hi; exact hpT_g11_5_36.symm)
    (by intro i hi; unfold mask_g11_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_17_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_17_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_17_19.symm | inr hi => subst hi; exact hst_g11_5_17_36.symm)
    (by decide +kernel)

private theorem hst_g11_5_18_2 : statsWU 241 59 29 = (197625, 26656745, 7596240, 4354540085) := groupStats_241_59_29
private theorem hst_g11_5_18_5 : statsWU 266 77 38 = (356460, 54068300, 17833400, 9798292400) := groupStats_266_77_38
private theorem hst_g11_5_18_6 : statsWU 251 66 33 = (253164, 35838023, 10875733, 6109378791) := groupStats_251_66_33
private theorem hst_g11_5_18_19 : statsWU 249 73 33 = (297619, 42320446, 14047117, 7183380974) := groupStats_249_73_33
private theorem hst_g11_5_18_36 : statsWU 287 89 42 = (502584, 82946312, 28980366, 16259343008) := groupStats_287_89_42
private def ivs_g11_5_18 : List AQInterval := [⟨2, 222, 2, 2338467, 3203742, 9628847518, 9263683995, 0⟩, ⟨6, 235, 2, 3203743, 3890979, 11191994949, 10788706220, 0⟩, ⟨19, 242, 2, 3890980, 4710403, 3615917318, 3206358653, 0⟩, ⟨36, 279, 2, 4710404, 5556746, 96208555290, 94954451765, 0⟩, ⟨5, 224, 1, 5556747, 6000000, 0, 0, 0⟩]
private def mask_g11_5_18 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 19) || ((i == 36)))))
private def pSt_g11_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (197625, 26656745, 7596240, 4354540085)
  | 5 => (356460, 54068300, 17833400, 9798292400)
  | 6 => (253164, 35838023, 10875733, 6109378791)
  | 19 => (297619, 42320446, 14047117, 7183380974)
  | 36 => (502584, 82946312, 28980366, 16259343008)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_18 : checkProfileCanon false 18 11 5 ivs_g11_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_18) (mask := mask_g11_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_19.symm | inr hi => subst hi; exact hpT_g11_5_36.symm)
    (by intro i hi; unfold mask_g11_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_18_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_18_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_18_19.symm | inr hi => subst hi; exact hst_g11_5_18_36.symm)
    (by decide +kernel)

private theorem hst_g11_5_19_2 : statsWU 240 59 29 = (196695, 26432615, 7559815, 4300524755) := groupStats_240_59_29
private theorem hst_g11_5_19_5 : statsWU 265 77 38 = (354900, 53653340, 17753580, 9687913040) := groupStats_265_77_38
private theorem hst_g11_5_19_6 : statsWU 250 66 33 = (252008, 35547867, 10825056, 6036549635) := groupStats_250_66_33
private theorem hst_g11_5_19_19 : statsWU 248 73 33 = (296225, 41973340, 13979780, 7096951580) := groupStats_248_73_33
private theorem hst_g11_5_19_36 : statsWU 286 89 42 = (500520, 82353944, 28858418, 16089333392) := groupStats_286_89_42
private def ivs_g11_5_19 : List AQInterval := [⟨2, 224, 2, 2469538, 3295293, 7194801104, 6880864726, 0⟩, ⟨6, 236, 2, 3295294, 3973977, 6091679274, 5741789813, 0⟩, ⟨19, 243, 2, 3973978, 4783144, 0, 0, 0⟩, ⟨36, 279, 2, 4783145, 5590068, 78454358339, 77441835936, 0⟩, ⟨5, 227, 1, 5590069, 6000000, 0, 0, 0⟩]
private def mask_g11_5_19 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 19) || ((i == 36)))))
private def pSt_g11_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (196695, 26432615, 7559815, 4300524755)
  | 5 => (354900, 53653340, 17753580, 9687913040)
  | 6 => (252008, 35547867, 10825056, 6036549635)
  | 19 => (296225, 41973340, 13979780, 7096951580)
  | 36 => (500520, 82353944, 28858418, 16089333392)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_19 : checkProfileCanon false 19 11 5 ivs_g11_5_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_19) (mask := mask_g11_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_19.symm | inr hi => subst hi; exact hpT_g11_5_36.symm)
    (by intro i hi; unfold mask_g11_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_19_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_19_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_19_19.symm | inr hi => subst hi; exact hst_g11_5_19_36.symm)
    (by decide +kernel)

private theorem hst_g11_5_20_2 : statsWU 239 59 29 = (195765, 26209415, 7523390, 4246956755) := groupStats_239_59_29
private theorem hst_g11_5_20_5 : statsWU 264 77 38 = (353340, 53239940, 17673760, 9578362040) := groupStats_264_77_38
private theorem hst_g11_5_20_6 : statsWU 249 66 33 = (250852, 35258867, 10774379, 5964299635) := groupStats_249_66_33
private theorem hst_g11_5_20_19 : statsWU 247 73 33 = (294831, 41627628, 13912443, 7011215004) := groupStats_247_73_33
private theorem hst_g11_5_20_51 : statsWU 280 82 38 = (421200, 67343445, 22382490, 12850950645) := groupStats_280_82_38
private def ivs_g11_5_20 : List AQInterval := [⟨2, 225, 2, 2600609, 3384123, 978376354, 704684467, 0⟩, ⟨6, 237, 2, 3384124, 4039245, 2841108006, 2492133636, 0⟩, ⟨19, 244, 2, 4039246, 4838683, 0, 0, 0⟩, ⟨51, 277, 2, 4838684, 5624902, 31171529967, 30416218642, 0⟩, ⟨5, 230, 1, 5624903, 6000000, 0, 0, 0⟩]
private def mask_g11_5_20 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 19) || ((i == 51)))))
private def pSt_g11_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (195765, 26209415, 7523390, 4246956755)
  | 5 => (353340, 53239940, 17673760, 9578362040)
  | 6 => (250852, 35258867, 10774379, 5964299635)
  | 19 => (294831, 41627628, 13912443, 7011215004)
  | 51 => (421200, 67343445, 22382490, 12850950645)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_20 : checkProfileCanon false 20 11 5 ivs_g11_5_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_20) (mask := mask_g11_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_19.symm | inr hi => subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_20_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_20_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_20_19.symm | inr hi => subst hi; exact hst_g11_5_20_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_21_5 : statsWU 263 77 38 = (351780, 52828100, 17593940, 9469636280) := groupStats_263_77_38
private theorem hst_g11_5_21_14 : statsWU 253 68 31 = (267520, 38264176, 11792032, 6579442512) := groupStats_253_68_31
private theorem hst_g11_5_21_19 : statsWU 246 73 33 = (293437, 41283310, 13845106, 6926168458) := groupStats_246_73_33
private theorem hst_g11_5_21_40 : statsWU 234 63 29 = (213675, 28272475, 8728555, 4497121475) := groupStats_234_63_29
private theorem hst_g11_5_21_51 : statsWU 279 82 38 = (419445, 66852045, 22287070, 12713358645) := groupStats_279_82_38
private def ivs_g11_5_21 : List AQInterval := [⟨40, 223, 2, 2731680, 3492076, 17500536652, 17083670936, 0⟩, ⟨14, 242, 2, 3492077, 4127875, 17129834523, 16676606675, 0⟩, ⟨19, 245, 2, 4127876, 4887808, 0, 0, 0⟩, ⟨51, 277, 2, 4887809, 5675289, 17074094093, 16440149978, 0⟩, ⟨5, 234, 1, 5675290, 6000000, 159972857414, 159734979399, 0⟩]
private def mask_g11_5_21 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 19) || ((i == 40) || ((i == 51)))))
private def pSt_g11_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (351780, 52828100, 17593940, 9469636280)
  | 14 => (267520, 38264176, 11792032, 6579442512)
  | 19 => (293437, 41283310, 13845106, 6926168458)
  | 40 => (213675, 28272475, 8728555, 4497121475)
  | 51 => (419445, 66852045, 22287070, 12713358645)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_21 : checkProfileCanon false 21 11 5 ivs_g11_5_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_21) (mask := mask_g11_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_40.symm | inr hi => subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_21_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_21_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_21_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_21_40.symm | inr hi => subst hi; exact hst_g11_5_21_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_22_5 : statsWU 262 77 38 = (350220, 52417820, 17514120, 9361732640) := groupStats_262_77_38
private theorem hst_g11_5_22_14 : statsWU 252 68 31 = (266304, 37956528, 11737296, 6501607568) := groupStats_252_68_31
private theorem hst_g11_5_22_19 : statsWU 245 73 33 = (292043, 40940386, 13777769, 6841809154) := groupStats_245_73_33
private theorem hst_g11_5_22_36 : statsWU 283 89 42 = (494328, 80589224, 28492574, 15586384064) := groupStats_283_89_42
private theorem hst_g11_5_22_40 : statsWU 233 63 29 = (212625, 28026775, 8684750, 4439627675) := groupStats_233_63_29
private def ivs_g11_5_22 : List AQInterval := [⟨40, 225, 2, 2862751, 3615173, 12722478747, 12235104505, 0⟩, ⟨14, 243, 2, 3615174, 4242267, 5635617216, 5198329977, 0⟩, ⟨19, 247, 2, 4242268, 4986762, 0, 0, 0⟩, ⟨36, 282, 2, 4986763, 5797597, 69687034493, 68283905078, 0⟩, ⟨5, 236, 1, 5797598, 6000000, 173891706452, 173620203535, 0⟩]
private def mask_g11_5_22 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 19) || ((i == 36) || ((i == 40)))))
private def pSt_g11_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350220, 52417820, 17514120, 9361732640)
  | 14 => (266304, 37956528, 11737296, 6501607568)
  | 19 => (292043, 40940386, 13777769, 6841809154)
  | 36 => (494328, 80589224, 28492574, 15586384064)
  | 40 => (212625, 28026775, 8684750, 4439627675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_22 : checkProfileCanon false 22 11 5 ivs_g11_5_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_22) (mask := mask_g11_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_36.symm | inr hi => subst hi; exact hpT_g11_5_40.symm)
    (by intro i hi; unfold mask_g11_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_22_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_22_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_22_36.symm | inr hi => subst hi; exact hst_g11_5_22_40.symm)
    (by decide +kernel)

private theorem hst_g11_5_23_5 : statsWU 261 77 38 = (348660, 52009100, 17434300, 9254648000) := groupStats_261_77_38
private theorem hst_g11_5_23_19 : statsWU 244 73 33 = (290649, 40598856, 13710432, 6758134304) := groupStats_244_73_33
private theorem hst_g11_5_23_36 : statsWU 282 89 42 = (492264, 80005112, 28370626, 15421080368) := groupStats_282_89_42
private theorem hst_g11_5_23_40 : statsWU 232 63 29 = (211575, 27782125, 8640945, 4382624225) := groupStats_232_63_29
private theorem hst_g11_5_23_54 : statsWU 251 80 38 = (355524, 51493403, 18410678, 8839466441) := groupStats_251_80_38
private def ivs_g11_5_23 : List AQInterval := [⟨40, 226, 2, 2993822, 3730696, 4265627945, 3961535861, 0⟩, ⟨19, 239, 2, 3730697, 4344627, 22432362509, 21796332694, 0⟩, ⟨54, 252, 2, 4344628, 5068994, 22498514286, 21913497087, 0⟩, ⟨36, 283, 2, 5068995, 5919590, 55463393597, 54421037063, 0⟩, ⟨5, 237, 1, 5919591, 6000000, 202784773354, 202506165120, 0⟩]
private def mask_g11_5_23 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 36) || ((i == 40) || ((i == 54)))))
private def pSt_g11_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348660, 52009100, 17434300, 9254648000)
  | 19 => (290649, 40598856, 13710432, 6758134304)
  | 36 => (492264, 80005112, 28370626, 15421080368)
  | 40 => (211575, 27782125, 8640945, 4382624225)
  | 54 => (355524, 51493403, 18410678, 8839466441)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_23 : checkProfileCanon false 23 11 5 ivs_g11_5_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_23) (mask := mask_g11_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_40.symm | inr hi => subst hi; exact hpT_g11_5_54.symm)
    (by intro i hi; unfold mask_g11_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_23_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_23_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_23_40.symm | inr hi => subst hi; exact hst_g11_5_23_54.symm)
    (by decide +kernel)

private theorem hst_g11_5_24_4 : statsWU 235 63 31 = (215952, 28682720, 8848224, 4581169648) := groupStats_235_63_31
private theorem hst_g11_5_24_19 : statsWU 243 73 33 = (289255, 40258720, 13643095, 6675141120) := groupStats_243_73_33
private theorem hst_g11_5_24_36 : statsWU 281 89 42 = (490200, 79423064, 28248678, 15256942832) := groupStats_281_89_42
private theorem hst_g11_5_24_54 : statsWU 250 80 38 = (353847, 51072476, 18321615, 8733813764) := groupStats_250_80_38
private def ivs_g11_5_24 : List AQInterval := [⟨4, 230, 2, 3124893, 3814039, 714950395, 410444574, 0⟩, ⟨19, 240, 2, 3814040, 4435635, 16199666930, 15711831724, 0⟩, ⟨54, 253, 2, 4435636, 5179915, 11289718095, 10797842355, 0⟩, ⟨36, 283, 2, 5179916, 6000000, 19847599161, 19124730128, 0⟩]
private def mask_g11_5_24 (i : Nat) : Bool := (i == 4) || ((i == 19) || ((i == 36) || ((i == 54))))
private def pSt_g11_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (215952, 28682720, 8848224, 4581169648)
  | 19 => (289255, 40258720, 13643095, 6675141120)
  | 36 => (490200, 79423064, 28248678, 15256942832)
  | 54 => (353847, 51072476, 18321615, 8733813764)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_24 : checkProfileCanon false 24 11 5 ivs_g11_5_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_24) (mask := mask_g11_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_36.symm | inr hi => subst hi; exact hpT_g11_5_54.symm)
    (by intro i hi; unfold mask_g11_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_24_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_24_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_24_36.symm | inr hi => subst hi; exact hst_g11_5_24_54.symm)
    (by decide +kernel)

private theorem hst_g11_5_25_6 : statsWU 244 66 33 = (245072, 33831207, 10520994, 5611656055) := groupStats_244_66_33
private theorem hst_g11_5_25_19 : statsWU 242 73 33 = (287861, 39919978, 13575758, 6592826814) := groupStats_242_73_33
private theorem hst_g11_5_25_36 : statsWU 280 89 42 = (488136, 78843080, 28126730, 15093967328) := groupStats_280_89_42
private theorem hst_g11_5_25_54 : statsWU 249 80 38 = (352170, 50653226, 18232552, 8629001264) := groupStats_249_80_38
private def ivs_g11_5_25 : List AQInterval := [⟨6, 237, 2, 3255964, 3887479, 14965772975, 14553128172, 0⟩, ⟨19, 241, 2, 3887480, 4504536, 13643246801, 13128528302, 0⟩, ⟨54, 254, 2, 4504537, 5254285, 8055230663, 7478825199, 0⟩, ⟨36, 283, 2, 5254286, 6000000, 3075406389, 2428054121, 0⟩]
private def mask_g11_5_25 (i : Nat) : Bool := (i == 6) || ((i == 19) || ((i == 36) || ((i == 54))))
private def pSt_g11_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (245072, 33831207, 10520994, 5611656055)
  | 19 => (287861, 39919978, 13575758, 6592826814)
  | 36 => (488136, 78843080, 28126730, 15093967328)
  | 54 => (352170, 50653226, 18232552, 8629001264)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_25 : checkProfileCanon false 25 11 5 ivs_g11_5_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_25) (mask := mask_g11_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_36.symm | inr hi => subst hi; exact hpT_g11_5_54.symm)
    (by intro i hi; unfold mask_g11_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_25_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_25_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_25_36.symm | inr hi => subst hi; exact hst_g11_5_25_54.symm)
    (by decide +kernel)

private theorem hst_g11_5_26_5 : statsWU 258 77 38 = (343980, 50792300, 17194840, 8938276880) := groupStats_258_77_38
private theorem hst_g11_5_26_6 : statsWU 243 66 33 = (243916, 33549143, 10470317, 5542832439) := groupStats_243_66_33
private theorem hst_g11_5_26_19 : statsWU 241 73 33 = (286467, 39582630, 13508421, 6511188598) := groupStats_241_73_33
private theorem hst_g11_5_26_36 : statsWU 279 89 42 = (486072, 78265160, 28004782, 14932149728) := groupStats_279_89_42
private def ivs_g11_5_26 : List AQInterval := [⟨6, 239, 2, 3387035, 4019481, 9637569645, 9190442063, 0⟩, ⟨19, 243, 2, 4019482, 4652119, 8868680729, 8455167110, 0⟩, ⟨5, 263, 2, 4652120, 5329955, 0, 0, 0⟩, ⟨36, 283, 2, 5329956, 6000000, 0, 0, 0⟩]
private def mask_g11_5_26 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 19) || ((i == 36))))
private def pSt_g11_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (343980, 50792300, 17194840, 8938276880)
  | 6 => (243916, 33549143, 10470317, 5542832439)
  | 19 => (286467, 39582630, 13508421, 6511188598)
  | 36 => (486072, 78265160, 28004782, 14932149728)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_26 : checkProfileCanon false 26 11 5 ivs_g11_5_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_26) (mask := mask_g11_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_19.symm | inr hi => subst hi; exact hpT_g11_5_36.symm)
    (by intro i hi; unfold mask_g11_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_26_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_26_19.symm | inr hi => subst hi; exact hst_g11_5_26_36.symm)
    (by decide +kernel)

private theorem hst_g11_5_27_5 : statsWU 257 77 38 = (342420, 50389820, 17115020, 8834437040) := groupStats_257_77_38
private theorem hst_g11_5_27_6 : statsWU 242 66 33 = (242760, 33268235, 10419640, 5474571795) := groupStats_242_66_33
private theorem hst_g11_5_27_19 : statsWU 240 73 33 = (285073, 39246676, 13441084, 6430223684) := groupStats_240_73_33
private theorem hst_g11_5_27_36 : statsWU 278 89 42 = (484008, 77689304, 27882834, 14771485904) := groupStats_278_89_42
private def ivs_g11_5_27 : List AQInterval := [⟨6, 240, 2, 3518106, 4113591, 1573695281, 1228690770, 0⟩, ⟨19, 244, 2, 4113592, 4749722, 636144743, 220458620, 0⟩, ⟨5, 264, 2, 4749723, 5381131, 0, 0, 0⟩, ⟨36, 283, 2, 5381132, 6000000, 0, 0, 0⟩]
private def mask_g11_5_27 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 19) || ((i == 36))))
private def pSt_g11_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342420, 50389820, 17115020, 8834437040)
  | 6 => (242760, 33268235, 10419640, 5474571795)
  | 19 => (285073, 39246676, 13441084, 6430223684)
  | 36 => (484008, 77689304, 27882834, 14771485904)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_27 : checkProfileCanon false 27 11 5 ivs_g11_5_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_27) (mask := mask_g11_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_19.symm | inr hi => subst hi; exact hpT_g11_5_36.symm)
    (by intro i hi; unfold mask_g11_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_27_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_27_19.symm | inr hi => subst hi; exact hst_g11_5_27_36.symm)
    (by decide +kernel)

private theorem hst_g11_5_28_14 : statsWU 246 68 31 = (259008, 36136176, 11408880, 6047408464) := groupStats_246_68_31
private theorem hst_g11_5_28_19 : statsWU 239 73 33 = (283679, 38912116, 13373747, 6349929284) := groupStats_239_73_33
private theorem hst_g11_5_28_36 : statsWU 277 89 42 = (481944, 77115512, 27760886, 14611971728) := groupStats_277_89_42
private theorem hst_g11_5_28_51 : statsWU 272 82 38 = (407160, 63461385, 21619130, 11777487345) := groupStats_272_82_38
private def ivs_g11_5_28 : List AQInterval := [⟨14, 245, 2, 3649177, 4218434, 11983523887, 11537075248, 0⟩, ⟨19, 245, 2, 4218435, 4797313, 0, 0, 0⟩, ⟨51, 275, 2, 4797314, 5431170, 30504187311, 29627213768, 0⟩, ⟨36, 283, 2, 5431171, 6000000, 0, 0, 0⟩]
private def mask_g11_5_28 (i : Nat) : Bool := (i == 14) || ((i == 19) || ((i == 36) || ((i == 51))))
private def pSt_g11_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259008, 36136176, 11408880, 6047408464)
  | 19 => (283679, 38912116, 13373747, 6349929284)
  | 36 => (481944, 77115512, 27760886, 14611971728)
  | 51 => (407160, 63461385, 21619130, 11777487345)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_28 : checkProfileCanon false 28 11 5 ivs_g11_5_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_28) (mask := mask_g11_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_36.symm | inr hi => subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_28_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_28_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_28_36.symm | inr hi => subst hi; exact hst_g11_5_28_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_29_19 : statsWU 238 73 33 = (282285, 38578950, 13306410, 6270302610) := groupStats_238_73_33
private theorem hst_g11_5_29_36 : statsWU 276 89 42 = (479880, 76543784, 27638938, 14453603072) := groupStats_276_89_42
private theorem hst_g11_5_29_51 : statsWU 271 82 38 = (405405, 62984025, 21523710, 11647645425) := groupStats_271_82_38
private def ivs_g11_5_29 : List AQInterval := [⟨19, 241, 2, 3780248, 4327995, 28880170274, 28168396450, 0⟩, ⟨19, 247, 2, 4327996, 4889683, 0, 0, 0⟩, ⟨51, 276, 2, 4889684, 5533850, 19831219848, 19150803589, 0⟩, ⟨36, 283, 2, 5533851, 6000000, 0, 0, 0⟩]
private def mask_g11_5_29 (i : Nat) : Bool := (i == 19) || ((i == 36) || ((i == 51)))
private def pSt_g11_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (282285, 38578950, 13306410, 6270302610)
  | 36 => (479880, 76543784, 27638938, 14453603072)
  | 51 => (405405, 62984025, 21523710, 11647645425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_29 : checkProfileCanon false 29 11 5 ivs_g11_5_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_29) (mask := mask_g11_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_36.symm | inr hi => subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_29_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_29_36.symm | inr hi => subst hi; exact hst_g11_5_29_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_30_19 : statsWU 237 73 33 = (280891, 38247178, 13239073, 6191340874) := groupStats_237_73_33
private theorem hst_g11_5_30_36 : statsWU 275 89 42 = (477816, 75974120, 27516990, 14296375808) := groupStats_275_89_42
private theorem hst_g11_5_30_54 : statsWU 244 80 38 = (343785, 48582131, 17787237, 8117424029) := groupStats_244_80_38
private def ivs_g11_5_30 : List AQInterval := [⟨19, 244, 2, 3911319, 4537496, 22076067730, 21547071945, 0⟩, ⟨54, 254, 2, 4537497, 5195922, 11401993960, 10814784198, 0⟩, ⟨36, 284, 2, 5195923, 6000000, 39615502059, 38736184300, 0⟩]
private def mask_g11_5_30 (i : Nat) : Bool := (i == 19) || ((i == 36) || ((i == 54)))
private def pSt_g11_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (280891, 38247178, 13239073, 6191340874)
  | 36 => (477816, 75974120, 27516990, 14296375808)
  | 54 => (343785, 48582131, 17787237, 8117424029)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_30 : checkProfileCanon false 30 11 5 ivs_g11_5_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_30) (mask := mask_g11_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_36.symm | inr hi => subst hi; exact hpT_g11_5_54.symm)
    (by intro i hi; unfold mask_g11_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_30_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_30_36.symm | inr hi => subst hi; exact hst_g11_5_30_54.symm)
    (by decide +kernel)

private theorem hst_g11_5_31_19 : statsWU 236 73 33 = (279497, 37916800, 13171736, 6113041288) := groupStats_236_73_33
private theorem hst_g11_5_31_36 : statsWU 274 89 42 = (475752, 75406520, 27395042, 14140285808) := groupStats_274_89_42
private theorem hst_g11_5_31_54 : statsWU 243 80 38 = (342108, 48172943, 17698174, 8017582157) := groupStats_243_80_38
private def ivs_g11_5_31 : List AQInterval := [⟨19, 246, 2, 4042390, 4697441, 13019458589, 12514870113, 0⟩, ⟨54, 256, 2, 4697442, 5369405, 0, 0, 0⟩, ⟨36, 283, 2, 5369406, 6000000, 0, 0, 0⟩]
private def mask_g11_5_31 (i : Nat) : Bool := (i == 19) || ((i == 36) || ((i == 54)))
private def pSt_g11_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (279497, 37916800, 13171736, 6113041288)
  | 36 => (475752, 75406520, 27395042, 14140285808)
  | 54 => (342108, 48172943, 17698174, 8017582157)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_31 : checkProfileCanon false 31 11 5 ivs_g11_5_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_31) (mask := mask_g11_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_36.symm | inr hi => subst hi; exact hpT_g11_5_54.symm)
    (by intro i hi; unfold mask_g11_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_31_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_31_36.symm | inr hi => subst hi; exact hst_g11_5_31_54.symm)
    (by decide +kernel)

private theorem hst_g11_5_32_5 : statsWU 252 77 38 = (334620, 48400820, 16715920, 8327226440) := groupStats_252_77_38
private theorem hst_g11_5_32_36 : statsWU 273 89 42 = (473688, 74840984, 27273094, 13985328944) := groupStats_273_89_42
private def ivs_g11_5_32 : List AQInterval := [⟨5, 255, 2, 4173461, 4481963, 44340465275, 43185742432, 0⟩, ⟨5, 260, 2, 4481964, 5021248, 14003761513, 13350140304, 0⟩, ⟨36, 281, 2, 5021249, 5675382, 64209190144, 62664057889, 0⟩, ⟨36, 283, 2, 5675383, 6000000, 0, 0, 0⟩]
private def mask_g11_5_32 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g11_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334620, 48400820, 16715920, 8327226440)
  | 36 => (473688, 74840984, 27273094, 13985328944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_32 : checkProfileCanon false 32 11 5 ivs_g11_5_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_32) (mask := mask_g11_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => subst hi; exact hpT_g11_5_36.symm)
    (by intro i hi; unfold mask_g11_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_32_5.symm | inr hi => subst hi; exact hst_g11_5_32_36.symm)
    (by decide +kernel)

private theorem hst_g11_5_33_5 : statsWU 251 77 38 = (333060, 48007700, 16636100, 8228160200) := groupStats_251_77_38
private theorem hst_g11_5_33_36 : statsWU 272 89 42 = (471624, 74277512, 27151146, 13831501088) := groupStats_272_89_42
private def ivs_g11_5_33 : List AQInterval := [⟨5, 259, 2, 4304532, 4818334, 35335157177, 34518505891, 0⟩, ⟨5, 265, 2, 4818335, 5368521, 2895518085, 2402729711, 0⟩, ⟨36, 284, 2, 5368522, 6000000, 0, 0, 0⟩]
private def mask_g11_5_33 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g11_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333060, 48007700, 16636100, 8228160200)
  | 36 => (471624, 74277512, 27151146, 13831501088)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_33 : checkProfileCanon false 33 11 5 ivs_g11_5_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_33) (mask := mask_g11_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => subst hi; exact hpT_g11_5_36.symm)
    (by intro i hi; unfold mask_g11_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_33_5.symm | inr hi => subst hi; exact hst_g11_5_33_36.symm)
    (by decide +kernel)

private theorem hst_g11_5_34_5 : statsWU 250 77 38 = (331500, 47616140, 16556280, 8129878640) := groupStats_250_77_38
private theorem hst_g11_5_34_36 : statsWU 271 89 42 = (469560, 73716104, 27029198, 13678798112) := groupStats_271_89_42
private theorem hst_g11_5_34_51 : statsWU 266 82 38 = (396630, 60623550, 21046610, 11012660100) := groupStats_266_82_38
private def ivs_g11_5_34 : List AQInterval := [⟨5, 262, 2, 4435603, 5026431, 28656383797, 27914061586, 0⟩, ⟨51, 278, 2, 5026432, 5643298, 18649267872, 17983578379, 0⟩, ⟨36, 284, 2, 5643299, 6000000, 0, 0, 0⟩]
private def mask_g11_5_34 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331500, 47616140, 16556280, 8129878640)
  | 36 => (469560, 73716104, 27029198, 13678798112)
  | 51 => (396630, 60623550, 21046610, 11012660100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_34 : checkProfileCanon false 34 11 5 ivs_g11_5_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_34) (mask := mask_g11_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_36.symm | inr hi => subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_34_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_34_36.symm | inr hi => subst hi; exact hst_g11_5_34_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_35_5 : statsWU 249 77 38 = (329940, 47226140, 16476460, 8032378640) := groupStats_249_77_38
private theorem hst_g11_5_35_36 : statsWU 270 89 42 = (467496, 73156760, 26907250, 13527215888) := groupStats_270_89_42
private def ivs_g11_5_35 : List AQInterval := [⟨5, 264, 2, 4566674, 5187871, 18601448049, 17542113060, 0⟩, ⟨36, 283, 2, 5187872, 5898962, 38969486584, 38099109662, 0⟩, ⟨36, 284, 2, 5898963, 6000000, 0, 0, 0⟩]
private def mask_g11_5_35 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g11_5_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329940, 47226140, 16476460, 8032378640)
  | 36 => (467496, 73156760, 26907250, 13527215888)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_35 : checkProfileCanon false 35 11 5 ivs_g11_5_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_35) (mask := mask_g11_5_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => subst hi; exact hpT_g11_5_36.symm)
    (by intro i hi; unfold mask_g11_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_35_5.symm | inr hi => subst hi; exact hst_g11_5_35_36.symm)
    (by decide +kernel)

private theorem hst_g11_5_36_51 : statsWU 264 82 38 = (393120, 59691645, 20855770, 10765238445) := groupStats_264_82_38
private def ivs_g11_5_36 : List AQInterval := [⟨51, 271, 2, 4697745, 4884271, 54090432330, 52815407637, 0⟩, ⟨51, 276, 2, 4884272, 5396308, 37831104883, 36737060185, 0⟩, ⟨51, 283, 2, 5396309, 6000000, 0, 0, 0⟩]
private def mask_g11_5_36 (i : Nat) : Bool := (i == 51)
private def pSt_g11_5_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (393120, 59691645, 20855770, 10765238445)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_36 : checkProfileCanon false 36 11 5 ivs_g11_5_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_36) (mask := mask_g11_5_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_36_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_37_51 : statsWU 263 82 38 = (391365, 59228325, 20760350, 10642921965) := groupStats_263_82_38
private def ivs_g11_5_37 : List AQInterval := [⟨51, 276, 2, 4828816, 5343229, 45715384798, 44779168858, 0⟩, ⟨51, 282, 2, 5343230, 5947347, 0, 0, 0⟩, ⟨51, 283, 2, 5947348, 6000000, 0, 0, 0⟩]
private def mask_g11_5_37 (i : Nat) : Bool := (i == 51)
private def pSt_g11_5_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (391365, 59228325, 20760350, 10642921965)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_37 : checkProfileCanon false 37 11 5 ivs_g11_5_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_37) (mask := mask_g11_5_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_37_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_38_51 : statsWU 262 82 38 = (389610, 58766760, 20664930, 10521530370) := groupStats_262_82_38
private def ivs_g11_5_38 : List AQInterval := [⟨51, 278, 2, 4959887, 5553079, 29402426325, 28545872006, 0⟩, ⟨51, 284, 2, 5553080, 6000000, 0, 0, 0⟩]
private def mask_g11_5_38 (i : Nat) : Bool := (i == 51)
private def pSt_g11_5_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389610, 58766760, 20664930, 10521530370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_38 : checkProfileCanon false 38 11 5 ivs_g11_5_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_38) (mask := mask_g11_5_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_38_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_39_51 : statsWU 261 82 38 = (387855, 58306950, 20569510, 10401060150) := groupStats_261_82_38
private def ivs_g11_5_39 : List AQInterval := [⟨51, 281, 2, 5090958, 5751139, 24125813097, 23432099493, 0⟩, ⟨51, 284, 2, 5751140, 6000000, 0, 0, 0⟩]
private def mask_g11_5_39 (i : Nat) : Bool := (i == 51)
private def pSt_g11_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (387855, 58306950, 20569510, 10401060150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_39 : checkProfileCanon false 39 11 5 ivs_g11_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_39) (mask := mask_g11_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_39_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_40_51 : statsWU 260 82 38 = (386100, 57848895, 20474090, 10281507795) := groupStats_260_82_38
private def ivs_g11_5_40 : List AQInterval := [⟨51, 283, 2, 5222029, 5905774, 13867649548, 13066762145, 0⟩, ⟨51, 284, 2, 5905775, 6000000, 0, 0, 0⟩]
private def mask_g11_5_40 (i : Nat) : Bool := (i == 51)
private def pSt_g11_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386100, 57848895, 20474090, 10281507795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_40 : checkProfileCanon false 40 11 5 ivs_g11_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_40) (mask := mask_g11_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_40_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_41_51 : statsWU 259 82 38 = (384345, 57392595, 20378670, 10162869795) := groupStats_259_82_38
private def ivs_g11_5_41 : List AQInterval := [⟨51, 284, 2, 5353100, 6000000, 0, 0, 0⟩]
private def mask_g11_5_41 (i : Nat) : Bool := (i == 51)
private def pSt_g11_5_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (384345, 57392595, 20378670, 10162869795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_41 : checkProfileCanon false 41 11 5 ivs_g11_5_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_41) (mask := mask_g11_5_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_41_51.symm)
    (by decide +kernel)

theorem groupLo_11_5_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 11 5 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g11_5_6, hpr_g11_5_6⟩
  | 7 => exact ⟨ivs_g11_5_7, hpr_g11_5_7⟩
  | 8 => exact ⟨ivs_g11_5_8, hpr_g11_5_8⟩
  | 9 => exact ⟨ivs_g11_5_9, hpr_g11_5_9⟩
  | 10 => exact ⟨ivs_g11_5_10, hpr_g11_5_10⟩
  | 11 => exact ⟨ivs_g11_5_11, hpr_g11_5_11⟩
  | 12 => exact ⟨ivs_g11_5_12, hpr_g11_5_12⟩
  | 13 => exact ⟨ivs_g11_5_13, hpr_g11_5_13⟩
  | 14 => exact ⟨ivs_g11_5_14, hpr_g11_5_14⟩
  | 15 => exact ⟨ivs_g11_5_15, hpr_g11_5_15⟩
  | 16 => exact ⟨ivs_g11_5_16, hpr_g11_5_16⟩
  | 17 => exact ⟨ivs_g11_5_17, hpr_g11_5_17⟩
  | 18 => exact ⟨ivs_g11_5_18, hpr_g11_5_18⟩
  | 19 => exact ⟨ivs_g11_5_19, hpr_g11_5_19⟩
  | 20 => exact ⟨ivs_g11_5_20, hpr_g11_5_20⟩
  | 21 => exact ⟨ivs_g11_5_21, hpr_g11_5_21⟩
  | 22 => exact ⟨ivs_g11_5_22, hpr_g11_5_22⟩
  | 23 => exact ⟨ivs_g11_5_23, hpr_g11_5_23⟩
  | 24 => exact ⟨ivs_g11_5_24, hpr_g11_5_24⟩
  | 25 => exact ⟨ivs_g11_5_25, hpr_g11_5_25⟩
  | 26 => exact ⟨ivs_g11_5_26, hpr_g11_5_26⟩
  | 27 => exact ⟨ivs_g11_5_27, hpr_g11_5_27⟩
  | 28 => exact ⟨ivs_g11_5_28, hpr_g11_5_28⟩
  | 29 => exact ⟨ivs_g11_5_29, hpr_g11_5_29⟩
  | 30 => exact ⟨ivs_g11_5_30, hpr_g11_5_30⟩
  | 31 => exact ⟨ivs_g11_5_31, hpr_g11_5_31⟩
  | 32 => exact ⟨ivs_g11_5_32, hpr_g11_5_32⟩
  | 33 => exact ⟨ivs_g11_5_33, hpr_g11_5_33⟩
  | 34 => exact ⟨ivs_g11_5_34, hpr_g11_5_34⟩
  | 35 => exact ⟨ivs_g11_5_35, hpr_g11_5_35⟩
  | 36 => exact ⟨ivs_g11_5_36, hpr_g11_5_36⟩
  | 37 => exact ⟨ivs_g11_5_37, hpr_g11_5_37⟩
  | 38 => exact ⟨ivs_g11_5_38, hpr_g11_5_38⟩
  | 39 => exact ⟨ivs_g11_5_39, hpr_g11_5_39⟩
  | 40 => exact ⟨ivs_g11_5_40, hpr_g11_5_40⟩
  | 41 => exact ⟨ivs_g11_5_41, hpr_g11_5_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
