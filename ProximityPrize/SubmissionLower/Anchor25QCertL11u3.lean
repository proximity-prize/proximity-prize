import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup47
import ProximityPrize.SubmissionLower.AnchorRankGroup5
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

private abbrev pB_g11_3_2 := baseRank_59_31
private abbrev pT_g11_3_2 := tailRank_59_31
private theorem hpT_g11_3_2 : buildWUTables 59 31 = (pB_g11_3_2, pT_g11_3_2) := rank_eq_59_31
private abbrev pB_g11_3_4 := baseRank_63_33
private abbrev pT_g11_3_4 := tailRank_63_33
private theorem hpT_g11_3_4 : buildWUTables 63 33 = (pB_g11_3_4, pT_g11_3_4) := rank_eq_63_33
private abbrev pB_g11_3_5 := baseRank_77_40
private abbrev pT_g11_3_5 := tailRank_77_40
private theorem hpT_g11_3_5 : buildWUTables 77 40 = (pB_g11_3_5, pT_g11_3_5) := rank_eq_77_40
private abbrev pB_g11_3_6 := baseRank_66_35
private abbrev pT_g11_3_6 := tailRank_66_35
private theorem hpT_g11_3_6 : buildWUTables 66 35 = (pB_g11_3_6, pT_g11_3_6) := rank_eq_66_35
private abbrev pB_g11_3_14 := baseRank_68_33
private abbrev pT_g11_3_14 := tailRank_68_33
private theorem hpT_g11_3_14 : buildWUTables 68 33 = (pB_g11_3_14, pT_g11_3_14) := rank_eq_68_33
private abbrev pB_g11_3_15 := baseRank_54_26
private abbrev pT_g11_3_15 := tailRank_54_26
private theorem hpT_g11_3_15 : buildWUTables 54 26 = (pB_g11_3_15, pT_g11_3_15) := rank_eq_54_26
private abbrev pB_g11_3_19 := baseRank_73_35
private abbrev pT_g11_3_19 := tailRank_73_35
private theorem hpT_g11_3_19 : buildWUTables 73 35 = (pB_g11_3_19, pT_g11_3_19) := rank_eq_73_35
private abbrev pB_g11_3_36 := baseRank_89_44
private abbrev pT_g11_3_36 := tailRank_89_44
private theorem hpT_g11_3_36 : buildWUTables 89 44 = (pB_g11_3_36, pT_g11_3_36) := rank_eq_89_44
private abbrev pB_g11_3_39 := baseRank_52_25
private abbrev pT_g11_3_39 := tailRank_52_25
private theorem hpT_g11_3_39 : buildWUTables 52 25 = (pB_g11_3_39, pT_g11_3_39) := rank_eq_52_25
private abbrev pB_g11_3_40 := baseRank_63_31
private abbrev pT_g11_3_40 := tailRank_63_31
private theorem hpT_g11_3_40 : buildWUTables 63 31 = (pB_g11_3_40, pT_g11_3_40) := rank_eq_63_31
private abbrev pB_g11_3_51 := baseRank_82_40
private abbrev pT_g11_3_51 := tailRank_82_40
private theorem hpT_g11_3_51 : buildWUTables 82 40 = (pB_g11_3_51, pT_g11_3_51) := rank_eq_82_40
private abbrev pB_g11_3_54 := baseRank_80_40
private abbrev pT_g11_3_54 := tailRank_80_40
private theorem hpT_g11_3_54 : buildWUTables 80 40 = (pB_g11_3_54, pT_g11_3_54) := rank_eq_80_40
private def pTbl_g11_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (pB_g11_3_2, pT_g11_3_2)
  | 4 => (pB_g11_3_4, pT_g11_3_4)
  | 5 => (pB_g11_3_5, pT_g11_3_5)
  | 6 => (pB_g11_3_6, pT_g11_3_6)
  | 14 => (pB_g11_3_14, pT_g11_3_14)
  | 15 => (pB_g11_3_15, pT_g11_3_15)
  | 19 => (pB_g11_3_19, pT_g11_3_19)
  | 36 => (pB_g11_3_36, pT_g11_3_36)
  | 39 => (pB_g11_3_39, pT_g11_3_39)
  | 40 => (pB_g11_3_40, pT_g11_3_40)
  | 51 => (pB_g11_3_51, pT_g11_3_51)
  | 54 => (pB_g11_3_54, pT_g11_3_54)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g11_3_8_5 : statsWU 276 77 40 = (372060, 58303700, 18631600, 10948332200) := groupStats_276_77_40
private theorem hst_g11_3_8_36 : statsWU 297 89 44 = (524745, 89243220, 30333435, 18077884770) := groupStats_297_89_44
private theorem hst_g11_3_8_51 : statsWU 292 82 40 = (444276, 73712793, 23689554, 14646409869) := groupStats_292_82_40
private def ivs_g11_3_8 : List AQInterval := [⟨5, 239, 3, 1027757, 1987125, 37067993609, 36146397417, 0⟩, ⟨51, 258, 3, 1987126, 2606350, 3220192404, 2367812629, 0⟩, ⟨36, 272, 3, 2606351, 3150715, 11671737642, 10666102489, 0⟩, ⟨51, 257, 2, 3150716, 4094856, 161801825471, 161190743457, 0⟩, ⟨5, 261, 2, 4094857, 6000000, 0, 0, 0⟩]
private def mask_g11_3_8 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (372060, 58303700, 18631600, 10948332200)
  | 36 => (524745, 89243220, 30333435, 18077884770)
  | 51 => (444276, 73712793, 23689554, 14646409869)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_8 : checkProfileCanon false 8 11 3 ivs_g11_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_8) (mask := mask_g11_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_36.symm | inr hi => subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_8_36.symm | inr hi => subst hi; exact hst_g11_3_8_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_9_5 : statsWU 275 77 40 = (370500, 57873140, 18551780, 10829497640) := groupStats_275_77_40
private theorem hst_g11_3_9_36 : statsWU 296 89 44 = (522675, 88628430, 30210960, 17895292140) := groupStats_296_89_44
private theorem hst_g11_3_9_51 : statsWU 291 82 40 = (442513, 73197997, 23593491, 14496089437) := groupStats_291_82_40
private def ivs_g11_3_9 : List AQInterval := [⟨5, 242, 3, 1158828, 2123807, 26589166782, 25781856022, 0⟩, ⟨51, 261, 3, 2123808, 2745999, 0, 0, 0⟩, ⟨36, 274, 3, 2746000, 3257823, 0, 0, 0⟩, ⟨5, 247, 2, 3257824, 4085129, 91793639813, 91088197755, 0⟩, ⟨5, 263, 2, 4085130, 6000000, 0, 0, 0⟩]
private def mask_g11_3_9 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (370500, 57873140, 18551780, 10829497640)
  | 36 => (522675, 88628430, 30210960, 17895292140)
  | 51 => (442513, 73197997, 23593491, 14496089437)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_9 : checkProfileCanon false 9 11 3 ivs_g11_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_9) (mask := mask_g11_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_36.symm | inr hi => subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_9_36.symm | inr hi => subst hi; exact hst_g11_3_9_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_10_5 : statsWU 274 77 40 = (368940, 57444140, 18471960, 10711522640) := groupStats_274_77_40
private theorem hst_g11_3_10_36 : statsWU 295 89 44 = (520605, 88015710, 30088485, 17713927020) := groupStats_295_89_44
private theorem hst_g11_3_10_51 : statsWU 290 82 40 = (440750, 72684964, 23497428, 14346796834) := groupStats_290_82_40
private def ivs_g11_3_10 : List AQInterval := [⟨5, 244, 3, 1289899, 2251273, 11224280371, 10509005669, 0⟩, ⟨51, 263, 3, 2251274, 2822835, 0, 0, 0⟩, ⟨36, 276, 3, 2822836, 3338024, 0, 0, 0⟩, ⟨5, 247, 2, 3338025, 4024663, 89325755104, 88707853298, 0⟩, ⟨5, 216, 1, 4024664, 6000000, 0, 0, 0⟩]
private def mask_g11_3_10 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (368940, 57444140, 18471960, 10711522640)
  | 36 => (520605, 88015710, 30088485, 17713927020)
  | 51 => (440750, 72684964, 23497428, 14346796834)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_10 : checkProfileCanon false 10 11 3 ivs_g11_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_10) (mask := mask_g11_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_36.symm | inr hi => subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_10_36.symm | inr hi => subst hi; exact hst_g11_3_10_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_11_5 : statsWU 273 77 40 = (367380, 57016700, 18392140, 10594404080) := groupStats_273_77_40
private theorem hst_g11_3_11_36 : statsWU 294 89 44 = (518535, 87405060, 29966010, 17533785270) := groupStats_294_89_44
private theorem hst_g11_3_11_51 : statsWU 289 82 40 = (438987, 72173694, 23401365, 14198528534) := groupStats_289_82_40
private def ivs_g11_3_11 : List AQInterval := [⟨5, 246, 3, 1420970, 2345565, 0, 0, 0⟩, ⟨51, 265, 3, 2345566, 2890996, 0, 0, 0⟩, ⟨36, 277, 3, 2890997, 3370482, 0, 0, 0⟩, ⟨36, 284, 3, 3370483, 3533357, 0, 0, 0⟩, ⟨5, 250, 2, 3533358, 4267890, 79125029336, 78498972644, 0⟩, ⟨5, 216, 1, 4267891, 6000000, 0, 0, 0⟩]
private def mask_g11_3_11 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (367380, 57016700, 18392140, 10594404080)
  | 36 => (518535, 87405060, 29966010, 17533785270)
  | 51 => (438987, 72173694, 23401365, 14198528534)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_11 : checkProfileCanon false 11 11 3 ivs_g11_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_11) (mask := mask_g11_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_36.symm | inr hi => subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_11_36.symm | inr hi => subst hi; exact hst_g11_3_11_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_12_2 : statsWU 247 59 31 = (203205, 28021055, 7814790, 4688130155) := groupStats_247_59_31
private theorem hst_g11_3_12_5 : statsWU 272 77 40 = (365820, 56590820, 18312320, 10478138840) := groupStats_272_77_40
private theorem hst_g11_3_12_6 : statsWU 257 66 35 = (260100, 37603235, 11179795, 6558645475) := groupStats_257_66_35
private theorem hst_g11_3_12_39 : statsWU 205 52 25 = (131040, 15090894, 4430088, 2099647914) := groupStats_205_52_25
private def ivs_g11_3_12 : List AQInterval := [⟨39, 185, 2, 1552041, 2540559, 303417415, 120307485, 0⟩, ⟨2, 222, 2, 2540560, 3335132, 3067235159, 2745841097, 0⟩, ⟨6, 238, 2, 3335133, 4187138, 4789398014, 4439172194, 0⟩, ⟨5, 222, 1, 4187139, 6000000, 0, 0, 0⟩]
private def mask_g11_3_12 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 39))))
private def pSt_g11_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (203205, 28021055, 7814790, 4688130155)
  | 5 => (365820, 56590820, 18312320, 10478138840)
  | 6 => (260100, 37603235, 11179795, 6558645475)
  | 39 => (131040, 15090894, 4430088, 2099647914)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_12 : checkProfileCanon false 12 11 3 ivs_g11_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_12) (mask := mask_g11_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_6.symm | inr hi => subst hi; exact hpT_g11_3_39.symm)
    (by intro i hi; unfold mask_g11_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_12_6.symm | inr hi => subst hi; exact hst_g11_3_12_39.symm)
    (by decide +kernel)

private theorem hst_g11_3_13_4 : statsWU 246 63 33 = (227568, 31482176, 9334160, 5255954704) := groupStats_246_63_33
private theorem hst_g11_3_13_5 : statsWU 271 77 40 = (364260, 56166500, 18232500, 10362723800) := groupStats_271_77_40
private theorem hst_g11_3_13_6 : statsWU 256 66 35 = (258944, 37306143, 11129118, 6482292831) := groupStats_256_66_35
private theorem hst_g11_3_13_15 : statsWU 210 54 26 = (144072, 17021376, 5057784, 2426846904) := groupStats_210_54_26
private def ivs_g11_3_13 : List AQInterval := [⟨15, 190, 2, 1683112, 2644311, 6129754952, 5899733283, 0⟩, ⟨4, 222, 2, 2644312, 3409759, 15979617198, 15578551261, 0⟩, ⟨6, 239, 2, 3409760, 4238132, 4231703264, 3882675707, 0⟩, ⟨5, 227, 1, 4238133, 6000000, 242386386774, 242103386377, 0⟩]
private def mask_g11_3_13 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 6) || ((i == 15))))
private def pSt_g11_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (227568, 31482176, 9334160, 5255954704)
  | 5 => (364260, 56166500, 18232500, 10362723800)
  | 6 => (258944, 37306143, 11129118, 6482292831)
  | 15 => (144072, 17021376, 5057784, 2426846904)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_13 : checkProfileCanon false 13 11 3 ivs_g11_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_13) (mask := mask_g11_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_6.symm | inr hi => subst hi; exact hpT_g11_3_15.symm)
    (by intro i hi; unfold mask_g11_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_13_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_13_6.symm | inr hi => subst hi; exact hst_g11_3_13_15.symm)
    (by decide +kernel)

private theorem hst_g11_3_14_4 : statsWU 245 63 33 = (226512, 31222400, 9289984, 5192049808) := groupStats_245_63_33
private theorem hst_g11_3_14_5 : statsWU 270 77 40 = (362700, 55743740, 18152680, 10248155840) := groupStats_270_77_40
private theorem hst_g11_3_14_6 : statsWU 255 66 35 = (257788, 37010207, 11078441, 6406533215) := groupStats_255_66_35
private theorem hst_g11_3_14_15 : statsWU 209 54 26 = (143289, 16856946, 5029740, 2392316604) := groupStats_209_54_26
private theorem hst_g11_3_14_36 : statsWU 291 89 44 = (512325, 85585530, 29598585, 17000658840) := groupStats_291_89_44
private def ivs_g11_3_14 : List AQInterval := [⟨15, 192, 2, 1814183, 2748109, 3272303186, 3037713861, 0⟩, ⟨4, 223, 2, 2748110, 3504022, 9283360901, 8934359035, 0⟩, ⟨6, 240, 2, 3504023, 4309880, 0, 0, 0⟩, ⟨36, 273, 2, 4309881, 5592916, 46949130403, 46246002013, 0⟩, ⟨5, 271, 2, 5592917, 6000000, 0, 0, 0⟩]
private def mask_g11_3_14 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 6) || ((i == 15) || ((i == 36)))))
private def pSt_g11_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (226512, 31222400, 9289984, 5192049808)
  | 5 => (362700, 55743740, 18152680, 10248155840)
  | 6 => (257788, 37010207, 11078441, 6406533215)
  | 15 => (143289, 16856946, 5029740, 2392316604)
  | 36 => (512325, 85585530, 29598585, 17000658840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_14 : checkProfileCanon false 14 11 3 ivs_g11_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_14) (mask := mask_g11_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_15.symm | inr hi => subst hi; exact hpT_g11_3_36.symm)
    (by intro i hi; unfold mask_g11_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_14_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_14_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_14_15.symm | inr hi => subst hi; exact hst_g11_3_14_36.symm)
    (by decide +kernel)

private theorem hst_g11_3_15_2 : statsWU 244 59 31 = (200415, 27334715, 7705515, 4519288655) := groupStats_244_59_31
private theorem hst_g11_3_15_4 : statsWU 244 63 33 = (225456, 30963680, 9245808, 5128663408) := groupStats_244_63_33
private theorem hst_g11_3_15_5 : statsWU 269 77 40 = (361140, 55322540, 18072860, 10134431840) := groupStats_269_77_40
private theorem hst_g11_3_15_14 : statsWU 259 68 33 = (276624, 40400466, 12240442, 7105982694) := groupStats_259_68_33
private theorem hst_g11_3_15_36 : statsWU 290 89 44 = (510255, 84983160, 29476110, 16825369170) := groupStats_290_89_44
private def ivs_g11_3_15 : List AQInterval := [⟨2, 217, 2, 1945254, 2829340, 25598872394, 25194912345, 0⟩, ⟨4, 224, 2, 2829341, 3570573, 6886825336, 6530730202, 0⟩, ⟨14, 243, 2, 3570574, 4356240, 10724479331, 10293536691, 0⟩, ⟨36, 275, 2, 4356241, 5298610, 128092121577, 127391874594, 0⟩, ⟨5, 273, 2, 5298611, 6000000, 0, 0, 0⟩]
private def mask_g11_3_15 (i : Nat) : Bool := (i == 2) || ((i == 4) || ((i == 5) || ((i == 14) || ((i == 36)))))
private def pSt_g11_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (200415, 27334715, 7705515, 4519288655)
  | 4 => (225456, 30963680, 9245808, 5128663408)
  | 5 => (361140, 55322540, 18072860, 10134431840)
  | 14 => (276624, 40400466, 12240442, 7105982694)
  | 36 => (510255, 84983160, 29476110, 16825369170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_15 : checkProfileCanon false 15 11 3 ivs_g11_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_15) (mask := mask_g11_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_14.symm | inr hi => subst hi; exact hpT_g11_3_36.symm)
    (by intro i hi; unfold mask_g11_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_15_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_15_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_15_14.symm | inr hi => subst hi; exact hst_g11_3_15_36.symm)
    (by decide +kernel)

private theorem hst_g11_3_16_2 : statsWU 243 59 31 = (199485, 27107795, 7669090, 4463920175) := groupStats_243_59_31
private theorem hst_g11_3_16_4 : statsWU 243 63 33 = (224400, 30706016, 9201632, 5065793392) := groupStats_243_63_33
private theorem hst_g11_3_16_5 : statsWU 268 77 40 = (359580, 54902900, 17993040, 10021548680) := groupStats_268_77_40
private theorem hst_g11_3_16_14 : statsWU 258 68 33 = (275400, 40083450, 12185175, 7023875550) := groupStats_258_68_33
private theorem hst_g11_3_16_36 : statsWU 289 89 44 = (508185, 84382860, 29353635, 16651282170) := groupStats_289_89_44
private def ivs_g11_3_16 : List AQInterval := [⟨2, 219, 2, 2076325, 2973793, 20667964919, 20314820565, 0⟩, ⟨4, 226, 2, 2973794, 3708690, 3111484882, 2800717589, 0⟩, ⟨14, 245, 2, 3708691, 4496937, 6758689314, 6358319840, 0⟩, ⟨36, 276, 2, 4496938, 5410164, 105905712754, 105214828826, 0⟩, ⟨5, 220, 1, 5410165, 6000000, 0, 0, 0⟩]
private def mask_g11_3_16 (i : Nat) : Bool := (i == 2) || ((i == 4) || ((i == 5) || ((i == 14) || ((i == 36)))))
private def pSt_g11_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (199485, 27107795, 7669090, 4463920175)
  | 4 => (224400, 30706016, 9201632, 5065793392)
  | 5 => (359580, 54902900, 17993040, 10021548680)
  | 14 => (275400, 40083450, 12185175, 7023875550)
  | 36 => (508185, 84382860, 29353635, 16651282170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_16 : checkProfileCanon false 16 11 3 ivs_g11_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_16) (mask := mask_g11_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_14.symm | inr hi => subst hi; exact hpT_g11_3_36.symm)
    (by intro i hi; unfold mask_g11_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_16_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_16_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_16_14.symm | inr hi => subst hi; exact hst_g11_3_16_36.symm)
    (by decide +kernel)

private theorem hst_g11_3_17_2 : statsWU 242 59 31 = (198555, 26881805, 7632665, 4409004605) := groupStats_242_59_31
private theorem hst_g11_3_17_5 : statsWU 267 77 40 = (358020, 54484820, 17913220, 9909503240) := groupStats_267_77_40
private theorem hst_g11_3_17_19 : statsWU 250 73 35 = (301158, 42976206, 14266512, 7322745924) := groupStats_250_73_35
private theorem hst_g11_3_17_36 : statsWU 288 89 44 = (506115, 83784630, 29231160, 16478393700) := groupStats_288_89_44
private theorem hst_g11_3_17_40 : statsWU 238 63 31 = (219120, 29433536, 8980752, 4759115152) := groupStats_238_63_31
private def ivs_g11_3_17 : List AQInterval := [⟨2, 221, 2, 2207396, 3094084, 16946479301, 16562529161, 0⟩, ⟨40, 224, 2, 3094085, 3800968, 0, 0, 0⟩, ⟨19, 241, 2, 3800969, 4584432, 28552344890, 27992798904, 0⟩, ⟨36, 277, 2, 4584433, 5421868, 109231068676, 108383923482, 0⟩, ⟨5, 222, 1, 5421869, 6000000, 0, 0, 0⟩]
private def mask_g11_3_17 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 19) || ((i == 36) || ((i == 40)))))
private def pSt_g11_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198555, 26881805, 7632665, 4409004605)
  | 5 => (358020, 54484820, 17913220, 9909503240)
  | 19 => (301158, 42976206, 14266512, 7322745924)
  | 36 => (506115, 83784630, 29231160, 16478393700)
  | 40 => (219120, 29433536, 8980752, 4759115152)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_17 : checkProfileCanon false 17 11 3 ivs_g11_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_17) (mask := mask_g11_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_36.symm | inr hi => subst hi; exact hpT_g11_3_40.symm)
    (by intro i hi; unfold mask_g11_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_17_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_17_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_17_36.symm | inr hi => subst hi; exact hst_g11_3_17_40.symm)
    (by decide +kernel)

private theorem hst_g11_3_18_2 : statsWU 241 59 31 = (197625, 26656745, 7596240, 4354540085) := groupStats_241_59_31
private theorem hst_g11_3_18_5 : statsWU 266 77 40 = (356460, 54068300, 17833400, 9798292400) := groupStats_266_77_40
private theorem hst_g11_3_18_6 : statsWU 251 66 35 = (253164, 35838023, 10875733, 6109378791) := groupStats_251_66_35
private theorem hst_g11_3_18_19 : statsWU 249 73 35 = (299754, 42625206, 14198466, 7234995924) := groupStats_249_73_35
private theorem hst_g11_3_18_36 : statsWU 287 89 44 = (504045, 83188470, 29108685, 16306699620) := groupStats_287_89_44
private def ivs_g11_3_18 : List AQInterval := [⟨2, 222, 2, 2338467, 3203742, 9628847518, 9263683995, 0⟩, ⟨6, 235, 2, 3203743, 3890979, 11191994949, 10788706220, 0⟩, ⟨19, 242, 2, 3890980, 4691785, 19676038860, 19095343118, 0⟩, ⟨36, 278, 2, 4691786, 5506103, 97249120973, 96446375869, 0⟩, ⟨5, 224, 1, 5506104, 6000000, 0, 0, 0⟩]
private def mask_g11_3_18 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 19) || ((i == 36)))))
private def pSt_g11_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (197625, 26656745, 7596240, 4354540085)
  | 5 => (356460, 54068300, 17833400, 9798292400)
  | 6 => (253164, 35838023, 10875733, 6109378791)
  | 19 => (299754, 42625206, 14198466, 7234995924)
  | 36 => (504045, 83188470, 29108685, 16306699620)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_18 : checkProfileCanon false 18 11 3 ivs_g11_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_18) (mask := mask_g11_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_19.symm | inr hi => subst hi; exact hpT_g11_3_36.symm)
    (by intro i hi; unfold mask_g11_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_18_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_18_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_18_19.symm | inr hi => subst hi; exact hst_g11_3_18_36.symm)
    (by decide +kernel)

private theorem hst_g11_3_19_2 : statsWU 240 59 31 = (196695, 26432615, 7559815, 4300524755) := groupStats_240_59_31
private theorem hst_g11_3_19_5 : statsWU 265 77 40 = (354900, 53653340, 17753580, 9687913040) := groupStats_265_77_40
private theorem hst_g11_3_19_6 : statsWU 250 66 35 = (252008, 35547867, 10825056, 6036549635) := groupStats_250_66_35
private theorem hst_g11_3_19_19 : statsWU 248 73 35 = (298350, 42275610, 14130420, 7147946520) := groupStats_248_73_35
private theorem hst_g11_3_19_36 : statsWU 286 89 44 = (501975, 82594380, 28986210, 16136195790) := groupStats_286_89_44
private def ivs_g11_3_19 : List AQInterval := [⟨2, 224, 2, 2469538, 3295293, 7194801104, 6880864726, 0⟩, ⟨6, 236, 2, 3295294, 3973977, 6091679274, 5741789813, 0⟩, ⟨19, 243, 2, 3973978, 4769808, 15011030304, 14526649567, 0⟩, ⟨36, 279, 2, 4769809, 5531646, 99818877407, 98821004455, 0⟩, ⟨5, 227, 1, 5531647, 6000000, 0, 0, 0⟩]
private def mask_g11_3_19 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 19) || ((i == 36)))))
private def pSt_g11_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (196695, 26432615, 7559815, 4300524755)
  | 5 => (354900, 53653340, 17753580, 9687913040)
  | 6 => (252008, 35547867, 10825056, 6036549635)
  | 19 => (298350, 42275610, 14130420, 7147946520)
  | 36 => (501975, 82594380, 28986210, 16136195790)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_19 : checkProfileCanon false 19 11 3 ivs_g11_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_19) (mask := mask_g11_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_19.symm | inr hi => subst hi; exact hpT_g11_3_36.symm)
    (by intro i hi; unfold mask_g11_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_19_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_19_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_19_19.symm | inr hi => subst hi; exact hst_g11_3_19_36.symm)
    (by decide +kernel)

private theorem hst_g11_3_20_2 : statsWU 239 59 31 = (195765, 26209415, 7523390, 4246956755) := groupStats_239_59_31
private theorem hst_g11_3_20_5 : statsWU 264 77 40 = (353340, 53239940, 17673760, 9578362040) := groupStats_264_77_40
private theorem hst_g11_3_20_6 : statsWU 249 66 35 = (250852, 35258867, 10774379, 5964299635) := groupStats_249_66_35
private theorem hst_g11_3_20_19 : statsWU 247 73 35 = (296946, 41927418, 14062374, 7061594904) := groupStats_247_73_35
private theorem hst_g11_3_20_51 : statsWU 280 82 40 = (423120, 67651599, 22536798, 12909625679) := groupStats_280_82_40
private def ivs_g11_3_20 : List AQInterval := [⟨2, 225, 2, 2600609, 3384123, 978376354, 704684467, 0⟩, ⟨6, 237, 2, 3384124, 4039245, 2841108006, 2492133636, 0⟩, ⟨19, 244, 2, 4039246, 4822353, 15128424571, 14623747338, 0⟩, ⟨51, 276, 2, 4822354, 5568782, 36858812615, 36112767216, 0⟩, ⟨5, 232, 1, 5568783, 6000000, 0, 0, 0⟩]
private def mask_g11_3_20 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 19) || ((i == 51)))))
private def pSt_g11_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (195765, 26209415, 7523390, 4246956755)
  | 5 => (353340, 53239940, 17673760, 9578362040)
  | 6 => (250852, 35258867, 10774379, 5964299635)
  | 19 => (296946, 41927418, 14062374, 7061594904)
  | 51 => (423120, 67651599, 22536798, 12909625679)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_20 : checkProfileCanon false 20 11 3 ivs_g11_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_20) (mask := mask_g11_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_19.symm | inr hi => subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_20_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_20_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_20_19.symm | inr hi => subst hi; exact hst_g11_3_20_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_21_4 : statsWU 238 63 33 = (219120, 29433536, 8980752, 4759115152) := groupStats_238_63_33
private theorem hst_g11_3_21_5 : statsWU 263 77 40 = (351780, 52828100, 17593940, 9469636280) := groupStats_263_77_40
private theorem hst_g11_3_21_6 : statsWU 248 66 35 = (249696, 34971023, 10723702, 5892626479) := groupStats_248_66_35
private theorem hst_g11_3_21_19 : statsWU 246 73 35 = (295542, 41580630, 13994328, 6975938268) := groupStats_246_73_35
private theorem hst_g11_3_21_51 : statsWU 279 82 40 = (421357, 67157959, 22440735, 12771406479) := groupStats_279_82_40
private def ivs_g11_3_21 : List AQInterval := [⟨4, 226, 2, 2731680, 3483423, 21214313305, 20788750634, 0⟩, ⟨6, 238, 2, 3483424, 4103101, 0, 0, 0⟩, ⟨19, 244, 2, 4103102, 4881782, 1217515924, 808135163, 0⟩, ⟨51, 277, 2, 4881783, 5633937, 36068149145, 35285324254, 0⟩, ⟨5, 235, 1, 5633938, 6000000, 172303896806, 172033239539, 0⟩]
private def mask_g11_3_21 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 6) || ((i == 19) || ((i == 51)))))
private def pSt_g11_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (219120, 29433536, 8980752, 4759115152)
  | 5 => (351780, 52828100, 17593940, 9469636280)
  | 6 => (249696, 34971023, 10723702, 5892626479)
  | 19 => (295542, 41580630, 13994328, 6975938268)
  | 51 => (421357, 67157959, 22440735, 12771406479)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_21 : checkProfileCanon false 21 11 3 ivs_g11_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_21) (mask := mask_g11_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_19.symm | inr hi => subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_21_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_21_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_21_19.symm | inr hi => subst hi; exact hst_g11_3_21_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_22_4 : statsWU 237 63 33 = (218064, 29182208, 8936576, 4699299088) := groupStats_237_63_33
private theorem hst_g11_3_22_5 : statsWU 262 77 40 = (350220, 52417820, 17514120, 9361732640) := groupStats_262_77_40
private theorem hst_g11_3_22_6 : statsWU 247 66 35 = (248540, 34684335, 10673025, 5821527855) := groupStats_247_66_35
private theorem hst_g11_3_22_19 : statsWU 245 73 35 = (294138, 41235246, 13926282, 6890973804) := groupStats_245_73_35
private theorem hst_g11_3_22_36 : statsWU 283 89 44 = (495765, 80824530, 28618785, 15631784400) := groupStats_283_89_44
private def ivs_g11_3_22 : List AQInterval := [⟨4, 227, 2, 2862751, 3610931, 11931324389, 11570598968, 0⟩, ⟨6, 240, 2, 3610932, 4209054, 0, 0, 0⟩, ⟨19, 246, 2, 4209055, 4985769, 4375257397, 3962043481, 0⟩, ⟨36, 281, 2, 4985770, 5766502, 64311770035, 63357681299, 0⟩, ⟨5, 236, 1, 5766503, 6000000, 202122550498, 201844465029, 0⟩]
private def mask_g11_3_22 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 6) || ((i == 19) || ((i == 36)))))
private def pSt_g11_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (218064, 29182208, 8936576, 4699299088)
  | 5 => (350220, 52417820, 17514120, 9361732640)
  | 6 => (248540, 34684335, 10673025, 5821527855)
  | 19 => (294138, 41235246, 13926282, 6890973804)
  | 36 => (495765, 80824530, 28618785, 15631784400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_22 : checkProfileCanon false 22 11 3 ivs_g11_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_22) (mask := mask_g11_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_19.symm | inr hi => subst hi; exact hpT_g11_3_36.symm)
    (by intro i hi; unfold mask_g11_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_22_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_22_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_22_19.symm | inr hi => subst hi; exact hst_g11_3_22_36.symm)
    (by decide +kernel)

private theorem hst_g11_3_23_4 : statsWU 236 63 33 = (217008, 28931936, 8892400, 4639984624) := groupStats_236_63_33
private theorem hst_g11_3_23_5 : statsWU 261 77 40 = (348660, 52009100, 17434300, 9254648000) := groupStats_261_77_40
private theorem hst_g11_3_23_14 : statsWU 251 68 33 = (266832, 37898610, 11798306, 6466707078) := groupStats_251_68_33
private theorem hst_g11_3_23_19 : statsWU 244 73 35 = (292734, 40891266, 13858236, 6806698704) := groupStats_244_73_35
private theorem hst_g11_3_23_36 : statsWU 282 89 44 = (493695, 80238720, 28496310, 15466000170) := groupStats_282_89_44
private def ivs_g11_3_23 : List AQInterval := [⟨4, 229, 2, 2993822, 3718022, 8168598026, 7787830580, 0⟩, ⟨14, 244, 2, 3718023, 4312002, 12298586564, 11830446431, 0⟩, ⟨19, 247, 2, 4312003, 5059310, 0, 0, 0⟩, ⟨36, 282, 2, 5059311, 5872188, 54385048606, 53358899570, 0⟩, ⟨5, 239, 1, 5872189, 6000000, 211251718437, 210960958608, 0⟩]
private def mask_g11_3_23 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 14) || ((i == 19) || ((i == 36)))))
private def pSt_g11_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (217008, 28931936, 8892400, 4639984624)
  | 5 => (348660, 52009100, 17434300, 9254648000)
  | 14 => (266832, 37898610, 11798306, 6466707078)
  | 19 => (292734, 40891266, 13858236, 6806698704)
  | 36 => (493695, 80238720, 28496310, 15466000170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_23 : checkProfileCanon false 23 11 3 ivs_g11_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_23) (mask := mask_g11_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_19.symm | inr hi => subst hi; exact hpT_g11_3_36.symm)
    (by intro i hi; unfold mask_g11_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_23_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_23_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_23_19.symm | inr hi => subst hi; exact hst_g11_3_23_36.symm)
    (by decide +kernel)

private theorem hst_g11_3_24_4 : statsWU 235 63 33 = (215952, 28682720, 8848224, 4581169648) := groupStats_235_63_33
private theorem hst_g11_3_24_14 : statsWU 250 68 33 = (265608, 37591386, 11743039, 6389593854) := groupStats_250_68_33
private theorem hst_g11_3_24_36 : statsWU 281 89 44 = (491625, 79654980, 28373835, 15301385490) := groupStats_281_89_44
private theorem hst_g11_3_24_54 : statsWU 250 80 40 = (354691, 51194855, 18388500, 8754690025) := groupStats_250_80_40
private def ivs_g11_3_24 : List AQInterval := [⟨4, 230, 2, 3124893, 3814039, 714950395, 410444574, 0⟩, ⟨14, 245, 2, 3814040, 4391550, 6666474734, 6257803152, 0⟩, ⟨54, 252, 2, 4391551, 5106711, 16650070413, 16099452976, 0⟩, ⟨36, 283, 2, 5106712, 5944469, 54229608996, 53132876539, 0⟩, ⟨36, 283, 2, 5944470, 6000000, 0, 0, 0⟩]
private def mask_g11_3_24 (i : Nat) : Bool := (i == 4) || ((i == 14) || ((i == 36) || ((i == 54))))
private def pSt_g11_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (215952, 28682720, 8848224, 4581169648)
  | 14 => (265608, 37591386, 11743039, 6389593854)
  | 36 => (491625, 79654980, 28373835, 15301385490)
  | 54 => (354691, 51194855, 18388500, 8754690025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_24 : checkProfileCanon false 24 11 3 ivs_g11_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_24) (mask := mask_g11_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_36.symm | inr hi => subst hi; exact hpT_g11_3_54.symm)
    (by intro i hi; unfold mask_g11_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_24_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_24_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_24_36.symm | inr hi => subst hi; exact hst_g11_3_24_54.symm)
    (by decide +kernel)

private theorem hst_g11_3_25_19 : statsWU 242 73 35 = (289926, 40207518, 13722144, 6640205364) := groupStats_242_73_35
private theorem hst_g11_3_25_36 : statsWU 280 89 44 = (489555, 79073310, 28251360, 15137936220) := groupStats_280_89_44
private theorem hst_g11_3_25_40 : statsWU 230 63 31 = (210672, 27452480, 8627344, 4294513168) := groupStats_230_63_31
private theorem hst_g11_3_25_54 : statsWU 249 80 40 = (353010, 50774605, 18299120, 8649627525) := groupStats_249_80_40
private def ivs_g11_3_25 : List AQInterval := [⟨40, 229, 2, 3255964, 3896322, 2995381730, 2693994423, 0⟩, ⟨19, 240, 2, 3896323, 4461060, 18099681208, 17481080061, 0⟩, ⟨54, 253, 2, 4461061, 5182534, 12992537310, 12427929384, 0⟩, ⟨36, 283, 2, 5182535, 6000000, 30709367201, 29983904079, 0⟩]
private def mask_g11_3_25 (i : Nat) : Bool := (i == 19) || ((i == 36) || ((i == 40) || ((i == 54))))
private def pSt_g11_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (289926, 40207518, 13722144, 6640205364)
  | 36 => (489555, 79073310, 28251360, 15137936220)
  | 40 => (210672, 27452480, 8627344, 4294513168)
  | 54 => (353010, 50774605, 18299120, 8649627525)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_25 : checkProfileCanon false 25 11 3 ivs_g11_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_25) (mask := mask_g11_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_40.symm | inr hi => subst hi; exact hpT_g11_3_54.symm)
    (by intro i hi; unfold mask_g11_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_25_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_25_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_25_40.symm | inr hi => subst hi; exact hst_g11_3_25_54.symm)
    (by decide +kernel)

private theorem hst_g11_3_26_6 : statsWU 243 66 35 = (243916, 33549143, 10470317, 5542832439) := groupStats_243_66_35
private theorem hst_g11_3_26_19 : statsWU 241 73 35 = (288522, 39867750, 13654098, 6557981508) := groupStats_241_73_35
private theorem hst_g11_3_26_36 : statsWU 279 89 44 = (487485, 78493710, 28128885, 14975648220) := groupStats_279_89_44
private theorem hst_g11_3_26_54 : statsWU 248 80 40 = (351329, 50356036, 18209740, 8545403844) := groupStats_248_80_40
private def ivs_g11_3_26 : List AQInterval := [⟨6, 239, 2, 3387035, 4019481, 9637569645, 9190442063, 0⟩, ⟨19, 242, 2, 4019482, 4617789, 13419542715, 12924714801, 0⟩, ⟨54, 256, 2, 4617790, 5370179, 14889341887, 14259876959, 0⟩, ⟨36, 283, 2, 5370180, 6000000, 0, 0, 0⟩]
private def mask_g11_3_26 (i : Nat) : Bool := (i == 6) || ((i == 19) || ((i == 36) || ((i == 54))))
private def pSt_g11_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (243916, 33549143, 10470317, 5542832439)
  | 19 => (288522, 39867750, 13654098, 6557981508)
  | 36 => (487485, 78493710, 28128885, 14975648220)
  | 54 => (351329, 50356036, 18209740, 8545403844)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_26 : checkProfileCanon false 26 11 3 ivs_g11_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_26) (mask := mask_g11_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_36.symm | inr hi => subst hi; exact hpT_g11_3_54.symm)
    (by intro i hi; unfold mask_g11_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_26_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_26_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_26_36.symm | inr hi => subst hi; exact hst_g11_3_26_54.symm)
    (by decide +kernel)

private theorem hst_g11_3_27_5 : statsWU 257 77 40 = (342420, 50389820, 17115020, 8834437040) := groupStats_257_77_40
private theorem hst_g11_3_27_6 : statsWU 242 66 35 = (242760, 33268235, 10419640, 5474571795) := groupStats_242_66_35
private theorem hst_g11_3_27_19 : statsWU 240 73 35 = (287118, 39529386, 13586052, 6476435784) := groupStats_240_73_35
private theorem hst_g11_3_27_36 : statsWU 278 89 44 = (485415, 77916180, 28006410, 14814517350) := groupStats_278_89_44
private def ivs_g11_3_27 : List AQInterval := [⟨6, 240, 2, 3518106, 4113591, 1573695281, 1228690770, 0⟩, ⟨19, 243, 2, 4113592, 4714773, 5272576001, 4863795123, 0⟩, ⟨5, 264, 2, 4714774, 5380488, 622484679, 135116655, 0⟩, ⟨36, 283, 2, 5380489, 6000000, 0, 0, 0⟩]
private def mask_g11_3_27 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 19) || ((i == 36))))
private def pSt_g11_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342420, 50389820, 17115020, 8834437040)
  | 6 => (242760, 33268235, 10419640, 5474571795)
  | 19 => (287118, 39529386, 13586052, 6476435784)
  | 36 => (485415, 77916180, 28006410, 14814517350)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_27 : checkProfileCanon false 27 11 3 ivs_g11_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_27) (mask := mask_g11_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_19.symm | inr hi => subst hi; exact hpT_g11_3_36.symm)
    (by intro i hi; unfold mask_g11_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_27_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_27_19.symm | inr hi => subst hi; exact hst_g11_3_27_36.symm)
    (by decide +kernel)

private theorem hst_g11_3_28_5 : statsWU 256 77 40 = (340860, 49988900, 17035200, 8731400600) := groupStats_256_77_40
private theorem hst_g11_3_28_6 : statsWU 241 66 35 = (241604, 32988483, 10368963, 5406871811) := groupStats_241_66_35
private theorem hst_g11_3_28_19 : statsWU 239 73 35 = (285714, 39192426, 13518006, 6395565384) := groupStats_239_73_35
private theorem hst_g11_3_28_36 : statsWU 277 89 44 = (483345, 77340720, 27883935, 14654539470) := groupStats_277_89_44
private def ivs_g11_3_28 : List AQInterval := [⟨6, 242, 2, 3649177, 4185180, 0, 0, 0⟩, ⟨19, 244, 2, 4185181, 4780096, 3303507425, 2892584067, 0⟩, ⟨5, 265, 2, 4780097, 5415734, 2873397532, 2383093371, 0⟩, ⟨36, 283, 2, 5415735, 6000000, 0, 0, 0⟩]
private def mask_g11_3_28 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 19) || ((i == 36))))
private def pSt_g11_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340860, 49988900, 17035200, 8731400600)
  | 6 => (241604, 32988483, 10368963, 5406871811)
  | 19 => (285714, 39192426, 13518006, 6395565384)
  | 36 => (483345, 77340720, 27883935, 14654539470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_28 : checkProfileCanon false 28 11 3 ivs_g11_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_28) (mask := mask_g11_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_19.symm | inr hi => subst hi; exact hpT_g11_3_36.symm)
    (by intro i hi; unfold mask_g11_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_28_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_28_19.symm | inr hi => subst hi; exact hst_g11_3_28_36.symm)
    (by decide +kernel)

private theorem hst_g11_3_29_5 : statsWU 255 77 40 = (339300, 49589540, 16955380, 8629164440) := groupStats_255_77_40
private theorem hst_g11_3_29_14 : statsWU 245 68 33 = (259488, 36073626, 11466704, 6013177134) := groupStats_245_68_33
private theorem hst_g11_3_29_19 : statsWU 238 73 35 = (284310, 38856870, 13449960, 6315367500) := groupStats_238_73_35
private theorem hst_g11_3_29_36 : statsWU 276 89 44 = (481275, 76767330, 27761460, 14495710440) := groupStats_276_89_44
private def ivs_g11_3_29 : List AQInterval := [⟨14, 245, 2, 3780248, 4259027, 13327012502, 12752852550, 0⟩, ⟨19, 245, 2, 4259028, 4850916, 0, 0, 0⟩, ⟨5, 266, 2, 4850917, 5435861, 6505947704, 6011487028, 0⟩, ⟨36, 283, 2, 5435862, 6000000, 0, 0, 0⟩]
private def mask_g11_3_29 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 19) || ((i == 36))))
private def pSt_g11_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (339300, 49589540, 16955380, 8629164440)
  | 14 => (259488, 36073626, 11466704, 6013177134)
  | 19 => (284310, 38856870, 13449960, 6315367500)
  | 36 => (481275, 76767330, 27761460, 14495710440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_29 : checkProfileCanon false 29 11 3 ivs_g11_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_29) (mask := mask_g11_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_19.symm | inr hi => subst hi; exact hpT_g11_3_36.symm)
    (by intro i hi; unfold mask_g11_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_29_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_29_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_29_19.symm | inr hi => subst hi; exact hst_g11_3_29_36.symm)
    (by decide +kernel)

private theorem hst_g11_3_30_14 : statsWU 244 68 33 = (258264, 35773746, 11411437, 5939706534) := groupStats_244_68_33
private theorem hst_g11_3_30_19 : statsWU 237 73 35 = (282906, 38522718, 13381914, 6235839324) := groupStats_237_73_35
private theorem hst_g11_3_30_36 : statsWU 275 89 44 = (479205, 76196010, 27638985, 14338026120) := groupStats_275_89_44
private theorem hst_g11_3_30_51 : statsWU 270 82 40 = (405490, 62794534, 21576168, 11571358824) := groupStats_270_82_40
private def ivs_g11_3_30 : List AQInterval := [⟨14, 247, 2, 3911319, 4379822, 8667258362, 8193651971, 0⟩, ⟨19, 247, 2, 4379823, 4965858, 0, 0, 0⟩, ⟨51, 277, 2, 4965859, 5595796, 29375479316, 28513232379, 0⟩, ⟨36, 283, 2, 5595797, 6000000, 0, 0, 0⟩]
private def mask_g11_3_30 (i : Nat) : Bool := (i == 14) || ((i == 19) || ((i == 36) || ((i == 51))))
private def pSt_g11_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258264, 35773746, 11411437, 5939706534)
  | 19 => (282906, 38522718, 13381914, 6235839324)
  | 36 => (479205, 76196010, 27638985, 14338026120)
  | 51 => (405490, 62794534, 21576168, 11571358824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_30 : checkProfileCanon false 30 11 3 ivs_g11_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_30) (mask := mask_g11_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_36.symm | inr hi => subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_30_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_30_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_30_36.symm | inr hi => subst hi; exact hst_g11_3_30_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_31_19 : statsWU 236 73 35 = (281502, 38189970, 13313868, 6156978048) := groupStats_236_73_35
private theorem hst_g11_3_31_36 : statsWU 274 89 44 = (477135, 75626760, 27516510, 14181482370) := groupStats_274_89_44
private theorem hst_g11_3_31_54 : statsWU 243 80 40 = (342924, 48288406, 17762840, 8036750054) := groupStats_243_80_40
private def ivs_g11_3_31 : List AQInterval := [⟨19, 244, 2, 4042390, 4623013, 21011383260, 20504321097, 0⟩, ⟨54, 255, 2, 4623014, 5291286, 8532992002, 7902693883, 0⟩, ⟨36, 283, 2, 5291287, 6000000, 12610990622, 11961795922, 0⟩]
private def mask_g11_3_31 (i : Nat) : Bool := (i == 19) || ((i == 36) || ((i == 54)))
private def pSt_g11_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (281502, 38189970, 13313868, 6156978048)
  | 36 => (477135, 75626760, 27516510, 14181482370)
  | 54 => (342924, 48288406, 17762840, 8036750054)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_31 : checkProfileCanon false 31 11 3 ivs_g11_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_31) (mask := mask_g11_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_36.symm | inr hi => subst hi; exact hpT_g11_3_54.symm)
    (by intro i hi; unfold mask_g11_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_31_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_31_36.symm | inr hi => subst hi; exact hst_g11_3_31_54.symm)
    (by decide +kernel)

private theorem hst_g11_3_32_5 : statsWU 252 77 40 = (334620, 48400820, 16715920, 8327226440) := groupStats_252_77_40
private theorem hst_g11_3_32_36 : statsWU 273 89 44 = (475065, 75059580, 27394035, 14026075050) := groupStats_273_89_44
private theorem hst_g11_3_32_51 : statsWU 268 82 40 = (401964, 61844277, 21384042, 11315263681) := groupStats_268_82_40
private def ivs_g11_3_32 : List AQInterval := [⟨5, 255, 2, 4173461, 4481963, 44340465275, 43185742432, 0⟩, ⟨5, 260, 2, 4481964, 5021248, 14003761513, 13350140304, 0⟩, ⟨51, 278, 2, 5021249, 5631418, 33445110500, 32482371045, 0⟩, ⟨36, 283, 2, 5631419, 6000000, 0, 0, 0⟩]
private def mask_g11_3_32 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334620, 48400820, 16715920, 8327226440)
  | 36 => (475065, 75059580, 27394035, 14026075050)
  | 51 => (401964, 61844277, 21384042, 11315263681)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_32 : checkProfileCanon false 32 11 3 ivs_g11_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_32) (mask := mask_g11_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_36.symm | inr hi => subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_32_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_32_36.symm | inr hi => subst hi; exact hst_g11_3_32_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_33_5 : statsWU 251 77 40 = (333060, 48007700, 16636100, 8228160200) := groupStats_251_77_40
private theorem hst_g11_3_33_36 : statsWU 272 89 44 = (472995, 74494470, 27271560, 13871800020) := groupStats_272_89_44
private def ivs_g11_3_33 : List AQInterval := [⟨5, 259, 2, 4304532, 4818334, 35335157177, 34518505891, 0⟩, ⟨5, 265, 2, 4818335, 5368521, 2895518085, 2402729711, 0⟩, ⟨36, 283, 2, 5368522, 6000000, 317304581, 0, 0⟩]
private def mask_g11_3_33 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g11_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333060, 48007700, 16636100, 8228160200)
  | 36 => (472995, 74494470, 27271560, 13871800020)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_33 : checkProfileCanon false 33 11 3 ivs_g11_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_33) (mask := mask_g11_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => subst hi; exact hpT_g11_3_36.symm)
    (by intro i hi; unfold mask_g11_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_33_5.symm | inr hi => subst hi; exact hst_g11_3_33_36.symm)
    (by decide +kernel)

private theorem hst_g11_3_34_5 : statsWU 250 77 40 = (331500, 47616140, 16556280, 8129878640) := groupStats_250_77_40
private theorem hst_g11_3_34_36 : statsWU 271 89 44 = (470925, 73931430, 27149085, 13718653140) := groupStats_271_89_44
private theorem hst_g11_3_34_51 : statsWU 266 82 40 = (398438, 60901072, 21191916, 11062955462) := groupStats_266_82_40
private def ivs_g11_3_34 : List AQInterval := [⟨5, 262, 2, 4435603, 5026431, 28656383797, 27914061586, 0⟩, ⟨51, 277, 2, 5026432, 5588727, 21835106893, 21171230743, 0⟩, ⟨36, 284, 2, 5588728, 6000000, 0, 0, 0⟩]
private def mask_g11_3_34 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331500, 47616140, 16556280, 8129878640)
  | 36 => (470925, 73931430, 27149085, 13718653140)
  | 51 => (398438, 60901072, 21191916, 11062955462)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_34 : checkProfileCanon false 34 11 3 ivs_g11_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_34) (mask := mask_g11_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_36.symm | inr hi => subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_34_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_34_36.symm | inr hi => subst hi; exact hst_g11_3_34_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_35_5 : statsWU 249 77 40 = (329940, 47226140, 16476460, 8032378640) := groupStats_249_77_40
private theorem hst_g11_3_35_36 : statsWU 270 89 44 = (468855, 73370460, 27026610, 13566630270) := groupStats_270_89_44
private def ivs_g11_3_35 : List AQInterval := [⟨5, 264, 2, 4566674, 5187871, 18601448049, 17542113060, 0⟩, ⟨36, 283, 2, 5187872, 5881762, 50978083290, 50105206845, 0⟩, ⟨36, 284, 2, 5881763, 6000000, 0, 0, 0⟩]
private def mask_g11_3_35 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g11_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329940, 47226140, 16476460, 8032378640)
  | 36 => (468855, 73370460, 27026610, 13566630270)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_35 : checkProfileCanon false 35 11 3 ivs_g11_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_35) (mask := mask_g11_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => subst hi; exact hpT_g11_3_36.symm)
    (by intro i hi; unfold mask_g11_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_35_5.symm | inr hi => subst hi; exact hst_g11_3_35_36.symm)
    (by decide +kernel)

private theorem hst_g11_3_36_5 : statsWU 248 77 40 = (328380, 46837700, 16396640, 7935657080) := groupStats_248_77_40
private theorem hst_g11_3_36_36 : statsWU 269 89 44 = (466785, 72811560, 26904135, 13415727270) := groupStats_269_89_44
private def ivs_g11_3_36 : List AQInterval := [⟨5, 265, 2, 4697745, 5334489, 2960191326, 2473196152, 0⟩, ⟨36, 284, 2, 5334490, 6000000, 18721184325, 17966522040, 0⟩]
private def mask_g11_3_36 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g11_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328380, 46837700, 16396640, 7935657080)
  | 36 => (466785, 72811560, 26904135, 13415727270)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_36 : checkProfileCanon false 36 11 3 ivs_g11_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_36) (mask := mask_g11_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => subst hi; exact hpT_g11_3_36.symm)
    (by intro i hi; unfold mask_g11_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_36_5.symm | inr hi => subst hi; exact hst_g11_3_36_36.symm)
    (by decide +kernel)

private theorem hst_g11_3_37_5 : statsWU 247 77 40 = (326820, 46450820, 16316820, 7839710840) := groupStats_247_77_40
private theorem hst_g11_3_37_36 : statsWU 268 89 44 = (464715, 72254730, 26781660, 13265940000) := groupStats_268_89_44
private def ivs_g11_3_37 : List AQInterval := [⟨5, 267, 2, 4828816, 5425764, 0, 0, 0⟩, ⟨36, 284, 2, 5425765, 6000000, 0, 0, 0⟩]
private def mask_g11_3_37 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g11_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (326820, 46450820, 16316820, 7839710840)
  | 36 => (464715, 72254730, 26781660, 13265940000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_37 : checkProfileCanon false 37 11 3 ivs_g11_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_37) (mask := mask_g11_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_5.symm | inr hi => subst hi; exact hpT_g11_3_36.symm)
    (by intro i hi; unfold mask_g11_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_37_5.symm | inr hi => subst hi; exact hst_g11_3_37_36.symm)
    (by decide +kernel)

private theorem hst_g11_3_38_51 : statsWU 262 82 40 = (391386, 59035818, 20807664, 10569586964) := groupStats_262_82_40
private def ivs_g11_3_38 : List AQInterval := [⟨51, 277, 2, 4959887, 5466581, 41390234716, 40533189239, 0⟩, ⟨51, 283, 2, 5466582, 6000000, 0, 0, 0⟩]
private def mask_g11_3_38 (i : Nat) : Bool := (i == 51)
private def pSt_g11_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (391386, 59035818, 20807664, 10569586964)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_38 : checkProfileCanon false 38 11 3 ivs_g11_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_38) (mask := mask_g11_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_38_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_39_51 : statsWU 261 82 40 = (389623, 58573912, 20711601, 10448567592) := groupStats_261_82_40
private def ivs_g11_3_39 : List AQInterval := [⟨51, 280, 2, 5090958, 5692156, 33786271879, 32546818964, 0⟩, ⟨51, 283, 2, 5692157, 6000000, 0, 0, 0⟩]
private def mask_g11_3_39 (i : Nat) : Bool := (i == 51)
private def pSt_g11_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389623, 58573912, 20711601, 10448567592)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_39 : checkProfileCanon false 39 11 3 ivs_g11_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_39) (mask := mask_g11_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_39_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_40_51 : statsWU 260 82 40 = (387860, 58113769, 20615538, 10328470269) := groupStats_260_82_40
private def ivs_g11_3_40 : List AQInterval := [⟨51, 282, 2, 5222029, 5880207, 20024147468, 19005404613, 0⟩, ⟨51, 283, 2, 5880208, 6000000, 0, 0, 0⟩]
private def mask_g11_3_40 (i : Nat) : Bool := (i == 51)
private def pSt_g11_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (387860, 58113769, 20615538, 10328470269)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_40 : checkProfileCanon false 40 11 3 ivs_g11_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_40) (mask := mask_g11_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_40_51.symm)
    (by decide +kernel)

private theorem hst_g11_3_41_51 : statsWU 259 82 40 = (386097, 57655389, 20519475, 10209291469) := groupStats_259_82_40
private def ivs_g11_3_41 : List AQInterval := [⟨51, 283, 2, 5353100, 6000000, 2121941839, 1550422341, 0⟩]
private def mask_g11_3_41 (i : Nat) : Bool := (i == 51)
private def pSt_g11_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386097, 57655389, 20519475, 10209291469)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_41 : checkProfileCanon false 41 11 3 ivs_g11_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_41) (mask := mask_g11_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_51.symm)
    (by intro i hi; unfold mask_g11_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_41_51.symm)
    (by decide +kernel)

theorem groupLo_11_3_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 11 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g11_3_8, hpr_g11_3_8⟩
  | 9 => exact ⟨ivs_g11_3_9, hpr_g11_3_9⟩
  | 10 => exact ⟨ivs_g11_3_10, hpr_g11_3_10⟩
  | 11 => exact ⟨ivs_g11_3_11, hpr_g11_3_11⟩
  | 12 => exact ⟨ivs_g11_3_12, hpr_g11_3_12⟩
  | 13 => exact ⟨ivs_g11_3_13, hpr_g11_3_13⟩
  | 14 => exact ⟨ivs_g11_3_14, hpr_g11_3_14⟩
  | 15 => exact ⟨ivs_g11_3_15, hpr_g11_3_15⟩
  | 16 => exact ⟨ivs_g11_3_16, hpr_g11_3_16⟩
  | 17 => exact ⟨ivs_g11_3_17, hpr_g11_3_17⟩
  | 18 => exact ⟨ivs_g11_3_18, hpr_g11_3_18⟩
  | 19 => exact ⟨ivs_g11_3_19, hpr_g11_3_19⟩
  | 20 => exact ⟨ivs_g11_3_20, hpr_g11_3_20⟩
  | 21 => exact ⟨ivs_g11_3_21, hpr_g11_3_21⟩
  | 22 => exact ⟨ivs_g11_3_22, hpr_g11_3_22⟩
  | 23 => exact ⟨ivs_g11_3_23, hpr_g11_3_23⟩
  | 24 => exact ⟨ivs_g11_3_24, hpr_g11_3_24⟩
  | 25 => exact ⟨ivs_g11_3_25, hpr_g11_3_25⟩
  | 26 => exact ⟨ivs_g11_3_26, hpr_g11_3_26⟩
  | 27 => exact ⟨ivs_g11_3_27, hpr_g11_3_27⟩
  | 28 => exact ⟨ivs_g11_3_28, hpr_g11_3_28⟩
  | 29 => exact ⟨ivs_g11_3_29, hpr_g11_3_29⟩
  | 30 => exact ⟨ivs_g11_3_30, hpr_g11_3_30⟩
  | 31 => exact ⟨ivs_g11_3_31, hpr_g11_3_31⟩
  | 32 => exact ⟨ivs_g11_3_32, hpr_g11_3_32⟩
  | 33 => exact ⟨ivs_g11_3_33, hpr_g11_3_33⟩
  | 34 => exact ⟨ivs_g11_3_34, hpr_g11_3_34⟩
  | 35 => exact ⟨ivs_g11_3_35, hpr_g11_3_35⟩
  | 36 => exact ⟨ivs_g11_3_36, hpr_g11_3_36⟩
  | 37 => exact ⟨ivs_g11_3_37, hpr_g11_3_37⟩
  | 38 => exact ⟨ivs_g11_3_38, hpr_g11_3_38⟩
  | 39 => exact ⟨ivs_g11_3_39, hpr_g11_3_39⟩
  | 40 => exact ⟨ivs_g11_3_40, hpr_g11_3_40⟩
  | 41 => exact ⟨ivs_g11_3_41, hpr_g11_3_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
