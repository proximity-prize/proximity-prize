import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup5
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

private abbrev pB_g11_2_2 := baseRank_59_32
private abbrev pT_g11_2_2 := tailRank_59_32
private theorem hpT_g11_2_2 : buildWUTables 59 32 = (pB_g11_2_2, pT_g11_2_2) := rank_eq_59_32
private abbrev pB_g11_2_4 := baseRank_63_34
private abbrev pT_g11_2_4 := tailRank_63_34
private theorem hpT_g11_2_4 : buildWUTables 63 34 = (pB_g11_2_4, pT_g11_2_4) := rank_eq_63_34
private abbrev pB_g11_2_5 := baseRank_77_41
private abbrev pT_g11_2_5 := tailRank_77_41
private theorem hpT_g11_2_5 : buildWUTables 77 41 = (pB_g11_2_5, pT_g11_2_5) := rank_eq_77_41
private abbrev pB_g11_2_6 := baseRank_66_36
private abbrev pT_g11_2_6 := tailRank_66_36
private theorem hpT_g11_2_6 : buildWUTables 66 36 = (pB_g11_2_6, pT_g11_2_6) := rank_eq_66_36
private abbrev pB_g11_2_14 := baseRank_68_34
private abbrev pT_g11_2_14 := tailRank_68_34
private theorem hpT_g11_2_14 : buildWUTables 68 34 = (pB_g11_2_14, pT_g11_2_14) := rank_eq_68_34
private abbrev pB_g11_2_15 := baseRank_54_27
private abbrev pT_g11_2_15 := tailRank_54_27
private theorem hpT_g11_2_15 : buildWUTables 54 27 = (pB_g11_2_15, pT_g11_2_15) := rank_eq_54_27
private abbrev pB_g11_2_19 := baseRank_73_36
private abbrev pT_g11_2_19 := tailRank_73_36
private theorem hpT_g11_2_19 : buildWUTables 73 36 = (pB_g11_2_19, pT_g11_2_19) := rank_eq_73_36
private abbrev pB_g11_2_36 := baseRank_89_45
private abbrev pT_g11_2_36 := tailRank_89_45
private theorem hpT_g11_2_36 : buildWUTables 89 45 = (pB_g11_2_36, pT_g11_2_36) := rank_eq_89_45
private abbrev pB_g11_2_39 := baseRank_52_26
private abbrev pT_g11_2_39 := tailRank_52_26
private theorem hpT_g11_2_39 : buildWUTables 52 26 = (pB_g11_2_39, pT_g11_2_39) := rank_eq_52_26
private abbrev pB_g11_2_40 := baseRank_63_32
private abbrev pT_g11_2_40 := tailRank_63_32
private theorem hpT_g11_2_40 : buildWUTables 63 32 = (pB_g11_2_40, pT_g11_2_40) := rank_eq_63_32
private abbrev pB_g11_2_51 := baseRank_82_41
private abbrev pT_g11_2_51 := tailRank_82_41
private theorem hpT_g11_2_51 : buildWUTables 82 41 = (pB_g11_2_51, pT_g11_2_51) := rank_eq_82_41
private abbrev pB_g11_2_54 := baseRank_80_41
private abbrev pT_g11_2_54 := tailRank_80_41
private theorem hpT_g11_2_54 : buildWUTables 80 41 = (pB_g11_2_54, pT_g11_2_54) := rank_eq_80_41
private abbrev pB_g11_2_58 := baseRank_80_40
private abbrev pT_g11_2_58 := tailRank_80_40
private theorem hpT_g11_2_58 : buildWUTables 80 40 = (pB_g11_2_58, pT_g11_2_58) := rank_eq_80_40
private def pTbl_g11_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (pB_g11_2_2, pT_g11_2_2)
  | 4 => (pB_g11_2_4, pT_g11_2_4)
  | 5 => (pB_g11_2_5, pT_g11_2_5)
  | 6 => (pB_g11_2_6, pT_g11_2_6)
  | 14 => (pB_g11_2_14, pT_g11_2_14)
  | 15 => (pB_g11_2_15, pT_g11_2_15)
  | 19 => (pB_g11_2_19, pT_g11_2_19)
  | 36 => (pB_g11_2_36, pT_g11_2_36)
  | 39 => (pB_g11_2_39, pT_g11_2_39)
  | 40 => (pB_g11_2_40, pT_g11_2_40)
  | 51 => (pB_g11_2_51, pT_g11_2_51)
  | 54 => (pB_g11_2_54, pT_g11_2_54)
  | 58 => (pB_g11_2_58, pT_g11_2_58)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g11_2_9_5 : statsWU 275 77 41 = (370500, 57873140, 18551780, 10829497640) := groupStats_275_77_41
private theorem hst_g11_2_9_36 : statsWU 296 89 45 = (522675, 88628430, 30210960, 17895292140) := groupStats_296_89_45
private theorem hst_g11_2_9_51 : statsWU 291 82 41 = (442764, 73239663, 23614073, 14504323743) := groupStats_291_82_41
private def ivs_g11_2_9 : List AQInterval := [⟨5, 242, 3, 1158828, 2123807, 26589166782, 25781856022, 0⟩, ⟨51, 261, 3, 2123808, 2747265, 2411363445, 1317712866, 0⟩, ⟨36, 274, 3, 2747266, 3257823, 0, 0, 0⟩, ⟨5, 247, 2, 3257824, 4085129, 91793639813, 91088197755, 0⟩, ⟨5, 263, 2, 4085130, 6000000, 0, 0, 0⟩]
private def mask_g11_2_9 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (370500, 57873140, 18551780, 10829497640)
  | 36 => (522675, 88628430, 30210960, 17895292140)
  | 51 => (442764, 73239663, 23614073, 14504323743)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_9 : checkProfileCanon false 9 11 2 ivs_g11_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_9) (mask := mask_g11_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_36.symm | inr hi => subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_9_36.symm | inr hi => subst hi; exact hst_g11_2_9_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_10_5 : statsWU 274 77 41 = (368940, 57444140, 18471960, 10711522640) := groupStats_274_77_41
private theorem hst_g11_2_10_36 : statsWU 295 89 45 = (520605, 88015710, 30088485, 17713927020) := groupStats_295_89_45
private theorem hst_g11_2_10_51 : statsWU 290 82 41 = (441000, 72726339, 23517928, 14354946459) := groupStats_290_82_41
private def ivs_g11_2_10 : List AQInterval := [⟨5, 244, 3, 1289899, 2251273, 11224280371, 10509005669, 0⟩, ⟨51, 263, 3, 2251274, 2827894, 0, 0, 0⟩, ⟨36, 276, 3, 2827895, 3338024, 0, 0, 0⟩, ⟨5, 247, 2, 3338025, 4024663, 89325755104, 88707853298, 0⟩, ⟨5, 216, 1, 4024664, 6000000, 0, 0, 0⟩]
private def mask_g11_2_10 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (368940, 57444140, 18471960, 10711522640)
  | 36 => (520605, 88015710, 30088485, 17713927020)
  | 51 => (441000, 72726339, 23517928, 14354946459)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_10 : checkProfileCanon false 10 11 2 ivs_g11_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_10) (mask := mask_g11_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_36.symm | inr hi => subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_10_36.symm | inr hi => subst hi; exact hst_g11_2_10_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_11_5 : statsWU 273 77 41 = (367380, 57016700, 18392140, 10594404080) := groupStats_273_77_41
private theorem hst_g11_2_11_36 : statsWU 294 89 45 = (518535, 87405060, 29966010, 17533785270) := groupStats_294_89_45
private theorem hst_g11_2_11_51 : statsWU 289 82 41 = (439236, 72214779, 23421783, 14206594059) := groupStats_289_82_41
private def ivs_g11_2_11 : List AQInterval := [⟨5, 246, 3, 1420970, 2345565, 0, 0, 0⟩, ⟨51, 265, 3, 2345566, 2897448, 0, 0, 0⟩, ⟨36, 277, 3, 2897449, 3370482, 0, 0, 0⟩, ⟨36, 284, 3, 3370483, 3533357, 0, 0, 0⟩, ⟨5, 250, 2, 3533358, 4267890, 79125029336, 78498972644, 0⟩, ⟨5, 216, 1, 4267891, 6000000, 0, 0, 0⟩]
private def mask_g11_2_11 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (367380, 57016700, 18392140, 10594404080)
  | 36 => (518535, 87405060, 29966010, 17533785270)
  | 51 => (439236, 72214779, 23421783, 14206594059)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_11 : checkProfileCanon false 11 11 2 ivs_g11_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_11) (mask := mask_g11_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_36.symm | inr hi => subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_11_36.symm | inr hi => subst hi; exact hst_g11_2_11_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_12_2 : statsWU 247 59 32 = (203205, 28021055, 7814790, 4688130155) := groupStats_247_59_32
private theorem hst_g11_2_12_5 : statsWU 272 77 41 = (365820, 56590820, 18312320, 10478138840) := groupStats_272_77_41
private theorem hst_g11_2_12_6 : statsWU 257 66 36 = (260100, 37603235, 11179795, 6558645475) := groupStats_257_66_36
private theorem hst_g11_2_12_39 : statsWU 205 52 26 = (131220, 15111684, 4439448, 2102535144) := groupStats_205_52_26
private def ivs_g11_2_12 : List AQInterval := [⟨39, 185, 2, 1552041, 2542517, 1486065080, 1302708956, 0⟩, ⟨2, 222, 2, 2542518, 3338122, 2701607265, 2380071418, 0⟩, ⟨6, 238, 2, 3338123, 4190287, 4202499502, 3852423966, 0⟩, ⟨5, 222, 1, 4190288, 6000000, 0, 0, 0⟩]
private def mask_g11_2_12 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 39))))
private def pSt_g11_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (203205, 28021055, 7814790, 4688130155)
  | 5 => (365820, 56590820, 18312320, 10478138840)
  | 6 => (260100, 37603235, 11179795, 6558645475)
  | 39 => (131220, 15111684, 4439448, 2102535144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_12 : checkProfileCanon false 12 11 2 ivs_g11_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_12) (mask := mask_g11_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_6.symm | inr hi => subst hi; exact hpT_g11_2_39.symm)
    (by intro i hi; unfold mask_g11_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_12_6.symm | inr hi => subst hi; exact hst_g11_2_12_39.symm)
    (by decide +kernel)

private theorem hst_g11_2_13_4 : statsWU 246 63 34 = (227568, 31482176, 9334160, 5255954704) := groupStats_246_63_34
private theorem hst_g11_2_13_5 : statsWU 271 77 41 = (364260, 56166500, 18232500, 10362723800) := groupStats_271_77_41
private theorem hst_g11_2_13_6 : statsWU 256 66 36 = (258944, 37306143, 11129118, 6482292831) := groupStats_256_66_36
private theorem hst_g11_2_13_15 : statsWU 210 54 27 = (144256, 17043180, 5067720, 2429949788) := groupStats_210_54_27
private def ivs_g11_2_13 : List AQInterval := [⟨15, 190, 2, 1683112, 2641812, 7515717641, 7285407477, 0⟩, ⟨4, 222, 2, 2641813, 3407387, 16406236952, 16005599202, 0⟩, ⟨6, 239, 2, 3407388, 4235114, 4737771287, 4388604393, 0⟩, ⟨5, 227, 1, 4235115, 6000000, 249298175117, 249013442173, 0⟩]
private def mask_g11_2_13 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 6) || ((i == 15))))
private def pSt_g11_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (227568, 31482176, 9334160, 5255954704)
  | 5 => (364260, 56166500, 18232500, 10362723800)
  | 6 => (258944, 37306143, 11129118, 6482292831)
  | 15 => (144256, 17043180, 5067720, 2429949788)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_13 : checkProfileCanon false 13 11 2 ivs_g11_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_13) (mask := mask_g11_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_6.symm | inr hi => subst hi; exact hpT_g11_2_15.symm)
    (by intro i hi; unfold mask_g11_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_13_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_13_6.symm | inr hi => subst hi; exact hst_g11_2_13_15.symm)
    (by decide +kernel)

private theorem hst_g11_2_14_4 : statsWU 245 63 34 = (226512, 31222400, 9289984, 5192049808) := groupStats_245_63_34
private theorem hst_g11_2_14_5 : statsWU 270 77 41 = (362700, 55743740, 18152680, 10248155840) := groupStats_270_77_41
private theorem hst_g11_2_14_6 : statsWU 255 66 36 = (257788, 37010207, 11078441, 6406533215) := groupStats_255_66_36
private theorem hst_g11_2_14_15 : statsWU 209 54 27 = (143472, 16878540, 5039622, 2395375388) := groupStats_209_54_27
private theorem hst_g11_2_14_36 : statsWU 291 89 45 = (512325, 85585530, 29598585, 17000658840) := groupStats_291_89_45
private def ivs_g11_2_14 : List AQInterval := [⟨15, 191, 2, 1814183, 2745962, 1641181022, 1436689898, 0⟩, ⟨4, 223, 2, 2745963, 3502728, 9588898184, 9239978629, 0⟩, ⟨6, 240, 2, 3502729, 4309880, 0, 0, 0⟩, ⟨36, 273, 2, 4309881, 5592916, 46949130403, 46246002013, 0⟩, ⟨5, 271, 2, 5592917, 6000000, 0, 0, 0⟩]
private def mask_g11_2_14 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 6) || ((i == 15) || ((i == 36)))))
private def pSt_g11_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (226512, 31222400, 9289984, 5192049808)
  | 5 => (362700, 55743740, 18152680, 10248155840)
  | 6 => (257788, 37010207, 11078441, 6406533215)
  | 15 => (143472, 16878540, 5039622, 2395375388)
  | 36 => (512325, 85585530, 29598585, 17000658840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_14 : checkProfileCanon false 14 11 2 ivs_g11_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_14) (mask := mask_g11_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_15.symm | inr hi => subst hi; exact hpT_g11_2_36.symm)
    (by intro i hi; unfold mask_g11_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_14_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_14_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_14_15.symm | inr hi => subst hi; exact hst_g11_2_14_36.symm)
    (by decide +kernel)

private theorem hst_g11_2_15_2 : statsWU 244 59 32 = (200415, 27334715, 7705515, 4519288655) := groupStats_244_59_32
private theorem hst_g11_2_15_4 : statsWU 244 63 34 = (225456, 30963680, 9245808, 5128663408) := groupStats_244_63_34
private theorem hst_g11_2_15_5 : statsWU 269 77 41 = (361140, 55322540, 18072860, 10134431840) := groupStats_269_77_41
private theorem hst_g11_2_15_14 : statsWU 259 68 34 = (276850, 40433575, 12255810, 7111795075) := groupStats_259_68_34
private theorem hst_g11_2_15_36 : statsWU 290 89 45 = (510255, 84983160, 29476110, 16825369170) := groupStats_290_89_45
private def ivs_g11_2_15 : List AQInterval := [⟨2, 217, 2, 1945254, 2829340, 25598872394, 25194912345, 0⟩, ⟨4, 224, 2, 2829341, 3570573, 6886825336, 6530730202, 0⟩, ⟨14, 243, 2, 3570574, 4354706, 12358584312, 11927301451, 0⟩, ⟨36, 275, 2, 4354707, 5295317, 128915472385, 128215180238, 0⟩, ⟨5, 273, 2, 5295318, 6000000, 0, 0, 0⟩]
private def mask_g11_2_15 (i : Nat) : Bool := (i == 2) || ((i == 4) || ((i == 5) || ((i == 14) || ((i == 36)))))
private def pSt_g11_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (200415, 27334715, 7705515, 4519288655)
  | 4 => (225456, 30963680, 9245808, 5128663408)
  | 5 => (361140, 55322540, 18072860, 10134431840)
  | 14 => (276850, 40433575, 12255810, 7111795075)
  | 36 => (510255, 84983160, 29476110, 16825369170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_15 : checkProfileCanon false 15 11 2 ivs_g11_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_15) (mask := mask_g11_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_14.symm | inr hi => subst hi; exact hpT_g11_2_36.symm)
    (by intro i hi; unfold mask_g11_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_15_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_15_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_15_14.symm | inr hi => subst hi; exact hst_g11_2_15_36.symm)
    (by decide +kernel)

private theorem hst_g11_2_16_2 : statsWU 243 59 32 = (199485, 27107795, 7669090, 4463920175) := groupStats_243_59_32
private theorem hst_g11_2_16_4 : statsWU 243 63 34 = (224400, 30706016, 9201632, 5065793392) := groupStats_243_63_34
private theorem hst_g11_2_16_5 : statsWU 268 77 41 = (359580, 54902900, 17993040, 10021548680) := groupStats_268_77_41
private theorem hst_g11_2_16_14 : statsWU 258 68 34 = (275625, 40116300, 12200475, 7029620850) := groupStats_258_68_34
private theorem hst_g11_2_16_36 : statsWU 289 89 45 = (508185, 84382860, 29353635, 16651282170) := groupStats_289_89_45
private def ivs_g11_2_16 : List AQInterval := [⟨2, 219, 2, 2076325, 2973793, 20667964919, 20314820565, 0⟩, ⟨4, 226, 2, 2973794, 3708690, 3111484882, 2800717589, 0⟩, ⟨14, 245, 2, 3708691, 4495478, 8374224000, 7949152131, 0⟩, ⟨36, 276, 2, 4495479, 5407665, 106569931857, 105878995628, 0⟩, ⟨5, 220, 1, 5407666, 6000000, 0, 0, 0⟩]
private def mask_g11_2_16 (i : Nat) : Bool := (i == 2) || ((i == 4) || ((i == 5) || ((i == 14) || ((i == 36)))))
private def pSt_g11_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (199485, 27107795, 7669090, 4463920175)
  | 4 => (224400, 30706016, 9201632, 5065793392)
  | 5 => (359580, 54902900, 17993040, 10021548680)
  | 14 => (275625, 40116300, 12200475, 7029620850)
  | 36 => (508185, 84382860, 29353635, 16651282170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_16 : checkProfileCanon false 16 11 2 ivs_g11_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_16) (mask := mask_g11_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_14.symm | inr hi => subst hi; exact hpT_g11_2_36.symm)
    (by intro i hi; unfold mask_g11_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_16_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_16_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_16_14.symm | inr hi => subst hi; exact hst_g11_2_16_36.symm)
    (by decide +kernel)

private theorem hst_g11_2_17_2 : statsWU 242 59 32 = (198555, 26881805, 7632665, 4409004605) := groupStats_242_59_32
private theorem hst_g11_2_17_5 : statsWU 267 77 41 = (358020, 54484820, 17913220, 9909503240) := groupStats_267_77_41
private theorem hst_g11_2_17_19 : statsWU 250 73 36 = (301587, 43037660, 14297614, 7333194058) := groupStats_250_73_36
private theorem hst_g11_2_17_36 : statsWU 288 89 45 = (506115, 83784630, 29231160, 16478393700) := groupStats_288_89_45
private theorem hst_g11_2_17_40 : statsWU 238 63 32 = (219120, 29433536, 8980752, 4759115152) := groupStats_238_63_32
private def ivs_g11_2_17 : List AQInterval := [⟨2, 221, 2, 2207396, 3094084, 16946479301, 16562529161, 0⟩, ⟨40, 224, 2, 3094085, 3800968, 0, 0, 0⟩, ⟨19, 241, 2, 3800969, 4576454, 32293251372, 31732926559, 0⟩, ⟨36, 277, 2, 4576455, 5404770, 113451602641, 112609029391, 0⟩, ⟨5, 222, 1, 5404771, 6000000, 0, 0, 0⟩]
private def mask_g11_2_17 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 19) || ((i == 36) || ((i == 40)))))
private def pSt_g11_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198555, 26881805, 7632665, 4409004605)
  | 5 => (358020, 54484820, 17913220, 9909503240)
  | 19 => (301587, 43037660, 14297614, 7333194058)
  | 36 => (506115, 83784630, 29231160, 16478393700)
  | 40 => (219120, 29433536, 8980752, 4759115152)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_17 : checkProfileCanon false 17 11 2 ivs_g11_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_17) (mask := mask_g11_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_36.symm | inr hi => subst hi; exact hpT_g11_2_40.symm)
    (by intro i hi; unfold mask_g11_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_17_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_17_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_17_36.symm | inr hi => subst hi; exact hst_g11_2_17_40.symm)
    (by decide +kernel)

private theorem hst_g11_2_18_2 : statsWU 241 59 32 = (197625, 26656745, 7596240, 4354540085) := groupStats_241_59_32
private theorem hst_g11_2_18_5 : statsWU 266 77 41 = (356460, 54068300, 17833400, 9798292400) := groupStats_266_77_41
private theorem hst_g11_2_18_6 : statsWU 251 66 36 = (253164, 35838023, 10875733, 6109378791) := groupStats_251_66_36
private theorem hst_g11_2_18_19 : statsWU 249 73 36 = (300181, 42686160, 14229423, 7245319058) := groupStats_249_73_36
private theorem hst_g11_2_18_36 : statsWU 287 89 45 = (504045, 83188470, 29108685, 16306699620) := groupStats_287_89_45
private def ivs_g11_2_18 : List AQInterval := [⟨2, 222, 2, 2338467, 3203742, 9628847518, 9263683995, 0⟩, ⟨6, 235, 2, 3203743, 3890979, 11191994949, 10788706220, 0⟩, ⟨19, 242, 2, 3890980, 4680459, 23784766126, 23165431041, 0⟩, ⟨36, 278, 2, 4680460, 5471327, 104848307796, 103652031712, 0⟩, ⟨5, 225, 1, 5471328, 6000000, 0, 0, 0⟩]
private def mask_g11_2_18 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 19) || ((i == 36)))))
private def pSt_g11_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (197625, 26656745, 7596240, 4354540085)
  | 5 => (356460, 54068300, 17833400, 9798292400)
  | 6 => (253164, 35838023, 10875733, 6109378791)
  | 19 => (300181, 42686160, 14229423, 7245319058)
  | 36 => (504045, 83188470, 29108685, 16306699620)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_18 : checkProfileCanon false 18 11 2 ivs_g11_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_18) (mask := mask_g11_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_19.symm | inr hi => subst hi; exact hpT_g11_2_36.symm)
    (by intro i hi; unfold mask_g11_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_18_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_18_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_18_19.symm | inr hi => subst hi; exact hst_g11_2_18_36.symm)
    (by decide +kernel)

private theorem hst_g11_2_19_2 : statsWU 240 59 32 = (196695, 26432615, 7559815, 4300524755) := groupStats_240_59_32
private theorem hst_g11_2_19_5 : statsWU 265 77 41 = (354900, 53653340, 17753580, 9687913040) := groupStats_265_77_41
private theorem hst_g11_2_19_6 : statsWU 250 66 36 = (252008, 35547867, 10825056, 6036549635) := groupStats_250_66_36
private theorem hst_g11_2_19_19 : statsWU 248 73 36 = (298775, 42336066, 14161232, 7158145652) := groupStats_248_73_36
private theorem hst_g11_2_19_36 : statsWU 286 89 45 = (501975, 82594380, 28986210, 16136195790) := groupStats_286_89_45
private def ivs_g11_2_19 : List AQInterval := [⟨2, 224, 2, 2469538, 3295293, 7194801104, 6880864726, 0⟩, ⟨6, 236, 2, 3295294, 3973977, 6091679274, 5741789813, 0⟩, ⟨19, 243, 2, 3973978, 4765840, 18239074831, 17754022000, 0⟩, ⟨36, 279, 2, 4765841, 5523273, 101940857282, 100929954397, 0⟩, ⟨5, 228, 1, 5523274, 6000000, 0, 0, 0⟩]
private def mask_g11_2_19 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 19) || ((i == 36)))))
private def pSt_g11_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (196695, 26432615, 7559815, 4300524755)
  | 5 => (354900, 53653340, 17753580, 9687913040)
  | 6 => (252008, 35547867, 10825056, 6036549635)
  | 19 => (298775, 42336066, 14161232, 7158145652)
  | 36 => (501975, 82594380, 28986210, 16136195790)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_19 : checkProfileCanon false 19 11 2 ivs_g11_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_19) (mask := mask_g11_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_19.symm | inr hi => subst hi; exact hpT_g11_2_36.symm)
    (by intro i hi; unfold mask_g11_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_19_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_19_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_19_19.symm | inr hi => subst hi; exact hst_g11_2_19_36.symm)
    (by decide +kernel)

private theorem hst_g11_2_20_2 : statsWU 239 59 32 = (195765, 26209415, 7523390, 4246956755) := groupStats_239_59_32
private theorem hst_g11_2_20_5 : statsWU 264 77 41 = (353340, 53239940, 17673760, 9578362040) := groupStats_264_77_41
private theorem hst_g11_2_20_6 : statsWU 249 66 36 = (250852, 35258867, 10774379, 5964299635) := groupStats_249_66_36
private theorem hst_g11_2_20_19 : statsWU 247 73 36 = (297369, 41987378, 14093041, 7071671028) := groupStats_247_73_36
private theorem hst_g11_2_20_51 : statsWU 280 82 41 = (423360, 67690119, 22556478, 12916960119) := groupStats_280_82_41
private def ivs_g11_2_20 : List AQInterval := [⟨2, 225, 2, 2600609, 3384123, 978376354, 704684467, 0⟩, ⟨6, 237, 2, 3384124, 4039245, 2841108006, 2492133636, 0⟩, ⟨19, 243, 2, 4039246, 4819081, 4825028167, 4416760798, 0⟩, ⟨51, 276, 2, 4819082, 5562875, 39728669919, 38983608042, 0⟩, ⟨5, 232, 1, 5562876, 6000000, 0, 0, 0⟩]
private def mask_g11_2_20 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 19) || ((i == 51)))))
private def pSt_g11_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (195765, 26209415, 7523390, 4246956755)
  | 5 => (353340, 53239940, 17673760, 9578362040)
  | 6 => (250852, 35258867, 10774379, 5964299635)
  | 19 => (297369, 41987378, 14093041, 7071671028)
  | 51 => (423360, 67690119, 22556478, 12916960119)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_20 : checkProfileCanon false 20 11 2 ivs_g11_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_20) (mask := mask_g11_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_19.symm | inr hi => subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_20_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_20_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_20_19.symm | inr hi => subst hi; exact hst_g11_2_20_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_21_4 : statsWU 238 63 34 = (219120, 29433536, 8980752, 4759115152) := groupStats_238_63_34
private theorem hst_g11_2_21_5 : statsWU 263 77 41 = (351780, 52828100, 17593940, 9469636280) := groupStats_263_77_41
private theorem hst_g11_2_21_6 : statsWU 248 66 36 = (249696, 34971023, 10723702, 5892626479) := groupStats_248_66_36
private theorem hst_g11_2_21_19 : statsWU 246 73 36 = (295963, 41640096, 14024850, 6985892374) := groupStats_246_73_36
private theorem hst_g11_2_21_51 : statsWU 279 82 41 = (421596, 67196199, 22460333, 12778662519) := groupStats_279_82_41
private def ivs_g11_2_21 : List AQInterval := [⟨4, 226, 2, 2731680, 3483423, 21214313305, 20788750634, 0⟩, ⟨6, 238, 2, 3483424, 4103101, 0, 0, 0⟩, ⟨19, 244, 2, 4103102, 4882194, 3943940252, 3533991835, 0⟩, ⟨51, 277, 2, 4882195, 5631176, 37961606424, 37178098448, 0⟩, ⟨5, 235, 1, 5631177, 6000000, 176190896546, 175919324670, 0⟩]
private def mask_g11_2_21 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 6) || ((i == 19) || ((i == 51)))))
private def pSt_g11_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (219120, 29433536, 8980752, 4759115152)
  | 5 => (351780, 52828100, 17593940, 9469636280)
  | 6 => (249696, 34971023, 10723702, 5892626479)
  | 19 => (295963, 41640096, 14024850, 6985892374)
  | 51 => (421596, 67196199, 22460333, 12778662519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_21 : checkProfileCanon false 21 11 2 ivs_g11_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_21) (mask := mask_g11_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_19.symm | inr hi => subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_21_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_21_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_21_19.symm | inr hi => subst hi; exact hst_g11_2_21_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_22_4 : statsWU 237 63 34 = (218064, 29182208, 8936576, 4699299088) := groupStats_237_63_34
private theorem hst_g11_2_22_5 : statsWU 262 77 41 = (350220, 52417820, 17514120, 9361732640) := groupStats_262_77_41
private theorem hst_g11_2_22_6 : statsWU 247 66 36 = (248540, 34684335, 10673025, 5821527855) := groupStats_247_66_36
private theorem hst_g11_2_22_19 : statsWU 245 73 36 = (294557, 41294220, 13956659, 6900806878) := groupStats_245_73_36
private theorem hst_g11_2_22_36 : statsWU 283 89 45 = (495765, 80824530, 28618785, 15631784400) := groupStats_283_89_45
private def ivs_g11_2_22 : List AQInterval := [⟨4, 227, 2, 2862751, 3610931, 11931324389, 11570598968, 0⟩, ⟨6, 240, 2, 3610932, 4209054, 0, 0, 0⟩, ⟨19, 246, 2, 4209055, 4982039, 7568604000, 7068836797, 0⟩, ⟨36, 281, 2, 4982040, 5762396, 65627954583, 64676394606, 0⟩, ⟨5, 236, 1, 5762397, 6000000, 204945154628, 204666411017, 0⟩]
private def mask_g11_2_22 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 6) || ((i == 19) || ((i == 36)))))
private def pSt_g11_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (218064, 29182208, 8936576, 4699299088)
  | 5 => (350220, 52417820, 17514120, 9361732640)
  | 6 => (248540, 34684335, 10673025, 5821527855)
  | 19 => (294557, 41294220, 13956659, 6900806878)
  | 36 => (495765, 80824530, 28618785, 15631784400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_22 : checkProfileCanon false 22 11 2 ivs_g11_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_22) (mask := mask_g11_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_19.symm | inr hi => subst hi; exact hpT_g11_2_36.symm)
    (by intro i hi; unfold mask_g11_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_22_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_22_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_22_19.symm | inr hi => subst hi; exact hst_g11_2_22_36.symm)
    (by decide +kernel)

private theorem hst_g11_2_23_4 : statsWU 236 63 34 = (217008, 28931936, 8892400, 4639984624) := groupStats_236_63_34
private theorem hst_g11_2_23_5 : statsWU 261 77 41 = (348660, 52009100, 17434300, 9254648000) := groupStats_261_77_41
private theorem hst_g11_2_23_14 : statsWU 251 68 34 = (267050, 37929675, 11813130, 6471997175) := groupStats_251_68_34
private theorem hst_g11_2_23_19 : statsWU 244 73 36 = (293151, 40949750, 13888468, 6816411728) := groupStats_244_73_36
private theorem hst_g11_2_23_36 : statsWU 282 89 45 = (493695, 80238720, 28496310, 15466000170) := groupStats_282_89_45
private def ivs_g11_2_23 : List AQInterval := [⟨4, 229, 2, 2993822, 3718022, 8168598026, 7787830580, 0⟩, ⟨14, 244, 2, 3718023, 4308981, 14089566596, 13571578799, 0⟩, ⟨19, 247, 2, 4308982, 5072133, 0, 0, 0⟩, ⟨36, 283, 2, 5072134, 5894496, 68460686283, 67411604539, 0⟩, ⟨5, 238, 1, 5894497, 6000000, 203924122126, 203638791533, 0⟩]
private def mask_g11_2_23 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 14) || ((i == 19) || ((i == 36)))))
private def pSt_g11_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (217008, 28931936, 8892400, 4639984624)
  | 5 => (348660, 52009100, 17434300, 9254648000)
  | 14 => (267050, 37929675, 11813130, 6471997175)
  | 19 => (293151, 40949750, 13888468, 6816411728)
  | 36 => (493695, 80238720, 28496310, 15466000170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_23 : checkProfileCanon false 23 11 2 ivs_g11_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_23) (mask := mask_g11_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_19.symm | inr hi => subst hi; exact hpT_g11_2_36.symm)
    (by intro i hi; unfold mask_g11_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_23_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_23_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_23_19.symm | inr hi => subst hi; exact hst_g11_2_23_36.symm)
    (by decide +kernel)

private theorem hst_g11_2_24_4 : statsWU 235 63 34 = (215952, 28682720, 8848224, 4581169648) := groupStats_235_63_34
private theorem hst_g11_2_24_14 : statsWU 250 68 34 = (265825, 37622200, 11757795, 6394820950) := groupStats_250_68_34
private theorem hst_g11_2_24_19 : statsWU 243 73 36 = (291745, 40606686, 13820277, 6732704112) := groupStats_243_73_36
private theorem hst_g11_2_24_36 : statsWU 281 89 45 = (491625, 79654980, 28373835, 15301385490) := groupStats_281_89_45
private def ivs_g11_2_24 : List AQInterval := [⟨4, 230, 2, 3124893, 3814039, 714950395, 410444574, 0⟩, ⟨14, 245, 2, 3814040, 4389673, 8329820416, 7887970649, 0⟩, ⟨19, 248, 2, 4389674, 5119090, 0, 0, 0⟩, ⟨36, 283, 2, 5119091, 5958900, 49788452024, 48949904394, 0⟩, ⟨36, 283, 2, 5958901, 6000000, 0, 0, 0⟩]
private def mask_g11_2_24 (i : Nat) : Bool := (i == 4) || ((i == 14) || ((i == 19) || ((i == 36))))
private def pSt_g11_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (215952, 28682720, 8848224, 4581169648)
  | 14 => (265825, 37622200, 11757795, 6394820950)
  | 19 => (291745, 40606686, 13820277, 6732704112)
  | 36 => (491625, 79654980, 28373835, 15301385490)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_24 : checkProfileCanon false 24 11 2 ivs_g11_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_24) (mask := mask_g11_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_19.symm | inr hi => subst hi; exact hpT_g11_2_36.symm)
    (by intro i hi; unfold mask_g11_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_24_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_24_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_24_19.symm | inr hi => subst hi; exact hst_g11_2_24_36.symm)
    (by decide +kernel)

private theorem hst_g11_2_25_14 : statsWU 249 68 34 = (264600, 37315950, 11702460, 6318258450) := groupStats_249_68_34
private theorem hst_g11_2_25_36 : statsWU 280 89 45 = (489555, 79073310, 28251360, 15137936220) := groupStats_280_89_45
private theorem hst_g11_2_25_40 : statsWU 230 63 32 = (210672, 27452480, 8627344, 4294513168) := groupStats_230_63_32
private theorem hst_g11_2_25_54 : statsWU 249 80 41 = (353010, 50774605, 18299120, 8649627525) := groupStats_249_80_41
private def ivs_g11_2_25 : List AQInterval := [⟨40, 229, 2, 3255964, 3896322, 2995381730, 2693994423, 0⟩, ⟨14, 246, 2, 3896323, 4449439, 6055112743, 5588569393, 0⟩, ⟨54, 253, 2, 4449440, 5171865, 16103323224, 15540429016, 0⟩, ⟨36, 283, 2, 5171866, 6000000, 33703949770, 32843692476, 0⟩]
private def mask_g11_2_25 (i : Nat) : Bool := (i == 14) || ((i == 36) || ((i == 40) || ((i == 54))))
private def pSt_g11_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (264600, 37315950, 11702460, 6318258450)
  | 36 => (489555, 79073310, 28251360, 15137936220)
  | 40 => (210672, 27452480, 8627344, 4294513168)
  | 54 => (353010, 50774605, 18299120, 8649627525)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_25 : checkProfileCanon false 25 11 2 ivs_g11_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_25) (mask := mask_g11_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_40.symm | inr hi => subst hi; exact hpT_g11_2_54.symm)
    (by intro i hi; unfold mask_g11_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_25_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_25_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_25_40.symm | inr hi => subst hi; exact hst_g11_2_25_54.symm)
    (by decide +kernel)

private theorem hst_g11_2_26_6 : statsWU 243 66 36 = (243916, 33549143, 10470317, 5542832439) := groupStats_243_66_36
private theorem hst_g11_2_26_19 : statsWU 241 73 36 = (288933, 39924776, 13683895, 6567340234) := groupStats_241_73_36
private theorem hst_g11_2_26_36 : statsWU 279 89 45 = (487485, 78493710, 28128885, 14975648220) := groupStats_279_89_45
private theorem hst_g11_2_26_54 : statsWU 248 80 41 = (351329, 50356036, 18209740, 8545403844) := groupStats_248_80_41
private def ivs_g11_2_26 : List AQInterval := [⟨6, 239, 2, 3387035, 4019481, 9637569645, 9190442063, 0⟩, ⟨19, 242, 2, 4019482, 4613290, 16704781345, 16209269401, 0⟩, ⟨54, 255, 2, 4613291, 5365216, 0, 0, 0⟩, ⟨36, 283, 2, 5365217, 6000000, 0, 0, 0⟩]
private def mask_g11_2_26 (i : Nat) : Bool := (i == 6) || ((i == 19) || ((i == 36) || ((i == 54))))
private def pSt_g11_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (243916, 33549143, 10470317, 5542832439)
  | 19 => (288933, 39924776, 13683895, 6567340234)
  | 36 => (487485, 78493710, 28128885, 14975648220)
  | 54 => (351329, 50356036, 18209740, 8545403844)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_26 : checkProfileCanon false 26 11 2 ivs_g11_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_26) (mask := mask_g11_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_36.symm | inr hi => subst hi; exact hpT_g11_2_54.symm)
    (by intro i hi; unfold mask_g11_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_26_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_26_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_26_36.symm | inr hi => subst hi; exact hst_g11_2_26_54.symm)
    (by decide +kernel)

private theorem hst_g11_2_27_5 : statsWU 257 77 41 = (342420, 50389820, 17115020, 8834437040) := groupStats_257_77_41
private theorem hst_g11_2_27_6 : statsWU 242 66 36 = (242760, 33268235, 10419640, 5474571795) := groupStats_242_66_36
private theorem hst_g11_2_27_19 : statsWU 240 73 36 = (287527, 39585930, 13615704, 6485678348) := groupStats_240_73_36
private theorem hst_g11_2_27_36 : statsWU 278 89 45 = (485415, 77916180, 28006410, 14814517350) := groupStats_278_89_45
private def ivs_g11_2_27 : List AQInterval := [⟨6, 240, 2, 3518106, 4113591, 1573695281, 1228690770, 0⟩, ⟨19, 243, 2, 4113592, 4715321, 7992771414, 7583424184, 0⟩, ⟨5, 264, 2, 4715322, 5381131, 460367308, 0, 0⟩, ⟨36, 283, 2, 5381132, 6000000, 0, 0, 0⟩]
private def mask_g11_2_27 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 19) || ((i == 36))))
private def pSt_g11_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342420, 50389820, 17115020, 8834437040)
  | 6 => (242760, 33268235, 10419640, 5474571795)
  | 19 => (287527, 39585930, 13615704, 6485678348)
  | 36 => (485415, 77916180, 28006410, 14814517350)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_27 : checkProfileCanon false 27 11 2 ivs_g11_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_27) (mask := mask_g11_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_19.symm | inr hi => subst hi; exact hpT_g11_2_36.symm)
    (by intro i hi; unfold mask_g11_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_27_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_27_19.symm | inr hi => subst hi; exact hst_g11_2_27_36.symm)
    (by decide +kernel)

private theorem hst_g11_2_28_5 : statsWU 256 77 41 = (340860, 49988900, 17035200, 8731400600) := groupStats_256_77_41
private theorem hst_g11_2_28_6 : statsWU 241 66 36 = (241604, 32988483, 10368963, 5406871811) := groupStats_241_66_36
private theorem hst_g11_2_28_19 : statsWU 239 73 36 = (286121, 39248490, 13547513, 6404692748) := groupStats_239_73_36
private theorem hst_g11_2_28_36 : statsWU 277 89 45 = (483345, 77340720, 27883935, 14654539470) := groupStats_277_89_45
private def ivs_g11_2_28 : List AQInterval := [⟨6, 242, 2, 3649177, 4185180, 0, 0, 0⟩, ⟨19, 244, 2, 4185181, 4780672, 6019071513, 5607582692, 0⟩, ⟨5, 265, 2, 4780673, 5416679, 2687867451, 2197570432, 0⟩, ⟨36, 283, 2, 5416680, 6000000, 0, 0, 0⟩]
private def mask_g11_2_28 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 19) || ((i == 36))))
private def pSt_g11_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340860, 49988900, 17035200, 8731400600)
  | 6 => (241604, 32988483, 10368963, 5406871811)
  | 19 => (286121, 39248490, 13547513, 6404692748)
  | 36 => (483345, 77340720, 27883935, 14654539470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_28 : checkProfileCanon false 28 11 2 ivs_g11_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_28) (mask := mask_g11_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_19.symm | inr hi => subst hi; exact hpT_g11_2_36.symm)
    (by intro i hi; unfold mask_g11_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_28_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_28_19.symm | inr hi => subst hi; exact hst_g11_2_28_36.symm)
    (by decide +kernel)

private theorem hst_g11_2_29_14 : statsWU 245 68 34 = (259700, 36103200, 11481120, 6018096700) := groupStats_245_68_34
private theorem hst_g11_2_29_19 : statsWU 238 73 36 = (284715, 38912456, 13479322, 6324380622) := groupStats_238_73_36
private theorem hst_g11_2_29_36 : statsWU 276 89 45 = (481275, 76767330, 27761460, 14495710440) := groupStats_276_89_45
private theorem hst_g11_2_29_58 : statsWU 245 80 40 = (346286, 49110415, 17941600, 8237732095) := groupStats_245_80_40
private def ivs_g11_2_29 : List AQInterval := [⟨14, 245, 2, 3780248, 4248055, 15694233118, 15056571185, 0⟩, ⟨19, 245, 2, 4248056, 4839199, 5224417770, 4798416071, 0⟩, ⟨58, 258, 2, 4839200, 5487118, 0, 0, 0⟩, ⟨36, 283, 2, 5487119, 6000000, 0, 0, 0⟩]
private def mask_g11_2_29 (i : Nat) : Bool := (i == 14) || ((i == 19) || ((i == 36) || ((i == 58))))
private def pSt_g11_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259700, 36103200, 11481120, 6018096700)
  | 19 => (284715, 38912456, 13479322, 6324380622)
  | 36 => (481275, 76767330, 27761460, 14495710440)
  | 58 => (346286, 49110415, 17941600, 8237732095)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_29 : checkProfileCanon false 29 11 2 ivs_g11_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_29) (mask := mask_g11_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_36.symm | inr hi => subst hi; exact hpT_g11_2_58.symm)
    (by intro i hi; unfold mask_g11_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_29_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_29_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_29_36.symm | inr hi => subst hi; exact hst_g11_2_29_58.symm)
    (by decide +kernel)

private theorem hst_g11_2_30_14 : statsWU 244 68 34 = (258475, 35803075, 11425785, 5944566075) := groupStats_244_68_34
private theorem hst_g11_2_30_19 : statsWU 237 73 36 = (283309, 38577828, 13411131, 6244739158) := groupStats_237_73_36
private theorem hst_g11_2_30_36 : statsWU 275 89 45 = (479205, 76196010, 27638985, 14338026120) := groupStats_275_89_45
private theorem hst_g11_2_30_51 : statsWU 270 82 41 = (405720, 62830299, 21595028, 11577934179) := groupStats_270_82_41
private def ivs_g11_2_30 : List AQInterval := [⟨14, 247, 2, 3911319, 4375925, 10423606346, 9949634192, 0⟩, ⟨19, 247, 2, 4375926, 4973435, 1630385265, 1218423082, 0⟩, ⟨51, 277, 2, 4973436, 5604453, 28643693411, 27771249335, 0⟩, ⟨36, 283, 2, 5604454, 6000000, 0, 0, 0⟩]
private def mask_g11_2_30 (i : Nat) : Bool := (i == 14) || ((i == 19) || ((i == 36) || ((i == 51))))
private def pSt_g11_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258475, 35803075, 11425785, 5944566075)
  | 19 => (283309, 38577828, 13411131, 6244739158)
  | 36 => (479205, 76196010, 27638985, 14338026120)
  | 51 => (405720, 62830299, 21595028, 11577934179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_30 : checkProfileCanon false 30 11 2 ivs_g11_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_30) (mask := mask_g11_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_36.symm | inr hi => subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_30_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_30_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_30_36.symm | inr hi => subst hi; exact hst_g11_2_30_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_31_19 : statsWU 236 73 36 = (281903, 38244606, 13342940, 6165765544) := groupStats_236_73_36
private theorem hst_g11_2_31_36 : statsWU 274 89 45 = (477135, 75626760, 27516510, 14181482370) := groupStats_274_89_45
private theorem hst_g11_2_31_54 : statsWU 243 80 41 = (342924, 48288406, 17762840, 8036750054) := groupStats_243_80_41
private def ivs_g11_2_31 : List AQInterval := [⟨19, 244, 2, 4042390, 4593447, 26252218571, 25208129960, 0⟩, ⟨54, 255, 2, 4593448, 5241417, 18827305744, 18212690997, 0⟩, ⟨36, 284, 2, 5241418, 6000000, 36047784114, 35136392561, 0⟩]
private def mask_g11_2_31 (i : Nat) : Bool := (i == 19) || ((i == 36) || ((i == 54)))
private def pSt_g11_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (281903, 38244606, 13342940, 6165765544)
  | 36 => (477135, 75626760, 27516510, 14181482370)
  | 54 => (342924, 48288406, 17762840, 8036750054)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_31 : checkProfileCanon false 31 11 2 ivs_g11_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_31) (mask := mask_g11_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_36.symm | inr hi => subst hi; exact hpT_g11_2_54.symm)
    (by intro i hi; unfold mask_g11_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_31_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_31_36.symm | inr hi => subst hi; exact hst_g11_2_31_54.symm)
    (by decide +kernel)

private theorem hst_g11_2_32_5 : statsWU 252 77 41 = (334620, 48400820, 16715920, 8327226440) := groupStats_252_77_41
private theorem hst_g11_2_32_36 : statsWU 273 89 45 = (475065, 75059580, 27394035, 14026075050) := groupStats_273_89_45
private theorem hst_g11_2_32_51 : statsWU 268 82 41 = (402192, 61879503, 21402738, 11321693775) := groupStats_268_82_41
private def ivs_g11_2_32 : List AQInterval := [⟨5, 255, 2, 4173461, 4481963, 44340465275, 43185742432, 0⟩, ⟨5, 260, 2, 4481964, 5021248, 14003761513, 13350140304, 0⟩, ⟨51, 278, 2, 5021249, 5624921, 35876331184, 34913085576, 0⟩, ⟨36, 283, 2, 5624922, 6000000, 0, 0, 0⟩]
private def mask_g11_2_32 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334620, 48400820, 16715920, 8327226440)
  | 36 => (475065, 75059580, 27394035, 14026075050)
  | 51 => (402192, 61879503, 21402738, 11321693775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_32 : checkProfileCanon false 32 11 2 ivs_g11_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_32) (mask := mask_g11_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_36.symm | inr hi => subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_32_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_32_36.symm | inr hi => subst hi; exact hst_g11_2_32_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_33_5 : statsWU 251 77 41 = (333060, 48007700, 16636100, 8228160200) := groupStats_251_77_41
private theorem hst_g11_2_33_36 : statsWU 272 89 45 = (472995, 74494470, 27271560, 13871800020) := groupStats_272_89_45
private def ivs_g11_2_33 : List AQInterval := [⟨5, 259, 2, 4304532, 4818334, 35335157177, 34518505891, 0⟩, ⟨5, 265, 2, 4818335, 5368521, 2895518085, 2402729711, 0⟩, ⟨36, 283, 2, 5368522, 6000000, 317304581, 0, 0⟩]
private def mask_g11_2_33 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g11_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333060, 48007700, 16636100, 8228160200)
  | 36 => (472995, 74494470, 27271560, 13871800020)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_33 : checkProfileCanon false 33 11 2 ivs_g11_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_33) (mask := mask_g11_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => subst hi; exact hpT_g11_2_36.symm)
    (by intro i hi; unfold mask_g11_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_33_5.symm | inr hi => subst hi; exact hst_g11_2_33_36.symm)
    (by decide +kernel)

private theorem hst_g11_2_34_5 : statsWU 250 77 41 = (331500, 47616140, 16556280, 8129878640) := groupStats_250_77_41
private theorem hst_g11_2_34_36 : statsWU 271 89 45 = (470925, 73931430, 27149085, 13718653140) := groupStats_271_89_45
private theorem hst_g11_2_34_51 : statsWU 266 82 41 = (398664, 60935763, 21210448, 11069242443) := groupStats_266_82_41
private def ivs_g11_2_34 : List AQInterval := [⟨5, 262, 2, 4435603, 5026431, 28656383797, 27914061586, 0⟩, ⟨51, 277, 2, 5026432, 5587522, 23549284418, 22885051449, 0⟩, ⟨36, 284, 2, 5587523, 6000000, 0, 0, 0⟩]
private def mask_g11_2_34 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g11_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331500, 47616140, 16556280, 8129878640)
  | 36 => (470925, 73931430, 27149085, 13718653140)
  | 51 => (398664, 60935763, 21210448, 11069242443)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_34 : checkProfileCanon false 34 11 2 ivs_g11_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_34) (mask := mask_g11_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_36.symm | inr hi => subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_34_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_34_36.symm | inr hi => subst hi; exact hst_g11_2_34_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_35_5 : statsWU 249 77 41 = (329940, 47226140, 16476460, 8032378640) := groupStats_249_77_41
private theorem hst_g11_2_35_36 : statsWU 270 89 45 = (468855, 73370460, 27026610, 13566630270) := groupStats_270_89_45
private def ivs_g11_2_35 : List AQInterval := [⟨5, 264, 2, 4566674, 5187871, 18601448049, 17542113060, 0⟩, ⟨36, 283, 2, 5187872, 5881762, 50978083290, 50105206845, 0⟩, ⟨36, 284, 2, 5881763, 6000000, 0, 0, 0⟩]
private def mask_g11_2_35 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g11_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329940, 47226140, 16476460, 8032378640)
  | 36 => (468855, 73370460, 27026610, 13566630270)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_35 : checkProfileCanon false 35 11 2 ivs_g11_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_35) (mask := mask_g11_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => subst hi; exact hpT_g11_2_36.symm)
    (by intro i hi; unfold mask_g11_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_35_5.symm | inr hi => subst hi; exact hst_g11_2_35_36.symm)
    (by decide +kernel)

private theorem hst_g11_2_36_5 : statsWU 248 77 41 = (328380, 46837700, 16396640, 7935657080) := groupStats_248_77_41
private theorem hst_g11_2_36_36 : statsWU 269 89 45 = (466785, 72811560, 26904135, 13415727270) := groupStats_269_89_45
private def ivs_g11_2_36 : List AQInterval := [⟨5, 265, 2, 4697745, 5334489, 2960191326, 2473196152, 0⟩, ⟨36, 284, 2, 5334490, 6000000, 18721184325, 17966522040, 0⟩]
private def mask_g11_2_36 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g11_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328380, 46837700, 16396640, 7935657080)
  | 36 => (466785, 72811560, 26904135, 13415727270)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_36 : checkProfileCanon false 36 11 2 ivs_g11_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_36) (mask := mask_g11_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => subst hi; exact hpT_g11_2_36.symm)
    (by intro i hi; unfold mask_g11_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_36_5.symm | inr hi => subst hi; exact hst_g11_2_36_36.symm)
    (by decide +kernel)

private theorem hst_g11_2_37_5 : statsWU 247 77 41 = (326820, 46450820, 16316820, 7839710840) := groupStats_247_77_41
private theorem hst_g11_2_37_36 : statsWU 268 89 45 = (464715, 72254730, 26781660, 13265940000) := groupStats_268_89_45
private def ivs_g11_2_37 : List AQInterval := [⟨5, 267, 2, 4828816, 5425764, 0, 0, 0⟩, ⟨36, 284, 2, 5425765, 6000000, 0, 0, 0⟩]
private def mask_g11_2_37 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g11_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (326820, 46450820, 16316820, 7839710840)
  | 36 => (464715, 72254730, 26781660, 13265940000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_37 : checkProfileCanon false 37 11 2 ivs_g11_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_37) (mask := mask_g11_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_5.symm | inr hi => subst hi; exact hpT_g11_2_36.symm)
    (by intro i hi; unfold mask_g11_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_37_5.symm | inr hi => subst hi; exact hst_g11_2_37_36.symm)
    (by decide +kernel)

private theorem hst_g11_2_38_51 : statsWU 262 82 41 = (391608, 59069451, 20825868, 10575594099) := groupStats_262_82_41
private def ivs_g11_2_38 : List AQInterval := [⟨51, 277, 2, 4959887, 5436740, 46761203701, 44309215054, 0⟩, ⟨51, 283, 2, 5436741, 6000000, 0, 0, 0⟩]
private def mask_g11_2_38 (i : Nat) : Bool := (i == 51)
private def pSt_g11_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (391608, 59069451, 20825868, 10575594099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_38 : checkProfileCanon false 38 11 2 ivs_g11_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_38) (mask := mask_g11_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_38_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_39_51 : statsWU 261 82 41 = (389844, 58607283, 20729723, 10454506083) := groupStats_261_82_41
private def ivs_g11_2_39 : List AQInterval := [⟨51, 280, 2, 5090958, 5679580, 36835858067, 35595770174, 0⟩, ⟨51, 283, 2, 5679581, 6000000, 0, 0, 0⟩]
private def mask_g11_2_39 (i : Nat) : Bool := (i == 51)
private def pSt_g11_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389844, 58607283, 20729723, 10454506083)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_39 : checkProfileCanon false 39 11 2 ivs_g11_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_39) (mask := mask_g11_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_39_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_40_51 : statsWU 260 82 41 = (388080, 58146879, 20633578, 10334340639) := groupStats_260_82_41
private def ivs_g11_2_40 : List AQInterval := [⟨51, 282, 2, 5222029, 5871159, 22578472954, 21559198310, 0⟩, ⟨51, 283, 2, 5871160, 6000000, 0, 0, 0⟩]
private def mask_g11_2_40 (i : Nat) : Bool := (i == 51)
private def pSt_g11_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (388080, 58146879, 20633578, 10334340639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_40 : checkProfileCanon false 40 11 2 ivs_g11_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_40) (mask := mask_g11_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_40_51.symm)
    (by decide +kernel)

private theorem hst_g11_2_41_51 : statsWU 259 82 41 = (386316, 57688239, 20537433, 10215094239) := groupStats_259_82_41
private def ivs_g11_2_41 : List AQInterval := [⟨51, 283, 2, 5353100, 6000000, 3592161330, 3020335795, 0⟩]
private def mask_g11_2_41 (i : Nat) : Bool := (i == 51)
private def pSt_g11_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386316, 57688239, 20537433, 10215094239)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_41 : checkProfileCanon false 41 11 2 ivs_g11_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_41) (mask := mask_g11_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_51.symm)
    (by intro i hi; unfold mask_g11_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_41_51.symm)
    (by decide +kernel)

theorem groupLo_11_2_ok (d : Nat) (hd1 : 9 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 11 2 ivs = true := by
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
  | 9 => exact ⟨ivs_g11_2_9, hpr_g11_2_9⟩
  | 10 => exact ⟨ivs_g11_2_10, hpr_g11_2_10⟩
  | 11 => exact ⟨ivs_g11_2_11, hpr_g11_2_11⟩
  | 12 => exact ⟨ivs_g11_2_12, hpr_g11_2_12⟩
  | 13 => exact ⟨ivs_g11_2_13, hpr_g11_2_13⟩
  | 14 => exact ⟨ivs_g11_2_14, hpr_g11_2_14⟩
  | 15 => exact ⟨ivs_g11_2_15, hpr_g11_2_15⟩
  | 16 => exact ⟨ivs_g11_2_16, hpr_g11_2_16⟩
  | 17 => exact ⟨ivs_g11_2_17, hpr_g11_2_17⟩
  | 18 => exact ⟨ivs_g11_2_18, hpr_g11_2_18⟩
  | 19 => exact ⟨ivs_g11_2_19, hpr_g11_2_19⟩
  | 20 => exact ⟨ivs_g11_2_20, hpr_g11_2_20⟩
  | 21 => exact ⟨ivs_g11_2_21, hpr_g11_2_21⟩
  | 22 => exact ⟨ivs_g11_2_22, hpr_g11_2_22⟩
  | 23 => exact ⟨ivs_g11_2_23, hpr_g11_2_23⟩
  | 24 => exact ⟨ivs_g11_2_24, hpr_g11_2_24⟩
  | 25 => exact ⟨ivs_g11_2_25, hpr_g11_2_25⟩
  | 26 => exact ⟨ivs_g11_2_26, hpr_g11_2_26⟩
  | 27 => exact ⟨ivs_g11_2_27, hpr_g11_2_27⟩
  | 28 => exact ⟨ivs_g11_2_28, hpr_g11_2_28⟩
  | 29 => exact ⟨ivs_g11_2_29, hpr_g11_2_29⟩
  | 30 => exact ⟨ivs_g11_2_30, hpr_g11_2_30⟩
  | 31 => exact ⟨ivs_g11_2_31, hpr_g11_2_31⟩
  | 32 => exact ⟨ivs_g11_2_32, hpr_g11_2_32⟩
  | 33 => exact ⟨ivs_g11_2_33, hpr_g11_2_33⟩
  | 34 => exact ⟨ivs_g11_2_34, hpr_g11_2_34⟩
  | 35 => exact ⟨ivs_g11_2_35, hpr_g11_2_35⟩
  | 36 => exact ⟨ivs_g11_2_36, hpr_g11_2_36⟩
  | 37 => exact ⟨ivs_g11_2_37, hpr_g11_2_37⟩
  | 38 => exact ⟨ivs_g11_2_38, hpr_g11_2_38⟩
  | 39 => exact ⟨ivs_g11_2_39, hpr_g11_2_39⟩
  | 40 => exact ⟨ivs_g11_2_40, hpr_g11_2_40⟩
  | 41 => exact ⟨ivs_g11_2_41, hpr_g11_2_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
