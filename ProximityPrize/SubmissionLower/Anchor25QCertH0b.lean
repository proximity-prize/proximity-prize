import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup25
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

private abbrev pB_g2_1_b_7 := baseRank_119_53
private abbrev pT_g2_1_b_7 := tailRank_119_53
private theorem hpT_g2_1_b_7 : buildWUTables 119 53 = (pB_g2_1_b_7, pT_g2_1_b_7) := rank_eq_119_53
private abbrev pB_g2_1_b_8 := baseRank_86_42
private abbrev pT_g2_1_b_8 := tailRank_86_42
private theorem hpT_g2_1_b_8 : buildWUTables 86 42 = (pB_g2_1_b_8, pT_g2_1_b_8) := rank_eq_86_42
private abbrev pB_g2_1_b_10 := baseRank_106_48
private abbrev pT_g2_1_b_10 := tailRank_106_48
private theorem hpT_g2_1_b_10 : buildWUTables 106 48 = (pB_g2_1_b_10, pT_g2_1_b_10) := rank_eq_106_48
private abbrev pB_g2_1_b_20 := baseRank_214_95
private abbrev pT_g2_1_b_20 := tailRank_214_95
private theorem hpT_g2_1_b_20 : buildWUTables 214 95 = (pB_g2_1_b_20, pT_g2_1_b_20) := rank_eq_214_95
private abbrev pB_g2_1_b_21 := baseRank_262_119
private abbrev pT_g2_1_b_21 := tailRank_262_119
private theorem hpT_g2_1_b_21 : buildWUTables 262 119 = (pB_g2_1_b_21, pT_g2_1_b_21) := rank_eq_262_119
private abbrev pB_g2_1_b_22 := baseRank_336_150
private abbrev pT_g2_1_b_22 := tailRank_336_150
private theorem hpT_g2_1_b_22 : buildWUTables 336 150 = (pB_g2_1_b_22, pT_g2_1_b_22) := rank_eq_336_150
private abbrev pB_g2_1_b_26 := baseRank_146_67
private abbrev pT_g2_1_b_26 := tailRank_146_67
private theorem hpT_g2_1_b_26 : buildWUTables 146 67 = (pB_g2_1_b_26, pT_g2_1_b_26) := rank_eq_146_67
private abbrev pB_g2_1_b_28 := baseRank_158_71
private abbrev pT_g2_1_b_28 := tailRank_158_71
private theorem hpT_g2_1_b_28 : buildWUTables 158 71 = (pB_g2_1_b_28, pT_g2_1_b_28) := rank_eq_158_71
private abbrev pB_g2_1_b_29 := baseRank_166_81
private abbrev pT_g2_1_b_29 := tailRank_166_81
private theorem hpT_g2_1_b_29 : buildWUTables 166 81 = (pB_g2_1_b_29, pT_g2_1_b_29) := rank_eq_166_81
private def pTbl_g2_1_b (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 7 => (pB_g2_1_b_7, pT_g2_1_b_7)
  | 8 => (pB_g2_1_b_8, pT_g2_1_b_8)
  | 10 => (pB_g2_1_b_10, pT_g2_1_b_10)
  | 20 => (pB_g2_1_b_20, pT_g2_1_b_20)
  | 21 => (pB_g2_1_b_21, pT_g2_1_b_21)
  | 22 => (pB_g2_1_b_22, pT_g2_1_b_22)
  | 26 => (pB_g2_1_b_26, pT_g2_1_b_26)
  | 28 => (pB_g2_1_b_28, pT_g2_1_b_28)
  | 29 => (pB_g2_1_b_29, pT_g2_1_b_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g2_1_b_5_8 : statsWU 279 86 42 = (458595, 73521615, 25586892, 14007236025) := groupStats_279_86_42
private theorem hst_g2_1_b_5_20 : statsWU 711 214 95 = (6969600, 2839231680, 964932560, 1376054101440) := groupStats_711_214_95
private theorem hst_g2_1_b_5_26 : statsWU 387 146 67 = (1713600, 391629680, 160997650, 104456370800) := groupStats_387_146_67
private theorem hst_g2_1_b_5_28 : statsWU 515 158 71 = (2768832, 818930640, 283026684, 287763337488) := groupStats_515_158_71
private def ivs_g2_1_b_5 : List AQInterval := [⟨20, 663, 36, 659079, 709311, 0, 0, 2⟩, ⟨20, 665, 36, 709312, 717298, 0, 0, 2⟩, ⟨28, 475, 26, 717299, 843970, 0, 0, 2⟩, ⟨8, 264, 13, 843971, 1096594, 54505434724, 51988867329, 0⟩, ⟨26, 275, 2, 1096595, 4490000, 5649282782799, 5649062455517, 0⟩]
private def mask_g2_1_b_5 (i : Nat) : Bool := (i == 8) || ((i == 20) || ((i == 26) || ((i == 28))))
private def pSt_g2_1_b_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (458595, 73521615, 25586892, 14007236025)
  | 20 => (6969600, 2839231680, 964932560, 1376054101440)
  | 26 => (1713600, 391629680, 160997650, 104456370800)
  | 28 => (2768832, 818930640, 283026684, 287763337488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_5 : checkProfileCanon true 5 2 1 ivs_g2_1_b_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_5) (mask := mask_g2_1_b_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g2_1_b_8.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g2_1_b_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g2_1_b_26.symm | inr hi => subst hi; exact hpT_g2_1_b_28.symm)
    (by intro i hi; unfold mask_g2_1_b_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g2_1_b_5_8.symm | inr hi => cases hi with | inl h => subst h; exact hst_g2_1_b_5_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g2_1_b_5_26.symm | inr hi => subst hi; exact hst_g2_1_b_5_28.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_6_8 : statsWU 278 86 42 = (456660, 72981750, 25476296, 13856613690) := groupStats_278_86_42
private theorem hst_g2_1_b_6_10 : statsWU 293 106 48 = (696731, 119826168, 47508097, 24150269164) := groupStats_293_106_48
private theorem hst_g2_1_b_6_21 : statsWU 798 262 119 = (11543040, 5336445600, 1955985520, 2913157643040) := groupStats_798_262_119
private theorem hst_g2_1_b_6_29 : statsWU 494 166 81 = (2905424, 834066485, 312668214, 282238449625) := groupStats_494_166_81
private def ivs_g2_1_b_6 : List AQInterval := [⟨21, 781, 43, 790150, 822974, 138404871801, 0, 0⟩, ⟨21, 788, 43, 822975, 850195, 399068884885, 177482569954, 0⟩, ⟨21, 790, 43, 850196, 856387, 472905925228, 246451557875, 0⟩, ⟨29, 484, 27, 856388, 972385, 17789712127, 0, 0⟩, ⟨8, 276, 13, 972386, 1263465, 6674112582, 4181197617, 0⟩, ⟨10, 208, 1, 1263466, 4490000, 1480163012294, 1480094259303, 0⟩]
private def mask_g2_1_b_6 (i : Nat) : Bool := (i == 8) || ((i == 10) || ((i == 21) || ((i == 29))))
private def pSt_g2_1_b_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (456660, 72981750, 25476296, 13856613690)
  | 10 => (696731, 119826168, 47508097, 24150269164)
  | 21 => (11543040, 5336445600, 1955985520, 2913157643040)
  | 29 => (2905424, 834066485, 312668214, 282238449625)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_6 : checkProfileCanon true 6 2 1 ivs_g2_1_b_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_6) (mask := mask_g2_1_b_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g2_1_b_8.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g2_1_b_10.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g2_1_b_21.symm | inr hi => subst hi; exact hpT_g2_1_b_29.symm)
    (by intro i hi; unfold mask_g2_1_b_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g2_1_b_6_8.symm | inr hi => cases hi with | inl h => subst h; exact hst_g2_1_b_6_10.symm | inr hi => cases hi with | inl h => subst h; exact hst_g2_1_b_6_21.symm | inr hi => subst hi; exact hst_g2_1_b_6_29.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_7_7 : statsWU 341 119 53 = (1022085, 203556519, 78255918, 47651296527) := groupStats_341_119_53
private theorem hst_g2_1_b_7_22 : statsWU 951 336 150 = (22137808, 12318137117, 4793695226, 8041182385027) := groupStats_951_336_150
private theorem hst_g2_1_b_7_26 : statsWU 385 146 67 = (1702720, 387424560, 159943718, 102831089200) := groupStats_385_146_67
private def ivs_g2_1_b_7 : List AQInterval := [⟨22, 954, 48, 921221, 978942, 51873213398, 0, 0⟩, ⟨26, 398, 20, 978943, 1244819, 60051114034, 46128956398, 0⟩, ⟨26, 391, 15, 1244820, 1670541, 590290314871, 580132950473, 0⟩, ⟨7, 241, 0, 1670542, 4490000, 0, 0, 0⟩]
private def mask_g2_1_b_7 (i : Nat) : Bool := (i == 7) || ((i == 22) || ((i == 26)))
private def pSt_g2_1_b_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (1022085, 203556519, 78255918, 47651296527)
  | 22 => (22137808, 12318137117, 4793695226, 8041182385027)
  | 26 => (1702720, 387424560, 159943718, 102831089200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_7 : checkProfileCanon true 7 2 1 ivs_g2_1_b_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_7) (mask := mask_g2_1_b_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g2_1_b_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g2_1_b_22.symm | inr hi => subst hi; exact hpT_g2_1_b_26.symm)
    (by intro i hi; unfold mask_g2_1_b_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g2_1_b_7_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g2_1_b_7_22.symm | inr hi => subst hi; exact hst_g2_1_b_7_26.symm)
    (by decide +kernel)

theorem groupHi_2_1_b_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 7) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 2 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g2_1_b_5, hpr_g2_1_b_5⟩
  | 6 => exact ⟨ivs_g2_1_b_6, hpr_g2_1_b_6⟩
  | 7 => exact ⟨ivs_g2_1_b_7, hpr_g2_1_b_7⟩
  | _ + 8 => omega

end Koala7000.Anchor25QCert
