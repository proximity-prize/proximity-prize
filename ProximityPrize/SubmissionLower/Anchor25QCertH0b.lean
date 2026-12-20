import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup9
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank11

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g2_1_b_5 : List AQInterval := [⟨39, 780, 42, 659100, 709311, 0, 0, 2⟩, ⟨20, 661, 36, 709312, 717298, 0, 0, 4930⟩, ⟨20, 661, 36, 717299, 718747, 0, 0, 4930⟩, ⟨20, 662, 36, 718748, 723105, 0, 0, 4930⟩, ⟨20, 658, 36, 723106, 727525, 0, 0, 6130⟩, ⟨20, 659, 36, 727526, 732352, 0, 0, 6130⟩, ⟨28, 475, 26, 732353, 843970, 0, 0, 9570⟩, ⟨8, 264, 13, 843971, 1093986, 58678088302, 56148986219, 0⟩, ⟨8, 264, 13, 1093987, 1096594, 0, 0, 0⟩, ⟨26, 275, 2, 1096595, 4486000, 5717696893766, 5716511499406, 0⟩, ⟨26, 275, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g2_1_b_5 (i : Nat) : Bool := (i == 8) || (i == 20) || (i == 26) || (i == 28) || (i == 39)
private def pTbl_g2_1_b_5 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | 20 => (baseRank_214_95, tailRank_214_95)
  | 26 => (baseRank_146_67, tailRank_146_67)
  | 28 => (baseRank_158_71, tailRank_158_71)
  | 39 => (baseRank_250_112, tailRank_250_112)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_5 : Nat → Nat × Nat × Nat × Nat
  | 8 => (458595, 73521615, 25586892, 14007236025)
  | 20 => (6969600, 2839231680, 964932560, 1376054101440)
  | 26 => (1713600, 391629680, 160997650, 104456370800)
  | 28 => (2768832, 818930640, 283026684, 287763337488)
  | 39 => (11246212, 5405297031, 1821391630, 3093411612339)
  | _ => (0, 0, 0, 0)
theorem standard_H0b_g2_1_b_5 : checkProfileCanon true 5 2 1 ivs_g2_1_b_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_5) (ySt := yStLit)
    (pSt := pSt_g2_1_b_5) (mask := mask_g2_1_b_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_5, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (((rfl | rfl) | rfl) | rfl) | rfl
      · exact rank_eq_86_42.symm
      · exact rank_eq_214_95.symm
      · exact rank_eq_146_67.symm
      · exact rank_eq_158_71.symm
      · exact rank_eq_250_112.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_5, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (((rfl | rfl) | rfl) | rfl) | rfl
      · exact groupStats_279_86_42.symm
      · exact groupStats_711_214_95.symm
      · exact groupStats_387_146_67.symm
      · exact groupStats_515_158_71.symm
      · exact groupStats_840_250_112.symm)
    (by decide +kernel)

private def ivs_g2_1_b_6 : List AQInterval := [⟨40, 926, 51, 790171, 822974, 180682572213, 0, 0⟩, ⟨21, 784, 43, 822975, 850195, 250554107250, 113219361300, 5472⟩, ⟨21, 786, 43, 850196, 856387, 324977640840, 187056184470, 5472⟩, ⟨21, 788, 43, 856388, 858224, 399121677526, 260614756919, 4992⟩, ⟨21, 787, 43, 858225, 863310, 362085408789, 223871061699, 5472⟩, ⟨21, 788, 43, 863311, 866332, 399121677526, 260614756919, 5472⟩, ⟨21, 789, 43, 866333, 869202, 436086447066, 297287276100, 5472⟩, ⟨21, 780, 42, 869203, 873182, 1453289290310, 1318931260285, 6672⟩, ⟨29, 484, 27, 873183, 972385, 19536661951, 0, 9592⟩, ⟨8, 275, 13, 972386, 1251185, 1324732577, 0, 0⟩, ⟨8, 276, 13, 1251186, 1263465, 0, 0, 0⟩, ⟨10, 208, 1, 1263466, 4486000, 1485591559072, 1485269065650, 0⟩, ⟨10, 208, 1, 4486001, 4550000, 1485591559072, 1485269065650, 0⟩]
private def mask_g2_1_b_6 (i : Nat) : Bool := (i == 8) || (i == 10) || (i == 21) || (i == 29) || (i == 40)
private def pTbl_g2_1_b_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | 10 => (baseRank_106_48, tailRank_106_48)
  | 21 => (baseRank_262_119, tailRank_262_119)
  | 29 => (baseRank_166_81, tailRank_166_81)
  | 40 => (baseRank_310_141, tailRank_310_141)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (456660, 72981750, 25476296, 13856613690)
  | 10 => (696731, 119826168, 47508097, 24150269164)
  | 21 => (11543040, 5336445600, 1955985520, 2913157643040)
  | 29 => (2905424, 834066485, 312668214, 282238449625)
  | 40 => (19046460, 10407158345, 3819776641, 6713440354805)
  | _ => (0, 0, 0, 0)
theorem standard_H0b_g2_1_b_6 : checkProfileCanon true 6 2 1 ivs_g2_1_b_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_6) (ySt := yStLit)
    (pSt := pSt_g2_1_b_6) (mask := mask_g2_1_b_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_6, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (((rfl | rfl) | rfl) | rfl) | rfl
      · exact rank_eq_86_42.symm
      · exact rank_eq_106_48.symm
      · exact rank_eq_262_119.symm
      · exact rank_eq_166_81.symm
      · exact rank_eq_310_141.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_6, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (((rfl | rfl) | rfl) | rfl) | rfl
      · exact groupStats_278_86_42.symm
      · exact groupStats_293_106_48.symm
      · exact groupStats_798_262_119.symm
      · exact groupStats_494_166_81.symm
      · exact groupStats_943_310_141.symm)
    (by decide +kernel)

private def ivs_g2_1_b_7 : List AQInterval := [⟨22, 954, 48, 921242, 927000, 72711269508, 0, 3⟩, ⟨22, 954, 48, 927001, 935666, 72711269508, 0, 0⟩, ⟨22, 954, 48, 935667, 978942, 72711269508, 0, 5976⟩, ⟨26, 397, 20, 978943, 1235976, 42996920604, 28838137766, 0⟩, ⟨26, 398, 20, 1235977, 1244819, 0, 0, 0⟩, ⟨26, 391, 15, 1244820, 1669588, 605589778784, 594935673685, 0⟩, ⟨26, 391, 15, 1669589, 1670541, 0, 0, 0⟩, ⟨7, 241, 0, 1670542, 4486000, 0, 0, 0⟩, ⟨7, 241, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g2_1_b_7 (i : Nat) : Bool := (i == 7) || (i == 22) || (i == 26)
private def pTbl_g2_1_b_7 : Nat → BTree Nat × BTree Nat
  | 7 => (baseRank_119_53, tailRank_119_53)
  | 22 => (baseRank_336_150, tailRank_336_150)
  | 26 => (baseRank_146_67, tailRank_146_67)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_b_7 : Nat → Nat × Nat × Nat × Nat
  | 7 => (1022085, 203556519, 78255918, 47651296527)
  | 22 => (22137808, 12318137117, 4793695226, 8041182385027)
  | 26 => (1702720, 387424560, 159943718, 102831089200)
  | _ => (0, 0, 0, 0)
theorem standard_H0b_g2_1_b_7 : checkProfileCanon true 7 2 1 ivs_g2_1_b_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b_7) (ySt := yStLit)
    (pSt := pSt_g2_1_b_7) (mask := mask_g2_1_b_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_b_7, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact rank_eq_119_53.symm
      · exact rank_eq_336_150.symm
      · exact rank_eq_146_67.symm)
    (by
      intro i hi
      simp only [mask_g2_1_b_7, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact groupStats_341_119_53.symm
      · exact groupStats_951_336_150.symm
      · exact groupStats_385_146_67.symm)
    (by decide +kernel)

theorem groupHi_2_1_b_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 7) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 2 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g2_1_b_5, standard_H0b_g2_1_b_5⟩
  | 6 => exact ⟨ivs_g2_1_b_6, standard_H0b_g2_1_b_6⟩
  | 7 => exact ⟨ivs_g2_1_b_7, standard_H0b_g2_1_b_7⟩
  | _ + 8 => omega

end Koala7000.Anchor25QCert
