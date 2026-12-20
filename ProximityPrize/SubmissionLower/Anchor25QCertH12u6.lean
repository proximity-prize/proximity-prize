import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup47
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

private abbrev pB_g12_6_0 := baseRank_88_41
private abbrev pT_g12_6_0 := tailRank_88_41
private theorem hpT_g12_6_0 : buildWUTables 88 41 = (pB_g12_6_0, pT_g12_6_0) := rank_eq_88_41
private abbrev pB_g12_6_1 := baseRank_59_25
private abbrev pT_g12_6_1 := tailRank_59_25
private theorem hpT_g12_6_1 : buildWUTables 59 25 = (pB_g12_6_1, pT_g12_6_1) := rank_eq_59_25
private abbrev pB_g12_6_2 := baseRank_81_37
private abbrev pT_g12_6_2 := tailRank_81_37
private theorem hpT_g12_6_2 : buildWUTables 81 37 = (pB_g12_6_2, pT_g12_6_2) := rank_eq_81_37
private abbrev pB_g12_6_11 := baseRank_76_37
private abbrev pT_g12_6_11 := tailRank_76_37
private theorem hpT_g12_6_11 : buildWUTables 76 37 = (pB_g12_6_11, pT_g12_6_11) := rank_eq_76_37
private abbrev pB_g12_6_14 := baseRank_67_30
private abbrev pT_g12_6_14 := tailRank_67_30
private theorem hpT_g12_6_14 : buildWUTables 67 30 = (pB_g12_6_14, pT_g12_6_14) := rank_eq_67_30
private abbrev pB_g12_6_35 := baseRank_73_34
private abbrev pT_g12_6_35 := tailRank_73_34
private theorem hpT_g12_6_35 : buildWUTables 73 34 = (pB_g12_6_35, pT_g12_6_35) := rank_eq_73_34
private def pTbl_g12_6 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 35 => (pB_g12_6_35, pT_g12_6_35)
  | 0 => (pB_g12_6_0, pT_g12_6_0)
  | 1 => (pB_g12_6_1, pT_g12_6_1)
  | 2 => (pB_g12_6_2, pT_g12_6_2)
  | 11 => (pB_g12_6_11, pT_g12_6_11)
  | 14 => (pB_g12_6_14, pT_g12_6_14)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g12_6_6_2 : statsWU 294 81 37 = (435195, 72539340, 22856582, 14502695250) := groupStats_294_81_37
private def ivs_g12_6_6 : List AQInterval := [⟨2, 250, 3, 756516, 2531309, 84232341404, 83722228561, 0⟩, ⟨2, 248, 3, 2531310, 2930765, 0, 0, 0⟩, ⟨2, 215, 1, 2930766, 6514649, 458975657790, 458782858710, 0⟩, ⟨2, 212, 1, 6514650, 6560000, 0, 0, 0⟩]
private def mask_g12_6_6 (i : Nat) : Bool := (i == 2)
private def pSt_g12_6_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435195, 72539340, 22856582, 14502695250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_6 : checkProfileCanon true 6 12 6 ivs_g12_6_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_6) (mask := mask_g12_6_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_6_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_7_2 : statsWU 293 81 37 = (433485, 72036600, 22764831, 14354889690) := groupStats_293_81_37
private def ivs_g12_6_7 : List AQInterval := [⟨2, 247, 3, 887587, 2840086, 0, 0, 0⟩, ⟨2, 250, 3, 2840087, 2966193, 0, 0, 0⟩, ⟨2, 215, 1, 2966194, 6560000, 429561262278, 429373894158, 0⟩]
private def mask_g12_6_7 (i : Nat) : Bool := (i == 2)
private def pSt_g12_6_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433485, 72036600, 22764831, 14354889690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_7 : checkProfileCanon true 7 12 6 ivs_g12_6_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_7) (mask := mask_g12_6_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_7_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_8_2 : statsWU 292 81 37 = (431775, 71535570, 22673080, 14208087900) := groupStats_292_81_37
private def ivs_g12_6_8 : List AQInterval := [⟨2, 252, 3, 1018658, 2989833, 0, 0, 0⟩, ⟨2, 253, 3, 2989834, 3025840, 0, 0, 0⟩, ⟨2, 216, 1, 3025841, 6560000, 433324460034, 433135734174, 0⟩]
private def mask_g12_6_8 (i : Nat) : Bool := (i == 2)
private def pSt_g12_6_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431775, 71535570, 22673080, 14208087900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_8 : checkProfileCanon true 8 12 6 ivs_g12_6_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_8) (mask := mask_g12_6_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_8_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_9_2 : statsWU 291 81 37 = (430065, 71036250, 22581329, 14062286460) := groupStats_291_81_37
private def ivs_g12_6_9 : List AQInterval := [⟨2, 256, 3, 1149729, 3054673, 0, 0, 0⟩, ⟨2, 217, 1, 3054674, 6560000, 437087657790, 436897574190, 0⟩]
private def mask_g12_6_9 (i : Nat) : Bool := (i == 2)
private def pSt_g12_6_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (430065, 71036250, 22581329, 14062286460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_9 : checkProfileCanon true 9 12 6 ivs_g12_6_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_9) (mask := mask_g12_6_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_9_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_10_2 : statsWU 290 81 37 = (428355, 70538640, 22489578, 13917481950) := groupStats_290_81_37
private def ivs_g12_6_10 : List AQInterval := [⟨2, 259, 3, 1280800, 2999548, 0, 0, 0⟩, ⟨2, 255, 2, 2999549, 5682995, 148840828278, 148515988983, 0⟩, ⟨2, 253, 2, 5682996, 6152126, 0, 0, 0⟩, ⟨2, 262, 2, 6152127, 6560000, 0, 0, 0⟩]
private def mask_g12_6_10 (i : Nat) : Bool := (i == 2)
private def pSt_g12_6_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428355, 70538640, 22489578, 13917481950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_10 : checkProfileCanon true 10 12 6 ivs_g12_6_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_10) (mask := mask_g12_6_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_10_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_11_2 : statsWU 289 81 37 = (426645, 70042740, 22397827, 13773670950) := groupStats_289_81_37
private def ivs_g12_6_11 : List AQInterval := [⟨2, 256, 3, 1411871, 2828747, 0, 0, 0⟩, ⟨2, 250, 2, 2828748, 5223825, 158706441621, 158385675546, 0⟩, ⟨2, 249, 2, 5223826, 5742330, 0, 0, 0⟩, ⟨2, 259, 2, 5742331, 6560000, 0, 0, 0⟩]
private def mask_g12_6_11 (i : Nat) : Bool := (i == 2)
private def pSt_g12_6_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (426645, 70042740, 22397827, 13773670950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_11 : checkProfileCanon true 11 12 6 ivs_g12_6_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_11) (mask := mask_g12_6_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_11_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_12_2 : statsWU 288 81 37 = (424935, 69548550, 22306076, 13630850040) := groupStats_288_81_37
private def ivs_g12_6_12 : List AQInterval := [⟨2, 251, 3, 1542942, 2577267, 0, 0, 0⟩, ⟨2, 239, 2, 2577268, 4252915, 156335281920, 156030808725, 0⟩, ⟨2, 242, 2, 4252916, 5007955, 0, 0, 0⟩, ⟨2, 260, 2, 5007956, 6560000, 0, 0, 0⟩]
private def mask_g12_6_12 (i : Nat) : Bool := (i == 2)
private def pSt_g12_6_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (424935, 69548550, 22306076, 13630850040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_12 : checkProfileCanon true 12 12 6 ivs_g12_6_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_12) (mask := mask_g12_6_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_12_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_13_0 : statsWU 292 88 41 = (501984, 83991768, 28621971, 16731866088) := groupStats_292_88_41
private def ivs_g12_6_13 : List AQInterval := [⟨0, 265, 3, 1674013, 3370732, 32161795820, 31600346113, 0⟩, ⟨0, 265, 3, 3370733, 3521441, 0, 0, 0⟩, ⟨0, 263, 2, 3521442, 6180677, 173000716623, 172628552943, 0⟩, ⟨0, 260, 2, 6180678, 6530504, 0, 0, 0⟩, ⟨0, 261, 2, 6530505, 6560000, 0, 0, 0⟩]
private def mask_g12_6_13 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501984, 83991768, 28621971, 16731866088)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_13 : checkProfileCanon true 13 12 6 ivs_g12_6_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_13) (mask := mask_g12_6_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_13_0.symm)
    (by decide +kernel)

private theorem hst_g12_6_14_0 : statsWU 291 88 41 = (499968, 83403096, 28504280, 16559973864) := groupStats_291_88_41
private def ivs_g12_6_14 : List AQInterval := [⟨0, 266, 3, 1805084, 3488580, 0, 0, 0⟩, ⟨0, 262, 2, 3488581, 6073061, 169963921722, 169594159098, 0⟩, ⟨0, 262, 2, 6073062, 6560000, 0, 0, 0⟩]
private def mask_g12_6_14 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499968, 83403096, 28504280, 16559973864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_14 : checkProfileCanon true 14 12 6 ivs_g12_6_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_14) (mask := mask_g12_6_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_14_0.symm)
    (by decide +kernel)

private theorem hst_g12_6_15_0 : statsWU 290 88 41 = (497952, 82816440, 28386589, 16389256968) := groupStats_290_88_41
private def ivs_g12_6_15 : List AQInterval := [⟨0, 271, 3, 1936155, 3505564, 0, 0, 0⟩, ⟨0, 262, 2, 3505565, 6028199, 169963921722, 169594159098, 0⟩, ⟨0, 261, 2, 6028200, 6503699, 0, 0, 0⟩, ⟨0, 262, 2, 6503700, 6560000, 0, 0, 0⟩]
private def mask_g12_6_15 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497952, 82816440, 28386589, 16389256968)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_15 : checkProfileCanon true 15 12 6 ivs_g12_6_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_15) (mask := mask_g12_6_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_15_0.symm)
    (by decide +kernel)

private theorem hst_g12_6_16_0 : statsWU 289 88 41 = (495936, 82231800, 28268898, 16219711368) := groupStats_289_88_41
private def ivs_g12_6_16 : List AQInterval := [⟨0, 266, 3, 2067226, 3224296, 0, 0, 0⟩, ⟨0, 253, 2, 3224297, 5174783, 193938347358, 193575787902, 0⟩, ⟨0, 253, 2, 5174784, 5729877, 0, 0, 0⟩, ⟨0, 263, 2, 5729878, 6560000, 0, 0, 0⟩]
private def mask_g12_6_16 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495936, 82231800, 28268898, 16219711368)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_16 : checkProfileCanon true 16 12 6 ivs_g12_6_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_16) (mask := mask_g12_6_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_16_0.symm)
    (by decide +kernel)

private theorem hst_g12_6_17_0 : statsWU 288 88 41 = (493920, 81649176, 28151207, 16051333032) := groupStats_288_88_41
private theorem hst_g12_6_17_11 : statsWU 267 76 37 = (349600, 53121340, 17265110, 9657059700) := groupStats_267_76_37
private def ivs_g12_6_17 : List AQInterval := [⟨0, 266, 3, 2198297, 2814866, 0, 0, 0⟩, ⟨11, 234, 2, 2814867, 4679694, 54369370545, 54108684465, 0⟩, ⟨11, 237, 2, 4679695, 5329943, 0, 0, 0⟩, ⟨11, 254, 2, 5329944, 6560000, 0, 0, 0⟩]
private def mask_g12_6_17 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_6_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (493920, 81649176, 28151207, 16051333032)
  | 11 => (349600, 53121340, 17265110, 9657059700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_17 : checkProfileCanon true 17 12 6 ivs_g12_6_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_17) (mask := mask_g12_6_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_0.symm | inr hi => subst hi; exact hpT_g12_6_11.symm)
    (by intro i hi; unfold mask_g12_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_17_0.symm | inr hi => subst hi; exact hst_g12_6_17_11.symm)
    (by decide +kernel)

private theorem hst_g12_6_18_14 : statsWU 256 67 30 = (263283, 37992267, 11424771, 6604611907) := groupStats_256_67_30
private def ivs_g12_6_18 : List AQInterval := [⟨14, 235, 2, 2329368, 5317091, 53090656462, 52868285249, 0⟩, ⟨14, 233, 2, 5317092, 5847752, 0, 0, 0⟩, ⟨14, 246, 2, 5847753, 6560000, 0, 0, 0⟩]
private def mask_g12_6_18 (i : Nat) : Bool := (i == 14)
private def pSt_g12_6_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (263283, 37992267, 11424771, 6604611907)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_18 : checkProfileCanon true 18 12 6 ivs_g12_6_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_18) (mask := mask_g12_6_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_14.symm)
    (by intro i hi; unfold mask_g12_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_18_14.symm)
    (by decide +kernel)

private theorem hst_g12_6_19_14 : statsWU 255 67 30 = (262105, 37690699, 11372598, 6527410499) := groupStats_255_67_30
private def ivs_g12_6_19 : List AQInterval := [⟨14, 237, 2, 2460439, 5478918, 41781856462, 41560888247, 0⟩, ⟨14, 235, 2, 5478919, 5898852, 0, 0, 0⟩, ⟨14, 248, 2, 5898853, 6560000, 0, 0, 0⟩]
private def mask_g12_6_19 (i : Nat) : Bool := (i == 14)
private def pSt_g12_6_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (262105, 37690699, 11372598, 6527410499)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_19 : checkProfileCanon true 19 12 6 ivs_g12_6_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_19) (mask := mask_g12_6_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_14.symm)
    (by intro i hi; unfold mask_g12_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_19_14.symm)
    (by decide +kernel)

private theorem hst_g12_6_20_14 : statsWU 254 67 30 = (260927, 37390309, 11320425, 6450811049) := groupStats_254_67_30
private def ivs_g12_6_20 : List AQInterval := [⟨14, 238, 2, 2591510, 5606048, 29449059670, 29230895069, 0⟩, ⟨14, 236, 2, 5606049, 5876641, 0, 0, 0⟩, ⟨14, 250, 2, 5876642, 6560000, 0, 0, 0⟩]
private def mask_g12_6_20 (i : Nat) : Bool := (i == 14)
private def pSt_g12_6_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260927, 37390309, 11320425, 6450811049)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_20 : checkProfileCanon true 20 12 6 ivs_g12_6_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_20) (mask := mask_g12_6_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_14.symm)
    (by intro i hi; unfold mask_g12_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_20_14.symm)
    (by decide +kernel)

private theorem hst_g12_6_21_14 : statsWU 253 67 30 = (259749, 37091097, 11268252, 6374811201) := groupStats_253_67_30
private def ivs_g12_6_21 : List AQInterval := [⟨14, 236, 2, 2722581, 5784263, 0, 0, 0⟩, ⟨14, 238, 2, 5784264, 5903323, 0, 0, 0⟩, ⟨14, 210, 1, 5903324, 6560000, 122860574522, 122755817338, 0⟩]
private def mask_g12_6_21 (i : Nat) : Bool := (i == 14)
private def pSt_g12_6_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259749, 37091097, 11268252, 6374811201)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_21 : checkProfileCanon true 21 12 6 ivs_g12_6_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_21) (mask := mask_g12_6_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_14.symm)
    (by intro i hi; unfold mask_g12_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_21_14.symm)
    (by decide +kernel)

private theorem hst_g12_6_22_14 : statsWU 252 67 30 = (258571, 36793063, 11216079, 6299408599) := groupStats_252_67_30
private def ivs_g12_6_22 : List AQInterval := [⟨14, 240, 2, 2853652, 5910633, 0, 0, 0⟩, ⟨14, 241, 2, 5910634, 5962899, 0, 0, 0⟩, ⟨14, 211, 1, 5962900, 6560000, 115321374522, 115217552670, 0⟩]
private def mask_g12_6_22 (i : Nat) : Bool := (i == 14)
private def pSt_g12_6_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258571, 36793063, 11216079, 6299408599)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_22 : checkProfileCanon true 22 12 6 ivs_g12_6_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_22) (mask := mask_g12_6_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_14.symm)
    (by intro i hi; unfold mask_g12_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_22_14.symm)
    (by decide +kernel)

private theorem hst_g12_6_23_14 : statsWU 251 67 30 = (257393, 36496207, 11163906, 6224600887) := groupStats_251_67_30
private def ivs_g12_6_23 : List AQInterval := [⟨14, 242, 2, 2984723, 5886721, 0, 0, 0⟩, ⟨14, 211, 1, 5886722, 6560000, 125190172894, 125084480378, 0⟩]
private def mask_g12_6_23 (i : Nat) : Bool := (i == 14)
private def pSt_g12_6_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (257393, 36496207, 11163906, 6224600887)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_23 : checkProfileCanon true 23 12 6 ivs_g12_6_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_23) (mask := mask_g12_6_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_14.symm)
    (by intro i hi; unfold mask_g12_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_23_14.symm)
    (by decide +kernel)

private theorem hst_g12_6_24_14 : statsWU 250 67 30 = (256215, 36200529, 11111733, 6150385709) := groupStats_250_67_30
private def ivs_g12_6_24 : List AQInterval := [⟨14, 245, 2, 3115794, 5825692, 0, 0, 0⟩, ⟨14, 210, 1, 5825693, 6560000, 122860574522, 122755817338, 0⟩]
private def mask_g12_6_24 (i : Nat) : Bool := (i == 14)
private def pSt_g12_6_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (256215, 36200529, 11111733, 6150385709)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_24 : checkProfileCanon true 24 12 6 ivs_g12_6_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_24) (mask := mask_g12_6_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_14.symm)
    (by intro i hi; unfold mask_g12_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_24_14.symm)
    (by decide +kernel)

private theorem hst_g12_6_25_11 : statsWU 259 76 37 = (337440, 49917180, 16651182, 8812699700) := groupStats_259_76_37
private theorem hst_g12_6_25_35 : statsWU 274 73 34 = (333900, 51673300, 15831410, 9618709800) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 73 34 = (51100, 2607500, 2143890, 144202800)) (by decide +kernel : tailPlate 73 34 = (1400, 67760)) (by decide +kernel)
private def ivs_g12_6_25 : List AQInterval := [⟨35, 260, 2, 3246865, 6120876, 63925724878, 63649770575, 0⟩, ⟨11, 265, 2, 6120877, 6560000, 0, 0, 0⟩]
private def mask_g12_6_25 (i : Nat) : Bool := (i == 11) || (((i == 35)))
private def pSt_g12_6_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337440, 49917180, 16651182, 8812699700)
  | 35 => (333900, 51673300, 15831410, 9618709800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_25 : checkProfileCanon true 25 12 6 ivs_g12_6_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_25) (mask := mask_g12_6_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_11.symm | inr hi => subst hi; exact hpT_g12_6_35.symm)
    (by intro i hi; unfold mask_g12_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_25_11.symm | inr hi => subst hi; exact hst_g12_6_25_35.symm)
    (by decide +kernel)

private theorem hst_g12_6_26_11 : statsWU 258 76 37 = (335920, 49523500, 16574441, 8710736580) := groupStats_258_76_37
private def ivs_g12_6_26 : List AQInterval := [⟨11, 250, 2, 3377936, 5006608, 60055314563, 59771274958, 0⟩, ⟨11, 249, 2, 5006609, 5816079, 0, 0, 0⟩, ⟨11, 261, 2, 5816080, 6560000, 0, 0, 0⟩]
private def mask_g12_6_26 (i : Nat) : Bool := (i == 11)
private def pSt_g12_6_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335920, 49523500, 16574441, 8710736580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_26 : checkProfileCanon true 26 12 6 ivs_g12_6_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_26) (mask := mask_g12_6_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_11.symm)
    (by intro i hi; unfold mask_g12_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_26_11.symm)
    (by decide +kernel)

private theorem hst_g12_6_27_11 : statsWU 257 76 37 = (334400, 49131340, 16497700, 8609559300) := groupStats_257_76_37
private def ivs_g12_6_27 : List AQInterval := [⟨11, 250, 2, 3509007, 5530973, 26421338366, 26153424901, 0⟩, ⟨11, 252, 2, 5530974, 5967000, 0, 0, 0⟩, ⟨11, 262, 2, 5967001, 6560000, 0, 0, 0⟩]
private def mask_g12_6_27 (i : Nat) : Bool := (i == 11)
private def pSt_g12_6_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334400, 49131340, 16497700, 8609559300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_27 : checkProfileCanon true 27 12 6 ivs_g12_6_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_27) (mask := mask_g12_6_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_11.symm)
    (by intro i hi; unfold mask_g12_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_27_11.symm)
    (by decide +kernel)

private theorem hst_g12_6_28_11 : statsWU 256 76 37 = (332880, 48740700, 16420959, 8509164820) := groupStats_256_76_37
private def ivs_g12_6_28 : List AQInterval := [⟨11, 252, 2, 3640078, 5703763, 17301338366, 17035235221, 0⟩, ⟨11, 254, 2, 5703764, 6037397, 0, 0, 0⟩, ⟨11, 264, 2, 6037398, 6560000, 0, 0, 0⟩]
private def mask_g12_6_28 (i : Nat) : Bool := (i == 11)
private def pSt_g12_6_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (332880, 48740700, 16420959, 8509164820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_28 : checkProfileCanon true 28 12 6 ivs_g12_6_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_28) (mask := mask_g12_6_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_11.symm)
    (by intro i hi; unfold mask_g12_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_28_11.symm)
    (by decide +kernel)

private theorem hst_g12_6_29_11 : statsWU 255 76 37 = (331360, 48351580, 16344218, 8409550100) := groupStats_255_76_37
private def ivs_g12_6_29 : List AQInterval := [⟨11, 257, 2, 3771149, 5826725, 22673318503, 22398263405, 0⟩, ⟨11, 256, 2, 5826726, 6097609, 0, 0, 0⟩, ⟨11, 265, 2, 6097610, 6560000, 0, 0, 0⟩]
private def mask_g12_6_29 (i : Nat) : Bool := (i == 11)
private def pSt_g12_6_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (331360, 48351580, 16344218, 8409550100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_29 : checkProfileCanon true 29 12 6 ivs_g12_6_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_29) (mask := mask_g12_6_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_11.symm)
    (by intro i hi; unfold mask_g12_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_29_11.symm)
    (by decide +kernel)

private theorem hst_g12_6_30_2 : statsWU 270 81 37 = (394155, 60945540, 20654558, 11225480250) := groupStats_270_81_37
private def ivs_g12_6_30 : List AQInterval := [⟨2, 266, 2, 3902220, 5502219, 109615206215, 109286474335, 0⟩, ⟨2, 266, 2, 5502220, 6272332, 0, 0, 0⟩, ⟨2, 270, 2, 6272333, 6557683, 0, 0, 0⟩, ⟨2, 271, 2, 6557684, 6560000, 0, 0, 0⟩]
private def mask_g12_6_30 (i : Nat) : Bool := (i == 2)
private def pSt_g12_6_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394155, 60945540, 20654558, 11225480250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_30 : checkProfileCanon true 30 12 6 ivs_g12_6_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_30) (mask := mask_g12_6_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_30_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_31_2 : statsWU 269 81 37 = (392445, 60483840, 20562807, 11100821250) := groupStats_269_81_37
private def ivs_g12_6_31 : List AQInterval := [⟨2, 270, 2, 4033291, 5752541, 97317597467, 96986918302, 0⟩, ⟨2, 269, 2, 5752542, 6433299, 0, 0, 0⟩, ⟨2, 271, 2, 6433300, 6560000, 0, 0, 0⟩]
private def mask_g12_6_31 (i : Nat) : Bool := (i == 2)
private def pSt_g12_6_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (392445, 60483840, 20562807, 11100821250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_31 : checkProfileCanon true 31 12 6 ivs_g12_6_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_31) (mask := mask_g12_6_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_31_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_32_2 : statsWU 268 81 37 = (390735, 60023850, 20471056, 10977083940) := groupStats_268_81_37
private def ivs_g12_6_32 : List AQInterval := [⟨2, 272, 2, 4164362, 6152856, 60658406215, 60335748038, 0⟩, ⟨2, 271, 2, 6152857, 6513590, 0, 0, 0⟩, ⟨2, 272, 2, 6513591, 6560000, 0, 0, 0⟩]
private def mask_g12_6_32 (i : Nat) : Bool := (i == 2)
private def pSt_g12_6_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (390735, 60023850, 20471056, 10977083940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_32 : checkProfileCanon true 32 12 6 ivs_g12_6_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_32) (mask := mask_g12_6_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_32_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_33_2 : statsWU 267 81 37 = (389025, 59565570, 20379305, 10854264900) := groupStats_267_81_37
private def ivs_g12_6_33 : List AQInterval := [⟨2, 274, 2, 4295433, 6323198, 44242406215, 43921784648, 0⟩, ⟨2, 273, 2, 6323199, 6560000, 0, 0, 0⟩]
private def mask_g12_6_33 (i : Nat) : Bool := (i == 2)
private def pSt_g12_6_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389025, 59565570, 20379305, 10854264900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_33 : checkProfileCanon true 33 12 6 ivs_g12_6_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_33) (mask := mask_g12_6_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_33_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_34_2 : statsWU 266 81 37 = (387315, 59109000, 20287554, 10732360710) := groupStats_266_81_37
private def ivs_g12_6_34 : List AQInterval := [⟨2, 276, 2, 4426504, 6488732, 27826406215, 27507821258, 0⟩, ⟨2, 275, 2, 6488733, 6560000, 0, 0, 0⟩]
private def mask_g12_6_34 (i : Nat) : Bool := (i == 2)
private def pSt_g12_6_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (387315, 59109000, 20287554, 10732360710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_34 : checkProfileCanon true 34 12 6 ivs_g12_6_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_34) (mask := mask_g12_6_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_34_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_35_2 : statsWU 265 81 37 = (385605, 58654140, 20195803, 10611367950) := groupStats_265_81_37
private def ivs_g12_6_35 : List AQInterval := [⟨2, 275, 2, 4557575, 6560000, 0, 0, 0⟩]
private def mask_g12_6_35 (i : Nat) : Bool := (i == 2)
private def pSt_g12_6_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (385605, 58654140, 20195803, 10611367950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_35 : checkProfileCanon true 35 12 6 ivs_g12_6_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_35) (mask := mask_g12_6_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_35_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_36_2 : statsWU 264 81 37 = (383895, 58200990, 20104052, 10491283200) := groupStats_264_81_37
private def ivs_g12_6_36 : List AQInterval := [⟨2, 277, 2, 4688646, 6560000, 0, 0, 0⟩]
private def mask_g12_6_36 (i : Nat) : Bool := (i == 2)
private def pSt_g12_6_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (383895, 58200990, 20104052, 10491283200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_36 : checkProfileCanon true 36 12 6 ivs_g12_6_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_36) (mask := mask_g12_6_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_36_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_37_2 : statsWU 263 81 37 = (382185, 57749550, 20012301, 10372103040) := groupStats_263_81_37
private def ivs_g12_6_37 : List AQInterval := [⟨2, 279, 2, 4819717, 6560000, 0, 0, 0⟩]
private def mask_g12_6_37 (i : Nat) : Bool := (i == 2)
private def pSt_g12_6_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (382185, 57749550, 20012301, 10372103040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_37 : checkProfileCanon true 37 12 6 ivs_g12_6_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_37) (mask := mask_g12_6_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_37_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_38_0 : statsWU 267 88 41 = (451584, 69879768, 25679696, 12777885288) := groupStats_267_88_41
private theorem hst_g12_6_38_2 : statsWU 262 81 37 = (380475, 57299820, 19920550, 10253824050) := groupStats_262_81_37
private def ivs_g12_6_38 : List AQInterval := [⟨2, 282, 2, 4950788, 6551247, 0, 0, 0⟩, ⟨0, 275, 2, 6551248, 6560000, 0, 0, 0⟩]
private def mask_g12_6_38 (i : Nat) : Bool := (i == 0) || (((i == 2)))
private def pSt_g12_6_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (451584, 69879768, 25679696, 12777885288)
  | 2 => (380475, 57299820, 19920550, 10253824050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_38 : checkProfileCanon true 38 12 6 ivs_g12_6_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_38) (mask := mask_g12_6_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_0.symm | inr hi => subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_38_0.symm | inr hi => subst hi; exact hst_g12_6_38_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_39_0 : statsWU 266 88 41 = (449568, 69341496, 25562005, 12634166664) := groupStats_266_88_41
private def ivs_g12_6_39 : List AQInterval := [⟨0, 276, 2, 5081859, 6560000, 0, 0, 0⟩]
private def mask_g12_6_39 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (449568, 69341496, 25562005, 12634166664)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_39 : checkProfileCanon true 39 12 6 ivs_g12_6_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_39) (mask := mask_g12_6_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_39_0.symm)
    (by decide +kernel)

private theorem hst_g12_6_40_0 : statsWU 265 88 41 = (447552, 68805240, 25444314, 12491522568) := groupStats_265_88_41
private def ivs_g12_6_40 : List AQInterval := [⟨0, 277, 2, 5212930, 6560000, 0, 0, 0⟩]
private def mask_g12_6_40 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (447552, 68805240, 25444314, 12491522568)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_40 : checkProfileCanon true 40 12 6 ivs_g12_6_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_40) (mask := mask_g12_6_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_40_0.symm)
    (by decide +kernel)

private theorem hst_g12_6_41_0 : statsWU 264 88 41 = (445536, 68271000, 25326623, 12349948968) := groupStats_264_88_41
private def ivs_g12_6_41 : List AQInterval := [⟨0, 278, 2, 5344001, 6560000, 0, 0, 0⟩]
private def mask_g12_6_41 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (445536, 68271000, 25326623, 12349948968)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_41 : checkProfileCanon true 41 12 6 ivs_g12_6_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_41) (mask := mask_g12_6_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_41_0.symm)
    (by decide +kernel)

private theorem hst_g12_6_42_0 : statsWU 263 88 41 = (443520, 67738776, 25208932, 12209441832) := groupStats_263_88_41
private def ivs_g12_6_42 : List AQInterval := [⟨0, 280, 2, 5475072, 6560000, 0, 0, 0⟩]
private def mask_g12_6_42 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (443520, 67738776, 25208932, 12209441832)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_42 : checkProfileCanon true 42 12 6 ivs_g12_6_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_42) (mask := mask_g12_6_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_42_0.symm)
    (by decide +kernel)

private theorem hst_g12_6_43_0 : statsWU 262 88 41 = (441504, 67208568, 25091241, 12069997128) := groupStats_262_88_41
private def ivs_g12_6_43 : List AQInterval := [⟨0, 282, 2, 5606143, 6560000, 0, 0, 0⟩]
private def mask_g12_6_43 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (441504, 67208568, 25091241, 12069997128)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_43 : checkProfileCanon true 43 12 6 ivs_g12_6_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_43) (mask := mask_g12_6_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_43_0.symm)
    (by decide +kernel)

private theorem hst_g12_6_44_0 : statsWU 261 88 41 = (439488, 66680376, 24973550, 11931610824) := groupStats_261_88_41
private def ivs_g12_6_44 : List AQInterval := [⟨0, 285, 2, 5737214, 6560000, 0, 0, 0⟩]
private def mask_g12_6_44 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (439488, 66680376, 24973550, 11931610824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_44 : checkProfileCanon true 44 12 6 ivs_g12_6_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_44) (mask := mask_g12_6_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_44_0.symm)
    (by decide +kernel)

private theorem hst_g12_6_45_0 : statsWU 260 88 41 = (437472, 66154200, 24855859, 11794278888) := groupStats_260_88_41
private theorem hst_g12_6_45_1 : statsWU 165 59 25 = (124215, 12007905, 4673760, 1363451635) := groupStats_165_59_25
private def ivs_g12_6_45 : List AQInterval := [⟨0, 292, 2, 5868285, 6409153, 0, 0, 0⟩, ⟨1, 178, 1, 6409154, 6560000, 2959858966, 2903501243, 0⟩]
private def mask_g12_6_45 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g12_6_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (437472, 66154200, 24855859, 11794278888)
  | 1 => (124215, 12007905, 4673760, 1363451635)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_45 : checkProfileCanon true 45 12 6 ivs_g12_6_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_45) (mask := mask_g12_6_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_0.symm | inr hi => subst hi; exact hpT_g12_6_1.symm)
    (by intro i hi; unfold mask_g12_6_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_45_0.symm | inr hi => subst hi; exact hst_g12_6_45_1.symm)
    (by decide +kernel)

private theorem hst_g12_6_46_0 : statsWU 259 88 41 = (435456, 65630040, 24738168, 11657997288) := groupStats_259_88_41
private theorem hst_g12_6_46_1 : statsWU 164 59 25 = (123305, 11857755, 4638465, 1338676885) := groupStats_164_59_25
private def ivs_g12_6_46 : List AQInterval := [⟨0, 293, 2, 5999356, 6303583, 0, 0, 0⟩, ⟨1, 181, 1, 6303584, 6560000, 7814255051, 7755740824, 0⟩]
private def mask_g12_6_46 (i : Nat) : Bool := (i == 0) || (((i == 1)))
private def pSt_g12_6_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (435456, 65630040, 24738168, 11657997288)
  | 1 => (123305, 11857755, 4638465, 1338676885)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_46 : checkProfileCanon true 46 12 6 ivs_g12_6_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_46) (mask := mask_g12_6_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_0.symm | inr hi => subst hi; exact hpT_g12_6_1.symm)
    (by intro i hi; unfold mask_g12_6_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_46_0.symm | inr hi => subst hi; exact hst_g12_6_46_1.symm)
    (by decide +kernel)

theorem groupHi_12_6_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 12 6 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g12_6_6, hpr_g12_6_6⟩
  | 7 => exact ⟨ivs_g12_6_7, hpr_g12_6_7⟩
  | 8 => exact ⟨ivs_g12_6_8, hpr_g12_6_8⟩
  | 9 => exact ⟨ivs_g12_6_9, hpr_g12_6_9⟩
  | 10 => exact ⟨ivs_g12_6_10, hpr_g12_6_10⟩
  | 11 => exact ⟨ivs_g12_6_11, hpr_g12_6_11⟩
  | 12 => exact ⟨ivs_g12_6_12, hpr_g12_6_12⟩
  | 13 => exact ⟨ivs_g12_6_13, hpr_g12_6_13⟩
  | 14 => exact ⟨ivs_g12_6_14, hpr_g12_6_14⟩
  | 15 => exact ⟨ivs_g12_6_15, hpr_g12_6_15⟩
  | 16 => exact ⟨ivs_g12_6_16, hpr_g12_6_16⟩
  | 17 => exact ⟨ivs_g12_6_17, hpr_g12_6_17⟩
  | 18 => exact ⟨ivs_g12_6_18, hpr_g12_6_18⟩
  | 19 => exact ⟨ivs_g12_6_19, hpr_g12_6_19⟩
  | 20 => exact ⟨ivs_g12_6_20, hpr_g12_6_20⟩
  | 21 => exact ⟨ivs_g12_6_21, hpr_g12_6_21⟩
  | 22 => exact ⟨ivs_g12_6_22, hpr_g12_6_22⟩
  | 23 => exact ⟨ivs_g12_6_23, hpr_g12_6_23⟩
  | 24 => exact ⟨ivs_g12_6_24, hpr_g12_6_24⟩
  | 25 => exact ⟨ivs_g12_6_25, hpr_g12_6_25⟩
  | 26 => exact ⟨ivs_g12_6_26, hpr_g12_6_26⟩
  | 27 => exact ⟨ivs_g12_6_27, hpr_g12_6_27⟩
  | 28 => exact ⟨ivs_g12_6_28, hpr_g12_6_28⟩
  | 29 => exact ⟨ivs_g12_6_29, hpr_g12_6_29⟩
  | 30 => exact ⟨ivs_g12_6_30, hpr_g12_6_30⟩
  | 31 => exact ⟨ivs_g12_6_31, hpr_g12_6_31⟩
  | 32 => exact ⟨ivs_g12_6_32, hpr_g12_6_32⟩
  | 33 => exact ⟨ivs_g12_6_33, hpr_g12_6_33⟩
  | 34 => exact ⟨ivs_g12_6_34, hpr_g12_6_34⟩
  | 35 => exact ⟨ivs_g12_6_35, hpr_g12_6_35⟩
  | 36 => exact ⟨ivs_g12_6_36, hpr_g12_6_36⟩
  | 37 => exact ⟨ivs_g12_6_37, hpr_g12_6_37⟩
  | 38 => exact ⟨ivs_g12_6_38, hpr_g12_6_38⟩
  | 39 => exact ⟨ivs_g12_6_39, hpr_g12_6_39⟩
  | 40 => exact ⟨ivs_g12_6_40, hpr_g12_6_40⟩
  | 41 => exact ⟨ivs_g12_6_41, hpr_g12_6_41⟩
  | 42 => exact ⟨ivs_g12_6_42, hpr_g12_6_42⟩
  | 43 => exact ⟨ivs_g12_6_43, hpr_g12_6_43⟩
  | 44 => exact ⟨ivs_g12_6_44, hpr_g12_6_44⟩
  | 45 => exact ⟨ivs_g12_6_45, hpr_g12_6_45⟩
  | 46 => exact ⟨ivs_g12_6_46, hpr_g12_6_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
