import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup31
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

private abbrev pB_g12_6_0 := baseRank_59_26
private abbrev pT_g12_6_0 := tailRank_59_26
private theorem hpT_g12_6_0 : buildWUTables 59 26 = (pB_g12_6_0, pT_g12_6_0) := rank_eq_59_26
private abbrev pB_g12_6_5 := baseRank_76_37
private abbrev pT_g12_6_5 := tailRank_76_37
private theorem hpT_g12_6_5 : buildWUTables 76 37 = (pB_g12_6_5, pT_g12_6_5) := rank_eq_76_37
private abbrev pB_g12_6_14 := baseRank_67_30
private abbrev pT_g12_6_14 := tailRank_67_30
private theorem hpT_g12_6_14 : buildWUTables 67 30 = (pB_g12_6_14, pT_g12_6_14) := rank_eq_67_30
private abbrev pB_g12_6_19 := baseRank_72_32
private abbrev pT_g12_6_19 := tailRank_72_32
private theorem hpT_g12_6_19 : buildWUTables 72 32 = (pB_g12_6_19, pT_g12_6_19) := rank_eq_72_32
private abbrev pB_g12_6_36 := baseRank_88_41
private abbrev pT_g12_6_36 := tailRank_88_41
private theorem hpT_g12_6_36 : buildWUTables 88 41 = (pB_g12_6_36, pT_g12_6_36) := rank_eq_88_41
private abbrev pB_g12_6_51 := baseRank_81_37
private abbrev pT_g12_6_51 := tailRank_81_37
private theorem hpT_g12_6_51 : buildWUTables 81 37 = (pB_g12_6_51, pT_g12_6_51) := rank_eq_81_37
private abbrev pB_g12_6_55 := baseRank_59_25
private abbrev pT_g12_6_55 := tailRank_59_25
private theorem hpT_g12_6_55 : buildWUTables 59 25 = (pB_g12_6_55, pT_g12_6_55) := rank_eq_59_25
private def pTbl_g12_6 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g12_6_0, pT_g12_6_0)
  | 5 => (pB_g12_6_5, pT_g12_6_5)
  | 14 => (pB_g12_6_14, pT_g12_6_14)
  | 19 => (pB_g12_6_19, pT_g12_6_19)
  | 36 => (pB_g12_6_36, pT_g12_6_36)
  | 51 => (pB_g12_6_51, pT_g12_6_51)
  | 55 => (pB_g12_6_55, pT_g12_6_55)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g12_6_6_51 : statsWU 294 81 37 = (435195, 72539340, 22856582, 14502695250) := groupStats_294_81_37
private def ivs_g12_6_6 : List AQInterval := [⟨51, 247, 3, 755553, 2716530, 28761589465, 27724203307, 0⟩, ⟨51, 214, 1, 2716531, 6950000, 287600554490, 287413040197, 0⟩]
private def mask_g12_6_6 (i : Nat) : Bool := (i == 51)
private def pSt_g12_6_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (435195, 72539340, 22856582, 14502695250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_6 : checkProfileCanon true 6 12 6 ivs_g12_6_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_6) (mask := mask_g12_6_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_6_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_7_51 : statsWU 293 81 37 = (433485, 72036600, 22764831, 14354889690) := groupStats_293_81_37
private def ivs_g12_6_7 : List AQInterval := [⟨51, 250, 3, 886624, 2841955, 17899272098, 16969164143, 0⟩, ⟨51, 215, 1, 2841956, 6950000, 291891769489, 291688838216, 0⟩]
private def mask_g12_6_7 (i : Nat) : Bool := (i == 51)
private def pSt_g12_6_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (433485, 72036600, 22764831, 14354889690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_7 : checkProfileCanon true 7 12 6 ivs_g12_6_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_7) (mask := mask_g12_6_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_7_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_8_51 : statsWU 292 81 37 = (431775, 71535570, 22673080, 14208087900) := groupStats_292_81_37
private def ivs_g12_6_8 : List AQInterval := [⟨51, 252, 3, 1017695, 2958244, 2335612210, 1495472237, 0⟩, ⟨51, 217, 1, 2958245, 6950000, 285733951449, 285507708179, 0⟩]
private def mask_g12_6_8 (i : Nat) : Bool := (i == 51)
private def pSt_g12_6_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (431775, 71535570, 22673080, 14208087900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_8 : checkProfileCanon true 8 12 6 ivs_g12_6_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_8) (mask := mask_g12_6_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_8_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_9_51 : statsWU 291 81 37 = (430065, 71036250, 22581329, 14062286460) := groupStats_291_81_37
private def ivs_g12_6_9 : List AQInterval := [⟨51, 256, 3, 1148766, 3025740, 745271588, 0, 0⟩, ⟨51, 218, 1, 3025741, 6950000, 310141213733, 309887096312, 0⟩]
private def mask_g12_6_9 (i : Nat) : Bool := (i == 51)
private def pSt_g12_6_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (430065, 71036250, 22581329, 14062286460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_9 : checkProfileCanon true 9 12 6 ivs_g12_6_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_9) (mask := mask_g12_6_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_9_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_10_51 : statsWU 290 81 37 = (428355, 70538640, 22489578, 13917481950) := groupStats_290_81_37
private def ivs_g12_6_10 : List AQInterval := [⟨51, 258, 3, 1279837, 2944034, 0, 0, 0⟩, ⟨51, 252, 2, 2944035, 5649431, 76942169158, 76279818787, 0⟩, ⟨51, 264, 2, 5649432, 6950000, 0, 0, 0⟩]
private def mask_g12_6_10 (i : Nat) : Bool := (i == 51)
private def pSt_g12_6_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (428355, 70538640, 22489578, 13917481950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_10 : checkProfileCanon true 10 12 6 ivs_g12_6_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_10) (mask := mask_g12_6_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_10_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_11_51 : statsWU 289 81 37 = (426645, 70042740, 22397827, 13773670950) := groupStats_289_81_37
private def ivs_g12_6_11 : List AQInterval := [⟨51, 254, 3, 1410908, 2755621, 0, 0, 0⟩, ⟨51, 247, 2, 2755622, 5060776, 102610287770, 101731225524, 0⟩, ⟨51, 265, 2, 5060777, 6950000, 0, 0, 0⟩]
private def mask_g12_6_11 (i : Nat) : Bool := (i == 51)
private def pSt_g12_6_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (426645, 70042740, 22397827, 13773670950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_11 : checkProfileCanon true 11 12 6 ivs_g12_6_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_11) (mask := mask_g12_6_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_11_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_12_36 : statsWU 293 88 41 = (504000, 84582456, 28739662, 16904937672) := groupStats_293_88_41
private def ivs_g12_6_12 : List AQInterval := [⟨36, 261, 3, 1541979, 3140811, 42661763738, 41221627770, 0⟩, ⟨36, 255, 2, 3140812, 5630255, 120989898251, 120174158234, 0⟩, ⟨36, 265, 2, 5630256, 6950000, 0, 0, 0⟩]
private def mask_g12_6_12 (i : Nat) : Bool := (i == 36)
private def pSt_g12_6_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (504000, 84582456, 28739662, 16904937672)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_12 : checkProfileCanon true 12 12 6 ivs_g12_6_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_12) (mask := mask_g12_6_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_12_36.symm)
    (by decide +kernel)

private theorem hst_g12_6_13_36 : statsWU 292 88 41 = (501984, 83991768, 28621971, 16731866088) := groupStats_292_88_41
private def ivs_g12_6_13 : List AQInterval := [⟨36, 263, 3, 1673050, 3297425, 20072382896, 19080665615, 0⟩, ⟨36, 258, 2, 3297426, 5847447, 115760293426, 114943990671, 0⟩, ⟨36, 266, 2, 5847448, 6950000, 0, 0, 0⟩]
private def mask_g12_6_13 (i : Nat) : Bool := (i == 36)
private def pSt_g12_6_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (501984, 83991768, 28621971, 16731866088)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_13 : checkProfileCanon true 13 12 6 ivs_g12_6_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_13) (mask := mask_g12_6_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_13_36.symm)
    (by decide +kernel)

private theorem hst_g12_6_14_36 : statsWU 291 88 41 = (499968, 83403096, 28504280, 16559973864) := groupStats_291_88_41
private def ivs_g12_6_14 : List AQInterval := [⟨36, 265, 3, 1804121, 3421753, 437175809, 0, 0⟩, ⟨36, 259, 2, 3421754, 5989064, 93008764327, 92214544007, 0⟩, ⟨36, 267, 2, 5989065, 6950000, 0, 0, 0⟩]
private def mask_g12_6_14 (i : Nat) : Bool := (i == 36)
private def pSt_g12_6_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (499968, 83403096, 28504280, 16559973864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_14 : checkProfileCanon true 14 12 6 ivs_g12_6_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_14) (mask := mask_g12_6_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_14_36.symm)
    (by decide +kernel)

private theorem hst_g12_6_15_14 : statsWU 259 67 30 = (266817, 38904039, 11581290, 6839851439) := groupStats_259_67_30
private def ivs_g12_6_15 : List AQInterval := [⟨14, 225, 2, 1935192, 4681735, 57288270244, 56326026333, 0⟩, ⟨14, 250, 2, 4681736, 6950000, 0, 0, 0⟩]
private def mask_g12_6_15 (i : Nat) : Bool := (i == 14)
private def pSt_g12_6_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (266817, 38904039, 11581290, 6839851439)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_15 : checkProfileCanon true 15 12 6 ivs_g12_6_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_15) (mask := mask_g12_6_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_14.symm)
    (by intro i hi; unfold mask_g12_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_15_14.symm)
    (by decide +kernel)

private theorem hst_g12_6_16_14 : statsWU 258 67 30 = (265639, 38598937, 11529117, 6760830021) := groupStats_258_67_30
private def ivs_g12_6_16 : List AQInterval := [⟨14, 228, 2, 2066263, 4955237, 47348800348, 46569772397, 0⟩, ⟨14, 252, 2, 4955238, 6950000, 0, 0, 0⟩]
private def mask_g12_6_16 (i : Nat) : Bool := (i == 14)
private def pSt_g12_6_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (265639, 38598937, 11529117, 6760830021)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_16 : checkProfileCanon true 16 12 6 ivs_g12_6_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_16) (mask := mask_g12_6_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_14.symm)
    (by intro i hi; unfold mask_g12_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_16_14.symm)
    (by decide +kernel)

private theorem hst_g12_6_17_14 : statsWU 257 67 30 = (264461, 38295013, 11476944, 6682417629) := groupStats_257_67_30
private def ivs_g12_6_17 : List AQInterval := [⟨14, 230, 2, 2197334, 5160728, 37298340282, 36648608957, 0⟩, ⟨14, 254, 2, 5160729, 6950000, 0, 0, 0⟩]
private def mask_g12_6_17 (i : Nat) : Bool := (i == 14)
private def pSt_g12_6_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (264461, 38295013, 11476944, 6682417629)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_17 : checkProfileCanon true 17 12 6 ivs_g12_6_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_17) (mask := mask_g12_6_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_14.symm)
    (by intro i hi; unfold mask_g12_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_17_14.symm)
    (by decide +kernel)

private theorem hst_g12_6_18_14 : statsWU 256 67 30 = (263283, 37992267, 11424771, 6604611907) := groupStats_256_67_30
private def ivs_g12_6_18 : List AQInterval := [⟨14, 232, 2, 2328405, 5327747, 29074627010, 28520367525, 0⟩, ⟨14, 258, 2, 5327748, 6950000, 0, 0, 0⟩]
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
private def ivs_g12_6_19 : List AQInterval := [⟨14, 233, 2, 2459476, 5470572, 18621399701, 18141308455, 0⟩, ⟨14, 208, 1, 5470573, 6950000, 0, 0, 0⟩]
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
private def ivs_g12_6_20 : List AQInterval := [⟨14, 235, 2, 2590547, 5597075, 12362628836, 11925621402, 0⟩, ⟨14, 209, 1, 5597076, 6950000, 0, 0, 0⟩]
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
private def ivs_g12_6_21 : List AQInterval := [⟨14, 237, 2, 2721618, 5704704, 6882542864, 6466334361, 0⟩, ⟨14, 209, 1, 5704705, 6950000, 0, 0, 0⟩]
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
private def ivs_g12_6_22 : List AQInterval := [⟨14, 239, 2, 2852689, 5800363, 1784567870, 1411750425, 0⟩, ⟨14, 210, 1, 5800364, 6950000, 0, 0, 0⟩]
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
private def ivs_g12_6_23 : List AQInterval := [⟨14, 241, 2, 2983760, 5802445, 0, 0, 0⟩, ⟨14, 210, 1, 5802446, 6950000, 0, 0, 0⟩]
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
private def ivs_g12_6_24 : List AQInterval := [⟨14, 243, 2, 3114831, 5708579, 0, 0, 0⟩, ⟨14, 209, 1, 5708580, 6950000, 0, 0, 0⟩]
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

private theorem hst_g12_6_25_14 : statsWU 249 67 30 = (255037, 35906029, 11059560, 6076760709) := groupStats_249_67_30
private def ivs_g12_6_25 : List AQInterval := [⟨14, 239, 2, 3245902, 5197758, 0, 0, 0⟩, ⟨14, 207, 1, 5197759, 6950000, 25383322991, 25256500434, 0⟩]
private def mask_g12_6_25 (i : Nat) : Bool := (i == 14)
private def pSt_g12_6_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (255037, 35906029, 11059560, 6076760709)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_25 : checkProfileCanon true 25 12 6 ivs_g12_6_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_25) (mask := mask_g12_6_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_14.symm)
    (by intro i hi; unfold mask_g12_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_25_14.symm)
    (by decide +kernel)

private theorem hst_g12_6_26_5 : statsWU 258 76 37 = (335920, 49523500, 16574441, 8710736580) := groupStats_258_76_37
private theorem hst_g12_6_26_19 : statsWU 241 72 32 = (278718, 38446397, 12948540, 6320975617) := groupStats_241_72_32
private def ivs_g12_6_26 : List AQInterval := [⟨19, 238, 2, 3376973, 6109238, 733211080, 322987281, 0⟩, ⟨5, 270, 2, 6109239, 6950000, 0, 0, 0⟩]
private def mask_g12_6_26 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g12_6_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (335920, 49523500, 16574441, 8710736580)
  | 19 => (278718, 38446397, 12948540, 6320975617)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_26 : checkProfileCanon true 26 12 6 ivs_g12_6_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_26) (mask := mask_g12_6_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => subst hi; exact hpT_g12_6_19.symm)
    (by intro i hi; unfold mask_g12_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_26_5.symm | inr hi => subst hi; exact hst_g12_6_26_19.symm)
    (by decide +kernel)

private theorem hst_g12_6_27_5 : statsWU 257 76 37 = (334400, 49131340, 16497700, 8609559300) := groupStats_257_76_37
private def ivs_g12_6_27 : List AQInterval := [⟨5, 249, 2, 3508044, 5283929, 42907383483, 42094653470, 0⟩, ⟨5, 218, 1, 5283930, 6950000, 176298938814, 175394499862, 0⟩]
private def mask_g12_6_27 (i : Nat) : Bool := (i == 5)
private def pSt_g12_6_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334400, 49131340, 16497700, 8609559300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_27 : checkProfileCanon true 27 12 6 ivs_g12_6_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_27) (mask := mask_g12_6_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_5.symm)
    (by intro i hi; unfold mask_g12_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_27_5.symm)
    (by decide +kernel)

private theorem hst_g12_6_28_5 : statsWU 256 76 37 = (332880, 48740700, 16420959, 8509164820) := groupStats_256_76_37
private def ivs_g12_6_28 : List AQInterval := [⟨5, 252, 2, 3639115, 5534963, 31503289262, 30830854382, 0⟩, ⟨5, 217, 1, 5534964, 6950000, 133825790425, 133579734231, 0⟩]
private def mask_g12_6_28 (i : Nat) : Bool := (i == 5)
private def pSt_g12_6_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332880, 48740700, 16420959, 8509164820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_28 : checkProfileCanon true 28 12 6 ivs_g12_6_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_28) (mask := mask_g12_6_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_5.symm)
    (by intro i hi; unfold mask_g12_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_28_5.symm)
    (by decide +kernel)

private theorem hst_g12_6_29_5 : statsWU 255 76 37 = (331360, 48351580, 16344218, 8409550100) := groupStats_255_76_37
private def ivs_g12_6_29 : List AQInterval := [⟨5, 255, 2, 3770186, 5724180, 23850448781, 23282047009, 0⟩, ⟨5, 217, 1, 5724181, 6950000, 116976401922, 116764326706, 0⟩]
private def mask_g12_6_29 (i : Nat) : Bool := (i == 5)
private def pSt_g12_6_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331360, 48351580, 16344218, 8409550100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_29 : checkProfileCanon true 29 12 6 ivs_g12_6_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_29) (mask := mask_g12_6_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_5.symm)
    (by intro i hi; unfold mask_g12_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_29_5.symm)
    (by decide +kernel)

private theorem hst_g12_6_30_5 : statsWU 254 76 37 = (329840, 47963980, 16267477, 8310712100) := groupStats_254_76_37
private def ivs_g12_6_30 : List AQInterval := [⟨5, 256, 2, 3901257, 5875441, 9892128081, 9405387438, 0⟩, ⟨5, 218, 1, 5875442, 6950000, 100456324276, 100256235877, 0⟩]
private def mask_g12_6_30 (i : Nat) : Bool := (i == 5)
private def pSt_g12_6_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329840, 47963980, 16267477, 8310712100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_30 : checkProfileCanon true 30 12 6 ivs_g12_6_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_30) (mask := mask_g12_6_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_5.symm)
    (by intro i hi; unfold mask_g12_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_30_5.symm)
    (by decide +kernel)

private theorem hst_g12_6_31_5 : statsWU 253 76 37 = (328320, 47577900, 16190736, 8212647780) := groupStats_253_76_37
private def ivs_g12_6_31 : List AQInterval := [⟨5, 258, 2, 4032328, 6010399, 1261301429, 777184108, 0⟩, ⟨5, 219, 1, 6010400, 6950000, 88560145790, 88359841398, 0⟩]
private def mask_g12_6_31 (i : Nat) : Bool := (i == 5)
private def pSt_g12_6_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328320, 47577900, 16190736, 8212647780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_31 : checkProfileCanon true 31 12 6 ivs_g12_6_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_31) (mask := mask_g12_6_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_5.symm)
    (by intro i hi; unfold mask_g12_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_31_5.symm)
    (by decide +kernel)

private theorem hst_g12_6_32_51 : statsWU 268 81 37 = (390735, 60023850, 20471056, 10977083940) := groupStats_268_81_37
private def ivs_g12_6_32 : List AQInterval := [⟨51, 268, 2, 4163399, 5932423, 39020057982, 37844770037, 0⟩, ⟨51, 279, 2, 5932424, 6950000, 0, 0, 0⟩]
private def mask_g12_6_32 (i : Nat) : Bool := (i == 51)
private def pSt_g12_6_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (390735, 60023850, 20471056, 10977083940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_32 : checkProfileCanon true 32 12 6 ivs_g12_6_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_32) (mask := mask_g12_6_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_32_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_33_51 : statsWU 267 81 37 = (389025, 59565570, 20379305, 10854264900) := groupStats_267_81_37
private def ivs_g12_6_33 : List AQInterval := [⟨51, 271, 2, 4294470, 6164710, 27768319394, 27103772044, 0⟩, ⟨51, 280, 2, 6164711, 6950000, 0, 0, 0⟩]
private def mask_g12_6_33 (i : Nat) : Bool := (i == 51)
private def pSt_g12_6_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389025, 59565570, 20379305, 10854264900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_33 : checkProfileCanon true 33 12 6 ivs_g12_6_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_33) (mask := mask_g12_6_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_33_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_34_51 : statsWU 266 81 37 = (387315, 59109000, 20287554, 10732360710) := groupStats_266_81_37
private def ivs_g12_6_34 : List AQInterval := [⟨51, 273, 2, 4425541, 6336126, 15567398360, 14917176523, 0⟩, ⟨51, 282, 2, 6336127, 6950000, 0, 0, 0⟩]
private def mask_g12_6_34 (i : Nat) : Bool := (i == 51)
private def pSt_g12_6_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (387315, 59109000, 20287554, 10732360710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_34 : checkProfileCanon true 34 12 6 ivs_g12_6_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_34) (mask := mask_g12_6_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_34_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_35_51 : statsWU 265 81 37 = (385605, 58654140, 20195803, 10611367950) := groupStats_265_81_37
private def ivs_g12_6_35 : List AQInterval := [⟨51, 275, 2, 4556612, 6471630, 6097211104, 5406041204, 0⟩, ⟨51, 284, 2, 6471631, 6950000, 0, 0, 0⟩]
private def mask_g12_6_35 (i : Nat) : Bool := (i == 51)
private def pSt_g12_6_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (385605, 58654140, 20195803, 10611367950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_35 : checkProfileCanon true 35 12 6 ivs_g12_6_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_35) (mask := mask_g12_6_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_35_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_36_51 : statsWU 264 81 37 = (383895, 58200990, 20104052, 10491283200) := groupStats_264_81_37
private def ivs_g12_6_36 : List AQInterval := [⟨51, 278, 2, 4687683, 6562056, 4244969424, 3672762797, 0⟩, ⟨51, 235, 1, 6562057, 6950000, 148004076609, 147592020161, 0⟩]
private def mask_g12_6_36 (i : Nat) : Bool := (i == 51)
private def pSt_g12_6_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (383895, 58200990, 20104052, 10491283200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_36 : checkProfileCanon true 36 12 6 ivs_g12_6_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_36) (mask := mask_g12_6_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_36_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_37_51 : statsWU 263 81 37 = (382185, 57749550, 20012301, 10372103040) := groupStats_263_81_37
private def ivs_g12_6_37 : List AQInterval := [⟨51, 280, 2, 4818754, 6588586, 0, 0, 0⟩, ⟨51, 236, 1, 6588587, 6950000, 173002954204, 169716143730, 0⟩]
private def mask_g12_6_37 (i : Nat) : Bool := (i == 51)
private def pSt_g12_6_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (382185, 57749550, 20012301, 10372103040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_37 : checkProfileCanon true 37 12 6 ivs_g12_6_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_37) (mask := mask_g12_6_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_37_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_38_36 : statsWU 267 88 41 = (451584, 69879768, 25679696, 12777885288) := groupStats_267_88_41
private def ivs_g12_6_38 : List AQInterval := [⟨36, 282, 2, 4949825, 6950000, 14455971499, 13702297546, 0⟩]
private def mask_g12_6_38 (i : Nat) : Bool := (i == 36)
private def pSt_g12_6_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (451584, 69879768, 25679696, 12777885288)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_38 : checkProfileCanon true 38 12 6 ivs_g12_6_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_38) (mask := mask_g12_6_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_38_36.symm)
    (by decide +kernel)

private theorem hst_g12_6_39_36 : statsWU 266 88 41 = (449568, 69341496, 25562005, 12634166664) := groupStats_266_88_41
private def ivs_g12_6_39 : List AQInterval := [⟨36, 282, 2, 5080896, 6950000, 0, 0, 0⟩]
private def mask_g12_6_39 (i : Nat) : Bool := (i == 36)
private def pSt_g12_6_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (449568, 69341496, 25562005, 12634166664)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_39 : checkProfileCanon true 39 12 6 ivs_g12_6_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_39) (mask := mask_g12_6_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_39_36.symm)
    (by decide +kernel)

private theorem hst_g12_6_40_36 : statsWU 265 88 41 = (447552, 68805240, 25444314, 12491522568) := groupStats_265_88_41
private def ivs_g12_6_40 : List AQInterval := [⟨36, 283, 2, 5211967, 6950000, 0, 0, 0⟩]
private def mask_g12_6_40 (i : Nat) : Bool := (i == 36)
private def pSt_g12_6_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (447552, 68805240, 25444314, 12491522568)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_40 : checkProfileCanon true 40 12 6 ivs_g12_6_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_40) (mask := mask_g12_6_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_40_36.symm)
    (by decide +kernel)

private theorem hst_g12_6_41_36 : statsWU 264 88 41 = (445536, 68271000, 25326623, 12349948968) := groupStats_264_88_41
private def ivs_g12_6_41 : List AQInterval := [⟨36, 284, 2, 5343038, 6950000, 0, 0, 0⟩]
private def mask_g12_6_41 (i : Nat) : Bool := (i == 36)
private def pSt_g12_6_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (445536, 68271000, 25326623, 12349948968)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_41 : checkProfileCanon true 41 12 6 ivs_g12_6_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_41) (mask := mask_g12_6_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_41_36.symm)
    (by decide +kernel)

private theorem hst_g12_6_42_36 : statsWU 263 88 41 = (443520, 67738776, 25208932, 12209441832) := groupStats_263_88_41
private def ivs_g12_6_42 : List AQInterval := [⟨36, 286, 2, 5474109, 6950000, 0, 0, 0⟩]
private def mask_g12_6_42 (i : Nat) : Bool := (i == 36)
private def pSt_g12_6_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (443520, 67738776, 25208932, 12209441832)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_42 : checkProfileCanon true 42 12 6 ivs_g12_6_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_42) (mask := mask_g12_6_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_42_36.symm)
    (by decide +kernel)

private theorem hst_g12_6_43_36 : statsWU 262 88 41 = (441504, 67208568, 25091241, 12069997128) := groupStats_262_88_41
private def ivs_g12_6_43 : List AQInterval := [⟨36, 289, 2, 5605180, 6950000, 0, 0, 0⟩]
private def mask_g12_6_43 (i : Nat) : Bool := (i == 36)
private def pSt_g12_6_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (441504, 67208568, 25091241, 12069997128)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_43 : checkProfileCanon true 43 12 6 ivs_g12_6_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_43) (mask := mask_g12_6_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_43_36.symm)
    (by decide +kernel)

private theorem hst_g12_6_44_36 : statsWU 261 88 41 = (439488, 66680376, 24973550, 11931610824) := groupStats_261_88_41
private theorem hst_g12_6_44_55 : statsWU 166 59 25 = (125125, 12158965, 4709055, 1388527595) := groupStats_166_59_25
private def ivs_g12_6_44 : List AQInterval := [⟨36, 289, 2, 5736251, 6438857, 0, 0, 0⟩, ⟨55, 178, 1, 6438858, 6950000, 0, 0, 0⟩]
private def mask_g12_6_44 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g12_6_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (439488, 66680376, 24973550, 11931610824)
  | 55 => (125125, 12158965, 4709055, 1388527595)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_44 : checkProfileCanon true 44 12 6 ivs_g12_6_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_44) (mask := mask_g12_6_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_36.symm | inr hi => subst hi; exact hpT_g12_6_55.symm)
    (by intro i hi; unfold mask_g12_6_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_44_36.symm | inr hi => subst hi; exact hst_g12_6_44_55.symm)
    (by decide +kernel)

private theorem hst_g12_6_45_36 : statsWU 260 88 41 = (437472, 66154200, 24855859, 11794278888) := groupStats_260_88_41
private theorem hst_g12_6_45_55 : statsWU 165 59 25 = (124215, 12007905, 4673760, 1363451635) := groupStats_165_59_25
private def ivs_g12_6_45 : List AQInterval := [⟨36, 292, 2, 5867322, 6217875, 0, 0, 0⟩, ⟨55, 180, 1, 6217876, 6950000, 0, 0, 0⟩]
private def mask_g12_6_45 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g12_6_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (437472, 66154200, 24855859, 11794278888)
  | 55 => (124215, 12007905, 4673760, 1363451635)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_45 : checkProfileCanon true 45 12 6 ivs_g12_6_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_45) (mask := mask_g12_6_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_36.symm | inr hi => subst hi; exact hpT_g12_6_55.symm)
    (by intro i hi; unfold mask_g12_6_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_45_36.symm | inr hi => subst hi; exact hst_g12_6_45_55.symm)
    (by decide +kernel)

private theorem hst_g12_6_46_0 : statsWU 145 59 26 = (106947, 9259101, 4019544, 930913659) := groupStats_145_59_26
private def ivs_g12_6_46 : List AQInterval := [⟨0, 173, 1, 5998393, 6950000, 4728079988, 4608267377, 0⟩]
private def mask_g12_6_46 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (106947, 9259101, 4019544, 930913659)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_46 : checkProfileCanon true 46 12 6 ivs_g12_6_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_46) (mask := mask_g12_6_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_46_0.symm)
    (by decide +kernel)

private theorem hst_g12_6_47_0 : statsWU 144 59 26 = (106029, 9125991, 3983805, 911612709) := groupStats_144_59_26
private def ivs_g12_6_47 : List AQInterval := [⟨0, 172, 1, 6129464, 6950000, 0, 0, 0⟩]
private def mask_g12_6_47 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (106029, 9125991, 3983805, 911612709)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_47 : checkProfileCanon true 47 12 6 ivs_g12_6_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_47) (mask := mask_g12_6_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_47_0.symm)
    (by decide +kernel)

private theorem hst_g12_6_48_0 : statsWU 143 59 26 = (105111, 8993799, 3948066, 892577061) := groupStats_143_59_26
private def ivs_g12_6_48 : List AQInterval := [⟨0, 172, 1, 6260535, 6950000, 0, 0, 0⟩]
private def mask_g12_6_48 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (105111, 8993799, 3948066, 892577061)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_48 : checkProfileCanon true 48 12 6 ivs_g12_6_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_48) (mask := mask_g12_6_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_48_0.symm)
    (by decide +kernel)

private theorem hst_g12_6_49_0 : statsWU 142 59 26 = (104193, 8862525, 3912327, 873804879) := groupStats_142_59_26
private def ivs_g12_6_49 : List AQInterval := [⟨0, 173, 1, 6391606, 6950000, 0, 0, 0⟩]
private def mask_g12_6_49 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (104193, 8862525, 3912327, 873804879)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_49 : checkProfileCanon true 49 12 6 ivs_g12_6_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_49) (mask := mask_g12_6_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_49_0.symm)
    (by decide +kernel)

private theorem hst_g12_6_50_0 : statsWU 141 59 26 = (103275, 8732169, 3876588, 855294327) := groupStats_141_59_26
private def ivs_g12_6_50 : List AQInterval := [⟨0, 174, 1, 6522677, 6950000, 0, 0, 0⟩]
private def mask_g12_6_50 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (103275, 8732169, 3876588, 855294327)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_50 : checkProfileCanon true 50 12 6 ivs_g12_6_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_50) (mask := mask_g12_6_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_50_0.symm)
    (by decide +kernel)

theorem groupHi_12_6_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 50) :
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
  | 47 => exact ⟨ivs_g12_6_47, hpr_g12_6_47⟩
  | 48 => exact ⟨ivs_g12_6_48, hpr_g12_6_48⟩
  | 49 => exact ⟨ivs_g12_6_49, hpr_g12_6_49⟩
  | 50 => exact ⟨ivs_g12_6_50, hpr_g12_6_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
