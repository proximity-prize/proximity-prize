import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup46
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

private abbrev pB_g9_4_0 := baseRank_91_43
private abbrev pT_g9_4_0 := tailRank_91_43
private theorem hpT_g9_4_0 : buildWUTables 91 43 = (pB_g9_4_0, pT_g9_4_0) := rank_eq_91_43
private abbrev pB_g9_4_2 := baseRank_84_39
private abbrev pT_g9_4_2 := tailRank_84_39
private theorem hpT_g9_4_2 : buildWUTables 84 39 = (pB_g9_4_2, pT_g9_4_2) := rank_eq_84_39
private abbrev pB_g9_4_7 := baseRank_74_34
private abbrev pT_g9_4_7 := tailRank_74_34
private theorem hpT_g9_4_7 : buildWUTables 74 34 = (pB_g9_4_7, pT_g9_4_7) := rank_eq_74_34
private abbrev pB_g9_4_8 := baseRank_71_32
private abbrev pT_g9_4_8 := tailRank_71_32
private theorem hpT_g9_4_8 : buildWUTables 71 32 = (pB_g9_4_8, pT_g9_4_8) := rank_eq_71_32
private abbrev pB_g9_4_11 := baseRank_79_39
private abbrev pT_g9_4_11 := tailRank_79_39
private theorem hpT_g9_4_11 : buildWUTables 79 39 = (pB_g9_4_11, pT_g9_4_11) := rank_eq_79_39
private abbrev pB_g9_4_16 := baseRank_75_34
private abbrev pT_g9_4_16 := tailRank_75_34
private theorem hpT_g9_4_16 : buildWUTables 75 34 = (pB_g9_4_16, pT_g9_4_16) := rank_eq_75_34
private abbrev pB_g9_4_21 := baseRank_82_38
private abbrev pT_g9_4_21 := tailRank_82_38
private theorem hpT_g9_4_21 : buildWUTables 82 38 = (pB_g9_4_21, pT_g9_4_21) := rank_eq_82_38
private def pTbl_g9_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g9_4_0, pT_g9_4_0)
  | 2 => (pB_g9_4_2, pT_g9_4_2)
  | 7 => (pB_g9_4_7, pT_g9_4_7)
  | 8 => (pB_g9_4_8, pT_g9_4_8)
  | 11 => (pB_g9_4_11, pT_g9_4_11)
  | 16 => (pB_g9_4_16, pT_g9_4_16)
  | 21 => (pB_g9_4_21, pT_g9_4_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_4_5_2 : statsWU 295 84 39 = (467360, 78465420, 25465520, 15758412740) := groupStats_295_84_39
private def ivs_g9_4_5 : List AQInterval := [⟨2, 244, 4, 635252, 1903377, 130621676702, 129094151336, 0⟩, ⟨2, 232, 2, 1903378, 4309793, 380322641368, 379804358609, 0⟩, ⟨2, 302, 3, 4309794, 6560000, 0, 0, 0⟩]
private def mask_g9_4_5 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (467360, 78465420, 25465520, 15758412740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_5 : checkProfileCanon true 5 9 4 ivs_g9_4_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_5) (mask := mask_g9_4_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_5_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_6_2 : statsWU 294 84 39 = (465520, 77922620, 25363020, 15598286740) := groupStats_294_84_39
private def ivs_g9_4_6 : List AQInterval := [⟨2, 249, 4, 766323, 2119447, 100927314504, 99498198160, 0⟩, ⟨2, 237, 2, 2119448, 4768176, 362173590938, 361632413984, 0⟩, ⟨2, 304, 3, 4768177, 6560000, 0, 0, 0⟩]
private def mask_g9_4_6 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (465520, 77922620, 25363020, 15598286740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_6 : checkProfileCanon true 6 9 4 ivs_g9_4_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_6) (mask := mask_g9_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_6_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_7_2 : statsWU 293 84 39 = (463680, 77381660, 25260520, 15439244500) := groupStats_293_84_39
private def ivs_g9_4_7 : List AQInterval := [⟨2, 253, 4, 897394, 2293496, 71568669740, 70352419854, 0⟩, ⟨2, 240, 2, 2293497, 4995419, 351788760264, 351242888828, 0⟩, ⟨2, 307, 3, 4995420, 6560000, 0, 0, 0⟩]
private def mask_g9_4_7 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (463680, 77381660, 25260520, 15439244500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_7 : checkProfileCanon true 7 9 4 ivs_g9_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_7) (mask := mask_g9_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_7_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_8_2 : statsWU 292 84 39 = (461840, 76842540, 25158020, 15281282340) := groupStats_292_84_39
private def ivs_g9_4_8 : List AQInterval := [⟨2, 257, 4, 1028465, 2442755, 47237842119, 45867974383, 0⟩, ⟨2, 241, 2, 2442756, 5135913, 319098131269, 318626603573, 0⟩, ⟨2, 309, 3, 5135914, 6560000, 0, 0, 0⟩]
private def mask_g9_4_8 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (461840, 76842540, 25158020, 15281282340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_8 : checkProfileCanon true 8 9 4 ivs_g9_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_8) (mask := mask_g9_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_8_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_9_2 : statsWU 291 84 39 = (460000, 76305260, 25055520, 15124396580) := groupStats_291_84_39
private def ivs_g9_4_9 : List AQInterval := [⟨2, 260, 4, 1159536, 2571939, 18778819808, 17678598420, 0⟩, ⟨2, 242, 2, 2571940, 5205408, 303712872306, 303192551469, 0⟩, ⟨2, 312, 3, 5205409, 6560000, 0, 0, 0⟩]
private def mask_g9_4_9 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (460000, 76305260, 25055520, 15124396580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_9 : checkProfileCanon true 9 9 4 ivs_g9_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_9) (mask := mask_g9_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_9_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_10_2 : statsWU 290 84 39 = (458160, 75769820, 24953020, 14968583540) := groupStats_290_84_39
private def ivs_g9_4_10 : List AQInterval := [⟨2, 264, 4, 1290607, 2655679, 4849525233, 3945448806, 0⟩, ⟨2, 242, 2, 2655680, 5109921, 306493679456, 305906110570, 0⟩, ⟨2, 254, 2, 5109922, 6560000, 0, 0, 0⟩]
private def mask_g9_4_10 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458160, 75769820, 24953020, 14968583540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_10 : checkProfileCanon true 10 9 4 ivs_g9_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_10) (mask := mask_g9_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_10_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_11_2 : statsWU 289 84 39 = (456320, 75236220, 24850520, 14813839540) := groupStats_289_84_39
private def ivs_g9_4_11 : List AQInterval := [⟨2, 264, 4, 1421678, 2555516, 0, 0, 0⟩, ⟨2, 264, 3, 2555517, 4337265, 58440801744, 57498830698, 0⟩, ⟨2, 246, 2, 4337266, 6560000, 0, 0, 0⟩]
private def mask_g9_4_11 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456320, 75236220, 24850520, 14813839540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_11 : checkProfileCanon true 11 9 4 ivs_g9_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_11) (mask := mask_g9_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_11_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_12_2 : statsWU 288 84 39 = (454480, 74704460, 24748020, 14660160900) := groupStats_288_84_39
private def ivs_g9_4_12 : List AQInterval := [⟨2, 259, 4, 1552749, 2204566, 0, 0, 0⟩, ⟨2, 253, 3, 2204567, 3562636, 116918848341, 115766258063, 0⟩, ⟨2, 247, 2, 3562637, 6560000, 0, 0, 0⟩]
private def mask_g9_4_12 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (454480, 74704460, 24748020, 14660160900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_12 : checkProfileCanon true 12 9 4 ivs_g9_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_12) (mask := mask_g9_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_12_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_13_0 : statsWU 292 91 43 = (533610, 89657260, 31460990, 17884197870) := groupStats_292_91_43
private def ivs_g9_4_13 : List AQInterval := [⟨0, 272, 4, 1683820, 2892711, 22407311748, 21324141763, 0⟩, ⟨0, 272, 3, 2892712, 4692845, 54095542151, 53221690482, 0⟩, ⟨0, 253, 2, 4692846, 6560000, 0, 0, 0⟩]
private def mask_g9_4_13 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (533610, 89657260, 31460990, 17884197870)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_13 : checkProfileCanon true 13 9 4 ivs_g9_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_13) (mask := mask_g9_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_13_0.symm)
    (by decide +kernel)

private theorem hst_g9_4_14_0 : statsWU 291 91 43 = (531454, 89027708, 31330728, 17700368686) := groupStats_291_91_43
private def ivs_g9_4_14 : List AQInterval := [⟨0, 276, 4, 1814891, 2996410, 0, 0, 0⟩, ⟨0, 274, 3, 2996411, 4803942, 34989181356, 34132603358, 0⟩, ⟨0, 254, 2, 4803943, 6560000, 0, 0, 0⟩]
private def mask_g9_4_14 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (531454, 89027708, 31330728, 17700368686)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_14 : checkProfileCanon true 14 9 4 ivs_g9_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_14) (mask := mask_g9_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_14_0.symm)
    (by decide +kernel)

private theorem hst_g9_4_15_0 : statsWU 290 91 43 = (529298, 88400312, 31200466, 17517796450) := groupStats_290_91_43
private def ivs_g9_4_15 : List AQInterval := [⟨0, 273, 4, 1945962, 2544894, 0, 0, 0⟩, ⟨0, 259, 3, 2544895, 3656161, 161044685369, 159120775504, 0⟩, ⟨0, 253, 2, 3656162, 6560000, 56035005563, 55566187833, 0⟩]
private def mask_g9_4_15 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529298, 88400312, 31200466, 17517796450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_15 : checkProfileCanon true 15 9 4 ivs_g9_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_15) (mask := mask_g9_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_15_0.symm)
    (by decide +kernel)

private theorem hst_g9_4_16_0 : statsWU 289 91 43 = (527142, 87775072, 31070204, 17336476850) := groupStats_289_91_43
private theorem hst_g9_4_16_11 : statsWU 268 79 39 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_39
private def ivs_g9_4_16 : List AQInterval := [⟨0, 276, 4, 2077033, 2354451, 0, 0, 0⟩, ⟨11, 249, 3, 2354452, 3802983, 31704904212, 30667705894, 0⟩, ⟨11, 241, 2, 3802984, 6560000, 0, 0, 0⟩]
private def mask_g9_4_16 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (527142, 87775072, 31070204, 17336476850)
  | 11 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_16 : checkProfileCanon true 16 9 4 ivs_g9_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_16) (mask := mask_g9_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_16_0.symm | inr hi => subst hi; exact hst_g9_4_16_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_17_11 : statsWU 267 79 39 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_39
private def ivs_g9_4_17 : List AQInterval := [⟨11, 248, 3, 2208104, 3467321, 57219073259, 55782145468, 0⟩, ⟨11, 240, 2, 3467322, 5889050, 87918330843, 87369019900, 0⟩, ⟨11, 251, 2, 5889051, 6560000, 0, 0, 0⟩]
private def mask_g9_4_17 (i : Nat) : Bool := (i == 11)
private def pSt_g9_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_17 : checkProfileCanon true 17 9 4 ivs_g9_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_17) (mask := mask_g9_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_17_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_18_11 : statsWU 266 79 39 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_39
private def ivs_g9_4_18 : List AQInterval := [⟨11, 252, 3, 2339175, 3767603, 37420111869, 36416851977, 0⟩, ⟨11, 246, 2, 3767604, 6475275, 66575023055, 66133444846, 0⟩, ⟨11, 258, 2, 6475276, 6560000, 0, 0, 0⟩]
private def mask_g9_4_18 (i : Nat) : Bool := (i == 11)
private def pSt_g9_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_18 : checkProfileCanon true 18 9 4 ivs_g9_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_18) (mask := mask_g9_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_18_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_19_11 : statsWU 265 79 39 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_39
private def ivs_g9_4_19 : List AQInterval := [⟨11, 255, 3, 2470246, 3962260, 22269369162, 21361442840, 0⟩, ⟨11, 244, 2, 3962261, 6560000, 10205172550, 9852217273, 0⟩]
private def mask_g9_4_19 (i : Nat) : Bool := (i == 11)
private def pSt_g9_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_19 : checkProfileCanon true 19 9 4 ivs_g9_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_19) (mask := mask_g9_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_19_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_20_11 : statsWU 264 79 39 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_39
private def ivs_g9_4_20 : List AQInterval := [⟨11, 258, 3, 2601317, 4112181, 11218947513, 10494968569, 0⟩, ⟨11, 244, 2, 4112182, 6560000, 0, 0, 0⟩]
private def mask_g9_4_20 (i : Nat) : Bool := (i == 11)
private def pSt_g9_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_20 : checkProfileCanon true 20 9 4 ivs_g9_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_20) (mask := mask_g9_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_20_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_21_2 : statsWU 279 84 39 = (437920, 70001420, 23825520, 13324387140) := groupStats_279_84_39
private def ivs_g9_4_21 : List AQInterval := [⟨2, 269, 3, 2732388, 4022685, 86377983480, 84783559089, 0⟩, ⟨2, 258, 2, 4022686, 6375640, 157530317297, 156936735092, 0⟩, ⟨2, 268, 2, 6375641, 6560000, 0, 0, 0⟩]
private def mask_g9_4_21 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437920, 70001420, 23825520, 13324387140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_21 : checkProfileCanon true 21 9 4 ivs_g9_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_21) (mask := mask_g9_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_21_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_22_2 : statsWU 278 84 39 = (436080, 69488060, 23723020, 13181159700) := groupStats_278_84_39
private def ivs_g9_4_22 : List AQInterval := [⟨2, 273, 3, 2863459, 4256297, 61409806001, 60264183843, 0⟩, ⟨2, 257, 2, 4256298, 6560000, 46386617415, 45956453219, 0⟩]
private def mask_g9_4_22 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (436080, 69488060, 23723020, 13181159700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_22 : checkProfileCanon true 22 9 4 ivs_g9_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_22) (mask := mask_g9_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_22_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_23_2 : statsWU 277 84 39 = (434240, 68976540, 23620520, 13038957140) := groupStats_277_84_39
private def ivs_g9_4_23 : List AQInterval := [⟨2, 276, 3, 2994530, 4436807, 36520935976, 35641116065, 0⟩, ⟨2, 256, 2, 4436808, 6560000, 0, 0, 0⟩]
private def mask_g9_4_23 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (434240, 68976540, 23620520, 13038957140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_23 : checkProfileCanon true 23 9 4 ivs_g9_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_23) (mask := mask_g9_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_23_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_24_2 : statsWU 276 84 39 = (432400, 68466860, 23518020, 12897775780) := groupStats_276_84_39
private def ivs_g9_4_24 : List AQInterval := [⟨2, 279, 3, 3125601, 4588213, 16539434424, 15836004200, 0⟩, ⟨2, 257, 2, 4588214, 6560000, 0, 0, 0⟩]
private def mask_g9_4_24 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (432400, 68466860, 23518020, 12897775780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_24 : checkProfileCanon true 24 9 4 ivs_g9_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_24) (mask := mask_g9_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_24_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_25_2 : statsWU 275 84 39 = (430560, 67959020, 23415520, 12757611940) := groupStats_275_84_39
private def ivs_g9_4_25 : List AQInterval := [⟨2, 282, 3, 3256672, 4710202, 474261169, 0, 0⟩, ⟨2, 257, 2, 4710203, 6560000, 0, 0, 0⟩]
private def mask_g9_4_25 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (430560, 67959020, 23415520, 12757611940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_25 : checkProfileCanon true 25 9 4 ivs_g9_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_25) (mask := mask_g9_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_25_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_26_2 : statsWU 274 84 39 = (428720, 67453020, 23313020, 12618461940) := groupStats_274_84_39
private def ivs_g9_4_26 : List AQInterval := [⟨2, 285, 3, 3387743, 4684157, 0, 0, 0⟩, ⟨2, 258, 2, 4684158, 6560000, 0, 0, 0⟩]
private def mask_g9_4_26 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428720, 67453020, 23313020, 12618461940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_26 : checkProfileCanon true 26 9 4 ivs_g9_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_26) (mask := mask_g9_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_26_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_27_2 : statsWU 273 84 39 = (426880, 66948860, 23210520, 12480322100) := groupStats_273_84_39
private def ivs_g9_4_27 : List AQInterval := [⟨2, 280, 3, 3518814, 4211314, 0, 0, 0⟩, ⟨2, 254, 2, 4211315, 5643277, 171756434028, 170778323644, 0⟩, ⟨2, 260, 2, 5643278, 6560000, 0, 0, 0⟩]
private def mask_g9_4_27 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (426880, 66948860, 23210520, 12480322100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_27 : checkProfileCanon true 27 9 4 ivs_g9_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_27) (mask := mask_g9_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_27_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_28_0 : statsWU 277 91 43 = (501270, 80440360, 29507060, 15256777690) := groupStats_277_91_43
private def ivs_g9_4_28 : List AQInterval := [⟨0, 293, 3, 3649885, 5182244, 5575186666, 4755251072, 0⟩, ⟨0, 261, 2, 5182245, 6560000, 0, 0, 0⟩]
private def mask_g9_4_28 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501270, 80440360, 29507060, 15256777690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_28 : checkProfileCanon true 28 9 4 ivs_g9_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_28) (mask := mask_g9_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_28_0.symm)
    (by decide +kernel)

private theorem hst_g9_4_29_0 : statsWU 276 91 43 = (499114, 79843148, 29376798, 15091349966) := groupStats_276_91_43
private def ivs_g9_4_29 : List AQInterval := [⟨0, 297, 3, 3780956, 5242127, 2776289791, 1961909939, 0⟩, ⟨0, 261, 2, 5242128, 6560000, 0, 0, 0⟩]
private def mask_g9_4_29 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499114, 79843148, 29376798, 15091349966)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_29 : checkProfileCanon true 29 9 4 ivs_g9_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_29) (mask := mask_g9_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_29_0.symm)
    (by decide +kernel)

private theorem hst_g9_4_30_0 : statsWU 275 91 43 = (496958, 79248092, 29246536, 14927114510) := groupStats_275_91_43
private def ivs_g9_4_30 : List AQInterval := [⟨0, 296, 3, 3912027, 5057437, 0, 0, 0⟩, ⟨0, 262, 2, 5057438, 6560000, 0, 0, 0⟩]
private def mask_g9_4_30 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496958, 79248092, 29246536, 14927114510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_30 : checkProfileCanon true 30 9 4 ivs_g9_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_30) (mask := mask_g9_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_30_0.symm)
    (by decide +kernel)

private theorem hst_g9_4_31_0 : statsWU 274 91 43 = (494802, 78655192, 29116274, 14764067010) := groupStats_274_91_43
private theorem hst_g9_4_31_11 : statsWU 253 79 39 = (351780, 51223760, 18020320, 8855528500) := groupStats_253_79_39
private def ivs_g9_4_31 : List AQInterval := [⟨0, 293, 3, 4043098, 4512909, 0, 0, 0⟩, ⟨11, 252, 2, 4512910, 6440638, 52574097057, 51946425291, 0⟩, ⟨11, 257, 2, 6440639, 6560000, 0, 0, 0⟩]
private def mask_g9_4_31 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494802, 78655192, 29116274, 14764067010)
  | 11 => (351780, 51223760, 18020320, 8855528500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_31 : checkProfileCanon true 31 9 4 ivs_g9_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_31) (mask := mask_g9_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_31_0.symm | inr hi => subst hi; exact hst_g9_4_31_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_32_8 : statsWU 185 71 32 = (198660, 21754480, 9034828, 2779338100) := groupStats_185_71_32
private def ivs_g9_4_32 : List AQInterval := [⟨8, 209, 2, 4174169, 6560000, 0, 0, 0⟩]
private def mask_g9_4_32 (i : Nat) : Bool := (i == 8)
private def pSt_g9_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (198660, 21754480, 9034828, 2779338100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_32 : checkProfileCanon true 32 9 4 ivs_g9_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_32) (mask := mask_g9_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_8.symm)
    (by intro i hi; unfold mask_g9_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_32_8.symm)
    (by decide +kernel)

private theorem hst_g9_4_33_8 : statsWU 184 71 32 = (197340, 21510280, 8972832, 2734161100) := groupStats_184_71_32
private def ivs_g9_4_33 : List AQInterval := [⟨8, 209, 2, 4305240, 6105710, 0, 0, 0⟩, ⟨8, 171, 1, 6105711, 6560000, 0, 0, 0⟩]
private def mask_g9_4_33 (i : Nat) : Bool := (i == 8)
private def pSt_g9_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (197340, 21510280, 8972832, 2734161100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_33 : checkProfileCanon true 33 9 4 ivs_g9_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_33) (mask := mask_g9_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_8.symm)
    (by intro i hi; unfold mask_g9_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_33_8.symm)
    (by decide +kernel)

private theorem hst_g9_4_34_7 : statsWU 189 74 34 = (219555, 24636080, 10416280, 3219101060) := groupStats_189_74_34
private def ivs_g9_4_34 : List AQInterval := [⟨7, 211, 2, 4436311, 6560000, 0, 0, 0⟩]
private def mask_g9_4_34 (i : Nat) : Bool := (i == 7)
private def pSt_g9_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (219555, 24636080, 10416280, 3219101060)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_34 : checkProfileCanon true 34 9 4 ivs_g9_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_34) (mask := mask_g9_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_7.symm)
    (by intro i hi; unfold mask_g9_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_34_7.symm)
    (by decide +kernel)

private theorem hst_g9_4_35_7 : statsWU 188 74 34 = (218120, 24364865, 10345930, 3167841425) := groupStats_188_74_34
private def ivs_g9_4_35 : List AQInterval := [⟨7, 215, 2, 4567382, 6560000, 0, 0, 0⟩]
private def mask_g9_4_35 (i : Nat) : Bool := (i == 7)
private def pSt_g9_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (218120, 24364865, 10345930, 3167841425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_35 : checkProfileCanon true 35 9 4 ivs_g9_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_35) (mask := mask_g9_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_7.symm)
    (by intro i hi; unfold mask_g9_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_35_7.symm)
    (by decide +kernel)

private theorem hst_g9_4_36_16 : statsWU 231 75 34 = (285915, 38201135, 13827730, 6040854505) := groupStats_231_75_34
private def ivs_g9_4_36 : List AQInterval := [⟨16, 243, 2, 4698453, 6560000, 41692786510, 41110836039, 0⟩]
private def mask_g9_4_36 (i : Nat) : Bool := (i == 16)
private def pSt_g9_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (285915, 38201135, 13827730, 6040854505)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_36 : checkProfileCanon true 36 9 4 ivs_g9_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_36) (mask := mask_g9_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_16.symm)
    (by intro i hi; unfold mask_g9_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_36_16.symm)
    (by decide +kernel)

private theorem hst_g9_4_37_21 : statsWU 237 82 38 = (345735, 47798010, 18279430, 7777061370) := groupStats_237_82_38
private def ivs_g9_4_37 : List AQInterval := [⟨21, 254, 2, 4829524, 6091017, 52663681734, 51899067095, 0⟩, ⟨21, 256, 2, 6091018, 6560000, 0, 0, 0⟩]
private def mask_g9_4_37 (i : Nat) : Bool := (i == 21)
private def pSt_g9_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (345735, 47798010, 18279430, 7777061370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_37 : checkProfileCanon true 37 9 4 ivs_g9_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_37) (mask := mask_g9_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_21.symm)
    (by intro i hi; unfold mask_g9_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_37_21.symm)
    (by decide +kernel)

private theorem hst_g9_4_38_21 : statsWU 236 82 38 = (343980, 47382075, 18184010, 7678484775) := groupStats_236_82_38
private def ivs_g9_4_38 : List AQInterval := [⟨21, 258, 2, 4960595, 6424506, 42670902955, 41973990073, 0⟩, ⟨21, 256, 2, 6424507, 6560000, 0, 0, 0⟩]
private def mask_g9_4_38 (i : Nat) : Bool := (i == 21)
private def pSt_g9_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (343980, 47382075, 18184010, 7678484775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_38 : checkProfileCanon true 38 9 4 ivs_g9_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_38) (mask := mask_g9_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_21.symm)
    (by intro i hi; unfold mask_g9_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_38_21.symm)
    (by decide +kernel)

private theorem hst_g9_4_39_21 : statsWU 235 82 38 = (342225, 46967895, 18088590, 7580738295) := groupStats_235_82_38
private def ivs_g9_4_39 : List AQInterval := [⟨21, 258, 2, 5091666, 6560000, 16621258278, 16178205629, 0⟩]
private def mask_g9_4_39 (i : Nat) : Bool := (i == 21)
private def pSt_g9_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (342225, 46967895, 18088590, 7580738295)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_39 : checkProfileCanon true 39 9 4 ivs_g9_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_39) (mask := mask_g9_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_21.symm)
    (by intro i hi; unfold mask_g9_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_39_21.symm)
    (by decide +kernel)

private theorem hst_g9_4_40_11 : statsWU 244 79 39 = (337020, 47548520, 17245420, 7940295340) := groupStats_244_79_39
private def ivs_g9_4_40 : List AQInterval := [⟨11, 259, 2, 5222737, 6560000, 21381038414, 20743937298, 0⟩]
private def mask_g9_4_40 (i : Nat) : Bool := (i == 11)
private def pSt_g9_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337020, 47548520, 17245420, 7940295340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_40 : checkProfileCanon true 40 9 4 ivs_g9_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_40) (mask := mask_g9_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_40_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_41_11 : statsWU 243 79 39 = (335380, 47148360, 17159320, 7842656300) := groupStats_243_79_39
private def ivs_g9_4_41 : List AQInterval := [⟨11, 259, 2, 5353808, 6560000, 8899311810, 8450812753, 0⟩]
private def mask_g9_4_41 (i : Nat) : Bool := (i == 11)
private def pSt_g9_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335380, 47148360, 17159320, 7842656300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_41 : checkProfileCanon true 41 9 4 ivs_g9_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_41) (mask := mask_g9_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_41_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_42_0 : statsWU 263 91 43 = (471086, 72275588, 27683392, 13047716374) := groupStats_263_91_43
private def ivs_g9_4_42 : List AQInterval := [⟨0, 276, 2, 5484879, 6560000, 129832183832, 127710340828, 0⟩]
private def mask_g9_4_42 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (471086, 72275588, 27683392, 13047716374)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_42 : checkProfileCanon true 42 9 4 ivs_g9_4_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_42) (mask := mask_g9_4_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_42_0.symm)
    (by decide +kernel)

private theorem hst_g9_4_43_2 : statsWU 257 84 39 = (397440, 59132540, 21570520, 10404463540) := groupStats_257_84_39
private def ivs_g9_4_43 : List AQInterval := [⟨2, 273, 2, 5615950, 6560000, 51948926125, 51135925607, 0⟩]
private def mask_g9_4_43 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (397440, 59132540, 21570520, 10404463540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_43 : checkProfileCanon true 43 9 4 ivs_g9_4_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_43) (mask := mask_g9_4_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_43_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_44_2 : statsWU 256 84 39 = (395600, 58659660, 21468020, 10282933380) := groupStats_256_84_39
private def ivs_g9_4_44 : List AQInterval := [⟨2, 272, 2, 5747021, 6560000, 37047076155, 36542914062, 0⟩]
private def mask_g9_4_44 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395600, 58659660, 21468020, 10282933380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_44 : checkProfileCanon true 44 9 4 ivs_g9_4_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_44) (mask := mask_g9_4_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_44_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_45_2 : statsWU 255 84 39 = (393760, 58188620, 21365520, 10162347140) := groupStats_255_84_39
private def ivs_g9_4_45 : List AQInterval := [⟨2, 273, 2, 5878092, 6560000, 8551049188, 8189025386, 0⟩]
private def mask_g9_4_45 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393760, 58188620, 21365520, 10162347140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_45 : checkProfileCanon true 45 9 4 ivs_g9_4_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_45) (mask := mask_g9_4_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_45_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_46_2 : statsWU 254 84 39 = (391920, 57719420, 21263020, 10042701140) := groupStats_254_84_39
private def ivs_g9_4_46 : List AQInterval := [⟨2, 273, 2, 6009163, 6560000, 5866266330, 5658272034, 0⟩]
private def mask_g9_4_46 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391920, 57719420, 21263020, 10042701140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_46 : checkProfileCanon true 46 9 4 ivs_g9_4_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_46) (mask := mask_g9_4_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_46_2.symm)
    (by decide +kernel)

theorem groupHi_9_4_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 9 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g9_4_5, hpr_g9_4_5⟩
  | 6 => exact ⟨ivs_g9_4_6, hpr_g9_4_6⟩
  | 7 => exact ⟨ivs_g9_4_7, hpr_g9_4_7⟩
  | 8 => exact ⟨ivs_g9_4_8, hpr_g9_4_8⟩
  | 9 => exact ⟨ivs_g9_4_9, hpr_g9_4_9⟩
  | 10 => exact ⟨ivs_g9_4_10, hpr_g9_4_10⟩
  | 11 => exact ⟨ivs_g9_4_11, hpr_g9_4_11⟩
  | 12 => exact ⟨ivs_g9_4_12, hpr_g9_4_12⟩
  | 13 => exact ⟨ivs_g9_4_13, hpr_g9_4_13⟩
  | 14 => exact ⟨ivs_g9_4_14, hpr_g9_4_14⟩
  | 15 => exact ⟨ivs_g9_4_15, hpr_g9_4_15⟩
  | 16 => exact ⟨ivs_g9_4_16, hpr_g9_4_16⟩
  | 17 => exact ⟨ivs_g9_4_17, hpr_g9_4_17⟩
  | 18 => exact ⟨ivs_g9_4_18, hpr_g9_4_18⟩
  | 19 => exact ⟨ivs_g9_4_19, hpr_g9_4_19⟩
  | 20 => exact ⟨ivs_g9_4_20, hpr_g9_4_20⟩
  | 21 => exact ⟨ivs_g9_4_21, hpr_g9_4_21⟩
  | 22 => exact ⟨ivs_g9_4_22, hpr_g9_4_22⟩
  | 23 => exact ⟨ivs_g9_4_23, hpr_g9_4_23⟩
  | 24 => exact ⟨ivs_g9_4_24, hpr_g9_4_24⟩
  | 25 => exact ⟨ivs_g9_4_25, hpr_g9_4_25⟩
  | 26 => exact ⟨ivs_g9_4_26, hpr_g9_4_26⟩
  | 27 => exact ⟨ivs_g9_4_27, hpr_g9_4_27⟩
  | 28 => exact ⟨ivs_g9_4_28, hpr_g9_4_28⟩
  | 29 => exact ⟨ivs_g9_4_29, hpr_g9_4_29⟩
  | 30 => exact ⟨ivs_g9_4_30, hpr_g9_4_30⟩
  | 31 => exact ⟨ivs_g9_4_31, hpr_g9_4_31⟩
  | 32 => exact ⟨ivs_g9_4_32, hpr_g9_4_32⟩
  | 33 => exact ⟨ivs_g9_4_33, hpr_g9_4_33⟩
  | 34 => exact ⟨ivs_g9_4_34, hpr_g9_4_34⟩
  | 35 => exact ⟨ivs_g9_4_35, hpr_g9_4_35⟩
  | 36 => exact ⟨ivs_g9_4_36, hpr_g9_4_36⟩
  | 37 => exact ⟨ivs_g9_4_37, hpr_g9_4_37⟩
  | 38 => exact ⟨ivs_g9_4_38, hpr_g9_4_38⟩
  | 39 => exact ⟨ivs_g9_4_39, hpr_g9_4_39⟩
  | 40 => exact ⟨ivs_g9_4_40, hpr_g9_4_40⟩
  | 41 => exact ⟨ivs_g9_4_41, hpr_g9_4_41⟩
  | 42 => exact ⟨ivs_g9_4_42, hpr_g9_4_42⟩
  | 43 => exact ⟨ivs_g9_4_43, hpr_g9_4_43⟩
  | 44 => exact ⟨ivs_g9_4_44, hpr_g9_4_44⟩
  | 45 => exact ⟨ivs_g9_4_45, hpr_g9_4_45⟩
  | 46 => exact ⟨ivs_g9_4_46, hpr_g9_4_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
