import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup6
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

private abbrev pB_g7_2_0 := baseRank_93_45
private abbrev pT_g7_2_0 := tailRank_93_45
private theorem hpT_g7_2_0 : buildWUTables 93 45 = (pB_g7_2_0, pT_g7_2_0) := rank_eq_93_45
private abbrev pB_g7_2_2 := baseRank_86_41
private abbrev pT_g7_2_2 := tailRank_86_41
private theorem hpT_g7_2_2 : buildWUTables 86 41 = (pB_g7_2_2, pT_g7_2_2) := rank_eq_86_41
private abbrev pB_g7_2_9 := baseRank_64_30
private abbrev pT_g7_2_9 := tailRank_64_30
private theorem hpT_g7_2_9 : buildWUTables 64 30 = (pB_g7_2_9, pT_g7_2_9) := rank_eq_64_30
private abbrev pB_g7_2_11 := baseRank_81_41
private abbrev pT_g7_2_11 := tailRank_81_41
private theorem hpT_g7_2_11 : buildWUTables 81 41 = (pB_g7_2_11, pT_g7_2_11) := rank_eq_81_41
private abbrev pB_g7_2_16 := baseRank_77_36
private abbrev pT_g7_2_16 := tailRank_77_36
private theorem hpT_g7_2_16 : buildWUTables 77 36 = (pB_g7_2_16, pT_g7_2_16) := rank_eq_77_36
private def pTbl_g7_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g7_2_0, pT_g7_2_0)
  | 2 => (pB_g7_2_2, pT_g7_2_2)
  | 9 => (pB_g7_2_9, pT_g7_2_9)
  | 11 => (pB_g7_2_11, pT_g7_2_11)
  | 16 => (pB_g7_2_16, pT_g7_2_16)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g7_2_5_2 : statsWU 295 86 41 = (488796, 82294345, 27291915, 16541205205) := groupStats_295_86_41
private def ivs_g7_2_5 : List AQInterval := [⟨2, 254, 6, 641952, 1441666, 0, 0, 0⟩, ⟨2, 264, 5, 1441667, 2468268, 21336290160, 20163033042, 0⟩, ⟨2, 229, 2, 2468269, 6560000, 0, 0, 0⟩]
private def mask_g7_2_5 (i : Nat) : Bool := (i == 2)
private def pSt_g7_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (488796, 82294345, 27291915, 16541205205)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_5 : checkProfileCanon true 5 7 2 ivs_g7_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_5) (mask := mask_g7_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_2.symm)
    (by intro i hi; unfold mask_g7_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_5_2.symm)
    (by decide +kernel)

private theorem hst_g7_2_6_2 : statsWU 294 86 41 = (486864, 81724405, 27181574, 16373072905) := groupStats_294_86_41
private def ivs_g7_2_6 : List AQInterval := [⟨2, 252, 6, 773023, 1129746, 0, 0, 0⟩, ⟨2, 253, 5, 1129747, 2019081, 71379604598, 69189568699, 0⟩, ⟨2, 210, 1, 2019082, 6560000, 647907997379, 647777728714, 0⟩]
private def mask_g7_2_6 (i : Nat) : Bool := (i == 2)
private def pSt_g7_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (486864, 81724405, 27181574, 16373072905)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_6 : checkProfileCanon true 6 7 2 ivs_g7_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_6) (mask := mask_g7_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_2.symm)
    (by intro i hi; unfold mask_g7_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_6_2.symm)
    (by decide +kernel)

private theorem hst_g7_2_7_2 : statsWU 293 86 41 = (484932, 81156397, 27071233, 16206078553) := groupStats_293_86_41
private def ivs_g7_2_7 : List AQInterval := [⟨2, 257, 6, 904094, 1076564, 0, 0, 0⟩, ⟨2, 252, 5, 1076565, 1905903, 94521770852, 92651186999, 0⟩, ⟨2, 243, 3, 1905904, 3322747, 292261759283, 291309598945, 0⟩, ⟨2, 285, 3, 3322748, 6560000, 0, 0, 0⟩]
private def mask_g7_2_7 (i : Nat) : Bool := (i == 2)
private def pSt_g7_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (484932, 81156397, 27071233, 16206078553)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_7 : checkProfileCanon true 7 7 2 ivs_g7_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_7) (mask := mask_g7_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_2.symm)
    (by intro i hi; unfold mask_g7_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_7_2.symm)
    (by decide +kernel)

private theorem hst_g7_2_8_2 : statsWU 292 86 41 = (483000, 80590321, 26960892, 16040218285) := groupStats_292_86_41
private def ivs_g7_2_8 : List AQInterval := [⟨2, 255, 5, 1035165, 1930495, 101368734833, 99620279718, 0⟩, ⟨2, 262, 4, 1930496, 3183140, 86309654421, 84724505610, 0⟩, ⟨2, 286, 3, 3183141, 6560000, 0, 0, 0⟩]
private def mask_g7_2_8 (i : Nat) : Bool := (i == 2)
private def pSt_g7_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (483000, 80590321, 26960892, 16040218285)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_8 : checkProfileCanon true 8 7 2 ivs_g7_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_8) (mask := mask_g7_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_2.symm)
    (by intro i hi; unfold mask_g7_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_8_2.symm)
    (by decide +kernel)

private theorem hst_g7_2_9_2 : statsWU 291 86 41 = (481068, 80026177, 26850551, 15875488237) := groupStats_291_86_41
private def ivs_g7_2_9 : List AQInterval := [⟨2, 262, 5, 1166236, 2151543, 70505371367, 67862577589, 0⟩, ⟨2, 247, 3, 2151544, 3514885, 261655386512, 260802344550, 0⟩, ⟨2, 288, 3, 3514886, 6560000, 0, 0, 0⟩]
private def mask_g7_2_9 (i : Nat) : Bool := (i == 2)
private def pSt_g7_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (481068, 80026177, 26850551, 15875488237)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_9 : checkProfileCanon true 9 7 2 ivs_g7_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_9) (mask := mask_g7_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_2.symm)
    (by intro i hi; unfold mask_g7_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_9_2.symm)
    (by decide +kernel)

private theorem hst_g7_2_10_2 : statsWU 290 86 41 = (479136, 79463965, 26740210, 15711884545) := groupStats_290_86_41
private def ivs_g7_2_10 : List AQInterval := [⟨2, 266, 5, 1297307, 2311832, 28168703241, 27011725767, 0⟩, ⟨2, 251, 3, 2311833, 3757089, 240932715596, 240079152564, 0⟩, ⟨2, 290, 3, 3757090, 6560000, 0, 0, 0⟩]
private def mask_g7_2_10 (i : Nat) : Bool := (i == 2)
private def pSt_g7_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (479136, 79463965, 26740210, 15711884545)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_10 : checkProfileCanon true 10 7 2 ivs_g7_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_10) (mask := mask_g7_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_2.symm)
    (by intro i hi; unfold mask_g7_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_10_2.symm)
    (by decide +kernel)

private theorem hst_g7_2_11_2 : statsWU 289 86 41 = (477204, 78903685, 26629869, 15549403345) := groupStats_289_86_41
private def ivs_g7_2_11 : List AQInterval := [⟨2, 271, 5, 1428378, 2427370, 6790765665, 5644649143, 0⟩, ⟨2, 253, 3, 2427371, 3849029, 229144891311, 228069333834, 0⟩, ⟨2, 291, 3, 3849030, 6560000, 0, 0, 0⟩]
private def mask_g7_2_11 (i : Nat) : Bool := (i == 2)
private def pSt_g7_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (477204, 78903685, 26629869, 15549403345)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_11 : checkProfileCanon true 11 7 2 ivs_g7_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_11) (mask := mask_g7_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_2.symm)
    (by intro i hi; unfold mask_g7_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_11_2.symm)
    (by decide +kernel)

private theorem hst_g7_2_12_2 : statsWU 288 86 41 = (475272, 78345337, 26519528, 15388040773) := groupStats_288_86_41
private def ivs_g7_2_12 : List AQInterval := [⟨2, 270, 5, 1559449, 2302118, 0, 0, 0⟩, ⟨2, 272, 4, 2302119, 3541947, 36511542059, 35334653189, 0⟩, ⟨2, 238, 2, 3541948, 6560000, 0, 0, 0⟩]
private def mask_g7_2_12 (i : Nat) : Bool := (i == 2)
private def pSt_g7_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (475272, 78345337, 26519528, 15388040773)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_12 : checkProfileCanon true 12 7 2 ivs_g7_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_12) (mask := mask_g7_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_2.symm)
    (by intro i hi; unfold mask_g7_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_12_2.symm)
    (by decide +kernel)

private theorem hst_g7_2_13_0 : statsWU 292 93 45 = (555611, 93613128, 33492094, 18690080094) := groupStats_292_93_45
private def ivs_g7_2_13 : List AQInterval := [⟨0, 278, 5, 1690520, 2546402, 33284490676, 31136226205, 0⟩, ⟨0, 281, 4, 2546403, 3836237, 42148874396, 40907176003, 0⟩, ⟨0, 294, 3, 3836238, 6560000, 0, 0, 0⟩]
private def mask_g7_2_13 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (555611, 93613128, 33492094, 18690080094)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_13 : checkProfileCanon true 13 7 2 ivs_g7_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_13) (mask := mask_g7_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_13_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_14_0 : statsWU 291 93 45 = (553357, 92954960, 33352783, 18497895038) := groupStats_291_93_45
private def ivs_g7_2_14 : List AQInterval := [⟨0, 283, 5, 1821591, 2672325, 0, 0, 0⟩, ⟨0, 284, 4, 2672326, 3974362, 5560436270, 4507385029, 0⟩, ⟨0, 296, 3, 3974363, 6560000, 0, 0, 0⟩]
private def mask_g7_2_14 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (553357, 92954960, 33352783, 18497895038)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_14 : checkProfileCanon true 14 7 2 ivs_g7_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_14) (mask := mask_g7_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_14_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_15_11 : statsWU 269 81 41 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_41
private def ivs_g7_2_15 : List AQInterval := [⟨11, 256, 4, 1952662, 2998229, 33609346580, 32584175979, 0⟩, ⟨11, 256, 3, 2998230, 4799713, 30014399545, 29394610030, 0⟩, ⟨11, 291, 3, 4799714, 6560000, 0, 0, 0⟩]
private def mask_g7_2_15 (i : Nat) : Bool := (i == 11)
private def pSt_g7_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (395199, 60910010, 20780809, 11178859510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_15 : checkProfileCanon true 15 7 2 ivs_g7_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_15) (mask := mask_g7_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_15_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_16_11 : statsWU 268 81 41 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_41
private def ivs_g7_2_16 : List AQInterval := [⟨11, 260, 4, 2083733, 3180684, 15308174976, 14512365214, 0⟩, ⟨11, 231, 2, 3180685, 5258806, 165593568654, 165094970287, 0⟩, ⟨11, 292, 3, 5258807, 6560000, 0, 0, 0⟩]
private def mask_g7_2_16 (i : Nat) : Bool := (i == 11)
private def pSt_g7_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_16 : checkProfileCanon true 16 7 2 ivs_g7_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_16) (mask := mask_g7_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_16_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_17_11 : statsWU 267 81 41 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_41
private def ivs_g7_2_17 : List AQInterval := [⟨11, 264, 4, 2214804, 3320273, 2172578688, 1371579476, 0⟩, ⟨11, 233, 2, 3320274, 5444040, 155439281866, 154949736695, 0⟩, ⟨11, 294, 3, 5444041, 6560000, 0, 0, 0⟩]
private def mask_g7_2_17 (i : Nat) : Bool := (i == 11)
private def pSt_g7_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_17 : checkProfileCanon true 17 7 2 ivs_g7_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_17) (mask := mask_g7_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_17_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_18_2 : statsWU 282 86 41 = (463680, 75035821, 25857482, 14443140145) := groupStats_282_86_41
private def ivs_g7_2_18 : List AQInterval := [⟨2, 274, 4, 2345875, 3270837, 71762223272, 70496824544, 0⟩, ⟨2, 271, 3, 3270838, 4894825, 99438477893, 98622232514, 0⟩, ⟨2, 301, 3, 4894826, 6560000, 0, 0, 0⟩]
private def mask_g7_2_18 (i : Nat) : Bool := (i == 2)
private def pSt_g7_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (463680, 75035821, 25857482, 14443140145)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_18 : checkProfileCanon true 18 7 2 ivs_g7_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_18) (mask := mask_g7_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_2.symm)
    (by intro i hi; unfold mask_g7_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_18_2.symm)
    (by decide +kernel)

private theorem hst_g7_2_19_2 : statsWU 281 86 41 = (461748, 74490997, 25747141, 14289499777) := groupStats_281_86_41
private def ivs_g7_2_19 : List AQInterval := [⟨2, 280, 4, 2476946, 3509053, 45471330942, 44284669931, 0⟩, ⟨2, 277, 3, 3509054, 5253363, 68157686510, 67308379118, 0⟩, ⟨2, 301, 3, 5253364, 6560000, 0, 0, 0⟩]
private def mask_g7_2_19 (i : Nat) : Bool := (i == 2)
private def pSt_g7_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (461748, 74490997, 25747141, 14289499777)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_19 : checkProfileCanon true 19 7 2 ivs_g7_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_19) (mask := mask_g7_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_2.symm)
    (by intro i hi; unfold mask_g7_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_19_2.symm)
    (by decide +kernel)

private theorem hst_g7_2_20_2 : statsWU 280 86 41 = (459816, 73948105, 25636800, 14136947125) := groupStats_280_86_41
private def ivs_g7_2_20 : List AQInterval := [⟨2, 283, 4, 2608017, 3659513, 10607259309, 9674625192, 0⟩, ⟨2, 280, 3, 3659514, 5440535, 39921098451, 39162977661, 0⟩, ⟨2, 302, 3, 5440536, 6560000, 0, 0, 0⟩]
private def mask_g7_2_20 (i : Nat) : Bool := (i == 2)
private def pSt_g7_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (459816, 73948105, 25636800, 14136947125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_20 : checkProfileCanon true 20 7 2 ivs_g7_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_20) (mask := mask_g7_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_2.symm)
    (by intro i hi; unfold mask_g7_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_20_2.symm)
    (by decide +kernel)

private theorem hst_g7_2_21_2 : statsWU 279 86 41 = (457884, 73407145, 25526459, 13985478325) := groupStats_279_86_41
private def ivs_g7_2_21 : List AQInterval := [⟨2, 287, 4, 2739088, 3737486, 0, 0, 0⟩, ⟨2, 282, 3, 3737487, 5501858, 44771489767, 43987042902, 0⟩, ⟨2, 303, 3, 5501859, 6560000, 0, 0, 0⟩]
private def mask_g7_2_21 (i : Nat) : Bool := (i == 2)
private def pSt_g7_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (457884, 73407145, 25526459, 13985478325)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_21 : checkProfileCanon true 21 7 2 ivs_g7_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_21) (mask := mask_g7_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_2.symm)
    (by intro i hi; unfold mask_g7_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_21_2.symm)
    (by decide +kernel)

private theorem hst_g7_2_22_2 : statsWU 278 86 41 = (455952, 72868117, 25416118, 13835089513) := groupStats_278_86_41
private def ivs_g7_2_22 : List AQInterval := [⟨2, 285, 4, 2870159, 3260358, 0, 0, 0⟩, ⟨2, 264, 3, 3260359, 4206257, 140200982507, 138623659003, 0⟩, ⟨2, 255, 2, 4206258, 6560000, 169685302016, 169266145722, 0⟩]
private def mask_g7_2_22 (i : Nat) : Bool := (i == 2)
private def pSt_g7_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (455952, 72868117, 25416118, 13835089513)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_22 : checkProfileCanon true 22 7 2 ivs_g7_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_22) (mask := mask_g7_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_2.symm)
    (by intro i hi; unfold mask_g7_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_22_2.symm)
    (by decide +kernel)

private theorem hst_g7_2_23_0 : statsWU 282 93 45 = (533071, 87132878, 32098984, 16826822264) := groupStats_282_93_45
private def ivs_g7_2_23 : List AQInterval := [⟨0, 299, 4, 3001230, 4130814, 9139709498, 8047051937, 0⟩, ⟨0, 257, 2, 4130815, 6216753, 313578105758, 312894305581, 0⟩, ⟨0, 305, 3, 6216754, 6560000, 0, 0, 0⟩]
private def mask_g7_2_23 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (533071, 87132878, 32098984, 16826822264)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_23 : checkProfileCanon true 23 7 2 ivs_g7_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_23) (mask := mask_g7_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_23_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_24_0 : statsWU 281 93 45 = (530817, 86497250, 31959673, 16647575168) := groupStats_281_93_45
private def ivs_g7_2_24 : List AQInterval := [⟨0, 302, 4, 3132301, 4100278, 0, 0, 0⟩, ⟨0, 293, 3, 4100279, 5963386, 33283916641, 32366404790, 0⟩, ⟨0, 304, 3, 5963387, 6560000, 0, 0, 0⟩]
private def mask_g7_2_24 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530817, 86497250, 31959673, 16647575168)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_24 : checkProfileCanon true 24 7 2 ivs_g7_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_24) (mask := mask_g7_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_24_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_25_0 : statsWU 280 93 45 = (528563, 85863876, 31820362, 16469597074) := groupStats_280_93_45
private def ivs_g7_2_25 : List AQInterval := [⟨0, 298, 4, 3263372, 3565083, 0, 0, 0⟩, ⟨0, 274, 3, 3565084, 4613024, 153431641642, 152081218137, 0⟩, ⟨0, 305, 3, 4613025, 6560000, 0, 0, 0⟩]
private def mask_g7_2_25 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (528563, 85863876, 31820362, 16469597074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_25 : checkProfileCanon true 25 7 2 ivs_g7_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_25) (mask := mask_g7_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_25_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_26_16 : statsWU 241 77 36 = (316239, 43991668, 15745313, 7252080808) := groupStats_241_77_36
private def ivs_g7_2_26 : List AQInterval := [⟨16, 251, 3, 3394443, 5127121, 35566679623, 27733539765, 0⟩, ⟨16, 230, 2, 5127122, 6560000, 0, 0, 0⟩]
private def mask_g7_2_26 (i : Nat) : Bool := (i == 16)
private def pSt_g7_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (316239, 43991668, 15745313, 7252080808)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_26 : checkProfileCanon true 26 7 2 ivs_g7_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_26) (mask := mask_g7_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_16.symm)
    (by intro i hi; unfold mask_g7_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_26_16.symm)
    (by decide +kernel)

private theorem hst_g7_2_27_16 : statsWU 240 77 36 = (314685, 43617154, 15665948, 7161822934) := groupStats_240_77_36
private def ivs_g7_2_27 : List AQInterval := [⟨16, 256, 3, 3525514, 5416472, 13789623234, 12740150102, 0⟩, ⟨16, 233, 2, 5416473, 6560000, 0, 0, 0⟩]
private def mask_g7_2_27 (i : Nat) : Bool := (i == 16)
private def pSt_g7_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (314685, 43617154, 15665948, 7161822934)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_27 : checkProfileCanon true 27 7 2 ivs_g7_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_27) (mask := mask_g7_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_16.symm)
    (by intro i hi; unfold mask_g7_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_27_16.symm)
    (by decide +kernel)

private theorem hst_g7_2_28_11 : statsWU 256 81 41 = (372813, 55022492, 19575696, 9630128872) := groupStats_256_81_41
private def ivs_g7_2_28 : List AQInterval := [⟨11, 270, 3, 3656585, 4868041, 34537036916, 33595043270, 0⟩, ⟨11, 243, 2, 4868042, 6560000, 0, 0, 0⟩]
private def mask_g7_2_28 (i : Nat) : Bool := (i == 11)
private def pSt_g7_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (372813, 55022492, 19575696, 9630128872)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_28 : checkProfileCanon true 28 7 2 ivs_g7_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_28) (mask := mask_g7_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_28_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_29_11 : statsWU 255 81 41 = (371091, 54581660, 19482995, 9517275880) := groupStats_255_81_41
private def ivs_g7_2_29 : List AQInterval := [⟨11, 273, 3, 3787656, 5093031, 15277111943, 14451017175, 0⟩, ⟨11, 244, 2, 5093032, 6560000, 0, 0, 0⟩]
private def mask_g7_2_29 (i : Nat) : Bool := (i == 11)
private def pSt_g7_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371091, 54581660, 19482995, 9517275880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_29 : checkProfileCanon true 29 7 2 ivs_g7_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_29) (mask := mask_g7_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_29_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_30_11 : statsWU 254 81 41 = (369369, 54142550, 19390294, 9405302830) := groupStats_254_81_41
private def ivs_g7_2_30 : List AQInterval := [⟨11, 276, 3, 3918727, 5255332, 2714987304, 2112057626, 0⟩, ⟨11, 244, 2, 5255333, 6560000, 0, 0, 0⟩]
private def mask_g7_2_30 (i : Nat) : Bool := (i == 11)
private def pSt_g7_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (369369, 54142550, 19390294, 9405302830)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_30 : checkProfileCanon true 30 7 2 ivs_g7_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_30) (mask := mask_g7_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_30_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_31_2 : statsWU 269 86 41 = (438564, 68103805, 24423049, 12529552105) := groupStats_269_86_41
private def ivs_g7_2_31 : List AQInterval := [⟨2, 286, 3, 4049798, 5227646, 58645642364, 56791882664, 0⟩, ⟨2, 257, 2, 5227647, 6560000, 0, 0, 0⟩]
private def mask_g7_2_31 (i : Nat) : Bool := (i == 2)
private def pSt_g7_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (438564, 68103805, 24423049, 12529552105)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_31 : checkProfileCanon true 31 7 2 ivs_g7_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_31) (mask := mask_g7_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_2.symm)
    (by intro i hi; unfold mask_g7_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_31_2.symm)
    (by decide +kernel)

private theorem hst_g7_2_32_2 : statsWU 268 86 41 = (436632, 67584097, 24312708, 12389750653) := groupStats_268_86_41
private def ivs_g7_2_32 : List AQInterval := [⟨2, 290, 3, 4180869, 5477387, 29773623892, 28714069962, 0⟩, ⟨2, 258, 2, 5477388, 6560000, 0, 0, 0⟩]
private def mask_g7_2_32 (i : Nat) : Bool := (i == 2)
private def pSt_g7_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (436632, 67584097, 24312708, 12389750653)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_32 : checkProfileCanon true 32 7 2 ivs_g7_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_32) (mask := mask_g7_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_2.symm)
    (by intro i hi; unfold mask_g7_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_32_2.symm)
    (by decide +kernel)

private theorem hst_g7_2_33_2 : statsWU 267 86 41 = (434700, 67066321, 24202367, 12250986685) := groupStats_267_86_41
private def ivs_g7_2_33 : List AQInterval := [⟨2, 294, 3, 4311940, 5661993, 15564987862, 14613444623, 0⟩, ⟨2, 260, 2, 5661994, 6560000, 0, 0, 0⟩]
private def mask_g7_2_33 (i : Nat) : Bool := (i == 2)
private def pSt_g7_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (434700, 67066321, 24202367, 12250986685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_33 : checkProfileCanon true 33 7 2 ivs_g7_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_33) (mask := mask_g7_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_2.symm)
    (by intro i hi; unfold mask_g7_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_33_2.symm)
    (by decide +kernel)

private theorem hst_g7_2_34_2 : statsWU 266 86 41 = (432768, 66550477, 24092026, 12113256337) := groupStats_266_86_41
private def ivs_g7_2_34 : List AQInterval := [⟨2, 298, 3, 4443011, 5800939, 9317256448, 8606000028, 0⟩, ⟨2, 261, 2, 5800940, 6560000, 0, 0, 0⟩]
private def mask_g7_2_34 (i : Nat) : Bool := (i == 2)
private def pSt_g7_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (432768, 66550477, 24092026, 12113256337)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_34 : checkProfileCanon true 34 7 2 ivs_g7_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_34) (mask := mask_g7_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_2.symm)
    (by intro i hi; unfold mask_g7_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_34_2.symm)
    (by decide +kernel)

private theorem hst_g7_2_35_2 : statsWU 265 86 41 = (430836, 66036565, 23981685, 11976555745) := groupStats_265_86_41
private def ivs_g7_2_35 : List AQInterval := [⟨2, 301, 3, 4574082, 5885045, 0, 0, 0⟩, ⟨2, 262, 2, 5885046, 6560000, 0, 0, 0⟩]
private def mask_g7_2_35 (i : Nat) : Bool := (i == 2)
private def pSt_g7_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (430836, 66036565, 23981685, 11976555745)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_35 : checkProfileCanon true 35 7 2 ivs_g7_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_35) (mask := mask_g7_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_2.symm)
    (by intro i hi; unfold mask_g7_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_35_2.symm)
    (by decide +kernel)

private theorem hst_g7_2_36_2 : statsWU 264 86 41 = (428904, 65524585, 23871344, 11840881045) := groupStats_264_86_41
private def ivs_g7_2_36 : List AQInterval := [⟨2, 304, 3, 4705153, 5868681, 0, 0, 0⟩, ⟨2, 262, 2, 5868682, 6560000, 0, 0, 0⟩]
private def mask_g7_2_36 (i : Nat) : Bool := (i == 2)
private def pSt_g7_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428904, 65524585, 23871344, 11840881045)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_36 : checkProfileCanon true 36 7 2 ivs_g7_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_36) (mask := mask_g7_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_2.symm)
    (by intro i hi; unfold mask_g7_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_36_2.symm)
    (by decide +kernel)

private theorem hst_g7_2_37_2 : statsWU 263 86 41 = (426972, 65014537, 23761003, 11706228373) := groupStats_263_86_41
private def ivs_g7_2_37 : List AQInterval := [⟨2, 300, 3, 4836224, 5209846, 0, 0, 0⟩, ⟨2, 261, 2, 5209847, 6304410, 170167709106, 169092963858, 0⟩, ⟨2, 267, 2, 6304411, 6560000, 0, 0, 0⟩]
private def mask_g7_2_37 (i : Nat) : Bool := (i == 2)
private def pSt_g7_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (426972, 65014537, 23761003, 11706228373)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_37 : checkProfileCanon true 37 7 2 ivs_g7_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_37) (mask := mask_g7_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_2.symm)
    (by intro i hi; unfold mask_g7_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_37_2.symm)
    (by decide +kernel)

private theorem hst_g7_2_38_0 : statsWU 267 93 45 = (499261, 77835128, 30009319, 14269309894) := groupStats_267_93_45
private def ivs_g7_2_38 : List AQInterval := [⟨0, 317, 3, 4967295, 6472333, 0, 0, 0⟩, ⟨0, 273, 2, 6472334, 6560000, 0, 0, 0⟩]
private def mask_g7_2_38 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499261, 77835128, 30009319, 14269309894)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_38 : checkProfileCanon true 38 7 2 ivs_g7_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_38) (mask := mask_g7_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_38_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_39_0 : statsWU 266 93 45 = (497007, 77233310, 29870008, 14108624488) := groupStats_266_93_45
private def ivs_g7_2_39 : List AQInterval := [⟨0, 317, 3, 5098366, 6311406, 0, 0, 0⟩, ⟨0, 271, 2, 6311407, 6560000, 0, 0, 0⟩]
private def mask_g7_2_39 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497007, 77233310, 29870008, 14108624488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_39 : checkProfileCanon true 39 7 2 ivs_g7_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_39) (mask := mask_g7_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_39_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_40_0 : statsWU 265 93 45 = (494753, 76633746, 29730697, 13949140464) := groupStats_265_93_45
private def ivs_g7_2_40 : List AQInterval := [⟨0, 310, 3, 5229437, 5926264, 0, 0, 0⟩, ⟨0, 267, 2, 5926265, 6560000, 0, 0, 0⟩]
private def mask_g7_2_40 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494753, 76633746, 29730697, 13949140464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_40 : checkProfileCanon true 40 7 2 ivs_g7_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_40) (mask := mask_g7_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_40_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_41_0 : statsWU 264 93 45 = (492499, 76036436, 29591386, 13790853314) := groupStats_264_93_45
private def ivs_g7_2_41 : List AQInterval := [⟨0, 313, 3, 5360508, 5623216, 0, 0, 0⟩, ⟨0, 266, 2, 5623217, 6560000, 97668700029, 97151725408, 0⟩]
private def mask_g7_2_41 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (492499, 76036436, 29591386, 13790853314)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_41 : checkProfileCanon true 41 7 2 ivs_g7_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_41) (mask := mask_g7_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_41_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_42_0 : statsWU 263 93 45 = (490245, 75441380, 29452075, 13633758530) := groupStats_263_93_45
private theorem hst_g7_2_42_11 : statsWU 242 81 41 = (348705, 49007546, 18277882, 8129008090) := groupStats_242_81_41
private def ivs_g7_2_42 : List AQInterval := [⟨0, 317, 3, 5491579, 5552803, 0, 0, 0⟩, ⟨11, 257, 2, 5552804, 6560000, 45879118713, 45262617250, 0⟩]
private def mask_g7_2_42 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (490245, 75441380, 29452075, 13633758530)
  | 11 => (348705, 49007546, 18277882, 8129008090)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_42 : checkProfileCanon true 42 7 2 ivs_g7_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_42) (mask := mask_g7_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_2_0.symm | inr hi => subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_2_42_0.symm | inr hi => subst hi; exact hst_g7_2_42_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_43_9 : statsWU 148 64 30 = (126945, 11326315, 5188625, 1166836125) := groupStats_148_64_30
private def ivs_g7_2_43 : List AQInterval := [⟨9, 158, 1, 5622650, 6560000, 45153819689, 45067087355, 0⟩]
private def mask_g7_2_43 (i : Nat) : Bool := (i == 9)
private def pSt_g7_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (126945, 11326315, 5188625, 1166836125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_43 : checkProfileCanon true 43 7 2 ivs_g7_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_43) (mask := mask_g7_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_9.symm)
    (by intro i hi; unfold mask_g7_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_43_9.symm)
    (by decide +kernel)

private theorem hst_g7_2_44_11 : statsWU 240 81 41 = (345261, 48175820, 18092480, 7928145400) := groupStats_240_81_41
private def ivs_g7_2_44 : List AQInterval := [⟨11, 258, 2, 5753721, 6560000, 31359044179, 30861626252, 0⟩]
private def mask_g7_2_44 (i : Nat) : Bool := (i == 11)
private def pSt_g7_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (345261, 48175820, 18092480, 7928145400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_44 : checkProfileCanon true 44 7 2 ivs_g7_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_44) (mask := mask_g7_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_11.symm)
    (by intro i hi; unfold mask_g7_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_44_11.symm)
    (by decide +kernel)

private theorem hst_g7_2_45_0 : statsWU 260 93 45 = (483483, 73669736, 29034142, 13169583294) := groupStats_260_93_45
private def ivs_g7_2_45 : List AQInterval := [⟨0, 270, 2, 5884792, 6560000, 150155650595, 147299802520, 0⟩]
private def mask_g7_2_45 (i : Nat) : Bool := (i == 0)
private def pSt_g7_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (483483, 73669736, 29034142, 13169583294)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_45 : checkProfileCanon true 45 7 2 ivs_g7_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_45) (mask := mask_g7_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_0.symm)
    (by intro i hi; unfold mask_g7_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_45_0.symm)
    (by decide +kernel)

private theorem hst_g7_2_46_2 : statsWU 254 86 41 = (409584, 60511045, 22767934, 10539708025) := groupStats_254_86_41
private def ivs_g7_2_46 : List AQInterval := [⟨2, 274, 2, 6015863, 6560000, 114478088458, 112953230175, 0⟩]
private def mask_g7_2_46 (i : Nat) : Bool := (i == 2)
private def pSt_g7_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (409584, 60511045, 22767934, 10539708025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_2_46 : checkProfileCanon true 46 7 2 ivs_g7_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_2) (ySt := yStLit) (pSt := pSt_g7_2_46) (mask := mask_g7_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_2_2.symm)
    (by intro i hi; unfold mask_g7_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_2_46_2.symm)
    (by decide +kernel)

theorem groupHi_7_2_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 7 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g7_2_5, hpr_g7_2_5⟩
  | 6 => exact ⟨ivs_g7_2_6, hpr_g7_2_6⟩
  | 7 => exact ⟨ivs_g7_2_7, hpr_g7_2_7⟩
  | 8 => exact ⟨ivs_g7_2_8, hpr_g7_2_8⟩
  | 9 => exact ⟨ivs_g7_2_9, hpr_g7_2_9⟩
  | 10 => exact ⟨ivs_g7_2_10, hpr_g7_2_10⟩
  | 11 => exact ⟨ivs_g7_2_11, hpr_g7_2_11⟩
  | 12 => exact ⟨ivs_g7_2_12, hpr_g7_2_12⟩
  | 13 => exact ⟨ivs_g7_2_13, hpr_g7_2_13⟩
  | 14 => exact ⟨ivs_g7_2_14, hpr_g7_2_14⟩
  | 15 => exact ⟨ivs_g7_2_15, hpr_g7_2_15⟩
  | 16 => exact ⟨ivs_g7_2_16, hpr_g7_2_16⟩
  | 17 => exact ⟨ivs_g7_2_17, hpr_g7_2_17⟩
  | 18 => exact ⟨ivs_g7_2_18, hpr_g7_2_18⟩
  | 19 => exact ⟨ivs_g7_2_19, hpr_g7_2_19⟩
  | 20 => exact ⟨ivs_g7_2_20, hpr_g7_2_20⟩
  | 21 => exact ⟨ivs_g7_2_21, hpr_g7_2_21⟩
  | 22 => exact ⟨ivs_g7_2_22, hpr_g7_2_22⟩
  | 23 => exact ⟨ivs_g7_2_23, hpr_g7_2_23⟩
  | 24 => exact ⟨ivs_g7_2_24, hpr_g7_2_24⟩
  | 25 => exact ⟨ivs_g7_2_25, hpr_g7_2_25⟩
  | 26 => exact ⟨ivs_g7_2_26, hpr_g7_2_26⟩
  | 27 => exact ⟨ivs_g7_2_27, hpr_g7_2_27⟩
  | 28 => exact ⟨ivs_g7_2_28, hpr_g7_2_28⟩
  | 29 => exact ⟨ivs_g7_2_29, hpr_g7_2_29⟩
  | 30 => exact ⟨ivs_g7_2_30, hpr_g7_2_30⟩
  | 31 => exact ⟨ivs_g7_2_31, hpr_g7_2_31⟩
  | 32 => exact ⟨ivs_g7_2_32, hpr_g7_2_32⟩
  | 33 => exact ⟨ivs_g7_2_33, hpr_g7_2_33⟩
  | 34 => exact ⟨ivs_g7_2_34, hpr_g7_2_34⟩
  | 35 => exact ⟨ivs_g7_2_35, hpr_g7_2_35⟩
  | 36 => exact ⟨ivs_g7_2_36, hpr_g7_2_36⟩
  | 37 => exact ⟨ivs_g7_2_37, hpr_g7_2_37⟩
  | 38 => exact ⟨ivs_g7_2_38, hpr_g7_2_38⟩
  | 39 => exact ⟨ivs_g7_2_39, hpr_g7_2_39⟩
  | 40 => exact ⟨ivs_g7_2_40, hpr_g7_2_40⟩
  | 41 => exact ⟨ivs_g7_2_41, hpr_g7_2_41⟩
  | 42 => exact ⟨ivs_g7_2_42, hpr_g7_2_42⟩
  | 43 => exact ⟨ivs_g7_2_43, hpr_g7_2_43⟩
  | 44 => exact ⟨ivs_g7_2_44, hpr_g7_2_44⟩
  | 45 => exact ⟨ivs_g7_2_45, hpr_g7_2_45⟩
  | 46 => exact ⟨ivs_g7_2_46, hpr_g7_2_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
