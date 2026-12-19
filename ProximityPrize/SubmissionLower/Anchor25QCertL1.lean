import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup7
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

private abbrev pB_g3_1_8 := baseRank_85_42
private abbrev pT_g3_1_8 := tailRank_85_42
private theorem hpT_g3_1_8 : buildWUTables 85 42 = (pB_g3_1_8, pT_g3_1_8) := rank_eq_85_42
private abbrev pB_g3_1_13 := baseRank_90_42
private abbrev pT_g3_1_13 := tailRank_90_42
private theorem hpT_g3_1_13 : buildWUTables 90 42 = (pB_g3_1_13, pT_g3_1_13) := rank_eq_90_42
private def pTbl_g3_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 8 => (pB_g3_1_8, pT_g3_1_8)
  | 13 => (pB_g3_1_13, pT_g3_1_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g3_1_2_8 : statsWU 282 85 42 = (455026, 73529742, 25112516, 14146733744) := groupStats_282_85_42
private def ivs_g3_1_2 : List AQInterval := [⟨8, 237, 13, 262139, 481205, 56940141789, 52881467767, 0⟩, ⟨8, 242, 12, 481206, 645961, 51535554571, 49062268014, 0⟩, ⟨8, 249, 11, 645962, 843010, 51797590266, 47968770147, 0⟩, ⟨8, 200, 0, 843011, 3930000, 566225051519, 566089315140, 0⟩]
private def mask_g3_1_2 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (455026, 73529742, 25112516, 14146733744)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_2 : checkProfileCanon false 2 3 1 ivs_g3_1_2 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_2) (mask := mask_g3_1_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_2_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_3_8 : statsWU 281 85 42 = (453134, 72996198, 25005618, 13996274336) := groupStats_281_85_42
private def ivs_g3_1_3 : List AQInterval := [⟨8, 249, 13, 393210, 643641, 4242756155, 1668550570, 0⟩, ⟨8, 254, 12, 643642, 822432, 6069574573, 3637225862, 0⟩, ⟨8, 254, 10, 822433, 1031996, 41349824995, 37903341112, 0⟩, ⟨8, 199, 0, 1031997, 3930000, 494866073736, 494781896653, 0⟩]
private def mask_g3_1_3 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (453134, 72996198, 25005618, 13996274336)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_3 : checkProfileCanon false 3 3 1 ivs_g3_1_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_3) (mask := mask_g3_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_3_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_4_8 : statsWU 280 85 42 = (451242, 72464546, 24898720, 13846880124) := groupStats_280_85_42
private def ivs_g3_1_4 : List AQInterval := [⟨8, 252, 12, 524281, 770371, 12467377735, 4002788218, 0⟩, ⟨8, 257, 11, 770372, 964257, 3361282516, 1196419666, 0⟩, ⟨8, 263, 10, 964258, 1192816, 8939799623, 6952064335, 0⟩, ⟨8, 199, 0, 1192817, 3930000, 566970965230, 566868282251, 0⟩]
private def mask_g3_1_4 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (451242, 72464546, 24898720, 13846880124)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_4 : checkProfileCanon false 4 3 1 ivs_g3_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_4) (mask := mask_g3_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_4_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_5_8 : statsWU 279 85 42 = (449350, 71934786, 24791822, 13698547324) := groupStats_279_85_42
private def ivs_g3_1_5 : List AQInterval := [⟨8, 253, 11, 655352, 835602, 50805332890, 46614394777, 0⟩, ⟨8, 262, 11, 835603, 1015967, 11157831552, 8889175234, 0⟩, ⟨8, 266, 10, 1015968, 1230848, 6619617540, 4548982027, 0⟩, ⟨8, 271, 9, 1230849, 1509644, 0, 0, 0⟩, ⟨8, 189, 0, 1509645, 3930000, 0, 0, 0⟩]
private def mask_g3_1_5 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (449350, 71934786, 24791822, 13698547324)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_5 : checkProfileCanon false 5 3 1 ivs_g3_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_5) (mask := mask_g3_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_5_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_6_8 : statsWU 278 85 42 = (447458, 71406918, 24684924, 13551272152) := groupStats_278_85_42
private def ivs_g3_1_6 : List AQInterval := [⟨8, 264, 11, 786423, 1014559, 4712093030, 2504958759, 0⟩, ⟨8, 266, 10, 1014560, 1211020, 13888403824, 11819434768, 0⟩, ⟨8, 270, 9, 1211021, 1464098, 21431356341, 19493865913, 0⟩, ⟨8, 236, 4, 1464099, 2095023, 290936570395, 290095932924, 0⟩, ⟨8, 175, 0, 2095024, 3930000, 0, 0, 0⟩]
private def mask_g3_1_6 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (447458, 71406918, 24684924, 13551272152)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_6 : checkProfileCanon false 6 3 1 ivs_g3_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_6) (mask := mask_g3_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_6_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_7_8 : statsWU 277 85 42 = (445566, 70880942, 24578026, 13405050824) := groupStats_277_85_42
private def ivs_g3_1_7 : List AQInterval := [⟨8, 267, 11, 917494, 922806, 0, 0, 0⟩, ⟨8, 262, 10, 922807, 1120393, 20900852035, 18932151824, 0⟩, ⟨8, 264, 9, 1120394, 1323864, 37106904194, 35335350869, 0⟩, ⟨8, 276, 9, 1323865, 1576305, 0, 0, 0⟩, ⟨8, 247, 5, 1576306, 1952618, 202329101600, 201343481618, 0⟩, ⟨8, 185, 0, 1952619, 3930000, 0, 0, 0⟩]
private def mask_g3_1_7 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (445566, 70880942, 24578026, 13405050824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_7 : checkProfileCanon false 7 3 1 ivs_g3_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_7) (mask := mask_g3_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_7_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_8_8 : statsWU 276 85 42 = (443674, 70356858, 24471128, 13259879556) := groupStats_276_85_42
private def ivs_g3_1_8 : List AQInterval := [⟨8, 271, 10, 1048565, 1244167, 1291243409, 0, 0⟩, ⟨8, 271, 9, 1244168, 1467360, 0, 0, 0⟩, ⟨8, 274, 8, 1467361, 1751148, 26045665750, 24461880428, 0⟩, ⟨8, 253, 5, 1751149, 2189956, 174349560277, 173358778510, 0⟩, ⟨8, 182, 0, 2189957, 3930000, 0, 0, 0⟩]
private def mask_g3_1_8 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (443674, 70356858, 24471128, 13259879556)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_8 : checkProfileCanon false 8 3 1 ivs_g3_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_8) (mask := mask_g3_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_8_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_9_8 : statsWU 275 85 42 = (441782, 69834666, 24364230, 13115754564) := groupStats_275_85_42
private def ivs_g3_1_9 : List AQInterval := [⟨8, 271, 9, 1179636, 1396244, 46841589318, 44977161592, 0⟩, ⟨8, 280, 9, 1396245, 1604538, 7756354103, 5786070412, 0⟩, ⟨8, 281, 8, 1604539, 1905471, 0, 0, 0⟩, ⟨8, 258, 5, 1905472, 2368020, 156762297032, 155773782073, 0⟩, ⟨8, 182, 0, 2368021, 3930000, 0, 0, 0⟩]
private def mask_g3_1_9 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (441782, 69834666, 24364230, 13115754564)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_9 : checkProfileCanon false 9 3 1 ivs_g3_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_9) (mask := mask_g3_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_9_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_10_8 : statsWU 274 85 42 = (439890, 69314366, 24257332, 12972672064) := groupStats_274_85_42
private def ivs_g3_1_10 : List AQInterval := [⟨8, 280, 9, 1310707, 1571623, 10027577227, 8214518288, 0⟩, ⟨8, 279, 8, 1571624, 1832917, 15973679940, 14220310905, 0⟩, ⟨8, 280, 7, 1832918, 2183061, 24865104681, 23464925898, 0⟩, ⟨8, 224, 2, 2183062, 3930000, 355414661338, 354974988749, 0⟩]
private def mask_g3_1_10 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (439890, 69314366, 24257332, 12972672064)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_10 : checkProfileCanon false 10 3 1 ivs_g3_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_10) (mask := mask_g3_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_10_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_11_13 : statsWU 289 90 42 = (516215, 85834966, 30079532, 16945635994) := groupStats_289_90_42
private def ivs_g3_1_11 : List AQInterval := [⟨13, 296, 9, 1441778, 1691934, 16302082831, 14211109249, 0⟩, ⟨13, 296, 8, 1691935, 1946364, 78726486626, 76810806174, 0⟩, ⟨13, 295, 7, 1946365, 2265297, 70524967617, 68921822953, 0⟩, ⟨13, 266, 4, 2265298, 2830822, 563820569739, 561976893095, 0⟩, ⟨13, 190, 0, 2830823, 3930000, 0, 0, 0⟩]
private def mask_g3_1_11 (i : Nat) : Bool := (i == 13)
private def pSt_g3_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (516215, 85834966, 30079532, 16945635994)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_11 : checkProfileCanon false 11 3 1 ivs_g3_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_11) (mask := mask_g3_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_13.symm)
    (by intro i hi; unfold mask_g3_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_11_13.symm)
    (by decide +kernel)

private theorem hst_g3_1_12_8 : statsWU 272 85 42 = (436106, 68279442, 24043536, 12689619404) := groupStats_272_85_42
private def ivs_g3_1_12 : List AQInterval := [⟨8, 281, 8, 1572849, 1803788, 32946701518, 31180866745, 0⟩, ⟨8, 277, 7, 1803789, 2069719, 28987600292, 27618959111, 0⟩, ⟨8, 275, 6, 2069720, 2418741, 49191317686, 47806387090, 0⟩, ⟨8, 259, 4, 2418742, 3091789, 181550537383, 180742169635, 0⟩, ⟨8, 176, 0, 3091790, 3930000, 0, 0, 0⟩]
private def mask_g3_1_12 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (436106, 68279442, 24043536, 12689619404)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_12 : checkProfileCanon false 12 3 1 ivs_g3_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_12) (mask := mask_g3_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_12_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_13_8 : statsWU 271 85 42 = (434214, 67764818, 23936638, 12549641676) := groupStats_271_85_42
private def ivs_g3_1_13 : List AQInterval := [⟨8, 289, 8, 1703920, 1965649, 5016901275, 3371878159, 0⟩, ⟨8, 285, 7, 1965650, 2277794, 2180775141, 809330237, 0⟩, ⟨8, 284, 6, 2277795, 2700947, 21570315571, 20398820540, 0⟩, ⟨8, 214, 1, 2700948, 3930000, 431902735694, 431639393287, 0⟩]
private def mask_g3_1_13 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (434214, 67764818, 23936638, 12549641676)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_13 : checkProfileCanon false 13 3 1 ivs_g3_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_13) (mask := mask_g3_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_13_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_14_8 : statsWU 270 85 42 = (432322, 67252086, 23829740, 12410691304) := groupStats_270_85_42
private def ivs_g3_1_14 : List AQInterval := [⟨8, 277, 7, 1834991, 2017214, 36754569142, 35382710690, 0⟩, ⟨8, 288, 7, 2017215, 2325982, 8739781774, 7333784509, 0⟩, ⟨8, 286, 6, 2325983, 2742164, 24148937737, 22958852060, 0⟩, ⟨8, 249, 3, 2742165, 3585442, 263272936577, 262365861742, 0⟩, ⟨8, 174, 0, 3585443, 3930000, 0, 0, 0⟩]
private def mask_g3_1_14 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (432322, 67252086, 23829740, 12410691304)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_14 : checkProfileCanon false 14 3 1 ivs_g3_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_14) (mask := mask_g3_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_14_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_15_8 : statsWU 269 85 42 = (430430, 66741246, 23722842, 12272764504) := groupStats_269_85_42
private def ivs_g3_1_15 : List AQInterval := [⟨8, 285, 7, 1966062, 2234096, 6766940783, 5394558613, 0⟩, ⟨8, 282, 6, 2234097, 2562439, 63457447731, 61551222756, 0⟩, ⟨8, 277, 5, 2562440, 3012469, 69556826800, 67721247460, 0⟩, ⟨8, 231, 2, 3012470, 3930000, 304703044137, 304302609124, 0⟩]
private def mask_g3_1_15 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (430430, 66741246, 23722842, 12272764504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_15 : checkProfileCanon false 15 3 1 ivs_g3_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_15) (mask := mask_g3_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_15_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_16_8 : statsWU 268 85 42 = (428538, 66232298, 23615944, 12135857492) := groupStats_268_85_42
private def ivs_g3_1_16 : List AQInterval := [⟨8, 293, 7, 2097133, 2389980, 6169767877, 4655472631, 0⟩, ⟨8, 289, 6, 2389981, 2774124, 41126207240, 39358451532, 0⟩, ⟨8, 285, 5, 2774125, 3313528, 47780992786, 46609671968, 0⟩, ⟨8, 194, 0, 3313529, 3930000, 483538155199, 483585259437, 0⟩]
private def mask_g3_1_16 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (428538, 66232298, 23615944, 12135857492)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_16 : checkProfileCanon false 16 3 1 ivs_g3_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_16) (mask := mask_g3_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_16_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_17_8 : statsWU 267 85 42 = (426646, 65725242, 23509046, 11999966484) := groupStats_267_85_42
private def ivs_g3_1_17 : List AQInterval := [⟨8, 297, 7, 2228204, 2414865, 0, 0, 0⟩, ⟨8, 290, 6, 2414866, 2776949, 43597335881, 41659283600, 0⟩, ⟨8, 285, 5, 2776950, 3272178, 64248639218, 62021577834, 0⟩, ⟨8, 254, 3, 3272179, 3930000, 146878172358, 146309690052, 0⟩]
private def mask_g3_1_17 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (426646, 65725242, 23509046, 11999966484)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_17 : checkProfileCanon false 17 3 1 ivs_g3_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_17) (mask := mask_g3_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_17_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_18_8 : statsWU 266 85 42 = (424754, 65220078, 23402148, 11865087696) := groupStats_266_85_42
private def ivs_g3_1_18 : List AQInterval := [⟨8, 287, 6, 2359275, 2680017, 37718817872, 36512738254, 0⟩, ⟨8, 280, 5, 2680018, 3064094, 70845456766, 69314900874, 0⟩, ⟨8, 295, 5, 3064095, 3652600, 23191575719, 21843848989, 0⟩, ⟨8, 194, 0, 3652601, 3930000, 462406188190, 462432400806, 0⟩]
private def mask_g3_1_18 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (424754, 65220078, 23402148, 11865087696)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_18 : checkProfileCanon false 18 3 1 ivs_g3_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_18) (mask := mask_g3_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_18_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_19_8 : statsWU 265 85 42 = (422862, 64716806, 23295250, 11731217344) := groupStats_265_85_42
private def ivs_g3_1_19 : List AQInterval := [⟨8, 293, 6, 2490346, 2861399, 12970250802, 11270503319, 0⟩, ⟨8, 287, 5, 2861400, 3330654, 47609936714, 46326868363, 0⟩, ⟨8, 278, 4, 3330655, 3930000, 38280231287, 37436256707, 0⟩]
private def mask_g3_1_19 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (422862, 64716806, 23295250, 11731217344)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_19 : checkProfileCanon false 19 3 1 ivs_g3_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_19) (mask := mask_g3_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_19_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_20_8 : statsWU 264 85 42 = (420970, 64215426, 23188352, 11598351644) := groupStats_264_85_42
private def ivs_g3_1_20 : List AQInterval := [⟨8, 299, 6, 2621417, 3004804, 4606445174, 3317655146, 0⟩, ⟨8, 292, 5, 3004805, 3518518, 25228309531, 24235698163, 0⟩, ⟨8, 279, 4, 3518519, 3930000, 0, 0, 0⟩]
private def mask_g3_1_20 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (420970, 64215426, 23188352, 11598351644)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_20 : checkProfileCanon false 20 3 1 ivs_g3_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_20) (mask := mask_g3_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_20_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_21_8 : statsWU 263 85 42 = (419078, 63715938, 23081454, 11466486812) := groupStats_263_85_42
private def ivs_g3_1_21 : List AQInterval := [⟨8, 305, 6, 2752488, 3123163, 0, 0, 0⟩, ⟨8, 296, 5, 3123164, 3658473, 9475685906, 7903948006, 0⟩, ⟨8, 261, 3, 3658474, 3930000, 175182965229, 173725809675, 0⟩]
private def mask_g3_1_21 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (419078, 63715938, 23081454, 11466486812)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_21 : checkProfileCanon false 21 3 1 ivs_g3_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_21) (mask := mask_g3_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_21_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_22_8 : statsWU 262 85 42 = (417186, 63218342, 22974556, 11335619064) := groupStats_262_85_42
private def ivs_g3_1_22 : List AQInterval := [⟨8, 285, 5, 2883559, 3188825, 46311001406, 45009316882, 0⟩, ⟨8, 298, 5, 3188826, 3712922, 3421803137, 2427489458, 0⟩, ⟨8, 279, 4, 3712923, 3930000, 0, 0, 0⟩]
private def mask_g3_1_22 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (417186, 63218342, 22974556, 11335619064)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_22 : checkProfileCanon false 22 3 1 ivs_g3_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_22) (mask := mask_g3_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_22_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_23_8 : statsWU 261 85 42 = (415294, 62722638, 22867658, 11205744616) := groupStats_261_85_42
private def ivs_g3_1_23 : List AQInterval := [⟨8, 292, 5, 3014630, 3449794, 31383030953, 30388303134, 0⟩, ⟨8, 280, 4, 3449795, 3930000, 41560343983, 40547623105, 0⟩]
private def mask_g3_1_23 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (415294, 62722638, 22867658, 11205744616)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_23 : checkProfileCanon false 23 3 1 ivs_g3_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_23) (mask := mask_g3_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_23_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_24_8 : statsWU 260 85 42 = (413402, 62228826, 22760760, 11076859684) := groupStats_260_85_42
private def ivs_g3_1_24 : List AQInterval := [⟨8, 297, 5, 3145701, 3628214, 11978960586, 10226549011, 0⟩, ⟨8, 280, 4, 3628215, 3930000, 0, 0, 0⟩]
private def mask_g3_1_24 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (413402, 62228826, 22760760, 11076859684)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_24 : checkProfileCanon false 24 3 1 ivs_g3_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_24) (mask := mask_g3_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_24_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_25_8 : statsWU 259 85 42 = (411510, 61736906, 22653862, 10948960484) := groupStats_259_85_42
private def ivs_g3_1_25 : List AQInterval := [⟨8, 304, 5, 3276772, 3797006, 22307387211, 21269437750, 0⟩, ⟨8, 281, 4, 3797007, 3930000, 0, 0, 0⟩]
private def mask_g3_1_25 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (411510, 61736906, 22653862, 10948960484)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_25 : checkProfileCanon false 25 3 1 ivs_g3_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_25) (mask := mask_g3_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_25_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_26_8 : statsWU 258 85 42 = (409618, 61246878, 22546964, 10822043232) := groupStats_258_85_42
private def ivs_g3_1_26 : List AQInterval := [⟨8, 308, 5, 3407843, 3930000, 0, 0, 0⟩]
private def mask_g3_1_26 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (409618, 61246878, 22546964, 10822043232)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_26 : checkProfileCanon false 26 3 1 ivs_g3_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_26) (mask := mask_g3_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_26_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_27_8 : statsWU 257 85 42 = (407726, 60758742, 22440066, 10696104144) := groupStats_257_85_42
private def ivs_g3_1_27 : List AQInterval := [⟨8, 309, 5, 3538914, 3930000, 0, 0, 0⟩]
private def mask_g3_1_27 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (407726, 60758742, 22440066, 10696104144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_27 : checkProfileCanon false 27 3 1 ivs_g3_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_27) (mask := mask_g3_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_27_8.symm)
    (by decide +kernel)

private theorem hst_g3_1_28_8 : statsWU 256 85 42 = (405834, 60272498, 22333168, 10571139436) := groupStats_256_85_42
private def ivs_g3_1_28 : List AQInterval := [⟨8, 283, 4, 3669985, 3930000, 30048184158, 29157799942, 0⟩]
private def mask_g3_1_28 (i : Nat) : Bool := (i == 8)
private def pSt_g3_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (405834, 60272498, 22333168, 10571139436)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_28 : checkProfileCanon false 28 3 1 ivs_g3_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_28) (mask := mask_g3_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_8.symm)
    (by intro i hi; unfold mask_g3_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_28_8.symm)
    (by decide +kernel)

theorem groupLo_3_1_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 3 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact ⟨ivs_g3_1_2, hpr_g3_1_2⟩
  | 3 => exact ⟨ivs_g3_1_3, hpr_g3_1_3⟩
  | 4 => exact ⟨ivs_g3_1_4, hpr_g3_1_4⟩
  | 5 => exact ⟨ivs_g3_1_5, hpr_g3_1_5⟩
  | 6 => exact ⟨ivs_g3_1_6, hpr_g3_1_6⟩
  | 7 => exact ⟨ivs_g3_1_7, hpr_g3_1_7⟩
  | 8 => exact ⟨ivs_g3_1_8, hpr_g3_1_8⟩
  | 9 => exact ⟨ivs_g3_1_9, hpr_g3_1_9⟩
  | 10 => exact ⟨ivs_g3_1_10, hpr_g3_1_10⟩
  | 11 => exact ⟨ivs_g3_1_11, hpr_g3_1_11⟩
  | 12 => exact ⟨ivs_g3_1_12, hpr_g3_1_12⟩
  | 13 => exact ⟨ivs_g3_1_13, hpr_g3_1_13⟩
  | 14 => exact ⟨ivs_g3_1_14, hpr_g3_1_14⟩
  | 15 => exact ⟨ivs_g3_1_15, hpr_g3_1_15⟩
  | 16 => exact ⟨ivs_g3_1_16, hpr_g3_1_16⟩
  | 17 => exact ⟨ivs_g3_1_17, hpr_g3_1_17⟩
  | 18 => exact ⟨ivs_g3_1_18, hpr_g3_1_18⟩
  | 19 => exact ⟨ivs_g3_1_19, hpr_g3_1_19⟩
  | 20 => exact ⟨ivs_g3_1_20, hpr_g3_1_20⟩
  | 21 => exact ⟨ivs_g3_1_21, hpr_g3_1_21⟩
  | 22 => exact ⟨ivs_g3_1_22, hpr_g3_1_22⟩
  | 23 => exact ⟨ivs_g3_1_23, hpr_g3_1_23⟩
  | 24 => exact ⟨ivs_g3_1_24, hpr_g3_1_24⟩
  | 25 => exact ⟨ivs_g3_1_25, hpr_g3_1_25⟩
  | 26 => exact ⟨ivs_g3_1_26, hpr_g3_1_26⟩
  | 27 => exact ⟨ivs_g3_1_27, hpr_g3_1_27⟩
  | 28 => exact ⟨ivs_g3_1_28, hpr_g3_1_28⟩
  | _ + 29 => omega

private abbrev pB_g4_1_8 := baseRank_84_42
private abbrev pT_g4_1_8 := tailRank_84_42
private theorem hpT_g4_1_8 : buildWUTables 84 42 = (pB_g4_1_8, pT_g4_1_8) := rank_eq_84_42
private def pTbl_g4_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 8 => (pB_g4_1_8, pT_g4_1_8)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g4_1_3_8 : statsWU 281 84 42 = (443760, 71382494, 24208828, 13680636362) := groupStats_281_84_42
private def ivs_g4_1_3 : List AQInterval := [⟨8, 245, 10, 390609, 768661, 3711449446, 1748935064, 0⟩, ⟨8, 250, 9, 768662, 1044141, 0, 0, 0⟩, ⟨8, 241, 6, 1044142, 1409967, 132647508141, 131462159471, 0⟩, ⟨8, 186, 0, 1409968, 3930000, 0, 0, 0⟩]
private def mask_g4_1_3 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (443760, 71382494, 24208828, 13680636362)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_3 : checkProfileCanon false 3 4 1 ivs_g4_1_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_3) (mask := mask_g4_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_3_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_4_8 : statsWU 280 84 42 = (441911, 70862925, 24105585, 13534637473) := groupStats_280_84_42
private def ivs_g4_1_4 : List AQInterval := [⟨8, 245, 9, 521680, 898804, 39785046415, 37991638528, 0⟩, ⟨8, 250, 8, 898805, 1197773, 29938497220, 28359124239, 0⟩, ⟨8, 247, 6, 1197774, 1571507, 124958504768, 122517224533, 0⟩, ⟨8, 186, 0, 1571508, 3930000, 0, 0, 0⟩]
private def mask_g4_1_4 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (441911, 70862925, 24105585, 13534637473)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_4 : checkProfileCanon false 4 4 1 ivs_g4_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_4) (mask := mask_g4_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_4_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_5_8 : statsWU 279 84 42 = (440062, 70345205, 24002342, 13389675873) := groupStats_279_84_42
private def ivs_g4_1_5 : List AQInterval := [⟨8, 253, 9, 652751, 1049284, 6476993466, 3138159301, 0⟩, ⟨8, 257, 8, 1049285, 1351743, 0, 0, 0⟩, ⟨8, 252, 6, 1351744, 1741401, 79088675589, 77921247699, 0⟩, ⟨8, 186, 0, 1741402, 3930000, 0, 0, 0⟩]
private def mask_g4_1_5 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (440062, 70345205, 24002342, 13389675873)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_5 : checkProfileCanon false 5 4 1 ivs_g4_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_5) (mask := mask_g4_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_5_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_6_8 : statsWU 278 84 42 = (438213, 69829334, 23899099, 13245747864) := groupStats_278_84_42
private def ivs_g4_1_6 : List AQInterval := [⟨8, 255, 9, 783822, 1047904, 0, 0, 0⟩, ⟨8, 258, 8, 1047905, 1348528, 9328512817, 7479298763, 0⟩, ⟨8, 262, 7, 1348529, 1716817, 7880009333, 5634447262, 0⟩, ⟨8, 198, 0, 1716818, 3930000, 493704427065, 493641911821, 0⟩]
private def mask_g4_1_6 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (438213, 69829334, 23899099, 13245747864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_6 : checkProfileCanon false 6 4 1 ivs_g4_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_6) (mask := mask_g4_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_6_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_7_8 : statsWU 277 84 42 = (436364, 69315312, 23795856, 13102849748) := groupStats_277_84_42
private def ivs_g4_1_7 : List AQInterval := [⟨8, 258, 8, 914893, 1293514, 35111225950, 33504690152, 0⟩, ⟨8, 260, 7, 1293515, 1625564, 39564584906, 37630509025, 0⟩, ⟨8, 263, 6, 1625565, 2049419, 58473066260, 56889433307, 0⟩, ⟨8, 189, 0, 2049420, 3930000, 0, 0, 0⟩]
private def mask_g4_1_7 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (436364, 69315312, 23795856, 13102849748)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_7 : checkProfileCanon false 7 4 1 ivs_g4_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_7) (mask := mask_g4_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_7_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_8_8 : statsWU 276 84 42 = (434515, 68803139, 23692613, 12960977827) := groupStats_276_84_42
private def ivs_g4_1_8 : List AQInterval := [⟨8, 265, 8, 1045964, 1447038, 2822049643, 1232345791, 0⟩, ⟨8, 267, 7, 1447039, 1802578, 13387051641, 11989750170, 0⟩, ⟨8, 270, 6, 1802579, 2263424, 31208720694, 29627438834, 0⟩, ⟨8, 187, 0, 2263425, 3930000, 0, 0, 0⟩]
private def mask_g4_1_8 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (434515, 68803139, 23692613, 12960977827)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_8 : checkProfileCanon false 8 4 1 ivs_g4_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_8) (mask := mask_g4_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_8_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_9_8 : statsWU 275 84 42 = (432666, 68292815, 23589370, 12820128403) := groupStats_275_84_42
private def ivs_g4_1_9 : List AQInterval := [⟨8, 265, 8, 1177035, 1404802, 0, 0, 0⟩, ⟨8, 265, 7, 1404803, 1724690, 22617296461, 18308112888, 0⟩, ⟨8, 266, 6, 1724691, 2133524, 33109844942, 31936392634, 0⟩, ⟨8, 227, 2, 2133525, 3930000, 357624317128, 357151455253, 0⟩]
private def mask_g4_1_9 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (432666, 68292815, 23589370, 12820128403)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_9 : checkProfileCanon false 9 4 1 ivs_g4_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_9) (mask := mask_g4_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_9_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_10_8 : statsWU 274 84 42 = (430817, 67784340, 23486127, 12680297778) := groupStats_274_84_42
private def ivs_g4_1_10 : List AQInterval := [⟨8, 264, 7, 1308106, 1646518, 44022763206, 41991312959, 0⟩, ⟨8, 262, 6, 1646519, 1965306, 59881313999, 58249228426, 0⟩, ⟨8, 276, 6, 1965307, 2421019, 12299258589, 11099898115, 0⟩, ⟨8, 196, 0, 2421020, 3930000, 511011478562, 510994658696, 0⟩]
private def mask_g4_1_10 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (430817, 67784340, 23486127, 12680297778)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_10 : checkProfileCanon false 10 4 1 ivs_g4_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_10) (mask := mask_g4_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_10_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_11_8 : statsWU 273 84 42 = (428968, 67277714, 23382884, 12541482254) := groupStats_273_84_42
private def ivs_g4_1_11 : List AQInterval := [⟨8, 272, 7, 1439177, 1838187, 18922194128, 17514910792, 0⟩, ⟨8, 271, 6, 1838188, 2231853, 41611839400, 39908559853, 0⟩, ⟨8, 270, 5, 2231854, 2762001, 48882524605, 47714341352, 0⟩, ⟨8, 188, 0, 2762002, 3930000, 0, 0, 0⟩]
private def mask_g4_1_11 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (428968, 67277714, 23382884, 12541482254)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_11 : checkProfileCanon false 11 4 1 ivs_g4_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_11) (mask := mask_g4_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_11_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_12_8 : statsWU 272 84 42 = (427119, 66772937, 23279641, 12403678133) := groupStats_272_84_42
private def ivs_g4_1_12 : List AQInterval := [⟨8, 277, 7, 1570248, 1928070, 0, 0, 0⟩, ⟨8, 274, 6, 1928071, 2330047, 15759658402, 12884239100, 0⟩, ⟨8, 273, 5, 2330048, 2872732, 32420820105, 31121630882, 0⟩, ⟨8, 192, 0, 2872733, 3930000, 0, 0, 0⟩]
private def mask_g4_1_12 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (427119, 66772937, 23279641, 12403678133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_12 : checkProfileCanon false 12 4 1 ivs_g4_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_12) (mask := mask_g4_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_12_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_13_8 : statsWU 271 84 42 = (425270, 66270009, 23176398, 12266881717) := groupStats_271_84_42
private def ivs_g4_1_13 : List AQInterval := [⟨8, 277, 7, 1701319, 1783865, 0, 0, 0⟩, ⟨8, 267, 6, 1783866, 2081392, 36574382766, 35059186508, 0⟩, ⟨8, 280, 6, 2081393, 2486026, 4163581388, 2878854777, 0⟩, ⟨8, 279, 5, 2486027, 3057670, 34547187498, 33278343550, 0⟩, ⟨8, 191, 0, 3057671, 3930000, 0, 0, 0⟩]
private def mask_g4_1_13 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (425270, 66270009, 23176398, 12266881717)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_13 : checkProfileCanon false 13 4 1 ivs_g4_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_13) (mask := mask_g4_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_13_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_14_8 : statsWU 270 84 42 = (423421, 65768930, 23073155, 12131089308) := groupStats_270_84_42
private def ivs_g4_1_14 : List AQInterval := [⟨8, 271, 6, 1832390, 2165542, 40013641750, 38333038724, 0⟩, ⟨8, 283, 6, 2165543, 2548149, 0, 0, 0⟩, ⟨8, 280, 5, 2548150, 3112630, 7250068360, 6276541502, 0⟩, ⟨8, 196, 0, 3112631, 3930000, 453411976780, 453387747956, 0⟩]
private def mask_g4_1_14 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (423421, 65768930, 23073155, 12131089308)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_14 : checkProfileCanon false 14 4 1 ivs_g4_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_14) (mask := mask_g4_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_14_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_15_8 : statsWU 269 84 42 = (421572, 65269700, 22969912, 11996297208) := groupStats_269_84_42
private def ivs_g4_1_15 : List AQInterval := [⟨8, 278, 6, 1963461, 2372086, 16652855807, 15445680110, 0⟩, ⟨8, 274, 5, 2372087, 2824094, 54257495605, 52844007705, 0⟩, ⟨8, 269, 4, 2824095, 3457342, 78412409872, 77239841782, 0⟩, ⟨8, 188, 0, 3457343, 3930000, 0, 0, 0⟩]
private def mask_g4_1_15 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (421572, 65269700, 22969912, 11996297208)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_15 : checkProfileCanon false 15 4 1 ivs_g4_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_15) (mask := mask_g4_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_15_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_16_8 : statsWU 268 84 42 = (419723, 64772319, 22866669, 11862501719) := groupStats_268_84_42
private def ivs_g4_1_16 : List AQInterval := [⟨8, 284, 6, 2094532, 2519140, 2142962448, 855454564, 0⟩, ⟨8, 279, 5, 2519141, 3011710, 30806884510, 29480971852, 0⟩, ⟨8, 275, 4, 3011711, 3715241, 72282288404, 71078471722, 0⟩, ⟨8, 185, 0, 3715242, 3930000, 0, 0, 0⟩]
private def mask_g4_1_16 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (419723, 64772319, 22866669, 11862501719)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_16 : checkProfileCanon false 16 4 1 ivs_g4_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_16) (mask := mask_g4_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_16_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_17_8 : statsWU 267 84 42 = (417874, 64276787, 22763426, 11729699143) := groupStats_267_84_42
private def ivs_g4_1_17 : List AQInterval := [⟨8, 288, 6, 2225603, 2556860, 0, 0, 0⟩, ⟨8, 280, 5, 2556861, 3032422, 26321274097, 24886071900, 0⟩, ⟨8, 275, 4, 3032423, 3704323, 68444041919, 66989077723, 0⟩, ⟨8, 192, 0, 3704324, 3930000, 464569199313, 464810782783, 0⟩]
private def mask_g4_1_17 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (417874, 64276787, 22763426, 11729699143)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_17 : checkProfileCanon false 17 4 1 ivs_g4_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_17) (mask := mask_g4_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_17_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_18_8 : statsWU 266 84 42 = (416025, 63783104, 22660183, 11597885782) := groupStats_266_84_42
private def ivs_g4_1_18 : List AQInterval := [⟨8, 289, 6, 2356674, 2407164, 0, 0, 0⟩, ⟨8, 273, 5, 2407165, 2712422, 55059718532, 53508389026, 0⟩, ⟨8, 286, 5, 2712423, 3219980, 19476671623, 18453792566, 0⟩, ⟨8, 279, 4, 3219981, 3930000, 20725542248, 19835782453, 0⟩]
private def mask_g4_1_18 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (416025, 63783104, 22660183, 11597885782)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_18 : checkProfileCanon false 18 4 1 ivs_g4_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_18) (mask := mask_g4_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_18_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_19_8 : statsWU 265 84 42 = (414176, 63291270, 22556940, 11467057938) := groupStats_265_84_42
private def ivs_g4_1_19 : List AQInterval := [⟨8, 277, 5, 2487745, 2846775, 45368292390, 38823576427, 0⟩, ⟨8, 290, 5, 2846776, 3358768, 0, 0, 0⟩, ⟨8, 279, 4, 3358769, 3930000, 0, 0, 0⟩]
private def mask_g4_1_19 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (414176, 63291270, 22556940, 11467057938)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_19 : checkProfileCanon false 19 4 1 ivs_g4_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_19) (mask := mask_g4_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_19_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_20_8 : statsWU 264 84 42 = (412327, 62801285, 22453697, 11337211913) := groupStats_264_84_42
private def ivs_g4_1_20 : List AQInterval := [⟨8, 283, 5, 2618816, 3068599, 23601988875, 21719333248, 0⟩, ⟨8, 274, 4, 3068600, 3607256, 63767557688, 62425497737, 0⟩, ⟨8, 259, 3, 3607257, 3930000, 103204902200, 102476088581, 0⟩]
private def mask_g4_1_20 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (412327, 62801285, 22453697, 11337211913)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_20 : checkProfileCanon false 20 4 1 ivs_g4_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_20) (mask := mask_g4_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_20_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_21_8 : statsWU 263 84 42 = (410478, 62313149, 22350454, 11208344009) := groupStats_263_84_42
private def ivs_g4_1_21 : List AQInterval := [⟨8, 290, 5, 2749887, 3255712, 22427589301, 21385853448, 0⟩, ⟨8, 280, 4, 3255713, 3893175, 44370698146, 42980702174, 0⟩, ⟨8, 260, 3, 3893176, 3930000, 64270720770, 63691984033, 0⟩]
private def mask_g4_1_21 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (410478, 62313149, 22350454, 11208344009)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_21 : checkProfileCanon false 21 4 1 ivs_g4_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_21) (mask := mask_g4_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_21_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_22_8 : statsWU 262 84 42 = (408629, 61826862, 22247211, 11080450528) := groupStats_262_84_42
private def ivs_g4_1_22 : List AQInterval := [⟨8, 294, 5, 2880958, 3399785, 0, 0, 0⟩, ⟨8, 280, 4, 3399786, 3930000, 0, 0, 0⟩]
private def mask_g4_1_22 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (408629, 61826862, 22247211, 11080450528)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_22 : checkProfileCanon false 22 4 1 ivs_g4_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_22) (mask := mask_g4_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_22_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_23_8 : statsWU 261 84 42 = (406780, 61342424, 22143968, 10953527772) := groupStats_261_84_42
private def ivs_g4_1_23 : List AQInterval := [⟨8, 298, 5, 3012029, 3440297, 0, 0, 0⟩, ⟨8, 281, 4, 3440298, 3930000, 0, 0, 0⟩]
private def mask_g4_1_23 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (406780, 61342424, 22143968, 10953527772)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_23 : checkProfileCanon false 23 4 1 ivs_g4_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_23) (mask := mask_g4_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_23_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_24_8 : statsWU 260 84 42 = (404931, 60859835, 22040725, 10827572043) := groupStats_260_84_42
private def ivs_g4_1_24 : List AQInterval := [⟨8, 295, 5, 3143100, 3305412, 0, 0, 0⟩, ⟨8, 280, 4, 3305413, 3828532, 43493658860, 41798009973, 0⟩, ⟨8, 262, 3, 3828533, 3930000, 115631261949, 113808382049, 0⟩]
private def mask_g4_1_24 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (404931, 60859835, 22040725, 10827572043)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_24 : checkProfileCanon false 24 4 1 ivs_g4_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_24) (mask := mask_g4_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_24_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_25_8 : statsWU 259 84 42 = (403082, 60379095, 21937482, 10702579643) := groupStats_259_84_42
private def ivs_g4_1_25 : List AQInterval := [⟨8, 278, 4, 3274171, 3671339, 58726842798, 57272918961, 0⟩, ⟨8, 282, 4, 3671340, 3930000, 0, 0, 0⟩]
private def mask_g4_1_25 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (403082, 60379095, 21937482, 10702579643)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_25 : checkProfileCanon false 25 4 1 ivs_g4_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_25) (mask := mask_g4_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_25_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_26_8 : statsWU 258 84 42 = (401233, 59900204, 21834239, 10578546874) := groupStats_258_84_42
private def ivs_g4_1_26 : List AQInterval := [⟨8, 284, 4, 3405242, 3930000, 45092373897, 44034923566, 0⟩]
private def mask_g4_1_26 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (401233, 59900204, 21834239, 10578546874)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_26 : checkProfileCanon false 26 4 1 ivs_g4_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_26) (mask := mask_g4_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_26_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_27_8 : statsWU 257 84 42 = (399384, 59423162, 21730996, 10455470038) := groupStats_257_84_42
private def ivs_g4_1_27 : List AQInterval := [⟨8, 283, 4, 3536313, 3930000, 0, 0, 0⟩]
private def mask_g4_1_27 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (399384, 59423162, 21730996, 10455470038)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_27 : checkProfileCanon false 27 4 1 ivs_g4_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_27) (mask := mask_g4_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_27_8.symm)
    (by decide +kernel)

private theorem hst_g4_1_28_8 : statsWU 256 84 42 = (397535, 58947969, 21627753, 10333345437) := groupStats_256_84_42
private def ivs_g4_1_28 : List AQInterval := [⟨8, 284, 4, 3667384, 3930000, 0, 0, 0⟩]
private def mask_g4_1_28 (i : Nat) : Bool := (i == 8)
private def pSt_g4_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (397535, 58947969, 21627753, 10333345437)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_28 : checkProfileCanon false 28 4 1 ivs_g4_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_28) (mask := mask_g4_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_8.symm)
    (by intro i hi; unfold mask_g4_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_28_8.symm)
    (by decide +kernel)

theorem groupLo_4_1_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 4 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_g4_1_3, hpr_g4_1_3⟩
  | 4 => exact ⟨ivs_g4_1_4, hpr_g4_1_4⟩
  | 5 => exact ⟨ivs_g4_1_5, hpr_g4_1_5⟩
  | 6 => exact ⟨ivs_g4_1_6, hpr_g4_1_6⟩
  | 7 => exact ⟨ivs_g4_1_7, hpr_g4_1_7⟩
  | 8 => exact ⟨ivs_g4_1_8, hpr_g4_1_8⟩
  | 9 => exact ⟨ivs_g4_1_9, hpr_g4_1_9⟩
  | 10 => exact ⟨ivs_g4_1_10, hpr_g4_1_10⟩
  | 11 => exact ⟨ivs_g4_1_11, hpr_g4_1_11⟩
  | 12 => exact ⟨ivs_g4_1_12, hpr_g4_1_12⟩
  | 13 => exact ⟨ivs_g4_1_13, hpr_g4_1_13⟩
  | 14 => exact ⟨ivs_g4_1_14, hpr_g4_1_14⟩
  | 15 => exact ⟨ivs_g4_1_15, hpr_g4_1_15⟩
  | 16 => exact ⟨ivs_g4_1_16, hpr_g4_1_16⟩
  | 17 => exact ⟨ivs_g4_1_17, hpr_g4_1_17⟩
  | 18 => exact ⟨ivs_g4_1_18, hpr_g4_1_18⟩
  | 19 => exact ⟨ivs_g4_1_19, hpr_g4_1_19⟩
  | 20 => exact ⟨ivs_g4_1_20, hpr_g4_1_20⟩
  | 21 => exact ⟨ivs_g4_1_21, hpr_g4_1_21⟩
  | 22 => exact ⟨ivs_g4_1_22, hpr_g4_1_22⟩
  | 23 => exact ⟨ivs_g4_1_23, hpr_g4_1_23⟩
  | 24 => exact ⟨ivs_g4_1_24, hpr_g4_1_24⟩
  | 25 => exact ⟨ivs_g4_1_25, hpr_g4_1_25⟩
  | 26 => exact ⟨ivs_g4_1_26, hpr_g4_1_26⟩
  | 27 => exact ⟨ivs_g4_1_27, hpr_g4_1_27⟩
  | 28 => exact ⟨ivs_g4_1_28, hpr_g4_1_28⟩
  | _ + 29 => omega

end Koala7000.Anchor25QCert
