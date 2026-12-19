import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup25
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

private abbrev pB_g7_1_8 := baseRank_81_42
private abbrev pT_g7_1_8 := tailRank_81_42
private theorem hpT_g7_1_8 : buildWUTables 81 42 = (pB_g7_1_8, pT_g7_1_8) := rank_eq_81_42
private abbrev pB_g7_1_12 := baseRank_93_46
private abbrev pT_g7_1_12 := tailRank_93_46
private theorem hpT_g7_1_12 : buildWUTables 93 46 = (pB_g7_1_12, pT_g7_1_12) := rank_eq_93_46
private abbrev pB_g7_1_13 := baseRank_86_42
private abbrev pT_g7_1_13 := tailRank_86_42
private theorem hpT_g7_1_13 : buildWUTables 86 42 = (pB_g7_1_13, pT_g7_1_13) := rank_eq_86_42
private def pTbl_g7_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 8 => (pB_g7_1_8, pT_g7_1_8)
  | 12 => (pB_g7_1_12, pT_g7_1_12)
  | 13 => (pB_g7_1_13, pT_g7_1_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g7_1_6_8 : statsWU 278 81 42 = (410697, 65156462, 21615118, 12342490678) := groupStats_278_81_42
private def ivs_g7_1_6 : List AQInterval := [⟨8, 245, 5, 776019, 1590228, 34632143119, 33456307222, 0⟩, ⟨8, 245, 4, 1590229, 2277945, 51102048859, 49663333447, 0⟩, ⟨8, 195, 0, 2277946, 3930000, 333517540967, 333648147090, 0⟩]
private def mask_g7_1_6 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (410697, 65156462, 21615118, 12342490678)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_6 : checkProfileCanon false 6 7 1 ivs_g7_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_6) (mask := mask_g7_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_6_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_7_8 : statsWU 277 81 42 = (408975, 64677746, 21522417, 12209407630) := groupStats_277_81_42
private def ivs_g7_1_7 : List AQInterval := [⟨8, 249, 5, 907090, 1732191, 14041631726, 13056232716, 0⟩, ⟨8, 249, 4, 1732192, 2454379, 37596556809, 36431903722, 0⟩, ⟨8, 194, 0, 2454380, 3930000, 460535121643, 460684215973, 0⟩]
private def mask_g7_1_7 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (408975, 64677746, 21522417, 12209407630)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_7 : checkProfileCanon false 7 7 1 ivs_g7_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_7) (mask := mask_g7_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_7_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_8_8 : statsWU 276 81 42 = (407253, 64200752, 21429716, 12077280292) := groupStats_276_81_42
private def ivs_g7_1_8 : List AQInterval := [⟨8, 253, 5, 1038161, 1829983, 0, 0, 0⟩, ⟨8, 252, 4, 1829984, 2559395, 36288431749, 34839030076, 0⟩, ⟨8, 197, 0, 2559396, 3930000, 445404810061, 445354807386, 0⟩]
private def mask_g7_1_8 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (407253, 64200752, 21429716, 12077280292)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_8 : checkProfileCanon false 8 7 1 ivs_g7_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_8) (mask := mask_g7_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_8_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_9_8 : statsWU 275 81 42 = (405531, 63725480, 21337015, 11946105220) := groupStats_275_81_42
private def ivs_g7_1_9 : List AQInterval := [⟨8, 253, 5, 1169232, 1781439, 0, 0, 0⟩, ⟨8, 250, 4, 1781440, 2465689, 34281141730, 33011755869, 0⟩, ⟨8, 231, 2, 2465690, 3899121, 237904000156, 237362491048, 0⟩, ⟨8, 174, 0, 3899122, 3930000, 0, 0, 0⟩]
private def mask_g7_1_9 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (405531, 63725480, 21337015, 11946105220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_9 : checkProfileCanon false 9 7 1 ivs_g7_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_9) (mask := mask_g7_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_9_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_10_8 : statsWU 274 81 42 = (403809, 63251930, 21244314, 11815878970) := groupStats_274_81_42
private def ivs_g7_1_10 : List AQInterval := [⟨8, 251, 5, 1300303, 1692547, 0, 0, 0⟩, ⟨8, 247, 4, 1692548, 2299710, 43583953040, 42482871984, 0⟩, ⟨8, 264, 4, 2299711, 3058119, 0, 0, 0⟩, ⟨8, 191, 0, 3058120, 3930000, 0, 0, 0⟩]
private def mask_g7_1_10 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (403809, 63251930, 21244314, 11815878970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_10 : checkProfileCanon false 10 7 1 ivs_g7_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_10) (mask := mask_g7_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_10_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_11_8 : statsWU 273 81 42 = (402087, 62780102, 21151613, 11686598098) := groupStats_273_81_42
private def ivs_g7_1_11 : List AQInterval := [⟨8, 253, 5, 1431374, 1626417, 0, 0, 0⟩, ⟨8, 246, 4, 1626418, 2171480, 66250963944, 64657631882, 0⟩, ⟨8, 261, 4, 2171481, 2903606, 11475571481, 10645978690, 0⟩, ⟨8, 231, 2, 2903607, 3930000, 163949487283, 163560958632, 0⟩]
private def mask_g7_1_11 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (402087, 62780102, 21151613, 11686598098)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_11 : checkProfileCanon false 11 7 1 ivs_g7_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_11) (mask := mask_g7_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_11_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_12_8 : statsWU 272 81 42 = (400365, 62309996, 21058912, 11558259160) := groupStats_272_81_42
private def ivs_g7_1_12 : List AQInterval := [⟨8, 257, 5, 1562445, 1630426, 0, 0, 0⟩, ⟨8, 247, 4, 1630427, 2184909, 65487157540, 63866701574, 0⟩, ⟨8, 261, 4, 2184910, 2913845, 102713742, 0, 0⟩, ⟨8, 234, 2, 2913846, 3930000, 209405900429, 208655187110, 0⟩]
private def mask_g7_1_12 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (400365, 62309996, 21058912, 11558259160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_12 : checkProfileCanon false 12 7 1 ivs_g7_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_12) (mask := mask_g7_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_12_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_13_8 : statsWU 271 81 42 = (398643, 61841612, 20966211, 11430858712) := groupStats_271_81_42
private def ivs_g7_1_13 : List AQInterval := [⟨8, 252, 4, 1693516, 2370361, 59316280652, 57133585047, 0⟩, ⟨8, 266, 4, 2370362, 3066462, 813856602, 0, 0⟩, ⟨8, 235, 2, 3066463, 3930000, 197542430209, 196861281567, 0⟩]
private def mask_g7_1_13 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (398643, 61841612, 20966211, 11430858712)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_13 : checkProfileCanon false 13 7 1 ivs_g7_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_13) (mask := mask_g7_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_13_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_14_8 : statsWU 270 81 42 = (396921, 61374950, 20873510, 11304393310) := groupStats_270_81_42
private def ivs_g7_1_14 : List AQInterval := [⟨8, 257, 4, 1824587, 2590399, 42013717991, 40585544331, 0⟩, ⟨8, 270, 4, 2590400, 3162077, 0, 0, 0⟩, ⟨8, 257, 3, 3162078, 3930000, 0, 0, 0⟩]
private def mask_g7_1_14 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (396921, 61374950, 20873510, 11304393310)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_14 : checkProfileCanon false 14 7 1 ivs_g7_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_14) (mask := mask_g7_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_14_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_15_8 : statsWU 269 81 42 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_42
private def ivs_g7_1_15 : List AQInterval := [⟨8, 261, 4, 1955658, 2765810, 25034639106, 23994044049, 0⟩, ⟨8, 252, 3, 2765811, 3508205, 70930927252, 69892572727, 0⟩, ⟨8, 235, 2, 3508206, 3930000, 158774537216, 158340930483, 0⟩]
private def mask_g7_1_15 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (395199, 60910010, 20780809, 11178859510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_15 : checkProfileCanon false 15 7 1 ivs_g7_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_15) (mask := mask_g7_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_15_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_16_8 : statsWU 268 81 42 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_42
private def ivs_g7_1_16 : List AQInterval := [⟨8, 265, 4, 2086729, 2914899, 12178639424, 11192398335, 0⟩, ⟨8, 256, 3, 2914900, 3748353, 63981797189, 63076219083, 0⟩, ⟨8, 221, 1, 3748354, 3930000, 308854299373, 308606500020, 0⟩]
private def mask_g7_1_16 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_16 : checkProfileCanon false 16 7 1 ivs_g7_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_16) (mask := mask_g7_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_16_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_17_8 : statsWU 267 81 42 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_42
private def ivs_g7_1_17 : List AQInterval := [⟨8, 269, 4, 2217800, 3039301, 2095583616, 1299725267, 0⟩, ⟨8, 259, 3, 3039302, 3923975, 56131664596, 54992705892, 0⟩, ⟨8, 221, 1, 3923976, 3930000, 297576567270, 297336942468, 0⟩]
private def mask_g7_1_17 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_17 : checkProfileCanon false 17 7 1 ivs_g7_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_17) (mask := mask_g7_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_17_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_18_8 : statsWU 266 81 42 = (390033, 59525522, 20502706, 10807813282) := groupStats_266_81_42
private def ivs_g7_1_18 : List AQInterval := [⟨8, 271, 4, 2348871, 3030707, 0, 0, 0⟩, ⟨8, 258, 3, 3030708, 3847517, 55107074558, 53999666838, 0⟩, ⟨8, 240, 2, 3847518, 3930000, 139682271660, 139169627578, 0⟩]
private def mask_g7_1_18 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (390033, 59525522, 20502706, 10807813282)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_18 : checkProfileCanon false 18 7 1 ivs_g7_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_18) (mask := mask_g7_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_18_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_19_8 : statsWU 265 81 42 = (388311, 59067470, 20410005, 10685971450) := groupStats_265_81_42
private def ivs_g7_1_19 : List AQInterval := [⟨8, 269, 4, 2479942, 2932764, 0, 0, 0⟩, ⟨8, 254, 3, 2932765, 3539549, 66294414407, 64651917590, 0⟩, ⟨8, 258, 3, 3539550, 3930000, 0, 0, 0⟩]
private def mask_g7_1_19 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (388311, 59067470, 20410005, 10685971450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_19 : checkProfileCanon false 19 7 1 ivs_g7_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_19) (mask := mask_g7_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_19_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_20_13 : statsWU 280 86 42 = (460530, 74063415, 25697488, 14158940025) := groupStats_280_86_42
private def ivs_g7_1_20 : List AQInterval := [⟨13, 288, 4, 2611013, 3426008, 19188084176, 18242529934, 0⟩, ⟨13, 271, 3, 3426009, 3930000, 59680309095, 58888833351, 0⟩]
private def mask_g7_1_20 (i : Nat) : Bool := (i == 13)
private def pSt_g7_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (460530, 74063415, 25697488, 14158940025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_20 : checkProfileCanon false 20 7 1 ivs_g7_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_20) (mask := mask_g7_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_13.symm)
    (by intro i hi; unfold mask_g7_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_20_13.symm)
    (by decide +kernel)

private theorem hst_g7_1_21_13 : statsWU 279 86 42 = (458595, 73521615, 25586892, 14007236025) := groupStats_279_86_42
private def ivs_g7_1_21 : List AQInterval := [⟨13, 292, 4, 2742084, 3549708, 0, 0, 0⟩, ⟨13, 271, 3, 3549709, 3930000, 35529709360, 34804720478, 0⟩]
private def mask_g7_1_21 (i : Nat) : Bool := (i == 13)
private def pSt_g7_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (458595, 73521615, 25586892, 14007236025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_21 : checkProfileCanon false 21 7 1 ivs_g7_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_21) (mask := mask_g7_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_13.symm)
    (by intro i hi; unfold mask_g7_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_21_13.symm)
    (by decide +kernel)

private theorem hst_g7_1_22_13 : statsWU 278 86 42 = (456660, 72981750, 25476296, 13856613690) := groupStats_278_86_42
private def ivs_g7_1_22 : List AQInterval := [⟨13, 295, 4, 2873155, 3549200, 0, 0, 0⟩, ⟨13, 272, 3, 3549201, 3930000, 38701541465, 37996238350, 0⟩]
private def mask_g7_1_22 (i : Nat) : Bool := (i == 13)
private def pSt_g7_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (456660, 72981750, 25476296, 13856613690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_22 : checkProfileCanon false 22 7 1 ivs_g7_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_22) (mask := mask_g7_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_13.symm)
    (by intro i hi; unfold mask_g7_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_22_13.symm)
    (by decide +kernel)

private theorem hst_g7_1_23_13 : statsWU 277 86 42 = (454725, 72443820, 25365700, 13707069150) := groupStats_277_86_42
private def ivs_g7_1_23 : List AQInterval := [⟨13, 293, 4, 3004226, 3464440, 0, 0, 0⟩, ⟨13, 272, 3, 3464441, 3930000, 95602210787, 94567888375, 0⟩]
private def mask_g7_1_23 (i : Nat) : Bool := (i == 13)
private def pSt_g7_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (454725, 72443820, 25365700, 13707069150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_23 : checkProfileCanon false 23 7 1 ivs_g7_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_23) (mask := mask_g7_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_13.symm)
    (by intro i hi; unfold mask_g7_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_23_13.symm)
    (by decide +kernel)

private theorem hst_g7_1_24_12 : statsWU 281 93 46 = (531288, 86574376, 32003240, 16662381344) := groupStats_281_93_46
private def ivs_g7_1_24 : List AQInterval := [⟨12, 306, 4, 3135297, 3930000, 0, 0, 0⟩]
private def mask_g7_1_24 (i : Nat) : Bool := (i == 12)
private def pSt_g7_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (531288, 86574376, 32003240, 16662381344)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_24 : checkProfileCanon false 24 7 1 ivs_g7_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_24) (mask := mask_g7_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_12.symm)
    (by intro i hi; unfold mask_g7_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_24_12.symm)
    (by decide +kernel)

private theorem hst_g7_1_25_8 : statsWU 259 81 42 = (377979, 56355320, 19853799, 9974001940) := groupStats_259_81_42
private def ivs_g7_1_25 : List AQInterval := [⟨8, 263, 3, 3266368, 3922191, 56469900012, 55131985032, 0⟩, ⟨8, 261, 3, 3922192, 3930000, 0, 0, 0⟩]
private def mask_g7_1_25 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (377979, 56355320, 19853799, 9974001940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_25 : checkProfileCanon false 25 7 1 ivs_g7_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_25) (mask := mask_g7_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_25_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_26_8 : statsWU 258 81 42 = (376257, 55909322, 19761098, 9858488458) := groupStats_258_81_42
private def ivs_g7_1_26 : List AQInterval := [⟨8, 262, 3, 3397439, 3930000, 20923695342, 20255871277, 0⟩]
private def mask_g7_1_26 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376257, 55909322, 19761098, 9858488458)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_26 : checkProfileCanon false 26 7 1 ivs_g7_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_26) (mask := mask_g7_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_26_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_27_8 : statsWU 257 81 42 = (374535, 55465046, 19668397, 9743865250) := groupStats_257_81_42
private def ivs_g7_1_27 : List AQInterval := [⟨8, 262, 3, 3528510, 3930000, 1700918222, 1137532541, 0⟩]
private def mask_g7_1_27 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374535, 55465046, 19668397, 9743865250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_27 : checkProfileCanon false 27 7 1 ivs_g7_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_27) (mask := mask_g7_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_27_8.symm)
    (by decide +kernel)

private theorem hst_g7_1_28_8 : statsWU 256 81 42 = (372813, 55022492, 19575696, 9630128872) := groupStats_256_81_42
private def ivs_g7_1_28 : List AQInterval := [⟨8, 263, 3, 3659581, 3930000, 0, 0, 0⟩]
private def mask_g7_1_28 (i : Nat) : Bool := (i == 8)
private def pSt_g7_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (372813, 55022492, 19575696, 9630128872)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_28 : checkProfileCanon false 28 7 1 ivs_g7_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_28) (mask := mask_g7_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_8.symm)
    (by intro i hi; unfold mask_g7_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_28_8.symm)
    (by decide +kernel)

theorem groupLo_7_1_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 7 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g7_1_6, hpr_g7_1_6⟩
  | 7 => exact ⟨ivs_g7_1_7, hpr_g7_1_7⟩
  | 8 => exact ⟨ivs_g7_1_8, hpr_g7_1_8⟩
  | 9 => exact ⟨ivs_g7_1_9, hpr_g7_1_9⟩
  | 10 => exact ⟨ivs_g7_1_10, hpr_g7_1_10⟩
  | 11 => exact ⟨ivs_g7_1_11, hpr_g7_1_11⟩
  | 12 => exact ⟨ivs_g7_1_12, hpr_g7_1_12⟩
  | 13 => exact ⟨ivs_g7_1_13, hpr_g7_1_13⟩
  | 14 => exact ⟨ivs_g7_1_14, hpr_g7_1_14⟩
  | 15 => exact ⟨ivs_g7_1_15, hpr_g7_1_15⟩
  | 16 => exact ⟨ivs_g7_1_16, hpr_g7_1_16⟩
  | 17 => exact ⟨ivs_g7_1_17, hpr_g7_1_17⟩
  | 18 => exact ⟨ivs_g7_1_18, hpr_g7_1_18⟩
  | 19 => exact ⟨ivs_g7_1_19, hpr_g7_1_19⟩
  | 20 => exact ⟨ivs_g7_1_20, hpr_g7_1_20⟩
  | 21 => exact ⟨ivs_g7_1_21, hpr_g7_1_21⟩
  | 22 => exact ⟨ivs_g7_1_22, hpr_g7_1_22⟩
  | 23 => exact ⟨ivs_g7_1_23, hpr_g7_1_23⟩
  | 24 => exact ⟨ivs_g7_1_24, hpr_g7_1_24⟩
  | 25 => exact ⟨ivs_g7_1_25, hpr_g7_1_25⟩
  | 26 => exact ⟨ivs_g7_1_26, hpr_g7_1_26⟩
  | 27 => exact ⟨ivs_g7_1_27, hpr_g7_1_27⟩
  | 28 => exact ⟨ivs_g7_1_28, hpr_g7_1_28⟩
  | _ + 29 => omega

private abbrev pB_g8_1_8 := baseRank_80_42
private abbrev pT_g8_1_8 := tailRank_80_42
private theorem hpT_g8_1_8 : buildWUTables 80 42 = (pB_g8_1_8, pT_g8_1_8) := rank_eq_80_42
private abbrev pB_g8_1_12 := baseRank_92_46
private abbrev pT_g8_1_12 := tailRank_92_46
private theorem hpT_g8_1_12 : buildWUTables 92 46 = (pB_g8_1_12, pT_g8_1_12) := rank_eq_92_46
private abbrev pB_g8_1_13 := baseRank_85_42
private abbrev pT_g8_1_13 := tailRank_85_42
private theorem hpT_g8_1_13 : buildWUTables 85 42 = (pB_g8_1_13, pT_g8_1_13) := rank_eq_85_42
private def pTbl_g8_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 8 => (pB_g8_1_8, pT_g8_1_8)
  | 12 => (pB_g8_1_12, pT_g8_1_12)
  | 13 => (pB_g8_1_13, pT_g8_1_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_1_7_8 : statsWU 277 80 42 = (400078, 63177023, 20801760, 11920735855) := groupStats_277_80_42
private def ivs_g8_1_7 : List AQInterval := [⟨8, 238, 4, 904489, 1685493, 81990157987, 80153301143, 0⟩, ⟨8, 251, 4, 1685494, 2439425, 0, 0, 0⟩, ⟨8, 212, 1, 2439426, 3930000, 337103621141, 336862884327, 0⟩]
private def mask_g8_1_7 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (400078, 63177023, 20801760, 11920735855)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_7 : checkProfileCanon false 7 8 1 ivs_g8_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_7) (mask := mask_g8_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_7_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_8_8 : statsWU 276 80 42 = (398397, 62711386, 20712380, 11791754406) := groupStats_276_80_42
private def ivs_g8_1_8 : List AQInterval := [⟨8, 242, 4, 1035560, 1911727, 57480310339, 56069477413, 0⟩, ⟨8, 256, 4, 1911728, 2580378, 0, 0, 0⟩, ⟨8, 214, 1, 2580379, 3930000, 335113291645, 334862422585, 0⟩]
private def mask_g8_1_8 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (398397, 62711386, 20712380, 11791754406)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_8 : checkProfileCanon false 8 8 1 ivs_g8_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_8) (mask := mask_g8_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_8_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_9_8 : statsWU 275 80 42 = (396716, 62247430, 20623000, 11663702550) := groupStats_275_80_42
private def ivs_g8_1_9 : List AQInterval := [⟨8, 247, 4, 1166631, 2095187, 45741302248, 44608870164, 0⟩, ⟨8, 241, 3, 2095188, 2825957, 81697131009, 80559948818, 0⟩, ⟨8, 200, 0, 2825958, 3930000, 473569858659, 473470313993, 0⟩]
private def mask_g8_1_9 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (396716, 62247430, 20623000, 11663702550)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_9 : checkProfileCanon false 9 8 1 ivs_g8_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_9) (mask := mask_g8_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_9_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_10_8 : statsWU 274 80 42 = (395035, 61785155, 20533620, 11536576925) := groupStats_274_80_42
private def ivs_g8_1_10 : List AQInterval := [⟨8, 251, 4, 1297702, 2253732, 31221280838, 30285216566, 0⟩, ⟨8, 245, 3, 2253733, 3084993, 69468546481, 68369660174, 0⟩, ⟨8, 196, 0, 3084994, 3930000, 422990238538, 422959080518, 0⟩]
private def mask_g8_1_10 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (395035, 61785155, 20533620, 11536576925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_10 : checkProfileCanon false 10 8 1 ivs_g8_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_10) (mask := mask_g8_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_10_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_11_8 : statsWU 273 80 42 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_42
private def ivs_g8_1_11 : List AQInterval := [⟨8, 254, 4, 1428773, 2396124, 13250550194, 12459595641, 0⟩, ⟨8, 248, 3, 2396125, 3294319, 52172801421, 51243342896, 0⟩, ⟨8, 194, 0, 3294320, 3930000, 450014310503, 450043055417, 0⟩]
private def mask_g8_1_11 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_11 : checkProfileCanon false 11 8 1 ivs_g8_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_11) (mask := mask_g8_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_11_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_12_8 : statsWU 272 80 42 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_42
private def ivs_g8_1_12 : List AQInterval := [⟨8, 257, 4, 1559844, 2505630, 0, 0, 0⟩, ⟨8, 251, 3, 2505631, 3436424, 53922890820, 53058350763, 0⟩, ⟨8, 195, 0, 3436425, 3930000, 442274803956, 442255592313, 0⟩]
private def mask_g8_1_12 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_12 : checkProfileCanon false 12 8 1 ivs_g8_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_12) (mask := mask_g8_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_12_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_13_8 : statsWU 271 80 42 = (389992, 60408416, 20265480, 11160723816) := groupStats_271_80_42
private def ivs_g8_1_13 : List AQInterval := [⟨8, 260, 4, 1690915, 2509051, 0, 0, 0⟩, ⟨8, 251, 3, 2509052, 3381374, 62714999654, 61375453608, 0⟩, ⟨8, 220, 1, 3381375, 3930000, 308417839659, 308105390896, 0⟩]
private def mask_g8_1_13 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389992, 60408416, 20265480, 11160723816)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_13 : checkProfileCanon false 13 8 1 ivs_g8_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_13) (mask := mask_g8_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_13_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_14_8 : statsWU 270 80 42 = (388311, 59952865, 20176100, 11037269495) := groupStats_270_80_42
private def ivs_g8_1_14 : List AQInterval := [⟨8, 258, 4, 1821986, 2428028, 0, 0, 0⟩, ⟨8, 248, 3, 2428029, 3173075, 67509291196, 66535194160, 0⟩, ⟨8, 258, 3, 3173076, 3930000, 0, 0, 0⟩]
private def mask_g8_1_14 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (388311, 59952865, 20176100, 11037269495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_14 : checkProfileCanon false 14 8 1 ivs_g8_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_14) (mask := mask_g8_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_14_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_15_13 : statsWU 285 85 42 = (460702, 75141726, 25433210, 14604540984) := groupStats_285_85_42
private def ivs_g8_1_15 : List AQInterval := [⟨13, 277, 4, 1953057, 2888168, 35118880163, 33926804591, 0⟩, ⟨13, 268, 3, 2888169, 3747278, 149697082229, 148657963329, 0⟩, ⟨13, 234, 1, 3747279, 3930000, 745660811732, 745277452838, 0⟩]
private def mask_g8_1_15 (i : Nat) : Bool := (i == 13)
private def pSt_g8_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (460702, 75141726, 25433210, 14604540984)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_15 : checkProfileCanon false 15 8 1 ivs_g8_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_15) (mask := mask_g8_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_13.symm)
    (by intro i hi; unfold mask_g8_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_15_13.symm)
    (by decide +kernel)

private theorem hst_g8_1_16_13 : statsWU 284 85 42 = (458810, 74602506, 25326312, 14450863284) := groupStats_284_85_42
private def ivs_g8_1_16 : List AQInterval := [⟨13, 280, 4, 2084128, 3011343, 103328825, 0, 0⟩, ⟨13, 271, 3, 3011344, 3911712, 138575574988, 137148331667, 0⟩, ⟨13, 234, 1, 3911713, 3930000, 737425727133, 737058796754, 0⟩]
private def mask_g8_1_16 (i : Nat) : Bool := (i == 13)
private def pSt_g8_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (458810, 74602506, 25326312, 14450863284)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_16 : checkProfileCanon false 16 8 1 ivs_g8_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_16) (mask := mask_g8_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_13.symm)
    (by intro i hi; unfold mask_g8_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_16_13.symm)
    (by decide +kernel)

private theorem hst_g8_1_17_13 : statsWU 283 85 42 = (456918, 74065178, 25219414, 14298262132) := groupStats_283_85_42
private def ivs_g8_1_17 : List AQInterval := [⟨13, 284, 4, 2215199, 3037867, 0, 0, 0⟩, ⟨13, 271, 3, 3037868, 3912566, 125239428430, 124230424216, 0⟩, ⟨13, 252, 2, 3912567, 3930000, 329529574480, 328874170466, 0⟩]
private def mask_g8_1_17 (i : Nat) : Bool := (i == 13)
private def pSt_g8_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (456918, 74065178, 25219414, 14298262132)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_17 : checkProfileCanon false 17 8 1 ivs_g8_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_17) (mask := mask_g8_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_13.symm)
    (by intro i hi; unfold mask_g8_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_17_13.symm)
    (by decide +kernel)

private theorem hst_g8_1_18_13 : statsWU 282 85 42 = (455026, 73529742, 25112516, 14146733744) := groupStats_282_85_42
private def ivs_g8_1_18 : List AQInterval := [⟨13, 282, 4, 2346270, 2960083, 0, 0, 0⟩, ⟨13, 268, 3, 2960084, 3694196, 139085737348, 137954208140, 0⟩, ⟨13, 270, 3, 3694197, 3930000, 0, 0, 0⟩]
private def mask_g8_1_18 (i : Nat) : Bool := (i == 13)
private def pSt_g8_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (455026, 73529742, 25112516, 14146733744)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_18 : checkProfileCanon false 18 8 1 ivs_g8_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_18) (mask := mask_g8_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_13.symm)
    (by intro i hi; unfold mask_g8_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_18_13.symm)
    (by decide +kernel)

private theorem hst_g8_1_19_13 : statsWU 281 85 42 = (453134, 72996198, 25005618, 13996274336) := groupStats_281_85_42
private def ivs_g8_1_19 : List AQInterval := [⟨13, 280, 4, 2477341, 2867056, 0, 0, 0⟩, ⟨13, 264, 3, 2867057, 3340534, 181285920342, 179757024589, 0⟩, ⟨13, 271, 3, 3340535, 3930000, 0, 0, 0⟩]
private def mask_g8_1_19 (i : Nat) : Bool := (i == 13)
private def pSt_g8_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (453134, 72996198, 25005618, 13996274336)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_19 : checkProfileCanon false 19 8 1 ivs_g8_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_19) (mask := mask_g8_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_13.symm)
    (by intro i hi; unfold mask_g8_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_19_13.symm)
    (by decide +kernel)

private theorem hst_g8_1_20_12 : statsWU 285 92 46 = (530160, 87335024, 31617088, 17028951264) := groupStats_285_92_46
private def ivs_g8_1_20 : List AQInterval := [⟨12, 295, 4, 2608412, 3348884, 0, 0, 0⟩, ⟨12, 275, 3, 3348885, 3930000, 39370155424, 38537339033, 0⟩]
private def mask_g8_1_20 (i : Nat) : Bool := (i == 12)
private def pSt_g8_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (530160, 87335024, 31617088, 17028951264)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_20 : checkProfileCanon false 20 8 1 ivs_g8_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_20) (mask := mask_g8_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_12.symm)
    (by intro i hi; unfold mask_g8_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_20_12.symm)
    (by decide +kernel)

private theorem hst_g8_1_21_8 : statsWU 263 80 42 = (376544, 56811076, 19550440, 10198364764) := groupStats_263_80_42
private def ivs_g8_1_21 : List AQInterval := [⟨8, 258, 3, 2739483, 3558348, 55413872493, 53993431826, 0⟩, ⟨8, 261, 3, 3558349, 3930000, 0, 0, 0⟩]
private def mask_g8_1_21 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376544, 56811076, 19550440, 10198364764)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_21 : checkProfileCanon false 21 8 1 ivs_g8_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_21) (mask := mask_g8_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_21_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_22_8 : statsWU 262 80 42 = (374863, 56368973, 19461060, 10082091675) := groupStats_262_80_42
private def ivs_g8_1_22 : List AQInterval := [⟨8, 262, 3, 2870554, 3798120, 41067669914, 39876817873, 0⟩, ⟨8, 262, 3, 3798121, 3930000, 0, 0, 0⟩]
private def mask_g8_1_22 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374863, 56368973, 19461060, 10082091675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_22 : checkProfileCanon false 22 8 1 ivs_g8_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_22) (mask := mask_g8_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_22_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_23_8 : statsWU 261 80 42 = (373182, 55928551, 19371680, 9966701111) := groupStats_261_80_42
private def ivs_g8_1_23 : List AQInterval := [⟨8, 263, 3, 3001625, 3930000, 16502269038, 15818593369, 0⟩]
private def mask_g8_1_23 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (373182, 55928551, 19371680, 9966701111)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_23 : checkProfileCanon false 23 8 1 ivs_g8_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_23) (mask := mask_g8_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_23_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_24_8 : statsWU 260 80 42 = (371501, 55489810, 19282300, 9852189710) := groupStats_260_80_42
private def ivs_g8_1_24 : List AQInterval := [⟨8, 263, 3, 3132696, 3930000, 0, 0, 0⟩]
private def mask_g8_1_24 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (371501, 55489810, 19282300, 9852189710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_24 : checkProfileCanon false 24 8 1 ivs_g8_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_24) (mask := mask_g8_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_24_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_25_8 : statsWU 259 80 42 = (369820, 55052750, 19192920, 9738554110) := groupStats_259_80_42
private def ivs_g8_1_25 : List AQInterval := [⟨8, 263, 3, 3263767, 3930000, 0, 0, 0⟩]
private def mask_g8_1_25 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (369820, 55052750, 19192920, 9738554110)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_25 : checkProfileCanon false 25 8 1 ivs_g8_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_25) (mask := mask_g8_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_25_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_26_8 : statsWU 258 80 42 = (368139, 54617371, 19103540, 9625790949) := groupStats_258_80_42
private def ivs_g8_1_26 : List AQInterval := [⟨8, 264, 3, 3394838, 3930000, 0, 0, 0⟩]
private def mask_g8_1_26 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (368139, 54617371, 19103540, 9625790949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_26 : checkProfileCanon false 26 8 1 ivs_g8_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_26) (mask := mask_g8_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_26_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_27_8 : statsWU 257 80 42 = (366458, 54183673, 19014160, 9513896865) := groupStats_257_80_42
private def ivs_g8_1_27 : List AQInterval := [⟨8, 265, 3, 3525909, 3930000, 0, 0, 0⟩]
private def mask_g8_1_27 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (366458, 54183673, 19014160, 9513896865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_27 : checkProfileCanon false 27 8 1 ivs_g8_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_27) (mask := mask_g8_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_27_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_28_8 : statsWU 256 80 42 = (364777, 53751656, 18924780, 9402868496) := groupStats_256_80_42
private def ivs_g8_1_28 : List AQInterval := [⟨8, 265, 3, 3656980, 3930000, 0, 0, 0⟩]
private def mask_g8_1_28 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (364777, 53751656, 18924780, 9402868496)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_28 : checkProfileCanon false 28 8 1 ivs_g8_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_28) (mask := mask_g8_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_28_8.symm)
    (by decide +kernel)

theorem groupLo_8_1_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 8 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g8_1_7, hpr_g8_1_7⟩
  | 8 => exact ⟨ivs_g8_1_8, hpr_g8_1_8⟩
  | 9 => exact ⟨ivs_g8_1_9, hpr_g8_1_9⟩
  | 10 => exact ⟨ivs_g8_1_10, hpr_g8_1_10⟩
  | 11 => exact ⟨ivs_g8_1_11, hpr_g8_1_11⟩
  | 12 => exact ⟨ivs_g8_1_12, hpr_g8_1_12⟩
  | 13 => exact ⟨ivs_g8_1_13, hpr_g8_1_13⟩
  | 14 => exact ⟨ivs_g8_1_14, hpr_g8_1_14⟩
  | 15 => exact ⟨ivs_g8_1_15, hpr_g8_1_15⟩
  | 16 => exact ⟨ivs_g8_1_16, hpr_g8_1_16⟩
  | 17 => exact ⟨ivs_g8_1_17, hpr_g8_1_17⟩
  | 18 => exact ⟨ivs_g8_1_18, hpr_g8_1_18⟩
  | 19 => exact ⟨ivs_g8_1_19, hpr_g8_1_19⟩
  | 20 => exact ⟨ivs_g8_1_20, hpr_g8_1_20⟩
  | 21 => exact ⟨ivs_g8_1_21, hpr_g8_1_21⟩
  | 22 => exact ⟨ivs_g8_1_22, hpr_g8_1_22⟩
  | 23 => exact ⟨ivs_g8_1_23, hpr_g8_1_23⟩
  | 24 => exact ⟨ivs_g8_1_24, hpr_g8_1_24⟩
  | 25 => exact ⟨ivs_g8_1_25, hpr_g8_1_25⟩
  | 26 => exact ⟨ivs_g8_1_26, hpr_g8_1_26⟩
  | 27 => exact ⟨ivs_g8_1_27, hpr_g8_1_27⟩
  | 28 => exact ⟨ivs_g8_1_28, hpr_g8_1_28⟩
  | _ + 29 => omega

end Koala7000.Anchor25QCert
