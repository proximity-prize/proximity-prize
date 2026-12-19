import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup5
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

private abbrev pB_g7_3_0 := baseRank_51_22
private abbrev pT_g7_3_0 := tailRank_51_22
private theorem hpT_g7_3_0 : buildWUTables 51 22 = (pB_g7_3_0, pT_g7_3_0) := rank_eq_51_22
private abbrev pB_g7_3_8 := baseRank_81_40
private abbrev pT_g7_3_8 := tailRank_81_40
private theorem hpT_g7_3_8 : buildWUTables 81 40 = (pB_g7_3_8, pT_g7_3_8) := rank_eq_81_40
private abbrev pB_g7_3_13 := baseRank_86_40
private abbrev pT_g7_3_13 := tailRank_86_40
private theorem hpT_g7_3_13 : buildWUTables 86 40 = (pB_g7_3_13, pT_g7_3_13) := rank_eq_86_40
private def pTbl_g7_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g7_3_0, pT_g7_3_0)
  | 8 => (pB_g7_3_8, pT_g7_3_8)
  | 13 => (pB_g7_3_13, pT_g7_3_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g7_3_4_8 : statsWU 280 81 40 = (414141, 66119060, 21800520, 12611537680) := groupStats_280_81_40
private def ivs_g7_3_4 : List AQInterval := [⟨8, 235, 5, 513877, 1231074, 77249691045, 75439155847, 0⟩, ⟨8, 248, 5, 1231075, 1809728, 0, 0, 0⟩, ⟨8, 200, 0, 1809729, 3930000, 506902989455, 506794775477, 0⟩]
private def mask_g7_3_4 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (414141, 66119060, 21800520, 12611537680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_4 : checkProfileCanon false 4 7 3 ivs_g7_3_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_4) (mask := mask_g7_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_4_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_5_8 : statsWU 279 81 40 = (412419, 65636900, 21707819, 12476532880) := groupStats_279_81_40
private def ivs_g7_3_5 : List AQInterval := [⟨8, 240, 5, 644948, 1426135, 53132631933, 51696737598, 0⟩, ⟨8, 240, 4, 1426136, 2040838, 68692335448, 67205746603, 0⟩, ⟨8, 197, 0, 2040839, 3930000, 461964318216, 461917672325, 0⟩]
private def mask_g7_3_5 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (412419, 65636900, 21707819, 12476532880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_5 : checkProfileCanon false 5 7 3 ivs_g7_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_5) (mask := mask_g7_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_5_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_6_8 : statsWU 278 81 40 = (410697, 65156462, 21615118, 12342490678) := groupStats_278_81_40
private def ivs_g7_3_6 : List AQInterval := [⟨8, 245, 5, 776019, 1590228, 34632143119, 33456307222, 0⟩, ⟨8, 245, 4, 1590229, 2277945, 51102048859, 49663333447, 0⟩, ⟨8, 195, 0, 2277946, 3930000, 333517540967, 333648147090, 0⟩]
private def mask_g7_3_6 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (410697, 65156462, 21615118, 12342490678)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_6 : checkProfileCanon false 6 7 3 ivs_g7_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_6) (mask := mask_g7_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_6_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_7_8 : statsWU 277 81 40 = (408975, 64677746, 21522417, 12209407630) := groupStats_277_81_40
private def ivs_g7_3_7 : List AQInterval := [⟨8, 249, 5, 907090, 1732191, 14041631726, 13056232716, 0⟩, ⟨8, 249, 4, 1732192, 2454379, 37596556809, 36431903722, 0⟩, ⟨8, 194, 0, 2454380, 3930000, 460535121643, 460684215973, 0⟩]
private def mask_g7_3_7 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (408975, 64677746, 21522417, 12209407630)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_7 : checkProfileCanon false 7 7 3 ivs_g7_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_7) (mask := mask_g7_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_7_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_8_8 : statsWU 276 81 40 = (407253, 64200752, 21429716, 12077280292) := groupStats_276_81_40
private def ivs_g7_3_8 : List AQInterval := [⟨8, 253, 5, 1038161, 1829983, 0, 0, 0⟩, ⟨8, 252, 4, 1829984, 2559395, 36288431749, 34839030076, 0⟩, ⟨8, 197, 0, 2559396, 3930000, 445404810061, 445354807386, 0⟩]
private def mask_g7_3_8 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (407253, 64200752, 21429716, 12077280292)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_8 : checkProfileCanon false 8 7 3 ivs_g7_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_8) (mask := mask_g7_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_8_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_9_8 : statsWU 275 81 40 = (405531, 63725480, 21337015, 11946105220) := groupStats_275_81_40
private def ivs_g7_3_9 : List AQInterval := [⟨8, 253, 5, 1169232, 1781439, 0, 0, 0⟩, ⟨8, 250, 4, 1781440, 2465689, 34281141730, 33011755869, 0⟩, ⟨8, 231, 2, 2465690, 3899121, 237904000156, 237362491048, 0⟩, ⟨8, 174, 0, 3899122, 3930000, 0, 0, 0⟩]
private def mask_g7_3_9 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (405531, 63725480, 21337015, 11946105220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_9 : checkProfileCanon false 9 7 3 ivs_g7_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_9) (mask := mask_g7_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_9_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_10_8 : statsWU 274 81 40 = (403809, 63251930, 21244314, 11815878970) := groupStats_274_81_40
private def ivs_g7_3_10 : List AQInterval := [⟨8, 251, 5, 1300303, 1692547, 0, 0, 0⟩, ⟨8, 247, 4, 1692548, 2299710, 43583953040, 42482871984, 0⟩, ⟨8, 264, 4, 2299711, 3058119, 0, 0, 0⟩, ⟨8, 191, 0, 3058120, 3930000, 0, 0, 0⟩]
private def mask_g7_3_10 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (403809, 63251930, 21244314, 11815878970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_10 : checkProfileCanon false 10 7 3 ivs_g7_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_10) (mask := mask_g7_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_10_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_11_8 : statsWU 273 81 40 = (402087, 62780102, 21151613, 11686598098) := groupStats_273_81_40
private def ivs_g7_3_11 : List AQInterval := [⟨8, 253, 5, 1431374, 1626417, 0, 0, 0⟩, ⟨8, 246, 4, 1626418, 2171480, 66250963944, 64657631882, 0⟩, ⟨8, 261, 4, 2171481, 2903606, 11475571481, 10645978690, 0⟩, ⟨8, 231, 2, 2903607, 3930000, 163949487283, 163560958632, 0⟩]
private def mask_g7_3_11 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (402087, 62780102, 21151613, 11686598098)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_11 : checkProfileCanon false 11 7 3 ivs_g7_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_11) (mask := mask_g7_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_11_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_12_8 : statsWU 272 81 40 = (400365, 62309996, 21058912, 11558259160) := groupStats_272_81_40
private def ivs_g7_3_12 : List AQInterval := [⟨8, 257, 5, 1562445, 1630426, 0, 0, 0⟩, ⟨8, 247, 4, 1630427, 2184909, 65487157540, 63866701574, 0⟩, ⟨8, 261, 4, 2184910, 2913845, 102713742, 0, 0⟩, ⟨8, 234, 2, 2913846, 3930000, 209405900429, 208655187110, 0⟩]
private def mask_g7_3_12 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (400365, 62309996, 21058912, 11558259160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_12 : checkProfileCanon false 12 7 3 ivs_g7_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_12) (mask := mask_g7_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_12_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_13_8 : statsWU 271 81 40 = (398643, 61841612, 20966211, 11430858712) := groupStats_271_81_40
private def ivs_g7_3_13 : List AQInterval := [⟨8, 252, 4, 1693516, 2370361, 59316280652, 57133585047, 0⟩, ⟨8, 266, 4, 2370362, 3066462, 813856602, 0, 0⟩, ⟨8, 235, 2, 3066463, 3930000, 197542430209, 196861281567, 0⟩]
private def mask_g7_3_13 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (398643, 61841612, 20966211, 11430858712)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_13 : checkProfileCanon false 13 7 3 ivs_g7_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_13) (mask := mask_g7_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_13_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_14_8 : statsWU 270 81 40 = (396921, 61374950, 20873510, 11304393310) := groupStats_270_81_40
private def ivs_g7_3_14 : List AQInterval := [⟨8, 257, 4, 1824587, 2590399, 42013717991, 40585544331, 0⟩, ⟨8, 270, 4, 2590400, 3162077, 0, 0, 0⟩, ⟨8, 257, 3, 3162078, 3930000, 0, 0, 0⟩]
private def mask_g7_3_14 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (396921, 61374950, 20873510, 11304393310)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_14 : checkProfileCanon false 14 7 3 ivs_g7_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_14) (mask := mask_g7_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_14_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_15_8 : statsWU 269 81 40 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_40
private def ivs_g7_3_15 : List AQInterval := [⟨8, 261, 4, 1955658, 2765810, 25034639106, 23994044049, 0⟩, ⟨8, 252, 3, 2765811, 3508205, 70930927252, 69892572727, 0⟩, ⟨8, 235, 2, 3508206, 3930000, 158774537216, 158340930483, 0⟩]
private def mask_g7_3_15 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (395199, 60910010, 20780809, 11178859510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_15 : checkProfileCanon false 15 7 3 ivs_g7_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_15) (mask := mask_g7_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_15_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_16_8 : statsWU 268 81 40 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_40
private def ivs_g7_3_16 : List AQInterval := [⟨8, 265, 4, 2086729, 2914899, 12178639424, 11192398335, 0⟩, ⟨8, 256, 3, 2914900, 3748353, 63981797189, 63076219083, 0⟩, ⟨8, 221, 1, 3748354, 3930000, 308854299373, 308606500020, 0⟩]
private def mask_g7_3_16 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_16 : checkProfileCanon false 16 7 3 ivs_g7_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_16) (mask := mask_g7_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_16_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_17_8 : statsWU 267 81 40 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_40
private def ivs_g7_3_17 : List AQInterval := [⟨8, 269, 4, 2217800, 3039301, 2095583616, 1299725267, 0⟩, ⟨8, 259, 3, 3039302, 3923975, 56131664596, 54992705892, 0⟩, ⟨8, 221, 1, 3923976, 3930000, 297576567270, 297336942468, 0⟩]
private def mask_g7_3_17 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_17 : checkProfileCanon false 17 7 3 ivs_g7_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_17) (mask := mask_g7_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_17_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_18_8 : statsWU 266 81 40 = (390033, 59525522, 20502706, 10807813282) := groupStats_266_81_40
private def ivs_g7_3_18 : List AQInterval := [⟨8, 271, 4, 2348871, 3030707, 0, 0, 0⟩, ⟨8, 258, 3, 3030708, 3847517, 55107074558, 53999666838, 0⟩, ⟨8, 240, 2, 3847518, 3930000, 139682271660, 139169627578, 0⟩]
private def mask_g7_3_18 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (390033, 59525522, 20502706, 10807813282)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_18 : checkProfileCanon false 18 7 3 ivs_g7_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_18) (mask := mask_g7_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_18_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_19_8 : statsWU 265 81 40 = (388311, 59067470, 20410005, 10685971450) := groupStats_265_81_40
private def ivs_g7_3_19 : List AQInterval := [⟨8, 269, 4, 2479942, 2932764, 0, 0, 0⟩, ⟨8, 254, 3, 2932765, 3539549, 66294414407, 64651917590, 0⟩, ⟨8, 258, 3, 3539550, 3930000, 0, 0, 0⟩]
private def mask_g7_3_19 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (388311, 59067470, 20410005, 10685971450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_19 : checkProfileCanon false 19 7 3 ivs_g7_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_19) (mask := mask_g7_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_19_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_20_13 : statsWU 280 86 40 = (458626, 73755925, 25536850, 14100292575) := groupStats_280_86_40
private def ivs_g7_3_20 : List AQInterval := [⟨13, 289, 4, 2611013, 3416902, 0, 0, 0⟩, ⟨13, 271, 3, 3416903, 3930000, 33479150841, 32757431090, 0⟩]
private def mask_g7_3_20 (i : Nat) : Bool := (i == 13)
private def pSt_g7_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (458626, 73755925, 25536850, 14100292575)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_20 : checkProfileCanon false 20 7 3 ivs_g7_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_20) (mask := mask_g7_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_13.symm)
    (by intro i hi; unfold mask_g7_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_20_13.symm)
    (by decide +kernel)

private theorem hst_g7_3_21_13 : statsWU 279 86 40 = (456699, 73216365, 25426929, 13949215775) := groupStats_279_86_40
private def ivs_g7_3_21 : List AQInterval := [⟨13, 292, 4, 2742084, 3424229, 0, 0, 0⟩, ⟨13, 271, 3, 3424230, 3930000, 45681464144, 44957992585, 0⟩]
private def mask_g7_3_21 (i : Nat) : Bool := (i == 13)
private def pSt_g7_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (456699, 73216365, 25426929, 13949215775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_21 : checkProfileCanon false 21 7 3 ivs_g7_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_21) (mask := mask_g7_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_13.symm)
    (by intro i hi; unfold mask_g7_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_21_13.symm)
    (by decide +kernel)

private theorem hst_g7_3_22_13 : statsWU 278 86 40 = (454772, 72678732, 25317008, 13799216168) := groupStats_278_86_40
private def ivs_g7_3_22 : List AQInterval := [⟨13, 290, 4, 2873155, 3335012, 0, 0, 0⟩, ⟨13, 272, 3, 3335013, 3930000, 131931223156, 130789534310, 0⟩]
private def mask_g7_3_22 (i : Nat) : Bool := (i == 13)
private def pSt_g7_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (454772, 72678732, 25317008, 13799216168)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_22 : checkProfileCanon false 22 7 3 ivs_g7_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_22) (mask := mask_g7_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_13.symm)
    (by intro i hi; unfold mask_g7_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_22_13.symm)
    (by decide +kernel)

private theorem hst_g7_3_23_0 : statsWU 157 51 22 = (91425, 8301505, 2986780, 892953725) := groupStats_157_51_22
private def ivs_g7_3_23 : List AQInterval := [⟨0, 166, 2, 3004226, 3482757, 9355814495, 9099692319, 0⟩, ⟨0, 172, 2, 3482758, 3930000, 0, 0, 0⟩]
private def mask_g7_3_23 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (91425, 8301505, 2986780, 892953725)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_23 : checkProfileCanon false 23 7 3 ivs_g7_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_23) (mask := mask_g7_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_23_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_24_0 : statsWU 156 51 22 = (90735, 8193175, 2963619, 875945915) := groupStats_156_51_22
private def ivs_g7_3_24 : List AQInterval := [⟨0, 169, 2, 3135297, 3733126, 1342978928, 1166791462, 0⟩, ⟨0, 173, 2, 3733127, 3930000, 0, 0, 0⟩]
private def mask_g7_3_24 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (90735, 8193175, 2963619, 875945915)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_24 : checkProfileCanon false 24 7 3 ivs_g7_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_24) (mask := mask_g7_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_24_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_25_8 : statsWU 259 81 40 = (377979, 56355320, 19853799, 9974001940) := groupStats_259_81_40
private def ivs_g7_3_25 : List AQInterval := [⟨8, 263, 3, 3266368, 3922191, 56469900012, 55131985032, 0⟩, ⟨8, 261, 3, 3922192, 3930000, 0, 0, 0⟩]
private def mask_g7_3_25 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (377979, 56355320, 19853799, 9974001940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_25 : checkProfileCanon false 25 7 3 ivs_g7_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_25) (mask := mask_g7_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_25_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_26_8 : statsWU 258 81 40 = (376257, 55909322, 19761098, 9858488458) := groupStats_258_81_40
private def ivs_g7_3_26 : List AQInterval := [⟨8, 262, 3, 3397439, 3930000, 20923695342, 20255871277, 0⟩]
private def mask_g7_3_26 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376257, 55909322, 19761098, 9858488458)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_26 : checkProfileCanon false 26 7 3 ivs_g7_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_26) (mask := mask_g7_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_26_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_27_8 : statsWU 257 81 40 = (374535, 55465046, 19668397, 9743865250) := groupStats_257_81_40
private def ivs_g7_3_27 : List AQInterval := [⟨8, 262, 3, 3528510, 3930000, 1700918222, 1137532541, 0⟩]
private def mask_g7_3_27 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374535, 55465046, 19668397, 9743865250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_27 : checkProfileCanon false 27 7 3 ivs_g7_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_27) (mask := mask_g7_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_27_8.symm)
    (by decide +kernel)

private theorem hst_g7_3_28_8 : statsWU 256 81 40 = (372813, 55022492, 19575696, 9630128872) := groupStats_256_81_40
private def ivs_g7_3_28 : List AQInterval := [⟨8, 263, 3, 3659581, 3930000, 0, 0, 0⟩]
private def mask_g7_3_28 (i : Nat) : Bool := (i == 8)
private def pSt_g7_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (372813, 55022492, 19575696, 9630128872)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_28 : checkProfileCanon false 28 7 3 ivs_g7_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_28) (mask := mask_g7_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_8.symm)
    (by intro i hi; unfold mask_g7_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_28_8.symm)
    (by decide +kernel)

theorem groupLo_7_3_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 7 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g7_3_4, hpr_g7_3_4⟩
  | 5 => exact ⟨ivs_g7_3_5, hpr_g7_3_5⟩
  | 6 => exact ⟨ivs_g7_3_6, hpr_g7_3_6⟩
  | 7 => exact ⟨ivs_g7_3_7, hpr_g7_3_7⟩
  | 8 => exact ⟨ivs_g7_3_8, hpr_g7_3_8⟩
  | 9 => exact ⟨ivs_g7_3_9, hpr_g7_3_9⟩
  | 10 => exact ⟨ivs_g7_3_10, hpr_g7_3_10⟩
  | 11 => exact ⟨ivs_g7_3_11, hpr_g7_3_11⟩
  | 12 => exact ⟨ivs_g7_3_12, hpr_g7_3_12⟩
  | 13 => exact ⟨ivs_g7_3_13, hpr_g7_3_13⟩
  | 14 => exact ⟨ivs_g7_3_14, hpr_g7_3_14⟩
  | 15 => exact ⟨ivs_g7_3_15, hpr_g7_3_15⟩
  | 16 => exact ⟨ivs_g7_3_16, hpr_g7_3_16⟩
  | 17 => exact ⟨ivs_g7_3_17, hpr_g7_3_17⟩
  | 18 => exact ⟨ivs_g7_3_18, hpr_g7_3_18⟩
  | 19 => exact ⟨ivs_g7_3_19, hpr_g7_3_19⟩
  | 20 => exact ⟨ivs_g7_3_20, hpr_g7_3_20⟩
  | 21 => exact ⟨ivs_g7_3_21, hpr_g7_3_21⟩
  | 22 => exact ⟨ivs_g7_3_22, hpr_g7_3_22⟩
  | 23 => exact ⟨ivs_g7_3_23, hpr_g7_3_23⟩
  | 24 => exact ⟨ivs_g7_3_24, hpr_g7_3_24⟩
  | 25 => exact ⟨ivs_g7_3_25, hpr_g7_3_25⟩
  | 26 => exact ⟨ivs_g7_3_26, hpr_g7_3_26⟩
  | 27 => exact ⟨ivs_g7_3_27, hpr_g7_3_27⟩
  | 28 => exact ⟨ivs_g7_3_28, hpr_g7_3_28⟩
  | _ + 29 => omega

private abbrev pB_g8_3_8 := baseRank_80_40
private abbrev pT_g8_3_8 := tailRank_80_40
private theorem hpT_g8_3_8 : buildWUTables 80 40 = (pB_g8_3_8, pT_g8_3_8) := rank_eq_80_40
private abbrev pB_g8_3_12 := baseRank_92_44
private abbrev pT_g8_3_12 := tailRank_92_44
private theorem hpT_g8_3_12 : buildWUTables 92 44 = (pB_g8_3_12, pT_g8_3_12) := rank_eq_92_44
private abbrev pB_g8_3_13 := baseRank_85_40
private abbrev pT_g8_3_13 := tailRank_85_40
private theorem hpT_g8_3_13 : buildWUTables 85 40 = (pB_g8_3_13, pT_g8_3_13) := rank_eq_85_40
private def pTbl_g8_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 8 => (pB_g8_3_8, pT_g8_3_8)
  | 12 => (pB_g8_3_12, pT_g8_3_12)
  | 13 => (pB_g8_3_13, pT_g8_3_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_3_5_8 : statsWU 279 80 40 = (403440, 64113340, 20980520, 12181500980) := groupStats_279_80_40
private def ivs_g8_3_5 : List AQInterval := [⟨8, 236, 5, 642347, 1171318, 0, 0, 0⟩, ⟨8, 239, 4, 1171319, 1922600, 44317461934, 43177990344, 0⟩, ⟨8, 225, 2, 1922601, 3311292, 238557352147, 238018354187, 0⟩, ⟨8, 174, 0, 3311293, 3930000, 0, 0, 0⟩]
private def mask_g8_3_5 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (403440, 64113340, 20980520, 12181500980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_5 : checkProfileCanon false 5 8 3 ivs_g8_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_5) (mask := mask_g8_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_5_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_6_8 : statsWU 278 80 40 = (401759, 63644341, 20891140, 12050650259) := groupStats_278_80_40
private def ivs_g8_3_6 : List AQInterval := [⟨8, 236, 5, 773418, 1104615, 0, 0, 0⟩, ⟨8, 238, 4, 1104616, 1833768, 53597182130, 51899072102, 0⟩, ⟨8, 237, 3, 1833769, 2642897, 99497372883, 98692132937, 0⟩, ⟨8, 186, 0, 2642898, 3930000, 0, 0, 0⟩]
private def mask_g8_3_6 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (401759, 63644341, 20891140, 12050650259)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_6 : checkProfileCanon false 6 8 3 ivs_g8_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_6) (mask := mask_g8_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_6_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_7_8 : statsWU 277 80 40 = (400078, 63177023, 20801760, 11920735855) := groupStats_277_80_40
private def ivs_g8_3_7 : List AQInterval := [⟨8, 238, 4, 904489, 1685493, 81990157987, 80153301143, 0⟩, ⟨8, 251, 4, 1685494, 2439425, 0, 0, 0⟩, ⟨8, 212, 1, 2439426, 3930000, 337103621141, 336862884327, 0⟩]
private def mask_g8_3_7 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (400078, 63177023, 20801760, 11920735855)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_7 : checkProfileCanon false 7 8 3 ivs_g8_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_7) (mask := mask_g8_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_7_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_8_8 : statsWU 276 80 40 = (398397, 62711386, 20712380, 11791754406) := groupStats_276_80_40
private def ivs_g8_3_8 : List AQInterval := [⟨8, 242, 4, 1035560, 1911727, 57480310339, 56069477413, 0⟩, ⟨8, 256, 4, 1911728, 2580378, 0, 0, 0⟩, ⟨8, 214, 1, 2580379, 3930000, 335113291645, 334862422585, 0⟩]
private def mask_g8_3_8 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (398397, 62711386, 20712380, 11791754406)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_8 : checkProfileCanon false 8 8 3 ivs_g8_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_8) (mask := mask_g8_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_8_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_9_8 : statsWU 275 80 40 = (396716, 62247430, 20623000, 11663702550) := groupStats_275_80_40
private def ivs_g8_3_9 : List AQInterval := [⟨8, 247, 4, 1166631, 2095187, 45741302248, 44608870164, 0⟩, ⟨8, 241, 3, 2095188, 2825957, 81697131009, 80559948818, 0⟩, ⟨8, 200, 0, 2825958, 3930000, 473569858659, 473470313993, 0⟩]
private def mask_g8_3_9 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (396716, 62247430, 20623000, 11663702550)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_9 : checkProfileCanon false 9 8 3 ivs_g8_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_9) (mask := mask_g8_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_9_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_10_8 : statsWU 274 80 40 = (395035, 61785155, 20533620, 11536576925) := groupStats_274_80_40
private def ivs_g8_3_10 : List AQInterval := [⟨8, 251, 4, 1297702, 2253732, 31221280838, 30285216566, 0⟩, ⟨8, 245, 3, 2253733, 3084993, 69468546481, 68369660174, 0⟩, ⟨8, 196, 0, 3084994, 3930000, 422990238538, 422959080518, 0⟩]
private def mask_g8_3_10 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (395035, 61785155, 20533620, 11536576925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_10 : checkProfileCanon false 10 8 3 ivs_g8_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_10) (mask := mask_g8_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_10_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_11_8 : statsWU 273 80 40 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_40
private def ivs_g8_3_11 : List AQInterval := [⟨8, 254, 4, 1428773, 2396124, 13250550194, 12459595641, 0⟩, ⟨8, 248, 3, 2396125, 3294319, 52172801421, 51243342896, 0⟩, ⟨8, 194, 0, 3294320, 3930000, 450014310503, 450043055417, 0⟩]
private def mask_g8_3_11 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_11 : checkProfileCanon false 11 8 3 ivs_g8_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_11) (mask := mask_g8_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_11_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_12_8 : statsWU 272 80 40 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_40
private def ivs_g8_3_12 : List AQInterval := [⟨8, 257, 4, 1559844, 2505630, 0, 0, 0⟩, ⟨8, 251, 3, 2505631, 3436424, 53922890820, 53058350763, 0⟩, ⟨8, 195, 0, 3436425, 3930000, 442274803956, 442255592313, 0⟩]
private def mask_g8_3_12 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_12 : checkProfileCanon false 12 8 3 ivs_g8_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_12) (mask := mask_g8_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_12_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_13_8 : statsWU 271 80 40 = (389992, 60408416, 20265480, 11160723816) := groupStats_271_80_40
private def ivs_g8_3_13 : List AQInterval := [⟨8, 260, 4, 1690915, 2509051, 0, 0, 0⟩, ⟨8, 251, 3, 2509052, 3381374, 62714999654, 61375453608, 0⟩, ⟨8, 220, 1, 3381375, 3930000, 308417839659, 308105390896, 0⟩]
private def mask_g8_3_13 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389992, 60408416, 20265480, 11160723816)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_13 : checkProfileCanon false 13 8 3 ivs_g8_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_13) (mask := mask_g8_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_13_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_14_8 : statsWU 270 80 40 = (388311, 59952865, 20176100, 11037269495) := groupStats_270_80_40
private def ivs_g8_3_14 : List AQInterval := [⟨8, 258, 4, 1821986, 2428028, 0, 0, 0⟩, ⟨8, 248, 3, 2428029, 3173075, 67509291196, 66535194160, 0⟩, ⟨8, 258, 3, 3173076, 3930000, 0, 0, 0⟩]
private def mask_g8_3_14 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (388311, 59952865, 20176100, 11037269495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_14 : checkProfileCanon false 14 8 3 ivs_g8_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_14) (mask := mask_g8_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_14_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_15_13 : statsWU 285 85 40 = (459241, 74902490, 25310735, 14558147160) := groupStats_285_85_40
private def ivs_g8_3_15 : List AQInterval := [⟨13, 277, 4, 1953057, 2892988, 4500434746, 3570843860, 0⟩, ⟨13, 269, 3, 2892989, 3787136, 146038334130, 144988743952, 0⟩, ⟨13, 231, 1, 3787137, 3930000, 730282207783, 729923309217, 0⟩]
private def mask_g8_3_15 (i : Nat) : Bool := (i == 13)
private def pSt_g8_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (459241, 74902490, 25310735, 14558147160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_15 : checkProfileCanon false 15 8 3 ivs_g8_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_15) (mask := mask_g8_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_13.symm)
    (by intro i hi; unfold mask_g8_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_15_13.symm)
    (by decide +kernel)

private theorem hst_g8_3_16_13 : statsWU 284 85 40 = (457355, 74364980, 25204340, 14404956810) := groupStats_284_85_40
private def ivs_g8_3_16 : List AQInterval := [⟨13, 281, 4, 2084128, 2946296, 0, 0, 0⟩, ⟨13, 270, 3, 2946297, 3825687, 142729328657, 141606020528, 0⟩, ⟨13, 250, 2, 3825688, 3930000, 335934492668, 335143543566, 0⟩]
private def mask_g8_3_16 (i : Nat) : Bool := (i == 13)
private def pSt_g8_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (457355, 74364980, 25204340, 14404956810)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_16 : checkProfileCanon false 16 8 3 ivs_g8_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_16) (mask := mask_g8_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_13.symm)
    (by intro i hi; unfold mask_g8_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_16_13.symm)
    (by decide +kernel)

private theorem hst_g8_3_17_13 : statsWU 283 85 40 = (455469, 73829356, 25097945, 14252839594) := groupStats_283_85_40
private def ivs_g8_3_17 : List AQInterval := [⟨13, 280, 4, 2215199, 2880622, 0, 0, 0⟩, ⟨13, 267, 3, 2880623, 3644949, 134970480116, 133946671927, 0⟩, ⟨13, 270, 3, 3644950, 3930000, 0, 0, 0⟩]
private def mask_g8_3_17 (i : Nat) : Bool := (i == 13)
private def pSt_g8_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (455469, 73829356, 25097945, 14252839594)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_17 : checkProfileCanon false 17 8 3 ivs_g8_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_17) (mask := mask_g8_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_13.symm)
    (by intro i hi; unfold mask_g8_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_17_13.symm)
    (by decide +kernel)

private theorem hst_g8_3_18_13 : statsWU 282 85 40 = (453583, 73295618, 24991550, 14101791740) := groupStats_282_85_40
private def ivs_g8_3_18 : List AQInterval := [⟨13, 278, 4, 2346270, 2799218, 0, 0, 0⟩, ⟨13, 264, 3, 2799219, 3360967, 179681940960, 176166929274, 0⟩, ⟨13, 271, 3, 3360968, 3930000, 0, 0, 0⟩]
private def mask_g8_3_18 (i : Nat) : Bool := (i == 13)
private def pSt_g8_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (453583, 73295618, 24991550, 14101791740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_18 : checkProfileCanon false 18 8 3 ivs_g8_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_18) (mask := mask_g8_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_13.symm)
    (by intro i hi; unfold mask_g8_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_18_13.symm)
    (by decide +kernel)

private theorem hst_g8_3_19_12 : statsWU 286 92 44 = (531405, 87806775, 31664250, 17178408975) := groupStats_286_92_44
private def ivs_g8_3_19 : List AQInterval := [⟨12, 293, 4, 2477341, 3323888, 0, 0, 0⟩, ⟨12, 274, 3, 3323889, 3930000, 16646482332, 15824869814, 0⟩]
private def mask_g8_3_19 (i : Nat) : Bool := (i == 12)
private def pSt_g8_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (531405, 87806775, 31664250, 17178408975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_19 : checkProfileCanon false 19 8 3 ivs_g8_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_19) (mask := mask_g8_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_12.symm)
    (by intro i hi; unfold mask_g8_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_19_12.symm)
    (by decide +kernel)

private theorem hst_g8_3_20_12 : statsWU 285 92 44 = (529200, 87176145, 31529490, 16998048795) := groupStats_285_92_44
private def ivs_g8_3_20 : List AQInterval := [⟨12, 292, 4, 2608412, 3249284, 0, 0, 0⟩, ⟨12, 275, 3, 3249285, 3930000, 92373350182, 91426858682, 0⟩]
private def mask_g8_3_20 (i : Nat) : Bool := (i == 12)
private def pSt_g8_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (529200, 87176145, 31529490, 16998048795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_20 : checkProfileCanon false 20 8 3 ivs_g8_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_20) (mask := mask_g8_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_12.symm)
    (by intro i hi; unfold mask_g8_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_20_12.symm)
    (by decide +kernel)

private theorem hst_g8_3_21_8 : statsWU 263 80 40 = (376544, 56811076, 19550440, 10198364764) := groupStats_263_80_40
private def ivs_g8_3_21 : List AQInterval := [⟨8, 258, 3, 2739483, 3558348, 55413872493, 53993431826, 0⟩, ⟨8, 261, 3, 3558349, 3930000, 0, 0, 0⟩]
private def mask_g8_3_21 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376544, 56811076, 19550440, 10198364764)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_21 : checkProfileCanon false 21 8 3 ivs_g8_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_21) (mask := mask_g8_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_21_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_22_8 : statsWU 262 80 40 = (374863, 56368973, 19461060, 10082091675) := groupStats_262_80_40
private def ivs_g8_3_22 : List AQInterval := [⟨8, 262, 3, 2870554, 3798120, 41067669914, 39876817873, 0⟩, ⟨8, 262, 3, 3798121, 3930000, 0, 0, 0⟩]
private def mask_g8_3_22 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374863, 56368973, 19461060, 10082091675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_22 : checkProfileCanon false 22 8 3 ivs_g8_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_22) (mask := mask_g8_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_22_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_23_8 : statsWU 261 80 40 = (373182, 55928551, 19371680, 9966701111) := groupStats_261_80_40
private def ivs_g8_3_23 : List AQInterval := [⟨8, 263, 3, 3001625, 3930000, 16502269038, 15818593369, 0⟩]
private def mask_g8_3_23 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (373182, 55928551, 19371680, 9966701111)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_23 : checkProfileCanon false 23 8 3 ivs_g8_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_23) (mask := mask_g8_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_23_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_24_8 : statsWU 260 80 40 = (371501, 55489810, 19282300, 9852189710) := groupStats_260_80_40
private def ivs_g8_3_24 : List AQInterval := [⟨8, 263, 3, 3132696, 3930000, 0, 0, 0⟩]
private def mask_g8_3_24 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (371501, 55489810, 19282300, 9852189710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_24 : checkProfileCanon false 24 8 3 ivs_g8_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_24) (mask := mask_g8_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_24_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_25_8 : statsWU 259 80 40 = (369820, 55052750, 19192920, 9738554110) := groupStats_259_80_40
private def ivs_g8_3_25 : List AQInterval := [⟨8, 263, 3, 3263767, 3930000, 0, 0, 0⟩]
private def mask_g8_3_25 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (369820, 55052750, 19192920, 9738554110)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_25 : checkProfileCanon false 25 8 3 ivs_g8_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_25) (mask := mask_g8_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_25_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_26_8 : statsWU 258 80 40 = (368139, 54617371, 19103540, 9625790949) := groupStats_258_80_40
private def ivs_g8_3_26 : List AQInterval := [⟨8, 264, 3, 3394838, 3930000, 0, 0, 0⟩]
private def mask_g8_3_26 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (368139, 54617371, 19103540, 9625790949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_26 : checkProfileCanon false 26 8 3 ivs_g8_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_26) (mask := mask_g8_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_26_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_27_8 : statsWU 257 80 40 = (366458, 54183673, 19014160, 9513896865) := groupStats_257_80_40
private def ivs_g8_3_27 : List AQInterval := [⟨8, 265, 3, 3525909, 3930000, 0, 0, 0⟩]
private def mask_g8_3_27 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (366458, 54183673, 19014160, 9513896865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_27 : checkProfileCanon false 27 8 3 ivs_g8_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_27) (mask := mask_g8_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_27_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_28_8 : statsWU 256 80 40 = (364777, 53751656, 18924780, 9402868496) := groupStats_256_80_40
private def ivs_g8_3_28 : List AQInterval := [⟨8, 265, 3, 3656980, 3930000, 0, 0, 0⟩]
private def mask_g8_3_28 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (364777, 53751656, 18924780, 9402868496)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_28 : checkProfileCanon false 28 8 3 ivs_g8_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_28) (mask := mask_g8_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_28_8.symm)
    (by decide +kernel)

theorem groupLo_8_3_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 8 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g8_3_5, hpr_g8_3_5⟩
  | 6 => exact ⟨ivs_g8_3_6, hpr_g8_3_6⟩
  | 7 => exact ⟨ivs_g8_3_7, hpr_g8_3_7⟩
  | 8 => exact ⟨ivs_g8_3_8, hpr_g8_3_8⟩
  | 9 => exact ⟨ivs_g8_3_9, hpr_g8_3_9⟩
  | 10 => exact ⟨ivs_g8_3_10, hpr_g8_3_10⟩
  | 11 => exact ⟨ivs_g8_3_11, hpr_g8_3_11⟩
  | 12 => exact ⟨ivs_g8_3_12, hpr_g8_3_12⟩
  | 13 => exact ⟨ivs_g8_3_13, hpr_g8_3_13⟩
  | 14 => exact ⟨ivs_g8_3_14, hpr_g8_3_14⟩
  | 15 => exact ⟨ivs_g8_3_15, hpr_g8_3_15⟩
  | 16 => exact ⟨ivs_g8_3_16, hpr_g8_3_16⟩
  | 17 => exact ⟨ivs_g8_3_17, hpr_g8_3_17⟩
  | 18 => exact ⟨ivs_g8_3_18, hpr_g8_3_18⟩
  | 19 => exact ⟨ivs_g8_3_19, hpr_g8_3_19⟩
  | 20 => exact ⟨ivs_g8_3_20, hpr_g8_3_20⟩
  | 21 => exact ⟨ivs_g8_3_21, hpr_g8_3_21⟩
  | 22 => exact ⟨ivs_g8_3_22, hpr_g8_3_22⟩
  | 23 => exact ⟨ivs_g8_3_23, hpr_g8_3_23⟩
  | 24 => exact ⟨ivs_g8_3_24, hpr_g8_3_24⟩
  | 25 => exact ⟨ivs_g8_3_25, hpr_g8_3_25⟩
  | 26 => exact ⟨ivs_g8_3_26, hpr_g8_3_26⟩
  | 27 => exact ⟨ivs_g8_3_27, hpr_g8_3_27⟩
  | 28 => exact ⟨ivs_g8_3_28, hpr_g8_3_28⟩
  | _ + 29 => omega

end Koala7000.Anchor25QCert
