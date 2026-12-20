import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup33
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

private abbrev pB_g12_5_0 := baseRank_88_42
private abbrev pT_g12_5_0 := tailRank_88_42
private theorem hpT_g12_5_0 : buildWUTables 88 42 = (pB_g12_5_0, pT_g12_5_0) := rank_eq_88_42
private abbrev pB_g12_5_1 := baseRank_59_26
private abbrev pT_g12_5_1 := tailRank_59_26
private theorem hpT_g12_5_1 : buildWUTables 59 26 = (pB_g12_5_1, pT_g12_5_1) := rank_eq_59_26
private abbrev pB_g12_5_2 := baseRank_81_38
private abbrev pT_g12_5_2 := tailRank_81_38
private theorem hpT_g12_5_2 : buildWUTables 81 38 = (pB_g12_5_2, pT_g12_5_2) := rank_eq_81_38
private abbrev pB_g12_5_11 := baseRank_76_38
private abbrev pT_g12_5_11 := tailRank_76_38
private theorem hpT_g12_5_11 : buildWUTables 76 38 = (pB_g12_5_11, pT_g12_5_11) := rank_eq_76_38
private abbrev pB_g12_5_14 := baseRank_67_31
private abbrev pT_g12_5_14 := tailRank_67_31
private theorem hpT_g12_5_14 : buildWUTables 67 31 = (pB_g12_5_14, pT_g12_5_14) := rank_eq_67_31
private abbrev pB_g12_5_12 := baseRank_65_33
private abbrev pT_g12_5_12 := tailRank_65_33
private theorem hpT_g12_5_12 : buildWUTables 65 33 = (pB_g12_5_12, pT_g12_5_12) := rank_eq_65_33
private abbrev pB_g12_5_35 := baseRank_73_35
private abbrev pT_g12_5_35 := tailRank_73_35
private theorem hpT_g12_5_35 : buildWUTables 73 35 = (pB_g12_5_35, pT_g12_5_35) := rank_eq_73_35
private def pTbl_g12_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 12 => (pB_g12_5_12, pT_g12_5_12)
  | 35 => (pB_g12_5_35, pT_g12_5_35)
  | 0 => (pB_g12_5_0, pT_g12_5_0)
  | 1 => (pB_g12_5_1, pT_g12_5_1)
  | 2 => (pB_g12_5_2, pT_g12_5_2)
  | 11 => (pB_g12_5_11, pT_g12_5_11)
  | 14 => (pB_g12_5_14, pT_g12_5_14)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g12_5_7_2 : statsWU 293 81 38 = (435006, 72290218, 22884212, 14405326364) := groupStats_293_81_38
private def ivs_g12_5_7 : List AQInterval := [⟨2, 253, 3, 887587, 2714536, 76705941404, 76196762305, 0⟩, ⟨2, 250, 3, 2714537, 3040089, 0, 0, 0⟩, ⟨2, 215, 1, 3040090, 6560000, 434860462278, 434672436726, 0⟩]
private def mask_g12_5_7 (i : Nat) : Bool := (i == 2)
private def pSt_g12_5_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435006, 72290218, 22884212, 14405326364)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_7 : checkProfileCanon true 7 12 5 ivs_g12_5_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_7) (mask := mask_g12_5_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_7_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_8_2 : statsWU 292 81 38 = (433290, 71787430, 22791990, 14258009480) := groupStats_292_81_38
private def ivs_g12_5_8 : List AQInterval := [⟨2, 255, 3, 1018658, 2859673, 53656347758, 53152550788, 0⟩, ⟨2, 253, 3, 2859674, 3113235, 0, 0, 0⟩, ⟨2, 215, 1, 3113236, 6560000, 420076464522, 419891163978, 0⟩]
private def mask_g12_5_8 (i : Nat) : Bool := (i == 2)
private def pSt_g12_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433290, 71787430, 22791990, 14258009480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_8 : checkProfileCanon true 8 12 5 ivs_g12_5_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_8) (mask := mask_g12_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_8_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_9_2 : statsWU 291 81 38 = (431574, 71286358, 22699768, 14111696456) := groupStats_291_81_38
private def ivs_g12_5_9 : List AQInterval := [⟨2, 254, 3, 1149729, 3095477, 0, 0, 0⟩, ⟨2, 255, 3, 3095478, 3130749, 0, 0, 0⟩, ⟨2, 216, 1, 3130750, 6560000, 423878062278, 423691399230, 0⟩]
private def mask_g12_5_9 (i : Nat) : Bool := (i == 2)
private def pSt_g12_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431574, 71286358, 22699768, 14111696456)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_9 : checkProfileCanon true 9 12 5 ivs_g12_5_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_9) (mask := mask_g12_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_9_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_10_2 : statsWU 290 81 38 = (429858, 70787002, 22607546, 13966383860) := groupStats_290_81_38
private def ivs_g12_5_10 : List AQInterval := [⟨2, 258, 3, 1280800, 3153902, 0, 0, 0⟩, ⟨2, 219, 1, 3153903, 6560000, 464850851058, 464654650482, 0⟩]
private def mask_g12_5_10 (i : Nat) : Bool := (i == 2)
private def pSt_g12_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429858, 70787002, 22607546, 13966383860)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_10 : checkProfileCanon true 10 12 5 ivs_g12_5_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_10) (mask := mask_g12_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_10_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_11_2 : statsWU 289 81 38 = (428142, 70289362, 22515324, 13822068260) := groupStats_289_81_38
private def ivs_g12_5_11 : List AQInterval := [⟨2, 260, 3, 1411871, 3078235, 0, 0, 0⟩, ⟨2, 255, 2, 3078236, 5647075, 158028028278, 157702049196, 0⟩, ⟨2, 254, 2, 5647076, 6221760, 0, 0, 0⟩, ⟨2, 262, 2, 6221761, 6560000, 0, 0, 0⟩]
private def mask_g12_5_11 (i : Nat) : Bool := (i == 2)
private def pSt_g12_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428142, 70289362, 22515324, 13822068260)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_11 : checkProfileCanon true 11 12 5 ivs_g12_5_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_11) (mask := mask_g12_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_11_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_12_2 : statsWU 288 81 38 = (426426, 69793438, 22423102, 13678746224) := groupStats_288_81_38
private def ivs_g12_5_12 : List AQInterval := [⟨2, 257, 3, 1542942, 2898802, 0, 0, 0⟩, ⟨2, 250, 2, 2898803, 5185123, 167778441621, 167456550051, 0⟩, ⟨2, 249, 2, 5185124, 5727306, 0, 0, 0⟩, ⟨2, 259, 2, 5727307, 6560000, 0, 0, 0⟩]
private def mask_g12_5_12 (i : Nat) : Bool := (i == 2)
private def pSt_g12_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (426426, 69793438, 22423102, 13678746224)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_12 : checkProfileCanon true 12 12 5 ivs_g12_5_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_12) (mask := mask_g12_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_12_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_13_2 : statsWU 287 81 38 = (424710, 69299230, 22330880, 13536414320) := groupStats_287_81_38
private def ivs_g12_5_13 : List AQInterval := [⟨2, 253, 3, 1674013, 2623455, 0, 0, 0⟩, ⟨2, 238, 2, 2623456, 3904624, 204242468460, 203926708158, 0⟩, ⟨2, 240, 2, 3904625, 4757841, 0, 0, 0⟩, ⟨2, 260, 2, 4757842, 6560000, 0, 0, 0⟩]
private def mask_g12_5_13 (i : Nat) : Bool := (i == 2)
private def pSt_g12_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (424710, 69299230, 22330880, 13536414320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_13 : checkProfileCanon true 13 12 5 ivs_g12_5_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_13) (mask := mask_g12_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_13_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_14_0 : statsWU 291 88 42 = (501208, 83610791, 28610910, 16601118489) := groupStats_291_88_42
private def ivs_g12_5_14 : List AQInterval := [⟨0, 267, 3, 1805084, 3315344, 45793781052, 45224777229, 0⟩, ⟨0, 267, 3, 3315345, 3596455, 0, 0, 0⟩, ⟨0, 265, 2, 3596456, 6259200, 186719106459, 186341205732, 0⟩, ⟨0, 262, 2, 6259201, 6560000, 0, 0, 0⟩]
private def mask_g12_5_14 (i : Nat) : Bool := (i == 0)
private def pSt_g12_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501208, 83610791, 28610910, 16601118489)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_14 : checkProfileCanon true 14 12 5 ivs_g12_5_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_14) (mask := mask_g12_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_0.symm)
    (by intro i hi; unfold mask_g12_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_14_0.symm)
    (by decide +kernel)

private theorem hst_g12_5_15_0 : statsWU 290 88 42 = (499187, 83022680, 28492789, 16429978188) := groupStats_290_88_42
private def ivs_g12_5_15 : List AQInterval := [⟨0, 269, 3, 1936155, 3586875, 0, 0, 0⟩, ⟨0, 263, 2, 3586876, 6097136, 180440716623, 180067629918, 0⟩, ⟨0, 263, 2, 6097137, 6560000, 0, 0, 0⟩]
private def mask_g12_5_15 (i : Nat) : Bool := (i == 0)
private def pSt_g12_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499187, 83022680, 28492789, 16429978188)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_15 : checkProfileCanon true 15 12 5 ivs_g12_5_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_15) (mask := mask_g12_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_0.symm)
    (by intro i hi; unfold mask_g12_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_15_0.symm)
    (by decide +kernel)

private theorem hst_g12_5_16_0 : statsWU 289 88 42 = (497166, 82436590, 28374668, 16260012088) := groupStats_289_88_42
private def ivs_g12_5_16 : List AQInterval := [⟨0, 271, 3, 2067226, 3480502, 0, 0, 0⟩, ⟨0, 260, 2, 3480503, 5867637, 171282331950, 170916466278, 0⟩, ⟨0, 259, 2, 5867638, 6315168, 0, 0, 0⟩, ⟨0, 262, 2, 6315169, 6560000, 0, 0, 0⟩]
private def mask_g12_5_16 (i : Nat) : Bool := (i == 0)
private def pSt_g12_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497166, 82436590, 28374668, 16260012088)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_16 : checkProfileCanon true 16 12 5 ivs_g12_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_16) (mask := mask_g12_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_0.symm)
    (by intro i hi; unfold mask_g12_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_16_0.symm)
    (by decide +kernel)

private theorem hst_g12_5_17_0 : statsWU 288 88 42 = (495145, 81852521, 28256547, 16091216147) := groupStats_288_88_42
private theorem hst_g12_5_17_11 : statsWU 267 76 38 = (349830, 53156415, 17282590, 9663422535) := groupStats_267_76_38
private def ivs_g12_5_17 : List AQInterval := [⟨0, 266, 3, 2198297, 3040721, 0, 0, 0⟩, ⟨11, 242, 2, 3040722, 5322346, 52521346374, 52251431235, 0⟩, ⟨11, 242, 2, 5322347, 5748055, 0, 0, 0⟩, ⟨11, 254, 2, 5748056, 6560000, 0, 0, 0⟩]
private def mask_g12_5_17 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495145, 81852521, 28256547, 16091216147)
  | 11 => (349830, 53156415, 17282590, 9663422535)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_17 : checkProfileCanon true 17 12 5 ivs_g12_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_17) (mask := mask_g12_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_0.symm | inr hi => subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_17_0.symm | inr hi => subst hi; exact hst_g12_5_17_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_18_0 : statsWU 287 88 42 = (493124, 81270473, 28138426, 15923586323) := groupStats_287_88_42
private theorem hst_g12_5_18_11 : statsWU 266 76 38 = (348309, 52750308, 17205773, 9554991966) := groupStats_266_76_38
private theorem hst_g12_5_18_12 : statsWU 251 65 33 = (246279, 34805188, 10421323, 5930583076) := groupStats_251_65_33
private def ivs_g12_5_18 : List AQInterval := [⟨0, 269, 3, 2329368, 2813077, 0, 0, 0⟩, ⟨12, 234, 2, 2813078, 5936106, 0, 0, 0⟩, ⟨11, 266, 2, 5936107, 6560000, 0, 0, 0⟩]
private def mask_g12_5_18 (i : Nat) : Bool := (i == 0) || ((i == 11) || (((i == 12))))
private def pSt_g12_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (493124, 81270473, 28138426, 15923586323)
  | 11 => (348309, 52750308, 17205773, 9554991966)
  | 12 => (246279, 34805188, 10421323, 5930583076)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_18 : checkProfileCanon true 18 12 5 ivs_g12_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_18) (mask := mask_g12_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_11.symm | inr hi => subst hi; exact hpT_g12_5_12.symm)
    (by intro i hi; unfold mask_g12_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_18_11.symm | inr hi => subst hi; exact hst_g12_5_18_12.symm)
    (by decide +kernel)

private theorem hst_g12_5_19_14 : statsWU 255 67 31 = (263440, 37883264, 11458688, 6560696144) := groupStats_255_67_31
private def ivs_g12_5_19 : List AQInterval := [⟨14, 235, 2, 2460439, 5452609, 48706662886, 48487385891, 0⟩, ⟨14, 234, 2, 5452610, 5953795, 0, 0, 0⟩, ⟨14, 245, 2, 5953796, 6560000, 0, 0, 0⟩]
private def mask_g12_5_19 (i : Nat) : Bool := (i == 14)
private def pSt_g12_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (263440, 37883264, 11458688, 6560696144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_19 : checkProfileCanon true 19 12 5 ivs_g12_5_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_19) (mask := mask_g12_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_19_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_20_14 : statsWU 254 67 31 = (262256, 37581344, 11406128, 6483706544) := groupStats_254_67_31
private def ivs_g12_5_20 : List AQInterval := [⟨14, 237, 2, 2591510, 5616908, 37340262886, 37122396035, 0⟩, ⟨14, 235, 2, 5616909, 5940943, 0, 0, 0⟩, ⟨14, 246, 2, 5940944, 6560000, 0, 0, 0⟩]
private def mask_g12_5_20 (i : Nat) : Bool := (i == 14)
private def pSt_g12_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (262256, 37581344, 11406128, 6483706544)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_20 : checkProfileCanon true 20 12 5 ivs_g12_5_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_20) (mask := mask_g12_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_20_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_21_14 : statsWU 253 67 31 = (261072, 37280608, 11353568, 6407319600) := groupStats_253_67_31
private def ivs_g12_5_21 : List AQInterval := [⟨14, 240, 2, 2722581, 5570052, 40533853262, 40311769477, 0⟩, ⟨14, 237, 2, 5570053, 5984748, 0, 0, 0⟩, ⟨14, 248, 2, 5984749, 6560000, 0, 0, 0⟩]
private def mask_g12_5_21 (i : Nat) : Bool := (i == 14)
private def pSt_g12_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261072, 37280608, 11353568, 6407319600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_21 : checkProfileCanon true 21 12 5 ivs_g12_5_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_21) (mask := mask_g12_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_21_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_22_14 : statsWU 252 67 31 = (259888, 36981056, 11301008, 6331532944) := groupStats_252_67_31
private def ivs_g12_5_22 : List AQInterval := [⟨14, 236, 2, 2853652, 5828437, 0, 0, 0⟩, ⟨14, 239, 2, 5828438, 6015005, 0, 0, 0⟩, ⟨14, 251, 2, 6015006, 6560000, 0, 0, 0⟩]
private def mask_g12_5_22 (i : Nat) : Bool := (i == 14)
private def pSt_g12_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259888, 36981056, 11301008, 6331532944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_22 : checkProfileCanon true 22 12 5 ivs_g12_5_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_22) (mask := mask_g12_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_22_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_23_14 : statsWU 251 67 31 = (258704, 36682688, 11248448, 6256344208) := groupStats_251_67_31
private def ivs_g12_5_23 : List AQInterval := [⟨14, 240, 2, 2984723, 5970210, 0, 0, 0⟩, ⟨14, 211, 1, 5970211, 6560000, 119583774522, 119479423866, 0⟩]
private def mask_g12_5_23 (i : Nat) : Bool := (i == 14)
private def pSt_g12_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258704, 36682688, 11248448, 6256344208)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_23 : checkProfileCanon true 23 12 5 ivs_g12_5_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_23) (mask := mask_g12_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_23_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_24_14 : statsWU 250 67 31 = (257520, 36385504, 11195888, 6181751024) := groupStats_250_67_31
private def ivs_g12_5_24 : List AQInterval := [⟨14, 243, 2, 3115794, 6005345, 0, 0, 0⟩, ⟨14, 211, 1, 6005346, 6560000, 119583774522, 119479423866, 0⟩]
private def mask_g12_5_24 (i : Nat) : Bool := (i == 14)
private def pSt_g12_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (257520, 36385504, 11195888, 6181751024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_24 : checkProfileCanon true 24 12 5 ivs_g12_5_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_24) (mask := mask_g12_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_24_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_25_11 : statsWU 259 76 38 = (337662, 49950147, 16668054, 8818507035) := groupStats_259_76_38
private theorem hst_g12_5_25_35 : statsWU 274 73 35 = (334854, 51821406, 15899616, 9646225524) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 73 35 = (51246, 2615418, 2154324, 144648504)) (by decide +kernel : tailPlate 73 35 = (1404, 68046)) (by decide +kernel)
private def ivs_g12_5_25 : List AQInterval := [⟨35, 258, 2, 3246865, 6058184, 67349732385, 67076333571, 0⟩, ⟨11, 265, 2, 6058185, 6560000, 0, 0, 0⟩]
private def mask_g12_5_25 (i : Nat) : Bool := (i == 11) || (((i == 35)))
private def pSt_g12_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337662, 49950147, 16668054, 8818507035)
  | 35 => (334854, 51821406, 15899616, 9646225524)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_25 : checkProfileCanon true 25 12 5 ivs_g12_5_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_25) (mask := mask_g12_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_11.symm | inr hi => subst hi; exact hpT_g12_5_35.symm)
    (by intro i hi; unfold mask_g12_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_25_11.symm | inr hi => subst hi; exact hst_g12_5_25_35.symm)
    (by decide +kernel)

private theorem hst_g12_5_26_11 : statsWU 258 76 38 = (336141, 49556208, 16591237, 8716476834) := groupStats_258_76_38
private def ivs_g12_5_26 : List AQInterval := [⟨11, 250, 2, 3377936, 5011896, 60997314563, 60713087971, 0⟩, ⟨11, 249, 2, 5011897, 5827582, 0, 0, 0⟩, ⟨11, 261, 2, 5827583, 6560000, 0, 0, 0⟩]
private def mask_g12_5_26 (i : Nat) : Bool := (i == 11)
private def pSt_g12_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (336141, 49556208, 16591237, 8716476834)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_26 : checkProfileCanon true 26 12 5 ivs_g12_5_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_26) (mask := mask_g12_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_26_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_27_11 : statsWU 257 76 38 = (334620, 49163790, 16514420, 8615232990) := groupStats_257_76_38
private def ivs_g12_5_27 : List AQInterval := [⟨11, 249, 2, 3509007, 5481221, 26213342366, 25947058189, 0⟩, ⟨11, 251, 2, 5481222, 5910298, 0, 0, 0⟩, ⟨11, 262, 2, 5910299, 6560000, 0, 0, 0⟩]
private def mask_g12_5_27 (i : Nat) : Bool := (i == 11)
private def pSt_g12_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334620, 49163790, 16514420, 8615232990)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_27 : checkProfileCanon true 27 12 5 ivs_g12_5_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_27) (mask := mask_g12_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_27_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_28_11 : statsWU 256 76 38 = (333099, 48772893, 16437603, 8514772461) := groupStats_256_76_38
private def ivs_g12_5_28 : List AQInterval := [⟨11, 252, 2, 3640078, 5708489, 18183338366, 17917060144, 0⟩, ⟨11, 254, 2, 5708490, 6052010, 0, 0, 0⟩, ⟨11, 263, 2, 6052011, 6560000, 0, 0, 0⟩]
private def mask_g12_5_28 (i : Nat) : Bool := (i == 11)
private def pSt_g12_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (333099, 48772893, 16437603, 8514772461)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_28 : checkProfileCanon true 28 12 5 ivs_g12_5_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_28) (mask := mask_g12_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_28_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_29_11 : statsWU 255 76 38 = (331578, 48383517, 16360786, 8415092205) := groupStats_255_76_38
private def ivs_g12_5_29 : List AQInterval := [⟨11, 257, 2, 3771149, 5832339, 23585318503, 23310082373, 0⟩, ⟨11, 256, 2, 5832340, 6113668, 0, 0, 0⟩, ⟨11, 265, 2, 6113669, 6560000, 0, 0, 0⟩]
private def mask_g12_5_29 (i : Nat) : Bool := (i == 11)
private def pSt_g12_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (331578, 48383517, 16360786, 8415092205)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_29 : checkProfileCanon true 29 12 5 ivs_g12_5_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_29) (mask := mask_g12_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_29_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_30_11 : statsWU 254 76 38 = (330057, 47995662, 16283969, 8316189180) := groupStats_254_76_38
private def ivs_g12_5_30 : List AQInterval := [⟨11, 259, 2, 3902220, 5994559, 14459318503, 14185893884, 0⟩, ⟨11, 257, 2, 5994560, 6100598, 0, 0, 0⟩, ⟨11, 267, 2, 6100599, 6560000, 0, 0, 0⟩]
private def mask_g12_5_30 (i : Nat) : Bool := (i == 11)
private def pSt_g12_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (330057, 47995662, 16283969, 8316189180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_30 : checkProfileCanon true 30 12 5 ivs_g12_5_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_30) (mask := mask_g12_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_30_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_31_2 : statsWU 269 81 38 = (393822, 60696922, 20670884, 11139840140) := groupStats_269_81_38
private def ivs_g12_5_31 : List AQInterval := [⟨2, 268, 2, 4033291, 5715063, 102444006215, 102116164012, 0⟩, ⟨2, 268, 2, 5715064, 6427082, 0, 0, 0⟩, ⟨2, 270, 2, 6427083, 6560000, 0, 0, 0⟩]
private def mask_g12_5_31 (i : Nat) : Bool := (i == 2)
private def pSt_g12_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393822, 60696922, 20670884, 11139840140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_31 : checkProfileCanon true 31 12 5 ivs_g12_5_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_31) (mask := mask_g12_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_31_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_32_2 : statsWU 268 81 38 = (392106, 60235318, 20578662, 11015668664) := groupStats_268_81_38
private def ivs_g12_5_32 : List AQInterval := [⟨2, 270, 2, 4164362, 6093019, 65445615010, 65125854536, 0⟩, ⟨2, 270, 2, 6093020, 6513500, 0, 0, 0⟩, ⟨2, 271, 2, 6513501, 6560000, 0, 0, 0⟩]
private def mask_g12_5_32 (i : Nat) : Bool := (i == 2)
private def pSt_g12_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (392106, 60235318, 20578662, 11015668664)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_32 : checkProfileCanon true 32 12 5 ivs_g12_5_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_32) (mask := mask_g12_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_32_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_33_2 : statsWU 267 81 38 = (390390, 59775430, 20486440, 10892418680) := groupStats_267_81_38
private def ivs_g12_5_33 : List AQInterval := [⟨2, 273, 2, 4295433, 6309099, 51144810607, 50825076335, 0⟩, ⟨2, 273, 2, 6309100, 6560000, 0, 0, 0⟩]
private def mask_g12_5_33 (i : Nat) : Bool := (i == 2)
private def pSt_g12_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (390390, 59775430, 20486440, 10892418680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_33 : checkProfileCanon true 33 12 5 ivs_g12_5_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_33) (mask := mask_g12_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_33_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_34_2 : statsWU 266 81 38 = (388674, 59317258, 20394218, 10770086756) := groupStats_266_81_38
private def ivs_g12_5_34 : List AQInterval := [⟨2, 275, 2, 4426504, 6478878, 34671210607, 34353520091, 0⟩, ⟨2, 275, 2, 6478879, 6560000, 0, 0, 0⟩]
private def mask_g12_5_34 (i : Nat) : Bool := (i == 2)
private def pSt_g12_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (388674, 59317258, 20394218, 10770086756)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_34 : checkProfileCanon true 34 12 5 ivs_g12_5_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_34) (mask := mask_g12_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_34_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_35_2 : statsWU 265 81 38 = (386958, 58860802, 20301996, 10648669460) := groupStats_265_81_38
private def ivs_g12_5_35 : List AQInterval := [⟨2, 274, 2, 4557575, 6560000, 0, 0, 0⟩]
private def mask_g12_5_35 (i : Nat) : Bool := (i == 2)
private def pSt_g12_5_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386958, 58860802, 20301996, 10648669460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_35 : checkProfileCanon true 35 12 5 ivs_g12_5_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_35) (mask := mask_g12_5_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_35_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_36_2 : statsWU 264 81 38 = (385242, 58406062, 20209774, 10528163360) := groupStats_264_81_38
private def ivs_g12_5_36 : List AQInterval := [⟨2, 275, 2, 4688646, 6560000, 0, 0, 0⟩]
private def mask_g12_5_36 (i : Nat) : Bool := (i == 2)
private def pSt_g12_5_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (385242, 58406062, 20209774, 10528163360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_36 : checkProfileCanon true 36 12 5 ivs_g12_5_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_36) (mask := mask_g12_5_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_36_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_37_2 : statsWU 263 81 38 = (383526, 57953038, 20117552, 10408565024) := groupStats_263_81_38
private def ivs_g12_5_37 : List AQInterval := [⟨2, 276, 2, 4819717, 6556534, 0, 0, 0⟩, ⟨2, 277, 2, 6556535, 6560000, 0, 0, 0⟩]
private def mask_g12_5_37 (i : Nat) : Bool := (i == 2)
private def pSt_g12_5_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (383526, 57953038, 20117552, 10408565024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_37 : checkProfileCanon true 37 12 5 ivs_g12_5_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_37) (mask := mask_g12_5_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_37_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_38_2 : statsWU 262 81 38 = (381810, 57501730, 20025330, 10289871020) := groupStats_262_81_38
private def ivs_g12_5_38 : List AQInterval := [⟨2, 278, 2, 4950788, 6560000, 0, 0, 0⟩]
private def mask_g12_5_38 (i : Nat) : Bool := (i == 2)
private def pSt_g12_5_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (381810, 57501730, 20025330, 10289871020)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_38 : checkProfileCanon true 38 12 5 ivs_g12_5_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_38) (mask := mask_g12_5_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_38_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_39_0 : statsWU 266 88 42 = (450683, 69514316, 25657885, 12665574664) := groupStats_266_88_42
private theorem hst_g12_5_39_2 : statsWU 261 81 38 = (380094, 57052138, 19933108, 10172077916) := groupStats_261_81_38
private def ivs_g12_5_39 : List AQInterval := [⟨2, 282, 2, 5081859, 6559684, 0, 0, 0⟩, ⟨0, 276, 2, 6559685, 6560000, 0, 0, 0⟩]
private def mask_g12_5_39 (i : Nat) : Bool := (i == 0) || (((i == 2)))
private def pSt_g12_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (450683, 69514316, 25657885, 12665574664)
  | 2 => (380094, 57052138, 19933108, 10172077916)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_39 : checkProfileCanon true 39 12 5 ivs_g12_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_39) (mask := mask_g12_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_0.symm | inr hi => subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_39_0.symm | inr hi => subst hi; exact hst_g12_5_39_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_40_0 : statsWU 265 88 42 = (448662, 68976730, 25539764, 12522576788) := groupStats_265_88_42
private def ivs_g12_5_40 : List AQInterval := [⟨0, 277, 2, 5212930, 6560000, 0, 0, 0⟩]
private def mask_g12_5_40 (i : Nat) : Bool := (i == 0)
private def pSt_g12_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (448662, 68976730, 25539764, 12522576788)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_40 : checkProfileCanon true 40 12 5 ivs_g12_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_40) (mask := mask_g12_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_0.symm)
    (by intro i hi; unfold mask_g12_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_40_0.symm)
    (by decide +kernel)

private theorem hst_g12_5_41_0 : statsWU 264 88 42 = (446641, 68441165, 25421643, 12380652063) := groupStats_264_88_42
private def ivs_g12_5_41 : List AQInterval := [⟨0, 278, 2, 5344001, 6560000, 0, 0, 0⟩]
private def mask_g12_5_41 (i : Nat) : Bool := (i == 0)
private def pSt_g12_5_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (446641, 68441165, 25421643, 12380652063)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_41 : checkProfileCanon true 41 12 5 ivs_g12_5_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_41) (mask := mask_g12_5_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_0.symm)
    (by intro i hi; unfold mask_g12_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_41_0.symm)
    (by decide +kernel)

private theorem hst_g12_5_42_0 : statsWU 263 88 42 = (444620, 67907621, 25303522, 12239796447) := groupStats_263_88_42
private def ivs_g12_5_42 : List AQInterval := [⟨0, 279, 2, 5475072, 6560000, 0, 0, 0⟩]
private def mask_g12_5_42 (i : Nat) : Bool := (i == 0)
private def pSt_g12_5_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (444620, 67907621, 25303522, 12239796447)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_42 : checkProfileCanon true 42 12 5 ivs_g12_5_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_42) (mask := mask_g12_5_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_0.symm)
    (by intro i hi; unfold mask_g12_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_42_0.symm)
    (by decide +kernel)

private theorem hst_g12_5_43_0 : statsWU 262 88 42 = (442599, 67376098, 25185401, 12100005898) := groupStats_262_88_42
private def ivs_g12_5_43 : List AQInterval := [⟨0, 280, 2, 5606143, 6560000, 0, 0, 0⟩]
private def mask_g12_5_43 (i : Nat) : Bool := (i == 0)
private def pSt_g12_5_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (442599, 67376098, 25185401, 12100005898)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_43 : checkProfileCanon true 43 12 5 ivs_g12_5_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_43) (mask := mask_g12_5_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_0.symm)
    (by intro i hi; unfold mask_g12_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_43_0.symm)
    (by decide +kernel)

private theorem hst_g12_5_44_0 : statsWU 261 88 42 = (440578, 66846596, 25067280, 11961276374) := groupStats_261_88_42
private def ivs_g12_5_44 : List AQInterval := [⟨0, 283, 2, 5737214, 6560000, 0, 0, 0⟩]
private def mask_g12_5_44 (i : Nat) : Bool := (i == 0)
private def pSt_g12_5_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (440578, 66846596, 25067280, 11961276374)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_44 : checkProfileCanon true 44 12 5 ivs_g12_5_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_44) (mask := mask_g12_5_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_0.symm)
    (by intro i hi; unfold mask_g12_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_44_0.symm)
    (by decide +kernel)

private theorem hst_g12_5_45_0 : statsWU 260 88 42 = (438557, 66319115, 24949159, 11823603833) := groupStats_260_88_42
private def ivs_g12_5_45 : List AQInterval := [⟨0, 288, 2, 5868285, 6557284, 0, 0, 0⟩, ⟨0, 289, 2, 6557285, 6560000, 0, 0, 0⟩]
private def mask_g12_5_45 (i : Nat) : Bool := (i == 0)
private def pSt_g12_5_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (438557, 66319115, 24949159, 11823603833)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_45 : checkProfileCanon true 45 12 5 ivs_g12_5_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_45) (mask := mask_g12_5_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_0.symm)
    (by intro i hi; unfold mask_g12_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_45_0.symm)
    (by decide +kernel)

private theorem hst_g12_5_46_0 : statsWU 259 88 42 = (436536, 65793655, 24831038, 11686984233) := groupStats_259_88_42
private theorem hst_g12_5_46_1 : statsWU 164 59 26 = (124389, 11962611, 4698585, 1350480969) := groupStats_164_59_26
private def ivs_g12_5_46 : List AQInterval := [⟨0, 293, 2, 5999356, 6413030, 0, 0, 0⟩, ⟨1, 179, 1, 6413031, 6560000, 8620657659, 8563078764, 0⟩]
private def mask_g12_5_46 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g12_5_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (436536, 65793655, 24831038, 11686984233)
  | 1 => (124389, 11962611, 4698585, 1350480969)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_46 : checkProfileCanon true 46 12 5 ivs_g12_5_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_46) (mask := mask_g12_5_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_0.symm | inr hi => subst hi; exact hpT_g12_5_1.symm)
    (by intro i hi; unfold mask_g12_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_46_0.symm | inr hi => subst hi; exact hst_g12_5_46_1.symm)
    (by decide +kernel)

theorem groupHi_12_5_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 12 5 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g12_5_7, hpr_g12_5_7⟩
  | 8 => exact ⟨ivs_g12_5_8, hpr_g12_5_8⟩
  | 9 => exact ⟨ivs_g12_5_9, hpr_g12_5_9⟩
  | 10 => exact ⟨ivs_g12_5_10, hpr_g12_5_10⟩
  | 11 => exact ⟨ivs_g12_5_11, hpr_g12_5_11⟩
  | 12 => exact ⟨ivs_g12_5_12, hpr_g12_5_12⟩
  | 13 => exact ⟨ivs_g12_5_13, hpr_g12_5_13⟩
  | 14 => exact ⟨ivs_g12_5_14, hpr_g12_5_14⟩
  | 15 => exact ⟨ivs_g12_5_15, hpr_g12_5_15⟩
  | 16 => exact ⟨ivs_g12_5_16, hpr_g12_5_16⟩
  | 17 => exact ⟨ivs_g12_5_17, hpr_g12_5_17⟩
  | 18 => exact ⟨ivs_g12_5_18, hpr_g12_5_18⟩
  | 19 => exact ⟨ivs_g12_5_19, hpr_g12_5_19⟩
  | 20 => exact ⟨ivs_g12_5_20, hpr_g12_5_20⟩
  | 21 => exact ⟨ivs_g12_5_21, hpr_g12_5_21⟩
  | 22 => exact ⟨ivs_g12_5_22, hpr_g12_5_22⟩
  | 23 => exact ⟨ivs_g12_5_23, hpr_g12_5_23⟩
  | 24 => exact ⟨ivs_g12_5_24, hpr_g12_5_24⟩
  | 25 => exact ⟨ivs_g12_5_25, hpr_g12_5_25⟩
  | 26 => exact ⟨ivs_g12_5_26, hpr_g12_5_26⟩
  | 27 => exact ⟨ivs_g12_5_27, hpr_g12_5_27⟩
  | 28 => exact ⟨ivs_g12_5_28, hpr_g12_5_28⟩
  | 29 => exact ⟨ivs_g12_5_29, hpr_g12_5_29⟩
  | 30 => exact ⟨ivs_g12_5_30, hpr_g12_5_30⟩
  | 31 => exact ⟨ivs_g12_5_31, hpr_g12_5_31⟩
  | 32 => exact ⟨ivs_g12_5_32, hpr_g12_5_32⟩
  | 33 => exact ⟨ivs_g12_5_33, hpr_g12_5_33⟩
  | 34 => exact ⟨ivs_g12_5_34, hpr_g12_5_34⟩
  | 35 => exact ⟨ivs_g12_5_35, hpr_g12_5_35⟩
  | 36 => exact ⟨ivs_g12_5_36, hpr_g12_5_36⟩
  | 37 => exact ⟨ivs_g12_5_37, hpr_g12_5_37⟩
  | 38 => exact ⟨ivs_g12_5_38, hpr_g12_5_38⟩
  | 39 => exact ⟨ivs_g12_5_39, hpr_g12_5_39⟩
  | 40 => exact ⟨ivs_g12_5_40, hpr_g12_5_40⟩
  | 41 => exact ⟨ivs_g12_5_41, hpr_g12_5_41⟩
  | 42 => exact ⟨ivs_g12_5_42, hpr_g12_5_42⟩
  | 43 => exact ⟨ivs_g12_5_43, hpr_g12_5_43⟩
  | 44 => exact ⟨ivs_g12_5_44, hpr_g12_5_44⟩
  | 45 => exact ⟨ivs_g12_5_45, hpr_g12_5_45⟩
  | 46 => exact ⟨ivs_g12_5_46, hpr_g12_5_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
