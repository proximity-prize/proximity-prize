import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup38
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

private abbrev pB_g8_3_0 := baseRank_92_44
private abbrev pT_g8_3_0 := tailRank_92_44
private theorem hpT_g8_3_0 : buildWUTables 92 44 = (pB_g8_3_0, pT_g8_3_0) := rank_eq_92_44
private abbrev pB_g8_3_2 := baseRank_85_40
private abbrev pT_g8_3_2 := tailRank_85_40
private theorem hpT_g8_3_2 : buildWUTables 85 40 = (pB_g8_3_2, pT_g8_3_2) := rank_eq_85_40
private abbrev pB_g8_3_7 := baseRank_75_35
private abbrev pT_g8_3_7 := tailRank_75_35
private theorem hpT_g8_3_7 : buildWUTables 75 35 = (pB_g8_3_7, pT_g8_3_7) := rank_eq_75_35
private abbrev pB_g8_3_8 := baseRank_72_33
private abbrev pT_g8_3_8 := tailRank_72_33
private theorem hpT_g8_3_8 : buildWUTables 72 33 = (pB_g8_3_8, pT_g8_3_8) := rank_eq_72_33
private abbrev pB_g8_3_11 := baseRank_80_40
private abbrev pT_g8_3_11 := tailRank_80_40
private theorem hpT_g8_3_11 : buildWUTables 80 40 = (pB_g8_3_11, pT_g8_3_11) := rank_eq_80_40
private abbrev pB_g8_3_16 := baseRank_76_35
private abbrev pT_g8_3_16 := tailRank_76_35
private theorem hpT_g8_3_16 : buildWUTables 76 35 = (pB_g8_3_16, pT_g8_3_16) := rank_eq_76_35
private abbrev pB_g8_3_21 := baseRank_83_39
private abbrev pT_g8_3_21 := tailRank_83_39
private theorem hpT_g8_3_21 : buildWUTables 83 39 = (pB_g8_3_21, pT_g8_3_21) := rank_eq_83_39
private def pTbl_g8_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g8_3_0, pT_g8_3_0)
  | 2 => (pB_g8_3_2, pT_g8_3_2)
  | 7 => (pB_g8_3_7, pT_g8_3_7)
  | 8 => (pB_g8_3_8, pT_g8_3_8)
  | 11 => (pB_g8_3_11, pT_g8_3_11)
  | 16 => (pB_g8_3_16, pT_g8_3_16)
  | 21 => (pB_g8_3_21, pT_g8_3_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_3_5_2 : statsWU 295 85 40 = (478101, 80381320, 26374685, 16149902870) := groupStats_295_85_40
private def ivs_g8_3_5 : List AQInterval := [⟨2, 253, 5, 638737, 1841090, 6295588249, 5496141806, 0⟩, ⟨2, 253, 5, 1841091, 1853291, 0, 0, 0⟩, ⟨2, 231, 2, 1853292, 4385333, 445141681920, 444801378681, 0⟩, ⟨2, 232, 2, 4385334, 6451775, 0, 0, 0⟩, ⟨2, 233, 2, 6451776, 6560000, 0, 0, 0⟩]
private def mask_g8_3_5 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (478101, 80381320, 26374685, 16149902870)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_5 : checkProfileCanon true 5 8 3 ivs_g8_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_5) (mask := mask_g8_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_5_2.symm)
    (by decide +kernel)

private theorem hst_g8_3_6_2 : statsWU 294 85 40 = (476215, 79824950, 26268290, 15985773720) := groupStats_294_85_40
private def ivs_g8_3_6 : List AQInterval := [⟨2, 258, 5, 769808, 1885725, 0, 0, 0⟩, ⟨2, 243, 3, 1885726, 3279255, 209246926246, 208794686078, 0⟩, ⟨2, 236, 2, 3279256, 6560000, 0, 0, 0⟩]
private def mask_g8_3_6 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (476215, 79824950, 26268290, 15985773720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_6 : checkProfileCanon true 6 8 3 ivs_g8_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_6) (mask := mask_g8_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_6_2.symm)
    (by decide +kernel)

private theorem hst_g8_3_7_2 : statsWU 293 85 40 = (474329, 79270466, 26161895, 15822755424) := groupStats_293_85_40
private def ivs_g8_3_7 : List AQInterval := [⟨2, 253, 5, 900879, 1669135, 0, 0, 0⟩, ⟨2, 259, 4, 1669136, 2909982, 53371265444, 52755425149, 0⟩, ⟨2, 260, 4, 2909983, 3032855, 0, 0, 0⟩, ⟨2, 236, 2, 3032856, 6560000, 0, 0, 0⟩]
private def mask_g8_3_7 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (474329, 79270466, 26161895, 15822755424)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_7 : checkProfileCanon true 7 8 3 ivs_g8_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_7) (mask := mask_g8_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_7_2.symm)
    (by decide +kernel)

private theorem hst_g8_3_8_2 : statsWU 292 85 40 = (472443, 78717868, 26055500, 15660844210) := groupStats_292_85_40
private def ivs_g8_3_8 : List AQInterval := [⟨2, 254, 5, 1031950, 1396701, 0, 0, 0⟩, ⟨2, 250, 4, 1396702, 2306480, 149022438856, 148384176398, 0⟩, ⟨2, 250, 4, 2306481, 2561436, 0, 0, 0⟩, ⟨2, 214, 1, 2561437, 6560000, 623814055546, 623599915334, 0⟩]
private def mask_g8_3_8 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (472443, 78717868, 26055500, 15660844210)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_8 : checkProfileCanon true 8 8 3 ivs_g8_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_8) (mask := mask_g8_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_8_2.symm)
    (by decide +kernel)

private theorem hst_g8_3_9_0 : statsWU 296 92 44 = (553455, 94234350, 33011850, 19052229000) := groupStats_296_92_44
private def ivs_g8_3_9 : List AQInterval := [⟨0, 267, 5, 1163021, 2105803, 0, 0, 0⟩, ⟨0, 271, 4, 2105804, 3386423, 0, 0, 0⟩, ⟨0, 273, 4, 3386424, 3467492, 0, 0, 0⟩, ⟨0, 241, 2, 3467493, 6560000, 0, 0, 0⟩]
private def mask_g8_3_9 (i : Nat) : Bool := (i == 0)
private def pSt_g8_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (553455, 94234350, 33011850, 19052229000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_9 : checkProfileCanon true 9 8 3 ivs_g8_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_9) (mask := mask_g8_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_0.symm)
    (by intro i hi; unfold mask_g8_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_9_0.symm)
    (by decide +kernel)

private theorem hst_g8_3_10_11 : statsWU 274 80 40 = (395035, 61785155, 20533620, 11536576925) := groupStats_274_80_40
private def ivs_g8_3_10 : List AQInterval := [⟨11, 246, 4, 1294092, 2548358, 30116637018, 29569554741, 0⟩, ⟨11, 247, 4, 2548359, 2738593, 0, 0, 0⟩, ⟨11, 232, 2, 2738594, 5341305, 183387370545, 183101074392, 0⟩, ⟨11, 229, 2, 5341306, 6431643, 0, 0, 0⟩, ⟨11, 231, 2, 6431644, 6560000, 0, 0, 0⟩]
private def mask_g8_3_10 (i : Nat) : Bool := (i == 11)
private def pSt_g8_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (395035, 61785155, 20533620, 11536576925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_10 : checkProfileCanon true 10 8 3 ivs_g8_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_10) (mask := mask_g8_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_10_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_11_11 : statsWU 273 80 40 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_40
private def ivs_g8_3_11 : List AQInterval := [⟨11, 249, 4, 1425163, 2690124, 12488644921, 11948199293, 0⟩, ⟨11, 250, 4, 2690125, 2790363, 0, 0, 0⟩, ⟨11, 234, 2, 2790364, 5510710, 173301370545, 173017076463, 0⟩, ⟨11, 231, 2, 5510711, 6515348, 0, 0, 0⟩, ⟨11, 232, 2, 6515349, 6560000, 0, 0, 0⟩]
private def mask_g8_3_11 (i : Nat) : Bool := (i == 11)
private def pSt_g8_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_11 : checkProfileCanon true 11 8 3 ivs_g8_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_11) (mask := mask_g8_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_11_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_12_2 : statsWU 288 85 40 = (464899, 76526336, 25629920, 15024194734) := groupStats_288_85_40
private def ivs_g8_3_12 : List AQInterval := [⟨2, 260, 4, 1556234, 2432975, 128164786238, 127508222080, 0⟩, ⟨2, 261, 4, 2432976, 2891817, 0, 0, 0⟩, ⟨2, 262, 3, 2891818, 4535227, 0, 0, 0⟩, ⟨2, 302, 3, 4535228, 6560000, 0, 0, 0⟩]
private def mask_g8_3_12 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (464899, 76526336, 25629920, 15024194734)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_12 : checkProfileCanon true 12 8 3 ivs_g8_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_12) (mask := mask_g8_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_12_2.symm)
    (by decide +kernel)

private theorem hst_g8_3_13_2 : statsWU 287 85 40 = (463013, 75983168, 25523525, 14867762350) := groupStats_287_85_40
private def ivs_g8_3_13 : List AQInterval := [⟨2, 265, 4, 1687305, 2646810, 99652777556, 98996303914, 0⟩, ⟨2, 266, 4, 2646811, 3048056, 0, 0, 0⟩, ⟨2, 239, 2, 3048057, 4873518, 321532099872, 321214258893, 0⟩, ⟨2, 239, 2, 4873519, 6045249, 0, 0, 0⟩, ⟨2, 304, 3, 6045250, 6560000, 0, 0, 0⟩]
private def mask_g8_3_13 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (463013, 75983168, 25523525, 14867762350)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_13 : checkProfileCanon true 13 8 3 ivs_g8_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_13) (mask := mask_g8_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_13_2.symm)
    (by decide +kernel)

private theorem hst_g8_3_14_2 : statsWU 286 85 40 = (461127, 75441886, 25417130, 14712414416) := groupStats_286_85_40
private def ivs_g8_3_14 : List AQInterval := [⟨2, 269, 4, 1818376, 3015503, 33076812442, 32442448127, 0⟩, ⟨2, 270, 4, 3015504, 3147183, 0, 0, 0⟩, ⟨2, 242, 2, 3147184, 5147848, 307170495384, 306852654405, 0⟩, ⟨2, 242, 2, 5147849, 6263725, 0, 0, 0⟩, ⟨2, 245, 2, 6263726, 6560000, 0, 0, 0⟩]
private def mask_g8_3_14 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (461127, 75441886, 25417130, 14712414416)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_14 : checkProfileCanon true 14 8 3 ivs_g8_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_14) (mask := mask_g8_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_14_2.symm)
    (by decide +kernel)

private theorem hst_g8_3_15_2 : statsWU 285 85 40 = (459241, 74902490, 25310735, 14558147160) := groupStats_285_85_40
private def ivs_g8_3_15 : List AQInterval := [⟨2, 272, 4, 1949447, 3155320, 1185621225, 558700263, 0⟩, ⟨2, 273, 4, 3155321, 3188684, 0, 0, 0⟩, ⟨2, 244, 2, 3188685, 5228489, 314658486408, 314336152977, 0⟩, ⟨2, 244, 2, 5228490, 6360506, 0, 0, 0⟩, ⟨2, 246, 2, 6360507, 6560000, 0, 0, 0⟩]
private def mask_g8_3_15 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (459241, 74902490, 25310735, 14558147160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_15 : checkProfileCanon true 15 8 3 ivs_g8_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_15) (mask := mask_g8_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_15_2.symm)
    (by decide +kernel)

private theorem hst_g8_3_16_2 : statsWU 284 85 40 = (457355, 74364980, 25204340, 14404956810) := groupStats_284_85_40
private def ivs_g8_3_16 : List AQInterval := [⟨2, 277, 4, 2080518, 3203781, 0, 0, 0⟩, ⟨2, 274, 3, 3203782, 4935794, 66773259091, 66312034019, 0⟩, ⟨2, 274, 3, 4935795, 5083840, 0, 0, 0⟩, ⟨2, 308, 3, 5083841, 6558616, 0, 0, 0⟩, ⟨2, 309, 3, 6558617, 6560000, 0, 0, 0⟩]
private def mask_g8_3_16 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (457355, 74364980, 25204340, 14404956810)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_16 : checkProfileCanon true 16 8 3 ivs_g8_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_16) (mask := mask_g8_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_16_2.symm)
    (by decide +kernel)

private theorem hst_g8_3_17_2 : statsWU 283 85 40 = (455469, 73829356, 25097945, 14252839594) := groupStats_283_85_40
private def ivs_g8_3_17 : List AQInterval := [⟨2, 272, 4, 2211589, 2802025, 411221225, 0, 0⟩, ⟨2, 260, 3, 2802026, 4066262, 93742912783, 93299657519, 0⟩, ⟨2, 263, 3, 4066263, 4419132, 0, 0, 0⟩, ⟨2, 248, 2, 4419133, 6560000, 0, 0, 0⟩]
private def mask_g8_3_17 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (455469, 73829356, 25097945, 14252839594)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_17 : checkProfileCanon true 17 8 3 ivs_g8_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_17) (mask := mask_g8_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_17_2.symm)
    (by decide +kernel)

private theorem hst_g8_3_18_0 : statsWU 287 92 44 = (533610, 88439610, 31799010, 17360032620) := groupStats_287_92_44
private def ivs_g8_3_18 : List AQInterval := [⟨0, 281, 4, 2342660, 3409923, 0, 0, 0⟩, ⟨0, 283, 4, 3409924, 3483980, 0, 0, 0⟩, ⟨0, 280, 3, 3483981, 5286223, 0, 0, 0⟩, ⟨0, 282, 3, 5286224, 5395378, 0, 0, 0⟩, ⟨0, 307, 3, 5395379, 6560000, 0, 0, 0⟩]
private def mask_g8_3_18 (i : Nat) : Bool := (i == 0)
private def pSt_g8_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (533610, 88439610, 31799010, 17360032620)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_18 : checkProfileCanon true 18 8 3 ivs_g8_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_18) (mask := mask_g8_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_0.symm)
    (by intro i hi; unfold mask_g8_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_18_0.symm)
    (by decide +kernel)

private theorem hst_g8_3_19_0 : statsWU 286 92 44 = (531405, 87806775, 31664250, 17178408975) := groupStats_286_92_44
private def ivs_g8_3_19 : List AQInterval := [⟨0, 288, 4, 2473731, 3541548, 0, 0, 0⟩, ⟨0, 289, 4, 3541549, 3561418, 0, 0, 0⟩, ⟨0, 282, 3, 3561419, 5364479, 0, 0, 0⟩, ⟨0, 284, 3, 5364480, 5471964, 0, 0, 0⟩, ⟨0, 308, 3, 5471965, 6560000, 0, 0, 0⟩]
private def mask_g8_3_19 (i : Nat) : Bool := (i == 0)
private def pSt_g8_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (531405, 87806775, 31664250, 17178408975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_19 : checkProfileCanon true 19 8 3 ivs_g8_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_19) (mask := mask_g8_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_0.symm)
    (by intro i hi; unfold mask_g8_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_19_0.symm)
    (by decide +kernel)

private theorem hst_g8_3_20_0 : statsWU 285 92 44 = (529200, 87176145, 31529490, 16998048795) := groupStats_285_92_44
private theorem hst_g8_3_20_11 : statsWU 264 80 40 = (378225, 57254860, 19639820, 10315523740) := groupStats_264_80_40
private def ivs_g8_3_20 : List AQInterval := [⟨0, 284, 4, 2604802, 3014385, 0, 0, 0⟩, ⟨11, 257, 3, 3014386, 4467071, 11147040680, 10763977762, 0⟩, ⟨0, 257, 2, 4467072, 6560000, 0, 0, 0⟩]
private def mask_g8_3_20 (i : Nat) : Bool := (i == 0) || (((i == 11)))
private def pSt_g8_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529200, 87176145, 31529490, 16998048795)
  | 11 => (378225, 57254860, 19639820, 10315523740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_20 : checkProfileCanon true 20 8 3 ivs_g8_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_20) (mask := mask_g8_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_20_0.symm | inr hi => subst hi; exact hst_g8_3_20_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_21_0 : statsWU 284 92 44 = (526995, 86547720, 31394730, 16818947670) := groupStats_284_92_44
private theorem hst_g8_3_21_11 : statsWU 263 80 40 = (376544, 56811076, 19550440, 10198364764) := groupStats_263_80_40
private theorem hst_g8_3_21_16 : statsWU 246 76 35 = (316008, 44680482, 15529206, 7507805382) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 76 35 = (57456, 3053610, 2508240, 175873950)) (by decide +kernel : tailPlate 76 35 = (1512, 76146)) (by decide +kernel)
private def ivs_g8_3_21 : List AQInterval := [⟨0, 288, 4, 2735873, 2879733, 0, 0, 0⟩, ⟨16, 245, 3, 2879734, 4741246, 29253553609, 28913907008, 0⟩, ⟨11, 244, 2, 4741247, 6560000, 0, 0, 0⟩]
private def mask_g8_3_21 (i : Nat) : Bool := (i == 0) || ((i == 11) || (((i == 16))))
private def pSt_g8_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (526995, 86547720, 31394730, 16818947670)
  | 11 => (376544, 56811076, 19550440, 10198364764)
  | 16 => (316008, 44680482, 15529206, 7507805382)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_21 : checkProfileCanon true 21 8 3 ivs_g8_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_21) (mask := mask_g8_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_3_11.symm | inr hi => subst hi; exact hpT_g8_3_16.symm)
    (by intro i hi; unfold mask_g8_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_3_21_11.symm | inr hi => subst hi; exact hst_g8_3_21_16.symm)
    (by decide +kernel)

private theorem hst_g8_3_22_16 : statsWU 245 76 35 = (314496, 44308530, 15453060, 7416305190) := groupStats_245_76_35
private def ivs_g8_3_22 : List AQInterval := [⟨16, 247, 3, 2866944, 4680539, 32559142836, 32214809253, 0⟩, ⟨16, 247, 3, 4680540, 4927082, 0, 0, 0⟩, ⟨16, 225, 2, 4927083, 6560000, 16636328919, 16447245759, 0⟩]
private def mask_g8_3_22 (i : Nat) : Bool := (i == 16)
private def pSt_g8_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (314496, 44308530, 15453060, 7416305190)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_22 : checkProfileCanon true 22 8 3 ivs_g8_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_22) (mask := mask_g8_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_16.symm)
    (by intro i hi; unfold mask_g8_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_22_16.symm)
    (by decide +kernel)

private theorem hst_g8_3_23_11 : statsWU 261 80 40 = (373182, 55928551, 19371680, 9966701111) := groupStats_261_80_40
private theorem hst_g8_3_23_16 : statsWU 244 76 35 = (312984, 43938090, 15376914, 7325547390) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 76 35 = (57456, 3053610, 2508240, 175873950)) (by decide +kernel : tailPlate 76 35 = (1512, 76146)) (by decide +kernel)
private def ivs_g8_3_23 : List AQInterval := [⟨16, 247, 3, 2998015, 4821585, 0, 0, 0⟩, ⟨11, 248, 2, 4821586, 6560000, 74549386728, 74291119569, 0⟩]
private def mask_g8_3_23 (i : Nat) : Bool := (i == 11) || (((i == 16)))
private def pSt_g8_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (373182, 55928551, 19371680, 9966701111)
  | 16 => (312984, 43938090, 15376914, 7325547390)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_23 : checkProfileCanon true 23 8 3 ivs_g8_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_23) (mask := mask_g8_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_11.symm | inr hi => subst hi; exact hpT_g8_3_16.symm)
    (by intro i hi; unfold mask_g8_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_23_11.symm | inr hi => subst hi; exact hst_g8_3_23_16.symm)
    (by decide +kernel)

private theorem hst_g8_3_24_11 : statsWU 260 80 40 = (371501, 55489810, 19282300, 9852189710) := groupStats_260_80_40
private def ivs_g8_3_24 : List AQInterval := [⟨11, 264, 3, 3129086, 4330429, 37494980720, 37082883604, 0⟩, ⟨11, 263, 3, 4330430, 4616968, 0, 0, 0⟩, ⟨11, 243, 2, 4616969, 6560000, 0, 0, 0⟩]
private def mask_g8_3_24 (i : Nat) : Bool := (i == 11)
private def pSt_g8_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371501, 55489810, 19282300, 9852189710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_24 : checkProfileCanon true 24 8 3 ivs_g8_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_24) (mask := mask_g8_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_24_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_25_11 : statsWU 259 80 40 = (369820, 55052750, 19192920, 9738554110) := groupStats_259_80_40
private def ivs_g8_3_25 : List AQInterval := [⟨11, 263, 3, 3260157, 4538879, 1639022573, 1250658514, 0⟩, ⟨11, 266, 3, 4538880, 4693590, 0, 0, 0⟩, ⟨11, 244, 2, 4693591, 6560000, 0, 0, 0⟩]
private def mask_g8_3_25 (i : Nat) : Bool := (i == 11)
private def pSt_g8_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (369820, 55052750, 19192920, 9738554110)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_25 : checkProfileCanon true 25 8 3 ivs_g8_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_25) (mask := mask_g8_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_25_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_26_11 : statsWU 258 80 40 = (368139, 54617371, 19103540, 9625790949) := groupStats_258_80_40
private def ivs_g8_3_26 : List AQInterval := [⟨11, 268, 3, 3391228, 4703211, 0, 0, 0⟩, ⟨11, 244, 2, 4703212, 6560000, 0, 0, 0⟩]
private def mask_g8_3_26 (i : Nat) : Bool := (i == 11)
private def pSt_g8_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (368139, 54617371, 19103540, 9625790949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_26 : checkProfileCanon true 26 8 3 ivs_g8_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_26) (mask := mask_g8_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_26_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_27_2 : statsWU 273 85 40 = (436609, 68576846, 24033995, 12789859964) := groupStats_273_85_40
private def ivs_g8_3_27 : List AQInterval := [⟨2, 280, 3, 3522299, 4624018, 81355619214, 80876753844, 0⟩, ⟨2, 280, 3, 4624019, 4958674, 0, 0, 0⟩, ⟨2, 256, 2, 4958675, 6560000, 0, 0, 0⟩]
private def mask_g8_3_27 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (436609, 68576846, 24033995, 12789859964)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_27 : checkProfileCanon true 27 8 3 ivs_g8_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_27) (mask := mask_g8_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_27_2.symm)
    (by decide +kernel)

private theorem hst_g8_3_28_2 : statsWU 272 85 40 = (434723, 68061968, 23927600, 12649298270) := groupStats_272_85_40
private def ivs_g8_3_28 : List AQInterval := [⟨2, 285, 3, 3653370, 4863091, 62171606039, 61689890209, 0⟩, ⟨2, 284, 3, 4863092, 5107648, 0, 0, 0⟩, ⟨2, 257, 2, 5107649, 6560000, 0, 0, 0⟩]
private def mask_g8_3_28 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (434723, 68061968, 23927600, 12649298270)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_28 : checkProfileCanon true 28 8 3 ivs_g8_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_28) (mask := mask_g8_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_28_2.symm)
    (by decide +kernel)

private theorem hst_g8_3_29_2 : statsWU 271 85 40 = (432837, 67548976, 23821205, 12509764446) := groupStats_271_85_40
private def ivs_g8_3_29 : List AQInterval := [⟨2, 285, 3, 3784441, 5093099, 0, 0, 0⟩, ⟨2, 287, 3, 5093100, 5186676, 0, 0, 0⟩, ⟨2, 257, 2, 5186677, 6560000, 0, 0, 0⟩]
private def mask_g8_3_29 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (432837, 67548976, 23821205, 12509764446)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_29 : checkProfileCanon true 29 8 3 ivs_g8_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_29) (mask := mask_g8_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_29_2.symm)
    (by decide +kernel)

private theorem hst_g8_3_30_2 : statsWU 270 85 40 = (430951, 67037870, 23714810, 12371254720) := groupStats_270_85_40
private def ivs_g8_3_30 : List AQInterval := [⟨2, 289, 3, 3915512, 5198754, 0, 0, 0⟩, ⟨2, 291, 3, 5198755, 5280558, 0, 0, 0⟩, ⟨2, 258, 2, 5280559, 6560000, 0, 0, 0⟩]
private def mask_g8_3_30 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (430951, 67037870, 23714810, 12371254720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_30 : checkProfileCanon true 30 8 3 ivs_g8_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_30) (mask := mask_g8_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_30_2.symm)
    (by decide +kernel)

private theorem hst_g8_3_31_2 : statsWU 269 85 40 = (429065, 66528650, 23608415, 12233765320) := groupStats_269_85_40
private def ivs_g8_3_31 : List AQInterval := [⟨2, 293, 3, 4046583, 5240982, 0, 0, 0⟩, ⟨2, 258, 2, 5240983, 6560000, 0, 0, 0⟩]
private def mask_g8_3_31 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429065, 66528650, 23608415, 12233765320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_31 : checkProfileCanon true 31 8 3 ivs_g8_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_31) (mask := mask_g8_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_31_2.symm)
    (by decide +kernel)

private theorem hst_g8_3_32_2 : statsWU 268 85 40 = (427179, 66021316, 23502020, 12097292474) := groupStats_268_85_40
private theorem hst_g8_3_32_11 : statsWU 252 80 40 = (358053, 52040398, 18567260, 8967344930) := groupStats_252_80_40
private def ivs_g8_3_32 : List AQInterval := [⟨2, 289, 3, 4177654, 4645880, 0, 0, 0⟩, ⟨11, 248, 2, 4645881, 6292762, 60483394824, 60231133878, 0⟩, ⟨2, 269, 2, 6292763, 6560000, 0, 0, 0⟩]
private def mask_g8_3_32 (i : Nat) : Bool := (i == 2) || (((i == 11)))
private def pSt_g8_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (427179, 66021316, 23502020, 12097292474)
  | 11 => (358053, 52040398, 18567260, 8967344930)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_32 : checkProfileCanon true 32 8 3 ivs_g8_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_32) (mask := mask_g8_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_2.symm | inr hi => subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_32_2.symm | inr hi => subst hi; exact hst_g8_3_32_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_33_0 : statsWU 272 92 44 = (500535, 79178610, 29777610, 14766335220) := groupStats_272_92_44
private def ivs_g8_3_33 : List AQInterval := [⟨0, 304, 3, 4308725, 5817173, 0, 0, 0⟩, ⟨0, 266, 2, 5817174, 6560000, 90460014624, 90136997559, 0⟩]
private def mask_g8_3_33 (i : Nat) : Bool := (i == 0)
private def pSt_g8_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500535, 79178610, 29777610, 14766335220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_33 : checkProfileCanon true 33 8 3 ivs_g8_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_33) (mask := mask_g8_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_0.symm)
    (by intro i hi; unfold mask_g8_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_33_0.symm)
    (by decide +kernel)

private theorem hst_g8_3_34_0 : statsWU 271 92 44 = (498330, 78578850, 29642850, 14603200500) := groupStats_271_92_44
private def ivs_g8_3_34 : List AQInterval := [⟨0, 308, 3, 4439796, 5828503, 0, 0, 0⟩, ⟨0, 266, 2, 5828504, 6560000, 90460014624, 90136997559, 0⟩]
private def mask_g8_3_34 (i : Nat) : Bool := (i == 0)
private def pSt_g8_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498330, 78578850, 29642850, 14603200500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_34 : checkProfileCanon true 34 8 3 ivs_g8_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_34) (mask := mask_g8_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_0.symm)
    (by intro i hi; unfold mask_g8_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_34_0.symm)
    (by decide +kernel)

private theorem hst_g8_3_35_0 : statsWU 270 92 44 = (496125, 77981295, 29508090, 14441263095) := groupStats_270_92_44
private def ivs_g8_3_35 : List AQInterval := [⟨0, 303, 3, 4570867, 5504976, 0, 0, 0⟩, ⟨0, 263, 2, 5504977, 6560000, 0, 0, 0⟩]
private def mask_g8_3_35 (i : Nat) : Bool := (i == 0)
private def pSt_g8_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496125, 77981295, 29508090, 14441263095)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_35 : checkProfileCanon true 35 8 3 ivs_g8_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_35) (mask := mask_g8_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_0.symm)
    (by intro i hi; unfold mask_g8_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_35_0.symm)
    (by decide +kernel)

private theorem hst_g8_3_36_0 : statsWU 269 92 44 = (493920, 77385945, 29373330, 14280518595) := groupStats_269_92_44
private theorem hst_g8_3_36_8 : statsWU 181 72 33 = (198560, 21387700, 9156710, 2679109900) := groupStats_181_72_33
private def ivs_g8_3_36 : List AQInterval := [⟨0, 303, 3, 4701938, 5040396, 0, 0, 0⟩, ⟨8, 206, 2, 5040397, 6560000, 0, 0, 0⟩]
private def mask_g8_3_36 (i : Nat) : Bool := (i == 0) || (((i == 8)))
private def pSt_g8_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (493920, 77385945, 29373330, 14280518595)
  | 8 => (198560, 21387700, 9156710, 2679109900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_36 : checkProfileCanon true 36 8 3 ivs_g8_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_36) (mask := mask_g8_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_3_0.symm | inr hi => subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_3_36_0.symm | inr hi => subst hi; exact hst_g8_3_36_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_37_8 : statsWU 180 72 33 = (197200, 21141540, 9091855, 2634554940) := groupStats_180_72_33
private def ivs_g8_3_37 : List AQInterval := [⟨8, 210, 2, 4833009, 6560000, 0, 0, 0⟩]
private def mask_g8_3_37 (i : Nat) : Bool := (i == 8)
private def pSt_g8_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (197200, 21141540, 9091855, 2634554940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_37 : checkProfileCanon true 37 8 3 ivs_g8_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_37) (mask := mask_g8_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_8.symm)
    (by intro i hi; unfold mask_g8_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_37_8.symm)
    (by decide +kernel)

private theorem hst_g8_3_38_7 : statsWU 185 75 35 = (219186, 24201480, 10535460, 3102007110) := groupStats_185_75_35
private def ivs_g8_3_38 : List AQInterval := [⟨7, 210, 2, 4964080, 6560000, 0, 0, 0⟩]
private def mask_g8_3_38 (i : Nat) : Bool := (i == 7)
private def pSt_g8_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (219186, 24201480, 10535460, 3102007110)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_38 : checkProfileCanon true 38 8 3 ivs_g8_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_38) (mask := mask_g8_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_7.symm)
    (by intro i hi; unfold mask_g8_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_38_7.symm)
    (by decide +kernel)

private theorem hst_g8_3_39_21 : statsWU 235 83 39 = (350100, 48129600, 18739280, 7772870100) := groupStats_235_83_39
private def ivs_g8_3_39 : List AQInterval := [⟨21, 255, 2, 5095151, 6260134, 70709342595, 70434316875, 0⟩, ⟨21, 255, 2, 6260135, 6560000, 0, 0, 0⟩]
private def mask_g8_3_39 (i : Nat) : Bool := (i == 21)
private def pSt_g8_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (350100, 48129600, 18739280, 7772870100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_39 : checkProfileCanon true 39 8 3 ivs_g8_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_39) (mask := mask_g8_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_21.symm)
    (by intro i hi; unfold mask_g8_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_39_21.symm)
    (by decide +kernel)

private theorem hst_g8_3_40_21 : statsWU 234 83 39 = (348300, 47706600, 18640140, 7673465100) := groupStats_234_83_39
private def ivs_g8_3_40 : List AQInterval := [⟨21, 257, 2, 5226222, 6560000, 45309351035, 45042717895, 0⟩]
private def mask_g8_3_40 (i : Nat) : Bool := (i == 21)
private def pSt_g8_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (348300, 47706600, 18640140, 7673465100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_40 : checkProfileCanon true 40 8 3 ivs_g8_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_40) (mask := mask_g8_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_21.symm)
    (by intro i hi; unfold mask_g8_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_40_21.symm)
    (by decide +kernel)

private theorem hst_g8_3_41_21 : statsWU 233 83 39 = (346500, 47285400, 18541000, 7574904300) := groupStats_233_83_39
private def ivs_g8_3_41 : List AQInterval := [⟨21, 256, 2, 5357293, 6560000, 28203363766, 27945180374, 0⟩]
private def mask_g8_3_41 (i : Nat) : Bool := (i == 21)
private def pSt_g8_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (346500, 47285400, 18541000, 7574904300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_41 : checkProfileCanon true 41 8 3 ivs_g8_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_41) (mask := mask_g8_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_21.symm)
    (by intro i hi; unfold mask_g8_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_41_21.symm)
    (by decide +kernel)

private theorem hst_g8_3_42_11 : statsWU 242 80 40 = (341243, 47879923, 17673460, 7937488685) := groupStats_242_80_40
private def ivs_g8_3_42 : List AQInterval := [⟨11, 261, 2, 5488364, 6560000, 43949366505, 43689144915, 0⟩]
private def mask_g8_3_42 (i : Nat) : Bool := (i == 11)
private def pSt_g8_3_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (341243, 47879923, 17673460, 7937488685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_42 : checkProfileCanon true 42 8 3 ivs_g8_3_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_42) (mask := mask_g8_3_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_42_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_43_11 : statsWU 241 80 40 = (339562, 47473121, 17584080, 7839042601) := groupStats_241_80_40
private def ivs_g8_3_43 : List AQInterval := [⟨11, 259, 2, 5619435, 6560000, 26069382680, 25819131745, 0⟩]
private def mask_g8_3_43 (i : Nat) : Bool := (i == 11)
private def pSt_g8_3_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (339562, 47473121, 17584080, 7839042601)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_43 : checkProfileCanon true 43 8 3 ivs_g8_3_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_43) (mask := mask_g8_3_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_11.symm)
    (by intro i hi; unfold mask_g8_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_43_11.symm)
    (by decide +kernel)

private theorem hst_g8_3_44_0 : statsWU 261 92 44 = (476280, 72702525, 28295250, 13036977975) := groupStats_261_92_44
private def ivs_g8_3_44 : List AQInterval := [⟨0, 273, 2, 5750506, 6560000, 122274378345, 121933011543, 0⟩]
private def mask_g8_3_44 (i : Nat) : Bool := (i == 0)
private def pSt_g8_3_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (476280, 72702525, 28295250, 13036977975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_44 : checkProfileCanon true 44 8 3 ivs_g8_3_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_44) (mask := mask_g8_3_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_0.symm)
    (by intro i hi; unfold mask_g8_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_44_0.symm)
    (by decide +kernel)

private theorem hst_g8_3_45_2 : statsWU 255 85 40 = (402661, 59597600, 22118885, 10413935630) := groupStats_255_85_40
private def ivs_g8_3_45 : List AQInterval := [⟨2, 274, 2, 5881577, 6560000, 94005668460, 93703584411, 0⟩]
private def mask_g8_3_45 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (402661, 59597600, 22118885, 10413935630)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_45 : checkProfileCanon true 45 8 3 ivs_g8_3_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_45) (mask := mask_g8_3_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_45_2.symm)
    (by decide +kernel)

private theorem hst_g8_3_46_2 : statsWU 254 85 40 = (400775, 59116670, 22012490, 10291298480) := groupStats_254_85_40
private def ivs_g8_3_46 : List AQInterval := [⟨2, 273, 2, 6012648, 6560000, 64860081920, 64566957367, 0⟩]
private def mask_g8_3_46 (i : Nat) : Bool := (i == 2)
private def pSt_g8_3_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (400775, 59116670, 22012490, 10291298480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_3_46 : checkProfileCanon true 46 8 3 ivs_g8_3_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3) (ySt := yStLit) (pSt := pSt_g8_3_46) (mask := mask_g8_3_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_3_2.symm)
    (by intro i hi; unfold mask_g8_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_3_46_2.symm)
    (by decide +kernel)

theorem groupHi_8_3_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 8 3 ivs = true := by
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
  | 29 => exact ⟨ivs_g8_3_29, hpr_g8_3_29⟩
  | 30 => exact ⟨ivs_g8_3_30, hpr_g8_3_30⟩
  | 31 => exact ⟨ivs_g8_3_31, hpr_g8_3_31⟩
  | 32 => exact ⟨ivs_g8_3_32, hpr_g8_3_32⟩
  | 33 => exact ⟨ivs_g8_3_33, hpr_g8_3_33⟩
  | 34 => exact ⟨ivs_g8_3_34, hpr_g8_3_34⟩
  | 35 => exact ⟨ivs_g8_3_35, hpr_g8_3_35⟩
  | 36 => exact ⟨ivs_g8_3_36, hpr_g8_3_36⟩
  | 37 => exact ⟨ivs_g8_3_37, hpr_g8_3_37⟩
  | 38 => exact ⟨ivs_g8_3_38, hpr_g8_3_38⟩
  | 39 => exact ⟨ivs_g8_3_39, hpr_g8_3_39⟩
  | 40 => exact ⟨ivs_g8_3_40, hpr_g8_3_40⟩
  | 41 => exact ⟨ivs_g8_3_41, hpr_g8_3_41⟩
  | 42 => exact ⟨ivs_g8_3_42, hpr_g8_3_42⟩
  | 43 => exact ⟨ivs_g8_3_43, hpr_g8_3_43⟩
  | 44 => exact ⟨ivs_g8_3_44, hpr_g8_3_44⟩
  | 45 => exact ⟨ivs_g8_3_45, hpr_g8_3_45⟩
  | 46 => exact ⟨ivs_g8_3_46, hpr_g8_3_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
