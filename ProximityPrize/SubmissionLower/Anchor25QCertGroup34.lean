import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Hi_10_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB185, yT185)
  | 3 => (yB223, yT223)
  | 4 => (yB256, yT256)
  | 6 => (yB145, yT145)
  | 8 => (yB280, yT280)
  | 10 => (yB203, yT203)
  | 15 => (yB184, yT184)
  | 16 => (yB196, yT196)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_10_2_8_0 : statsWU 222 65 31 = (213360, 27045200, 8992192, 4093356960) := by decide +kernel
private theorem hst_Hi_10_2_8_3 : statsWU 208 59 31 = (166935, 19751495, 6394215, 2798076275) := by decide +kernel
private theorem hst_Hi_10_2_8_4 : statsWU 202 53 27 = (133434, 15197238, 4597236, 2085633648) := by decide +kernel
private def ivs_Hi_10_2_8 : List AQInterval := [⟨0,191,3,1025458,1443362,17513398465,17269953698,0⟩,⟨0,193,3,1443363,1664621,0,0,0⟩,⟨0,197,3,1664622,1823107,0,0,0⟩,⟨4,174,2,1823108,2238221,12100243845,11995347711,0⟩,⟨4,179,2,2238222,2666742,5579741766,5475746028,0⟩,⟨3,188,2,2666743,3064735,12022185770,11894254505,0⟩,⟨0,203,2,3064736,3642055,23176117291,23018047771,0⟩,⟨0,170,0,3642056,4770000,0,0,0⟩]
private def mask_Hi_10_2_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213360, 27045200, 8992192, 4093356960)
  | 3 => (166935, 19751495, 6394215, 2798076275)
  | 4 => (133434, 15197238, 4597236, 2085633648)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_8 : checkProfileFor 0 true 8 10 2 ivs_Hi_10_2_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_8) (mask := mask_Hi_10_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => subst hi; exact hyWU_256.symm)
    (by intro i hi; unfold mask_Hi_10_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_2_8_3.symm | inr hi => subst hi; exact hst_Hi_10_2_8_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_9_0 : statsWU 221 65 31 = (212240, 26796560, 8943888, 4038158880) := by decide +kernel
private theorem hst_Hi_10_2_9_3 : statsWU 207 59 31 = (166005, 19558055, 6357790, 2757840755) := by decide +kernel
private theorem hst_Hi_10_2_9_4 : statsWU 201 53 27 = (132678, 15044526, 4570650, 2054785824) := by decide +kernel
private theorem hst_Hi_10_2_9_8 : statsWU 186 48 23 = (101712, 10647260, 3170876, 1345037668) := by decide +kernel
private def ivs_Hi_10_2_9 : List AQInterval := [⟨0,194,3,1156529,1613554,10793398465,10551732258,0⟩,⟨0,196,3,1613555,1781037,0,0,0⟩,⟨8,163,2,1781038,2139858,5480795862,5398302438,0⟩,⟨4,178,2,2139859,2541034,9274239693,9168443163,0⟩,⟨4,182,2,2541035,2914845,0,0,0⟩,⟨3,191,2,2914846,3365186,3157188230,3032579855,0⟩,⟨0,206,2,3365187,3876882,18902614442,18744544922,0⟩,⟨0,170,0,3876883,4770000,0,0,0⟩]
private def mask_Hi_10_2_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212240, 26796560, 8943888, 4038158880)
  | 3 => (166005, 19558055, 6357790, 2757840755)
  | 4 => (132678, 15044526, 4570650, 2054785824)
  | 8 => (101712, 10647260, 3170876, 1345037668)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_9 : checkProfileFor 0 true 9 10 2 ivs_Hi_10_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_9) (mask := mask_Hi_10_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_256.symm | inr hi => subst hi; exact hyWU_280.symm)
    (by intro i hi; unfold mask_Hi_10_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_2_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_2_9_4.symm | inr hi => subst hi; exact hst_Hi_10_2_9_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_10_0 : statsWU 220 65 31 = (211120, 26549040, 8895584, 3983456960) := by decide +kernel
private theorem hst_Hi_10_2_10_3 : statsWU 206 59 31 = (165075, 19365545, 6321365, 2717991185) := by decide +kernel
private theorem hst_Hi_10_2_10_4 : statsWU 200 53 27 = (131922, 14892570, 4544064, 2024242668) := by decide +kernel
private theorem hst_Hi_10_2_10_8 : statsWU 185 48 23 = (101088, 10531196, 3151024, 1323449764) := by decide +kernel
private def ivs_Hi_10_2_10 : List AQInterval := [⟨0,196,3,1287600,1745611,3786902641,3548748693,0⟩,⟨8,163,2,1745612,2133867,5480795862,5398302438,0⟩,⟨4,178,2,2133868,2534663,9274239693,9168443163,0⟩,⟨4,182,2,2534664,2908413,0,0,0⟩,⟨3,191,2,2908414,3357864,3157188230,3032579855,0⟩,⟨0,206,2,3357865,3846741,18902614442,18744544922,0⟩,⟨0,169,0,3846742,4770000,0,0,0⟩]
private def mask_Hi_10_2_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211120, 26549040, 8895584, 3983456960)
  | 3 => (165075, 19365545, 6321365, 2717991185)
  | 4 => (131922, 14892570, 4544064, 2024242668)
  | 8 => (101088, 10531196, 3151024, 1323449764)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_10 : checkProfileFor 0 true 10 10 2 ivs_Hi_10_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_10) (mask := mask_Hi_10_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_256.symm | inr hi => subst hi; exact hyWU_280.symm)
    (by intro i hi; unfold mask_Hi_10_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_2_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_2_10_4.symm | inr hi => subst hi; exact hst_Hi_10_2_10_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_11_0 : statsWU 219 65 31 = (210000, 26302640, 8847280, 3929248960) := by decide +kernel
private theorem hst_Hi_10_2_11_3 : statsWU 205 59 31 = (164145, 19173965, 6284940, 2678525705) := by decide +kernel
private theorem hst_Hi_10_2_11_4 : statsWU 199 53 27 = (131166, 14741370, 4517478, 1994002668) := by decide +kernel
private theorem hst_Hi_10_2_11_8 : statsWU 184 48 23 = (100464, 10415756, 3131172, 1302093364) := by decide +kernel
private def ivs_Hi_10_2_11 : List AQInterval := [⟨0,198,3,1418671,1785183,4139394310,3897839660,0⟩,⟨8,163,2,1785184,2127987,5480795862,5398302438,0⟩,⟨4,178,2,2127988,2528392,9274239693,9168443163,0⟩,⟨4,182,2,2528393,2902079,0,0,0⟩,⟨3,191,2,2902080,3350638,3157188230,3032579855,0⟩,⟨0,205,2,3350639,3763981,18136117291,17979381691,0⟩,⟨0,168,0,3763982,4770000,0,0,0⟩]
private def mask_Hi_10_2_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210000, 26302640, 8847280, 3929248960)
  | 3 => (164145, 19173965, 6284940, 2678525705)
  | 4 => (131166, 14741370, 4517478, 1994002668)
  | 8 => (100464, 10415756, 3131172, 1302093364)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_11 : checkProfileFor 0 true 11 10 2 ivs_Hi_10_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_11) (mask := mask_Hi_10_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_256.symm | inr hi => subst hi; exact hyWU_280.symm)
    (by intro i hi; unfold mask_Hi_10_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_2_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_2_11_4.symm | inr hi => subst hi; exact hst_Hi_10_2_11_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_12_0 : statsWU 218 65 31 = (208880, 26057360, 8798976, 3875532640) := by decide +kernel
private theorem hst_Hi_10_2_12_3 : statsWU 204 59 31 = (163215, 18983315, 6248515, 2639442455) := by decide +kernel
private theorem hst_Hi_10_2_12_4 : statsWU 198 53 27 = (130410, 14590926, 4490892, 1964064312) := by decide +kernel
private def ivs_Hi_10_2_12 : List AQInterval := [⟨0,200,3,1549742,1857711,0,0,0⟩,⟨4,175,2,1857712,2277374,12383741766,12277945236,0⟩,⟨4,179,2,2277375,2640832,5579741766,5475746028,0⟩,⟨4,183,2,2640833,2953643,0,0,0⟩,⟨3,191,2,2953644,3342796,3157188230,3032579855,0⟩,⟨0,205,2,3342797,3755352,18136117291,17979381691,0⟩,⟨0,210,2,3755353,4203724,8822614442,8667212762,0⟩,⟨0,169,0,4203725,4770000,0,0,0⟩]
private def mask_Hi_10_2_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208880, 26057360, 8798976, 3875532640)
  | 3 => (163215, 18983315, 6248515, 2639442455)
  | 4 => (130410, 14590926, 4490892, 1964064312)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_12 : checkProfileFor 0 true 12 10 2 ivs_Hi_10_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_12) (mask := mask_Hi_10_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => subst hi; exact hyWU_256.symm)
    (by intro i hi; unfold mask_Hi_10_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_2_12_3.symm | inr hi => subst hi; exact hst_Hi_10_2_12_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_13_0 : statsWU 217 65 31 = (207760, 25813200, 8750672, 3822305760) := by decide +kernel
private theorem hst_Hi_10_2_13_3 : statsWU 203 59 31 = (162285, 18793595, 6212090, 2600739575) := by decide +kernel
private theorem hst_Hi_10_2_13_4 : statsWU 197 53 27 = (129654, 14441238, 4464306, 1934426088) := by decide +kernel
private def ivs_Hi_10_2_13 : List AQInterval := [⟨0,203,3,1680813,1859221,0,0,0⟩,⟨4,175,2,1859222,2270639,12383741766,12277945236,0⟩,⟨4,179,2,2270640,2634609,5579741766,5475746028,0⟩,⟨4,183,2,2634610,2947282,0,0,0⟩,⟨3,191,2,2947283,3334974,3157188230,3032579855,0⟩,⟨0,205,2,3334975,3746022,18136117291,17979381691,0⟩,⟨0,210,2,3746023,4196135,8822614442,8667212762,0⟩,⟨0,168,0,4196136,4770000,0,0,0⟩]
private def mask_Hi_10_2_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207760, 25813200, 8750672, 3822305760)
  | 3 => (162285, 18793595, 6212090, 2600739575)
  | 4 => (129654, 14441238, 4464306, 1934426088)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_13 : checkProfileFor 0 true 13 10 2 ivs_Hi_10_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_13) (mask := mask_Hi_10_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => subst hi; exact hyWU_256.symm)
    (by intro i hi; unfold mask_Hi_10_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_2_13_3.symm | inr hi => subst hi; exact hst_Hi_10_2_13_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_14_0 : statsWU 216 65 31 = (206640, 25570160, 8702368, 3769566080) := by decide +kernel
private theorem hst_Hi_10_2_14_3 : statsWU 202 59 31 = (161355, 18604805, 6175665, 2562415205) := by decide +kernel
private theorem hst_Hi_10_2_14_4 : statsWU 196 53 27 = (128898, 14292306, 4437720, 1905086484) := by decide +kernel
private theorem hst_Hi_10_2_14_8 : statsWU 181 48 23 = (98592, 10073180, 3071616, 1239400708) := by decide +kernel
private def ivs_Hi_10_2_14 : List AQInterval := [⟨8,165,2,1811884,2278143,2671295862,2589546019,0⟩,⟨4,179,2,2278144,2628488,5579741766,5475746028,0⟩,⟨4,183,2,2628489,2940569,0,0,0⟩,⟨3,191,2,2940570,3327261,3157188230,3032579855,0⟩,⟨0,205,2,3327262,3736806,18136117291,17979381691,0⟩,⟨0,210,2,3736807,4188635,8822614442,8667212762,0⟩,⟨0,215,2,4188636,4590589,0,0,0⟩,⟨0,169,0,4590590,4770000,0,0,0⟩]
private def mask_Hi_10_2_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (206640, 25570160, 8702368, 3769566080)
  | 3 => (161355, 18604805, 6175665, 2562415205)
  | 4 => (128898, 14292306, 4437720, 1905086484)
  | 8 => (98592, 10073180, 3071616, 1239400708)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_14 : checkProfileFor 0 true 14 10 2 ivs_Hi_10_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_14) (mask := mask_Hi_10_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_256.symm | inr hi => subst hi; exact hyWU_280.symm)
    (by intro i hi; unfold mask_Hi_10_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_2_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_2_14_4.symm | inr hi => subst hi; exact hst_Hi_10_2_14_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_15_0 : statsWU 215 65 31 = (205520, 25328240, 8654064, 3717311360) := by decide +kernel
private theorem hst_Hi_10_2_15_3 : statsWU 201 59 31 = (160425, 18416945, 6139240, 2524467485) := by decide +kernel
private theorem hst_Hi_10_2_15_4 : statsWU 195 53 27 = (128142, 14144130, 4411134, 1876043988) := by decide +kernel
private def ivs_Hi_10_2_15 : List AQInterval := [⟨4,178,2,1942955,2425442,13237235566,13128751743,0⟩,⟨4,181,2,2425443,2792346,2177741766,2074646424,0⟩,⟨3,189,2,2792347,3137586,7340688230,7214972622,0⟩,⟨3,193,2,3137587,3479912,0,0,0⟩,⟨0,207,2,3479913,3930604,13096117291,12940715611,0⟩,⟨0,212,2,3930605,4363099,3782614442,3628546682,0⟩,⟨0,217,2,4363100,4690469,0,0,0⟩,⟨0,169,0,4690470,4770000,0,0,0⟩]
private def mask_Hi_10_2_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205520, 25328240, 8654064, 3717311360)
  | 3 => (160425, 18416945, 6139240, 2524467485)
  | 4 => (128142, 14144130, 4411134, 1876043988)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_15 : checkProfileFor 0 true 15 10 2 ivs_Hi_10_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_15) (mask := mask_Hi_10_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => subst hi; exact hyWU_256.symm)
    (by intro i hi; unfold mask_Hi_10_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_2_15_3.symm | inr hi => subst hi; exact hst_Hi_10_2_15_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_16_0 : statsWU 214 65 31 = (204400, 25087440, 8605760, 3665539360) := by decide +kernel
private theorem hst_Hi_10_2_16_3 : statsWU 200 59 31 = (159495, 18230015, 6102815, 2486894555) := by decide +kernel
private theorem hst_Hi_10_2_16_4 : statsWU 194 53 27 = (127386, 13996710, 4384548, 1847297088) := by decide +kernel
private def ivs_Hi_10_2_16 : List AQInterval := [⟨4,179,2,2074026,2549730,9545737626,9439048640,0⟩,⟨4,182,2,2549731,2869922,0,0,0⟩,⟨3,190,2,2869923,3248646,2674190698,2550689953,0⟩,⟨3,195,2,3248647,3591302,0,0,0⟩,⟨0,208,2,3591303,4050040,7304620150,7151886310,0⟩,⟨0,214,2,4050041,4516139,0,0,0⟩,⟨0,219,2,4516140,4770000,0,0,0⟩]
private def mask_Hi_10_2_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204400, 25087440, 8605760, 3665539360)
  | 3 => (159495, 18230015, 6102815, 2486894555)
  | 4 => (127386, 13996710, 4384548, 1847297088)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_16 : checkProfileFor 0 true 16 10 2 ivs_Hi_10_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_16) (mask := mask_Hi_10_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => subst hi; exact hyWU_256.symm)
    (by intro i hi; unfold mask_Hi_10_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_2_16_3.symm | inr hi => subst hi; exact hst_Hi_10_2_16_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_17_0 : statsWU 213 65 31 = (203280, 24847760, 8557456, 3614247840) := by decide +kernel
private theorem hst_Hi_10_2_17_3 : statsWU 199 59 31 = (158565, 18044015, 6066390, 2449694555) := by decide +kernel
private theorem hst_Hi_10_2_17_4 : statsWU 193 53 27 = (126630, 13850046, 4357962, 1818844272) := by decide +kernel
private def ivs_Hi_10_2_17 : List AQInterval := [⟨4,180,2,2205097,2665826,5857239693,5752347529,0⟩,⟨4,184,2,2665827,2974459,0,0,0⟩,⟨3,191,2,2974460,3304819,3151188230,3026581443,0⟩,⟨3,195,2,3304820,3583990,0,0,0⟩,⟨0,208,2,3583991,3975325,13856614442,13699880430,0⟩,⟨0,213,2,3975326,4446079,0,0,0⟩,⟨0,218,2,4446080,4722012,0,0,0⟩,⟨0,194,1,4722013,4770000,80278309359,80181377839,0⟩]
private def mask_Hi_10_2_17 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203280, 24847760, 8557456, 3614247840)
  | 3 => (158565, 18044015, 6066390, 2449694555)
  | 4 => (126630, 13850046, 4357962, 1818844272)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_17 : checkProfileFor 0 true 17 10 2 ivs_Hi_10_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_17) (mask := mask_Hi_10_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => subst hi; exact hyWU_256.symm)
    (by intro i hi; unfold mask_Hi_10_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_2_17_3.symm | inr hi => subst hi; exact hst_Hi_10_2_17_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_18_0 : statsWU 212 65 31 = (202160, 24609200, 8509152, 3563434560) := by decide +kernel
private theorem hst_Hi_10_2_18_3 : statsWU 198 59 31 = (157635, 17858945, 6029965, 2412865625) := by decide +kernel
private theorem hst_Hi_10_2_18_4 : statsWU 192 53 27 = (125874, 13704138, 4331376, 1790684028) := by decide +kernel
private def ivs_Hi_10_2_18 : List AQInterval := [⟨4,182,2,2336168,2827131,2455239693,2351247925,0⟩,⟨3,190,2,2827132,3174088,7784685770,7657876030,0⟩,⟨3,194,2,3174089,3518590,0,0,0⟩,⟨0,207,2,3518591,3905354,13090117291,12934717199,0⟩,⟨0,212,2,3905355,4340315,3781114442,3627047079,0⟩,⟨0,217,2,4340316,4666725,0,0,0⟩,⟨0,221,2,4666726,4770000,0,0,0⟩]
private def mask_Hi_10_2_18 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202160, 24609200, 8509152, 3563434560)
  | 3 => (157635, 17858945, 6029965, 2412865625)
  | 4 => (125874, 13704138, 4331376, 1790684028)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_18 : checkProfileFor 0 true 18 10 2 ivs_Hi_10_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_18) (mask := mask_Hi_10_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => subst hi; exact hyWU_256.symm)
    (by intro i hi; unfold mask_Hi_10_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_2_18_3.symm | inr hi => subst hi; exact hst_Hi_10_2_18_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_19_0 : statsWU 211 65 31 = (201040, 24371760, 8460848, 3513097280) := by decide +kernel
private theorem hst_Hi_10_2_19_3 : statsWU 197 59 31 = (156705, 17674805, 5993540, 2376405905) := by decide +kernel
private theorem hst_Hi_10_2_19_4 : statsWU 191 53 27 = (125118, 13558986, 4304790, 1762814844) := by decide +kernel
private def ivs_Hi_10_2_19 : List AQInterval := [⟨4,183,2,2467239,2868929,2719237626,2614355387,0⟩,⟨3,190,2,2868930,3224738,2659190698,2535693923,0⟩,⟨3,195,2,3224739,3567714,0,0,0⟩,⟨0,208,2,3567715,3958262,13832614442,13675886782,0⟩,⟨0,212,2,3958263,4365508,0,0,0⟩,⟨0,217,2,4365509,4658992,0,0,0⟩,⟨0,221,2,4658993,4770000,0,0,0⟩]
private def mask_Hi_10_2_19 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201040, 24371760, 8460848, 3513097280)
  | 3 => (156705, 17674805, 5993540, 2376405905)
  | 4 => (125118, 13558986, 4304790, 1762814844)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_19 : checkProfileFor 0 true 19 10 2 ivs_Hi_10_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_19) (mask := mask_Hi_10_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => subst hi; exact hyWU_256.symm)
    (by intro i hi; unfold mask_Hi_10_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_2_19_3.symm | inr hi => subst hi; exact hst_Hi_10_2_19_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_20_0 : statsWU 210 65 31 = (199920, 24135440, 8412544, 3463233760) := by decide +kernel
private theorem hst_Hi_10_2_20_3 : statsWU 196 59 31 = (155775, 17491595, 5957115, 2340313535) := by decide +kernel
private theorem hst_Hi_10_2_20_4 : statsWU 190 53 27 = (124362, 13414590, 4278204, 1735235208) := by decide +kernel
private def ivs_Hi_10_2_20 : List AQInterval := [⟨4,185,2,2598310,3002658,0,0,0⟩,⟨3,192,2,3002659,3340064,3568185770,3442491997,0⟩,⟨0,205,2,3340065,3680947,18083617291,17926895586,0⟩,⟨0,209,2,3680948,4082107,8041117291,7887053501,0⟩,⟨0,214,2,4082108,4485259,0,0,0⟩,⟨0,219,2,4485260,4740974,0,0,0⟩,⟨0,222,2,4740975,4770000,0,0,0⟩]
private def mask_Hi_10_2_20 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199920, 24135440, 8412544, 3463233760)
  | 3 => (155775, 17491595, 5957115, 2340313535)
  | 4 => (124362, 13414590, 4278204, 1735235208)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_20 : checkProfileFor 0 true 20 10 2 ivs_Hi_10_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_20) (mask := mask_Hi_10_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => subst hi; exact hyWU_256.symm)
    (by intro i hi; unfold mask_Hi_10_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_2_20_3.symm | inr hi => subst hi; exact hst_Hi_10_2_20_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_21_0 : statsWU 209 65 31 = (198800, 23900240, 8364240, 3413841760) := by decide +kernel
private theorem hst_Hi_10_2_21_3 : statsWU 195 59 31 = (154845, 17309315, 5920690, 2304586655) := by decide +kernel
private def ivs_Hi_10_2_21 : List AQInterval := [⟨3,191,2,2729381,3207394,8098183319,7970317559,0⟩,⟨3,194,2,3207395,3494506,0,0,0⟩,⟨0,207,2,3494507,3879749,13043617291,12888229506,0⟩,⟨0,211,2,3879750,4259639,3001117291,2848387421,0⟩,⟨0,216,2,4259640,4593791,0,0,0⟩,⟨0,220,2,4593792,4770000,0,0,0⟩]
private def mask_Hi_10_2_21 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_10_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198800, 23900240, 8364240, 3413841760)
  | 3 => (154845, 17309315, 5920690, 2304586655)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_21 : checkProfileFor 0 true 21 10 2 ivs_Hi_10_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_21) (mask := mask_Hi_10_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => subst hi; exact hyWU_223.symm)
    (by intro i hi; unfold mask_Hi_10_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_21_0.symm | inr hi => subst hi; exact hst_Hi_10_2_21_3.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_22_0 : statsWU 208 65 31 = (197680, 23666160, 8315936, 3364919040) := by decide +kernel
private theorem hst_Hi_10_2_22_3 : statsWU 194 59 31 = (153915, 17127965, 5884265, 2269223405) := by decide +kernel
private def ivs_Hi_10_2_22 : List AQInterval := [⟨3,193,2,2860452,3290570,8861678447,8731676430,0⟩,⟨3,195,2,3290571,3543144,0,0,0⟩,⟨0,208,2,3543145,3933882,13736614442,13579912190,0⟩,⟨0,212,2,3933883,4309794,3730114442,3576060577,0⟩,⟨0,217,2,4309795,4635292,0,0,0⟩,⟨0,221,2,4635293,4770000,0,0,0⟩]
private def mask_Hi_10_2_22 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_10_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (197680, 23666160, 8315936, 3364919040)
  | 3 => (153915, 17127965, 5884265, 2269223405)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_22 : checkProfileFor 0 true 22 10 2 ivs_Hi_10_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_22) (mask := mask_Hi_10_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => subst hi; exact hyWU_223.symm)
    (by intro i hi; unfold mask_Hi_10_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_22_0.symm | inr hi => subst hi; exact hst_Hi_10_2_22_3.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_23_0 : statsWU 207 65 31 = (196560, 23433200, 8267632, 3316463360) := by decide +kernel
private theorem hst_Hi_10_2_23_3 : statsWU 193 59 31 = (152985, 16947545, 5847840, 2234221925) := by decide +kernel
private def ivs_Hi_10_2_23 : List AQInterval := [⟨3,194,2,2991523,3417158,4255180878,4127363155,0⟩,⟨0,206,2,3417159,3791331,12260620150,12106574622,0⟩,⟨0,211,2,3791332,4244529,2963617291,2810897346,0⟩,⟨0,216,2,4244530,4578344,0,0,0⟩,⟨0,220,2,4578345,4751980,0,0,0⟩,⟨0,222,2,4751981,4770000,0,0,0⟩]
private def mask_Hi_10_2_23 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_10_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (196560, 23433200, 8267632, 3316463360)
  | 3 => (152985, 16947545, 5847840, 2234221925)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_23 : checkProfileFor 0 true 23 10 2 ivs_Hi_10_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_23) (mask := mask_Hi_10_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => subst hi; exact hyWU_223.symm)
    (by intro i hi; unfold mask_Hi_10_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_23_0.symm | inr hi => subst hi; exact hst_Hi_10_2_23_3.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_24_0 : statsWU 206 65 31 = (195440, 23201360, 8219328, 3268472480) := by decide +kernel
private theorem hst_Hi_10_2_24_3 : statsWU 192 59 31 = (152055, 16768055, 5811415, 2199580355) := by decide +kernel
private def ivs_Hi_10_2_24 : List AQInterval := [⟨3,196,2,3122594,3575830,70180878,0,0⟩,⟨0,208,2,3575831,3917239,13615114442,13458444347,0⟩,⟨0,212,2,3917240,4294922,3656614442,3502580030,0⟩,⟨0,216,2,4294923,4570026,0,0,0⟩,⟨0,220,2,4570027,4742077,0,0,0⟩,⟨0,222,2,4742078,4770000,0,0,0⟩]
private def mask_Hi_10_2_24 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_10_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (195440, 23201360, 8219328, 3268472480)
  | 3 => (152055, 16768055, 5811415, 2199580355)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_24 : checkProfileFor 0 true 24 10 2 ivs_Hi_10_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_24) (mask := mask_Hi_10_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => subst hi; exact hyWU_223.symm)
    (by intro i hi; unfold mask_Hi_10_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_24_0.symm | inr hi => subst hi; exact hst_Hi_10_2_24_3.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_25_0 : statsWU 205 65 31 = (194320, 22970640, 8171024, 3220944160) := by decide +kernel
private theorem hst_Hi_10_2_25_3 : statsWU 191 59 31 = (151125, 16589495, 5774990, 2165296835) := by decide +kernel
private def ivs_Hi_10_2_25 : List AQInterval := [⟨3,197,2,3253665,3608392,0,0,0⟩,⟨0,208,2,3608393,3975172,7178620150,7025919658,0⟩,⟨0,213,2,3975173,4383542,0,0,0⟩,⟨0,218,2,4383543,4655620,0,0,0⟩,⟨0,221,2,4655621,4760889,0,0,0⟩,⟨0,222,2,4760890,4770000,0,0,0⟩]
private def mask_Hi_10_2_25 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_10_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (194320, 22970640, 8171024, 3220944160)
  | 3 => (151125, 16589495, 5774990, 2165296835)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_25 : checkProfileFor 0 true 25 10 2 ivs_Hi_10_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_25) (mask := mask_Hi_10_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => subst hi; exact hyWU_223.symm)
    (by intro i hi; unfold mask_Hi_10_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_25_0.symm | inr hi => subst hi; exact hst_Hi_10_2_25_3.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_26_6 : statsWU 229 72 36 = (265586, 35034079, 12392928, 5484557619) := by decide +kernel
private theorem hst_Hi_10_2_26_10 : statsWU 220 62 32 = (194560, 24329984, 7835808, 3644328704) := by decide +kernel
private theorem hst_Hi_10_2_26_16 : statsWU 220 63 32 = (200112, 25071200, 8185584, 3757447408) := by decide +kernel
private def ivs_Hi_10_2_26 : List AQInterval := [⟨10,218,2,3384736,3771527,12479602851,12318631658,0⟩,⟨16,222,2,3771528,4196488,593599645,434501498,0⟩,⟨6,233,2,4196489,4694713,16743989630,16536941029,0⟩,⟨6,239,2,4694714,4770000,0,0,0⟩]
private def mask_Hi_10_2_26 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Hi_10_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (265586, 35034079, 12392928, 5484557619)
  | 10 => (194560, 24329984, 7835808, 3644328704)
  | 16 => (200112, 25071200, 8185584, 3757447408)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_26 : checkProfileFor 0 true 26 10 2 ivs_Hi_10_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_26) (mask := mask_Hi_10_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_145.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => subst hi; exact hyWU_196.symm)
    (by intro i hi; unfold mask_Hi_10_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_26_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_2_26_10.symm | inr hi => subst hi; exact hst_Hi_10_2_26_16.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_27_6 : statsWU 228 72 36 = (264217, 34720578, 12327438, 5412765890) := by decide +kernel
private theorem hst_Hi_10_2_27_10 : statsWU 219 62 32 = (193536, 24104704, 7793648, 3594767104) := by decide +kernel
private theorem hst_Hi_10_2_27_15 : statsWU 219 65 32 = (210375, 26349796, 8871467, 3936277444) := by decide +kernel
private def ivs_Hi_10_2_27 : List AQInterval := [⟨10,220,2,3515807,3940769,7871602851,7711851242,0⟩,⟨15,224,2,3940770,4330560,8872076806,8701720533,0⟩,⟨6,234,2,4330561,4770000,9621993075,9418197095,0⟩]
private def mask_Hi_10_2_27 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_10_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (264217, 34720578, 12327438, 5412765890)
  | 10 => (193536, 24104704, 7793648, 3594767104)
  | 15 => (210375, 26349796, 8871467, 3936277444)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_27 : checkProfileFor 0 true 27 10 2 ivs_Hi_10_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_27) (mask := mask_Hi_10_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_145.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => subst hi; exact hyWU_184.symm)
    (by intro i hi; unfold mask_Hi_10_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_27_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_2_27_10.symm | inr hi => subst hi; exact hst_Hi_10_2_27_15.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_28_6 : statsWU 227 72 36 = (262848, 34408446, 12261948, 5341599794) := by decide +kernel
private theorem hst_Hi_10_2_28_16 : statsWU 218 63 32 = (198000, 24607616, 8097232, 3655690192) := by decide +kernel
private def ivs_Hi_10_2_28 : List AQInterval := [⟨16,221,2,3646878,4067472,5878096866,5716496825,0⟩,⟨6,231,2,4067473,4478158,22740989630,22532353823,0⟩,⟨6,236,2,4478159,4770000,11495486195,11288463002,0⟩]
private def mask_Hi_10_2_28 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Hi_10_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (262848, 34408446, 12261948, 5341599794)
  | 16 => (198000, 24607616, 8097232, 3655690192)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_28 : checkProfileFor 0 true 28 10 2 ivs_Hi_10_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_28) (mask := mask_Hi_10_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_145.symm | inr hi => subst hi; exact hyWU_196.symm)
    (by intro i hi; unfold mask_Hi_10_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_28_6.symm | inr hi => subst hi; exact hst_Hi_10_2_28_16.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_29_6 : statsWU 226 72 36 = (261479, 34097683, 12196458, 5271056593) := by decide +kernel
private theorem hst_Hi_10_2_29_16 : statsWU 217 63 32 = (196944, 24377408, 8053056, 3605504848) := by decide +kernel
private def ivs_Hi_10_2_29 : List AQInterval := [⟨16,223,2,3777949,4230854,1126096866,965754521,0⟩,⟨6,233,2,4230855,4671636,16580489630,16373484302,0⟩,⟨6,238,2,4671637,4770000,0,0,0⟩]
private def mask_Hi_10_2_29 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Hi_10_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (261479, 34097683, 12196458, 5271056593)
  | 16 => (196944, 24377408, 8053056, 3605504848)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_29 : checkProfileFor 0 true 29 10 2 ivs_Hi_10_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_29) (mask := mask_Hi_10_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_145.symm | inr hi => subst hi; exact hyWU_196.symm)
    (by intro i hi; unfold mask_Hi_10_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_29_6.symm | inr hi => subst hi; exact hst_Hi_10_2_29_16.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_30_6 : statsWU 225 72 36 = (260110, 33788289, 12130968, 5201133549) := by decide +kernel
private theorem hst_Hi_10_2_30_15 : statsWU 216 65 32 = (207009, 25616008, 8726168, 3776309416) := by decide +kernel
private def ivs_Hi_10_2_30 : List AQInterval := [⟨15,224,2,3909020,4309738,8708576806,8538263806,0⟩,⟨6,234,2,4309739,4770000,9494493075,9290730840,0⟩]
private def mask_Hi_10_2_30 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Hi_10_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (260110, 33788289, 12130968, 5201133549)
  | 15 => (207009, 25616008, 8726168, 3776309416)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_30 : checkProfileFor 0 true 30 10 2 ivs_Hi_10_2_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_30) (mask := mask_Hi_10_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_145.symm | inr hi => subst hi; exact hyWU_184.symm)
    (by intro i hi; unfold mask_Hi_10_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_2_30_6.symm | inr hi => subst hi; exact hst_Hi_10_2_30_15.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_31_6 : statsWU 224 72 36 = (258741, 33480264, 12065478, 5131827924) := by decide +kernel
private def ivs_Hi_10_2_31 : List AQInterval := [⟨6,232,2,4040091,4518881,23313986195,23103835039,0⟩,⟨6,237,2,4518882,4770000,4259489630,4055745260,0⟩]
private def mask_Hi_10_2_31 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_10_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (258741, 33480264, 12065478, 5131827924)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_31 : checkProfileFor 0 true 31 10 2 ivs_Hi_10_2_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_31) (mask := mask_Hi_10_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_145.symm)
    (by intro i hi; unfold mask_Hi_10_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_2_31_6.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_32_6 : statsWU 223 72 36 = (257372, 33173608, 11999988, 5063136980) := by decide +kernel
private def ivs_Hi_10_2_32 : List AQInterval := [⟨6,233,2,4171162,4648820,16281989630,16075063305,0⟩,⟨6,238,2,4648821,4770000,5085986195,4880659383,0⟩]
private def mask_Hi_10_2_32 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_10_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (257372, 33173608, 11999988, 5063136980)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_32 : checkProfileFor 0 true 32 10 2 ivs_Hi_10_2_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_32) (mask := mask_Hi_10_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_145.symm)
    (by intro i hi; unfold mask_Hi_10_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_2_32_6.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_33_6 : statsWU 222 72 36 = (256003, 32868321, 11934498, 4995057979) := by decide +kernel
private def ivs_Hi_10_2_33 : List AQInterval := [⟨6,235,2,4302233,4770000,10121489630,9916193784,0⟩]
private def mask_Hi_10_2_33 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_10_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (256003, 32868321, 11934498, 4995057979)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_33 : checkProfileFor 0 true 33 10 2 ivs_Hi_10_2_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_33) (mask := mask_Hi_10_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_145.symm)
    (by intro i hi; unfold mask_Hi_10_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_2_33_6.symm)
    (by decide +kernel)

private theorem hst_Hi_10_2_34_6 : statsWU 221 72 36 = (254634, 32564403, 11869008, 4927588183) := by decide +kernel
private def ivs_Hi_10_2_34 : List AQInterval := [⟨6,237,2,4433304,4770000,11678482770,11470051418,0⟩]
private def mask_Hi_10_2_34 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_10_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (254634, 32564403, 11869008, 4927588183)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_2_34 : checkProfileFor 0 true 34 10 2 ivs_Hi_10_2_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_2) (ySt := yStLit) (pSt := pSt_Hi_10_2_34) (mask := mask_Hi_10_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_145.symm)
    (by intro i hi; unfold mask_Hi_10_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_2_34_6.symm)
    (by decide +kernel)

theorem groupHi_10_2_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 10 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_Hi_10_2_8, hpr_Hi_10_2_8⟩
  | 9 => exact ⟨ivs_Hi_10_2_9, hpr_Hi_10_2_9⟩
  | 10 => exact ⟨ivs_Hi_10_2_10, hpr_Hi_10_2_10⟩
  | 11 => exact ⟨ivs_Hi_10_2_11, hpr_Hi_10_2_11⟩
  | 12 => exact ⟨ivs_Hi_10_2_12, hpr_Hi_10_2_12⟩
  | 13 => exact ⟨ivs_Hi_10_2_13, hpr_Hi_10_2_13⟩
  | 14 => exact ⟨ivs_Hi_10_2_14, hpr_Hi_10_2_14⟩
  | 15 => exact ⟨ivs_Hi_10_2_15, hpr_Hi_10_2_15⟩
  | 16 => exact ⟨ivs_Hi_10_2_16, hpr_Hi_10_2_16⟩
  | 17 => exact ⟨ivs_Hi_10_2_17, hpr_Hi_10_2_17⟩
  | 18 => exact ⟨ivs_Hi_10_2_18, hpr_Hi_10_2_18⟩
  | 19 => exact ⟨ivs_Hi_10_2_19, hpr_Hi_10_2_19⟩
  | 20 => exact ⟨ivs_Hi_10_2_20, hpr_Hi_10_2_20⟩
  | 21 => exact ⟨ivs_Hi_10_2_21, hpr_Hi_10_2_21⟩
  | 22 => exact ⟨ivs_Hi_10_2_22, hpr_Hi_10_2_22⟩
  | 23 => exact ⟨ivs_Hi_10_2_23, hpr_Hi_10_2_23⟩
  | 24 => exact ⟨ivs_Hi_10_2_24, hpr_Hi_10_2_24⟩
  | 25 => exact ⟨ivs_Hi_10_2_25, hpr_Hi_10_2_25⟩
  | 26 => exact ⟨ivs_Hi_10_2_26, hpr_Hi_10_2_26⟩
  | 27 => exact ⟨ivs_Hi_10_2_27, hpr_Hi_10_2_27⟩
  | 28 => exact ⟨ivs_Hi_10_2_28, hpr_Hi_10_2_28⟩
  | 29 => exact ⟨ivs_Hi_10_2_29, hpr_Hi_10_2_29⟩
  | 30 => exact ⟨ivs_Hi_10_2_30, hpr_Hi_10_2_30⟩
  | 31 => exact ⟨ivs_Hi_10_2_31, hpr_Hi_10_2_31⟩
  | 32 => exact ⟨ivs_Hi_10_2_32, hpr_Hi_10_2_32⟩
  | 33 => exact ⟨ivs_Hi_10_2_33, hpr_Hi_10_2_33⟩
  | 34 => exact ⟨ivs_Hi_10_2_34, hpr_Hi_10_2_34⟩
  | _ + 35 => omega

private def pTbl_Up_11_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB192, yT192)
  | 3 => (yB231, yT231)
  | 4 => (yB263, yT263)
  | 6 => (yB154, yT154)
  | 10 => (yB211, yT211)
  | 14 => (yB286, yT286)
  | 15 => (yB191, yT191)
  | 16 => (yB204, yT204)
  | 17 => (yB185, yT185)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_11_3_8_0 : statsWU 222 64 30 = (207235, 26220110, 8595215, 3966267410) := by decide +kernel
private theorem hst_Up_11_3_8_3 : statsWU 208 58 30 = (162000, 19129575, 6103050, 2708387775) := by decide +kernel
private theorem hst_Up_11_3_8_4 : statsWU 202 52 26 = (129033, 14665536, 4363983, 2011519494) := by decide +kernel
private def ivs_Up_11_3_8 : List AQInterval := [⟨0,192,3,1019757,1260906,0,0,0⟩,⟨4,168,2,1260907,1744703,9427243845,9323055165,0⟩,⟨4,173,2,1744704,2158610,3028241766,2924921325,0⟩,⟨3,182,2,2158611,2587893,5846690698,5722350298,0⟩,⟨3,187,2,2587894,2977457,0,0,0⟩,⟨0,201,2,2977458,3432593,11836117291,11681049091,0⟩,⟨0,168,0,3432594,4770000,0,0,0⟩]
private def mask_Up_11_3_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207235, 26220110, 8595215, 3966267410)
  | 3 => (162000, 19129575, 6103050, 2708387775)
  | 4 => (129033, 14665536, 4363983, 2011519494)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_8 : checkProfileFor 3301 true 8 11 3 ivs_Up_11_3_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_8) (mask := mask_Up_11_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_231.symm | inr hi => subst hi; exact hyWU_263.symm)
    (by intro i hi; unfold mask_Up_11_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_3_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_3_8_3.symm | inr hi => subst hi; exact hst_Up_11_3_8_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_9_0 : statsWU 221 64 30 = (206150, 25979240, 8549180, 3912794270) := by decide +kernel
private theorem hst_Up_11_3_9_3 : statsWU 207 58 30 = (161100, 18942375, 6068395, 2669450175) := by decide +kernel
private theorem hst_Up_11_3_9_4 : statsWU 201 52 26 = (128304, 14518278, 4338828, 1981773378) := by decide +kernel
private def ivs_Up_11_3_9 : List AQInterval := [⟨4,170,2,1150828,1796729,13405235566,13296707279,0⟩,⟨4,174,2,1796730,2250353,0,0,0⟩,⟨3,183,2,2250354,2644677,6194688230,6069275930,0⟩,⟨3,188,2,2644678,3026930,0,0,0⟩,⟨0,202,2,3026931,3484947,12445114442,12288754007,0⟩,⟨0,207,2,3484948,3938042,0,0,0⟩,⟨0,170,0,3938043,4770000,0,0,0⟩]
private def mask_Up_11_3_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (206150, 25979240, 8549180, 3912794270)
  | 3 => (161100, 18942375, 6068395, 2669450175)
  | 4 => (128304, 14518278, 4338828, 1981773378)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_9 : checkProfileFor 3301 true 9 11 3 ivs_Up_11_3_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_9) (mask := mask_Up_11_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_231.symm | inr hi => subst hi; exact hyWU_263.symm)
    (by intro i hi; unfold mask_Up_11_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_3_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_3_9_3.symm | inr hi => subst hi; exact hst_Up_11_3_9_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_10_0 : statsWU 220 64 30 = (205065, 25739455, 8503145, 3859801785) := by decide +kernel
private theorem hst_Up_11_3_10_3 : statsWU 206 58 30 = (160200, 18756075, 6033740, 2630886075) := by decide +kernel
private theorem hst_Up_11_3_10_4 : statsWU 200 52 26 = (127575, 14371749, 4313673, 1952321049) := by decide +kernel
private def ivs_Up_11_3_10 : List AQInterval := [⟨4,171,2,1281899,1914955,9938737626,9831944626,0⟩,⟨4,175,2,1914956,2303522,0,0,0⟩,⟨3,184,2,2303523,2696562,6554685770,6428201570,0⟩,⟨3,189,2,2696563,3073077,0,0,0⟩,⟨0,203,2,3073078,3602082,6953617291,6799841326,0⟩,⟨0,209,2,3602083,4046195,0,0,0⟩,⟨0,169,0,4046196,4770000,0,0,0⟩]
private def mask_Up_11_3_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205065, 25739455, 8503145, 3859801785)
  | 3 => (160200, 18756075, 6033740, 2630886075)
  | 4 => (127575, 14371749, 4313673, 1952321049)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_10 : checkProfileFor 3301 true 10 11 3 ivs_Up_11_3_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_10) (mask := mask_Up_11_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_231.symm | inr hi => subst hi; exact hyWU_263.symm)
    (by intro i hi; unfold mask_Up_11_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_3_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_3_10_3.symm | inr hi => subst hi; exact hst_Up_11_3_10_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_11_0 : statsWU 219 64 30 = (203980, 25500755, 8457110, 3807287785) := by decide +kernel
private theorem hst_Up_11_3_11_3 : statsWU 205 58 30 = (159300, 18570675, 5999085, 2592693675) := by decide +kernel
private theorem hst_Up_11_3_11_4 : statsWU 199 52 26 = (126846, 14225949, 4288518, 1923161049) := by decide +kernel
private def ivs_Up_11_3_11 : List AQInterval := [⟨4,173,2,1412970,2007331,10303233514,10194711579,0⟩,⟨4,176,2,2007332,2352904,0,0,0⟩,⟨3,185,2,2352905,2805352,2144688230,2020347830,0⟩,⟨0,200,2,2805353,3268657,17327614442,17169961772,0⟩,⟨0,205,2,3268658,3775193,2071117291,1918633561,0⟩,⟨0,211,2,3775194,4143807,0,0,0⟩,⟨0,169,0,4143808,4770000,0,0,0⟩]
private def mask_Up_11_3_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203980, 25500755, 8457110, 3807287785)
  | 3 => (159300, 18570675, 5999085, 2592693675)
  | 4 => (126846, 14225949, 4288518, 1923161049)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_11 : checkProfileFor 3301 true 11 11 3 ivs_Up_11_3_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_11) (mask := mask_Up_11_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_231.symm | inr hi => subst hi; exact hyWU_263.symm)
    (by intro i hi; unfold mask_Up_11_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_3_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_3_11_3.symm | inr hi => subst hi; exact hst_Up_11_3_11_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_12_0 : statsWU 218 64 30 = (202895, 25263140, 8411075, 3755250100) := by decide +kernel
private theorem hst_Up_11_3_12_3 : statsWU 204 58 30 = (158400, 18386175, 5964430, 2554871175) := by decide +kernel
private theorem hst_Up_11_3_12_4 : statsWU 198 52 26 = (126117, 14080878, 4263363, 1894291920) := by decide +kernel
private def ivs_Up_11_3_12 : List AQInterval := [⟨4,174,2,1544041,2123605,6835235566,6728446139,0⟩,⟨4,178,2,2123606,2445669,0,0,0⟩,⟨3,186,2,2445670,2855162,2504685770,2379273470,0⟩,⟨0,200,2,2855163,3258308,17327614442,17169961772,0⟩,⟨0,205,2,3258309,3765359,2071117291,1918633561,0⟩,⟨0,211,2,3765360,4134281,0,0,0⟩,⟨0,168,0,4134282,4770000,0,0,0⟩]
private def mask_Up_11_3_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202895, 25263140, 8411075, 3755250100)
  | 3 => (158400, 18386175, 5964430, 2554871175)
  | 4 => (126117, 14080878, 4263363, 1894291920)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_12 : checkProfileFor 3301 true 12 11 3 ivs_Up_11_3_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_12) (mask := mask_Up_11_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_231.symm | inr hi => subst hi; exact hyWU_263.symm)
    (by intro i hi; unfold mask_Up_11_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_3_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_3_12_3.symm | inr hi => subst hi; exact hst_Up_11_3_12_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_13_0 : statsWU 217 64 30 = (201810, 25026610, 8365040, 3703686560) := by decide +kernel
private theorem hst_Up_11_3_13_3 : statsWU 203 58 30 = (157500, 18202575, 5929775, 2517416775) := by decide +kernel
private theorem hst_Up_11_3_13_4 : statsWU 197 52 26 = (125388, 13936536, 4238208, 1865712204) := by decide +kernel
private def ivs_Up_11_3_13 : List AQInterval := [⟨4,175,2,1675112,2233022,3373237626,3268182295,0⟩,⟨3,183,2,2233023,2608501,6193188230,6067776327,0⟩,⟨3,188,2,2608502,2991148,0,0,0⟩,⟨0,202,2,2991149,3444910,12445114442,12288754007,0⟩,⟨0,207,2,3444911,3900457,0,0,0⟩,⟨0,212,2,3900458,4171208,0,0,0⟩,⟨0,191,1,4171209,4770000,80225809359,80128891734,0⟩]
private def mask_Up_11_3_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201810, 25026610, 8365040, 3703686560)
  | 3 => (157500, 18202575, 5929775, 2517416775)
  | 4 => (125388, 13936536, 4238208, 1865712204)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_13 : checkProfileFor 3301 true 13 11 3 ivs_Up_11_3_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_13) (mask := mask_Up_11_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_231.symm | inr hi => subst hi; exact hyWU_263.symm)
    (by intro i hi; unfold mask_Up_11_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_3_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_3_13_3.symm | inr hi => subst hi; exact hst_Up_11_3_13_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_14_0 : statsWU 216 64 30 = (200725, 24791165, 8319005, 3652594995) := by decide +kernel
private theorem hst_Up_11_3_14_3 : statsWU 202 58 30 = (156600, 18019875, 5895120, 2480328675) := by decide +kernel
private theorem hst_Up_11_3_14_4 : statsWU 196 52 26 = (124659, 13792923, 4213053, 1837420443) := by decide +kernel
private def ivs_Up_11_3_14 : List AQInterval := [⟨4,177,2,1806183,2385088,92737626,0,0⟩,⟨3,185,2,2385089,2778940,2143188230,2018848227,0⟩,⟨0,199,2,2778941,3168744,16717117291,16560757253,0⟩,⟨0,204,2,3168745,3623358,7562614442,7407546242,0⟩,⟨0,209,2,3623359,4008450,0,0,0⟩,⟨0,214,2,4008451,4237947,0,0,0⟩,⟨3,181,1,4237948,4770000,51946344731,51870954431,0⟩]
private def mask_Up_11_3_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200725, 24791165, 8319005, 3652594995)
  | 3 => (156600, 18019875, 5895120, 2480328675)
  | 4 => (124659, 13792923, 4213053, 1837420443)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_14 : checkProfileFor 3301 true 14 11 3 ivs_Up_11_3_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_14) (mask := mask_Up_11_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_231.symm | inr hi => subst hi; exact hyWU_263.symm)
    (by intro i hi; unfold mask_Up_11_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_3_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_3_14_3.symm | inr hi => subst hi; exact hst_Up_11_3_14_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_15_0 : statsWU 215 64 30 = (199640, 24556805, 8272970, 3601973235) := by decide +kernel
private theorem hst_Up_11_3_15_3 : statsWU 201 58 30 = (155700, 17838075, 5860465, 2443605075) := by decide +kernel
private theorem hst_Up_11_3_15_4 : statsWU 195 52 26 = (123930, 13650039, 4187898, 1809415179) := by decide +kernel
private theorem hst_Up_11_3_15_14 : statsWU 165 47 22 = (85215, 8001539, 2591548, 899783989) := by decide +kernel
private def ivs_Up_11_3_15 : List AQInterval := [⟨4,178,2,1937254,2421544,259235566,154186587,0⟩,⟨3,185,2,2421545,2769609,2138688230,2014349418,0⟩,⟨3,190,2,2769610,3077135,0,0,0⟩,⟨0,203,2,3077136,3552744,6953617291,6799841326,0⟩,⟨0,208,2,3552745,3941303,0,0,0⟩,⟨0,213,2,3941304,4190939,0,0,0⟩,⟨0,216,2,4190940,4279066,0,0,0⟩,⟨14,155,1,4279067,4770000,16019909020,15979550000,0⟩]
private def mask_Up_11_3_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Up_11_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199640, 24556805, 8272970, 3601973235)
  | 3 => (155700, 17838075, 5860465, 2443605075)
  | 4 => (123930, 13650039, 4187898, 1809415179)
  | 14 => (85215, 8001539, 2591548, 899783989)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_15 : checkProfileFor 3301 true 15 11 3 ivs_Up_11_3_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_15) (mask := mask_Up_11_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_231.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_263.symm | inr hi => subst hi; exact hyWU_286.symm)
    (by intro i hi; unfold mask_Up_11_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_3_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_3_15_4.symm | inr hi => subst hi; exact hst_Up_11_3_15_14.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_16_0 : statsWU 214 64 30 = (198555, 24323530, 8226935, 3551819110) := by decide +kernel
private theorem hst_Up_11_3_16_3 : statsWU 200 58 30 = (154800, 17657175, 5825810, 2407244175) := by decide +kernel
private theorem hst_Up_11_3_16_4 : statsWU 194 52 26 = (123201, 13507884, 4162743, 1781694954) := by decide +kernel
private theorem hst_Up_11_3_16_14 : statsWU 164 47 22 = (84617, 7902869, 2572941, 883503439) := by decide +kernel
private def ivs_Up_11_3_16 : List AQInterval := [⟨4,180,2,2068325,2492496,0,0,0⟩,⟨3,186,2,2492497,2819492,2474685770,2349281410,0⟩,⟨0,200,2,2819493,3214091,17297614442,17139969712,0⟩,⟨0,204,2,3214092,3603137,7556614442,7401547830,0⟩,⟨0,209,2,3603138,3988771,0,0,0⟩,⟨0,213,2,3988772,4180033,0,0,0⟩,⟨0,216,2,4180034,4264613,0,0,0⟩,⟨14,155,1,4264614,4770000,16019909020,15979550000,0⟩]
private def mask_Up_11_3_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Up_11_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198555, 24323530, 8226935, 3551819110)
  | 3 => (154800, 17657175, 5825810, 2407244175)
  | 4 => (123201, 13507884, 4162743, 1781694954)
  | 14 => (84617, 7902869, 2572941, 883503439)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_16 : checkProfileFor 3301 true 16 11 3 ivs_Up_11_3_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_16) (mask := mask_Up_11_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_231.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_263.symm | inr hi => subst hi; exact hyWU_286.symm)
    (by intro i hi; unfold mask_Up_11_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_3_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_3_16_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_3_16_4.symm | inr hi => subst hi; exact hst_Up_11_3_16_14.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_17_6 : statsWU 238 71 35 = (271062, 36919932, 12489498, 5994084138) := by decide +kernel
private theorem hst_Up_11_3_17_10 : statsWU 229 61 31 = (197904, 25596080, 7851184, 3983177600) := by decide +kernel
private theorem hst_Up_11_3_17_16 : statsWU 229 62 31 = (203776, 26403584, 8215248, 4110950144) := by decide +kernel
private def ivs_Up_11_3_17 : List AQInterval := [⟨10,206,2,2199396,2778428,22538602851,22374969376,0⟩,⟨10,211,2,2778429,3270922,8747605560,8588697576,0⟩,⟨16,216,2,3270923,3717222,0,0,0⟩,⟨6,228,2,3717223,4261870,17502986195,17294373017,0⟩,⟨6,234,2,4261871,4770000,0,0,0⟩]
private def mask_Up_11_3_17 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Up_11_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (271062, 36919932, 12489498, 5994084138)
  | 10 => (197904, 25596080, 7851184, 3983177600)
  | 16 => (203776, 26403584, 8215248, 4110950144)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_17 : checkProfileFor 3301 true 17 11 3 ivs_Up_11_3_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_17) (mask := mask_Up_11_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_204.symm)
    (by intro i hi; unfold mask_Up_11_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_3_17_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_3_17_10.symm | inr hi => subst hi; exact hst_Up_11_3_17_16.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_18_6 : statsWU 237 71 35 = (269730, 36602916, 12426672, 5918634330) := by decide +kernel
private theorem hst_Up_11_3_18_10 : statsWU 228 61 31 = (196912, 25368912, 7811008, 3931156128) := by decide +kernel
private theorem hst_Up_11_3_18_15 : statsWU 228 64 31 = (214336, 27764944, 8908656, 4309220656) := by decide +kernel
private def ivs_Up_11_3_18 : List AQInterval := [⟨10,208,2,2330467,2960268,18074602851,17912150848,0⟩,⟨10,213,2,2960269,3435526,4283605560,4125879048,0⟩,⟨15,218,2,3435527,3922117,607082613,441219189,0⟩,⟨6,230,2,3922118,4441203,11508986195,11301959429,0⟩,⟨6,236,2,4441204,4770000,0,0,0⟩]
private def mask_Up_11_3_18 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_11_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (269730, 36602916, 12426672, 5918634330)
  | 10 => (196912, 25368912, 7811008, 3931156128)
  | 15 => (214336, 27764944, 8908656, 4309220656)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_18 : checkProfileFor 3301 true 18 11 3 ivs_Up_11_3_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_18) (mask := mask_Up_11_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_191.symm)
    (by intro i hi; unfold mask_Up_11_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_3_18_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_3_18_10.symm | inr hi => subst hi; exact hst_Up_11_3_18_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_19_6 : statsWU 236 71 35 = (268398, 36287232, 12363846, 5843817222) := by decide +kernel
private theorem hst_Up_11_3_19_10 : statsWU 227 61 31 = (195920, 25142736, 7770832, 3879588000) := by decide +kernel
private theorem hst_Up_11_3_19_15 : statsWU 227 64 31 = (213248, 27516880, 8862432, 4252662064) := by decide +kernel
private def ivs_Up_11_3_19 : List AQInterval := [⟨10,209,2,2461538,3008580,18470600148,18306970246,0⟩,⟨10,213,2,3008581,3427764,4283605560,4125879048,0⟩,⟨15,218,2,3427765,3913423,607082613,441219189,0⟩,⟨6,230,2,3913424,4431719,11507486195,11300459826,0⟩,⟨6,236,2,4431720,4770000,0,0,0⟩]
private def mask_Up_11_3_19 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_11_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (268398, 36287232, 12363846, 5843817222)
  | 10 => (195920, 25142736, 7770832, 3879588000)
  | 15 => (213248, 27516880, 8862432, 4252662064)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_19 : checkProfileFor 3301 true 19 11 3 ivs_Up_11_3_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_19) (mask := mask_Up_11_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_191.symm)
    (by intro i hi; unfold mask_Up_11_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_3_19_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_3_19_10.symm | inr hi => subst hi; exact hst_Up_11_3_19_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_20_6 : statsWU 235 71 35 = (267066, 35972880, 12301020, 5769630150) := by decide +kernel
private theorem hst_Up_11_3_20_10 : statsWU 226 61 31 = (194928, 24917552, 7730656, 3828471232) := by decide +kernel
private theorem hst_Up_11_3_20_16 : statsWU 226 62 31 = (200704, 25703168, 8088768, 3951253248) := by decide +kernel
private def ivs_Up_11_3_20 : List AQInterval := [⟨10,211,2,2592609,3181744,14006600148,13844151718,0⟩,⟨16,215,2,3181745,3599682,3554596866,3393611778,0⟩,⟨6,226,2,3599683,4104966,15833493075,15628053118,0⟩,⟨6,232,2,4104967,4606284,5513486195,5308046238,0⟩,⟨6,238,2,4606285,4770000,0,0,0⟩]
private def mask_Up_11_3_20 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Up_11_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (267066, 35972880, 12301020, 5769630150)
  | 10 => (194928, 24917552, 7730656, 3828471232)
  | 16 => (200704, 25703168, 8088768, 3951253248)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_20 : checkProfileFor 3301 true 20 11 3 ivs_Up_11_3_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_20) (mask := mask_Up_11_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_204.symm)
    (by intro i hi; unfold mask_Up_11_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_3_20_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_3_20_10.symm | inr hi => subst hi; exact hst_Up_11_3_20_16.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_21_6 : statsWU 234 71 35 = (265734, 35659860, 12238194, 5696070450) := by decide +kernel
private theorem hst_Up_11_3_21_10 : statsWU 225 61 31 = (193936, 24693360, 7690480, 3777803840) := by decide +kernel
private theorem hst_Up_11_3_21_16 : statsWU 225 62 31 = (199680, 25471744, 8046608, 3898951424) := by decide +kernel
private def ivs_Up_11_3_21 : List AQInterval := [⟨10,212,2,2723680,3296624,9142102851,8982014983,0⟩,⟨16,217,2,3296625,3744669,0,0,0⟩,⟨6,228,2,3744670,4223495,17472986195,17264380957,0⟩,⟨6,233,2,4223496,4704984,0,0,0⟩,⟨6,239,2,4704985,4770000,0,0,0⟩]
private def mask_Up_11_3_21 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Up_11_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (265734, 35659860, 12238194, 5696070450)
  | 10 => (193936, 24693360, 7690480, 3777803840)
  | 16 => (199680, 25471744, 8046608, 3898951424)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_21 : checkProfileFor 3301 true 21 11 3 ivs_Up_11_3_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_21) (mask := mask_Up_11_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_204.symm)
    (by intro i hi; unfold mask_Up_11_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_3_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_3_21_10.symm | inr hi => subst hi; exact hst_Up_11_3_21_16.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_22_6 : statsWU 233 71 35 = (264402, 35348172, 12175368, 5623135458) := by decide +kernel
private theorem hst_Up_11_3_22_10 : statsWU 224 61 31 = (192944, 24470160, 7650304, 3727583840) := by decide +kernel
private theorem hst_Up_11_3_22_15 : statsWU 224 64 31 = (209984, 26779216, 8723760, 4085947824) := by decide +kernel
private def ivs_Up_11_3_22 : List AQInterval := [⟨10,214,2,2854751,3388432,9923597451,9761158946,0⟩,⟨15,218,2,3388433,3827854,6569576806,6399829928,0⟩,⟨6,229,2,3827855,4344012,10652489630,10447053246,0⟩,⟨6,235,2,4344013,4770000,0,0,0⟩]
private def mask_Up_11_3_22 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_11_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (264402, 35348172, 12175368, 5623135458)
  | 10 => (192944, 24470160, 7650304, 3727583840)
  | 15 => (209984, 26779216, 8723760, 4085947824)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_22 : checkProfileFor 3301 true 22 11 3 ivs_Up_11_3_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_22) (mask := mask_Up_11_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_191.symm)
    (by intro i hi; unfold mask_Up_11_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_3_22_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_3_22_10.symm | inr hi => subst hi; exact hst_Up_11_3_22_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_23_6 : statsWU 232 71 35 = (263070, 35037816, 12112542, 5550822510) := by decide +kernel
private theorem hst_Up_11_3_23_10 : statsWU 223 61 31 = (191952, 24247952, 7610128, 3677809248) := by decide +kernel
private theorem hst_Up_11_3_23_15 : statsWU 223 64 31 = (208896, 26535504, 8677536, 4031356336) := by decide +kernel
private def ivs_Up_11_3_23 : List AQInterval := [⟨10,215,2,2985822,3501435,5063600148,4903518632,0⟩,⟨15,219,2,3501436,3936882,1136579706,969422062,0⟩,⟨6,230,2,3936883,4394806,11456486195,11249473324,0⟩,⟨6,235,2,4394807,4770000,0,0,0⟩]
private def mask_Up_11_3_23 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_11_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (263070, 35037816, 12112542, 5550822510)
  | 10 => (191952, 24247952, 7610128, 3677809248)
  | 15 => (208896, 26535504, 8677536, 4031356336)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_23 : checkProfileFor 3301 true 23 11 3 ivs_Up_11_3_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_23) (mask := mask_Up_11_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_191.symm)
    (by intro i hi; unfold mask_Up_11_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_3_23_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_3_23_10.symm | inr hi => subst hi; exact hst_Up_11_3_23_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_24_6 : statsWU 231 71 35 = (261738, 34728792, 12049716, 5479128942) := by decide +kernel
private theorem hst_Up_11_3_24_10 : statsWU 222 61 31 = (190960, 24026736, 7569952, 3628478080) := by decide +kernel
private def ivs_Up_11_3_24 : List AQInterval := [⟨10,217,2,3116893,3654970,599600148,440700104,0⟩,⟨6,227,2,3654971,4132008,16577489630,16370485096,0⟩,⟨6,232,2,4132009,4611005,0,0,0⟩,⟨6,238,2,4611006,4770000,0,0,0⟩]
private def mask_Up_11_3_24 (i : Nat) : Bool := (i == 6) || ((i == 10))
private def pSt_Up_11_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (261738, 34728792, 12049716, 5479128942)
  | 10 => (190960, 24026736, 7569952, 3628478080)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_24 : checkProfileFor 3301 true 24 11 3 ivs_Up_11_3_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_24) (mask := mask_Up_11_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => subst hi; exact hyWU_211.symm)
    (by intro i hi; unfold mask_Up_11_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_3_24_6.symm | inr hi => subst hi; exact hst_Up_11_3_24_10.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_25_6 : statsWU 230 71 35 = (260406, 34421100, 11986890, 5408052090) := by decide +kernel
private theorem hst_Up_11_3_25_16 : statsWU 221 62 31 = (195584, 24556288, 7877968, 3694341888) := by decide +kernel
private def ivs_Up_11_3_25 : List AQInterval := [⟨16,218,2,3247964,3767982,0,0,0⟩,⟨6,228,2,3767983,4249504,9788493075,9584653028,0⟩,⟨6,234,2,4249505,4732220,0,0,0⟩,⟨6,240,2,4732221,4770000,0,0,0⟩]
private def mask_Up_11_3_25 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Up_11_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (260406, 34421100, 11986890, 5408052090)
  | 16 => (195584, 24556288, 7877968, 3694341888)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_25 : checkProfileFor 3301 true 25 11 3 ivs_Up_11_3_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_25) (mask := mask_Up_11_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => subst hi; exact hyWU_204.symm)
    (by intro i hi; unfold mask_Up_11_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_3_25_6.symm | inr hi => subst hi; exact hst_Up_11_3_25_16.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_26_6 : statsWU 229 71 35 = (259074, 34114740, 11924064, 5337589290) := by decide +kernel
private theorem hst_Up_11_3_26_15 : statsWU 220 64 31 = (205632, 25810896, 8538864, 3870491184) := by decide +kernel
private def ivs_Up_11_3_26 : List AQInterval := [⟨15,220,2,3379035,3890475,7465071030,7292794071,0⟩,⟨6,230,2,3890476,4366505,11328986195,11122007069,0⟩,⟨6,235,2,4366506,4770000,0,0,0⟩]
private def mask_Up_11_3_26 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Up_11_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (259074, 34114740, 11924064, 5337589290)
  | 15 => (205632, 25810896, 8538864, 3870491184)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_26 : checkProfileFor 3301 true 26 11 3 ivs_Up_11_3_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_26) (mask := mask_Up_11_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => subst hi; exact hyWU_191.symm)
    (by intro i hi; unfold mask_Up_11_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_3_26_6.symm | inr hi => subst hi; exact hst_Up_11_3_26_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_27_6 : statsWU 228 71 35 = (257742, 33809712, 11861238, 5267737878) := by decide +kernel
private theorem hst_Up_11_3_27_15 : statsWU 219 64 31 = (204544, 25571536, 8492640, 3817831984) := by decide +kernel
private def ivs_Up_11_3_27 : List AQInterval := [⟨15,221,2,3510106,4004941,2066573914,1896870706,0⟩,⟨6,231,2,4004942,4482986,4547489630,4343669036,0⟩,⟨6,236,2,4482987,4770000,0,0,0⟩]
private def mask_Up_11_3_27 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Up_11_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (257742, 33809712, 11861238, 5267737878)
  | 15 => (204544, 25571536, 8492640, 3817831984)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_27 : checkProfileFor 3301 true 27 11 3 ivs_Up_11_3_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_27) (mask := mask_Up_11_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => subst hi; exact hyWU_191.symm)
    (by intro i hi; unfold mask_Up_11_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_3_27_6.symm | inr hi => subst hi; exact hst_Up_11_3_27_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_28_6 : statsWU 227 71 35 = (256410, 33506016, 11798412, 5198495190) := by decide +kernel
private theorem hst_Up_11_3_28_17 : statsWU 218 65 31 = (208880, 26057360, 8798976, 3875532640) := by decide +kernel
private def ivs_Up_11_3_28 : List AQInterval := [⟨17,223,2,3641177,4177189,419565325,246888190,0⟩,⟨6,233,2,4177190,4639392,0,0,0⟩,⟨6,238,2,4639393,4770000,0,0,0⟩]
private def mask_Up_11_3_28 (i : Nat) : Bool := (i == 6) || ((i == 17))
private def pSt_Up_11_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (256410, 33506016, 11798412, 5198495190)
  | 17 => (208880, 26057360, 8798976, 3875532640)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_28 : checkProfileFor 3301 true 28 11 3 ivs_Up_11_3_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_28) (mask := mask_Up_11_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => subst hi; exact hyWU_185.symm)
    (by intro i hi; unfold mask_Up_11_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_3_28_6.symm | inr hi => subst hi; exact hst_Up_11_3_28_17.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_29_6 : statsWU 226 71 35 = (255078, 33203652, 11735586, 5129858562) := by decide +kernel
private def ivs_Up_11_3_29 : List AQInterval := [⟨6,231,2,3772248,4395611,11819482770,11611014100,0⟩,⟨6,236,2,4395612,4770000,0,0,0⟩]
private def mask_Up_11_3_29 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (255078, 33203652, 11735586, 5129858562)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_29 : checkProfileFor 3301 true 29 11 3 ivs_Up_11_3_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_29) (mask := mask_Up_11_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_154.symm)
    (by intro i hi; unfold mask_Up_11_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_3_29_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_30_6 : statsWU 225 71 35 = (253746, 32902620, 11672760, 5061825330) := by decide +kernel
private def ivs_Up_11_3_30 : List AQInterval := [⟨6,232,2,3903319,4438747,12398479356,12188502086,0⟩,⟨6,236,2,4438748,4770000,0,0,0⟩]
private def mask_Up_11_3_30 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (253746, 32902620, 11672760, 5061825330)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_30 : checkProfileFor 3301 true 30 11 3 ivs_Up_11_3_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_30) (mask := mask_Up_11_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_154.symm)
    (by intro i hi; unfold mask_Up_11_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_3_30_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_31_6 : statsWU 224 71 35 = (252414, 32602920, 11609934, 4994392830) := by decide +kernel
private def ivs_Up_11_3_31 : List AQInterval := [⟨6,234,2,4034390,4611571,6404479356,6196088498,0⟩,⟨6,238,2,4611572,4770000,0,0,0⟩]
private def mask_Up_11_3_31 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (252414, 32602920, 11609934, 4994392830)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_31 : checkProfileFor 3301 true 31 11 3 ivs_Up_11_3_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_31) (mask := mask_Up_11_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_154.symm)
    (by intro i hi; unfold mask_Up_11_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_3_31_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_32_6 : statsWU 223 71 35 = (251082, 32304552, 11547108, 4927558398) := by decide +kernel
private def ivs_Up_11_3_32 : List AQInterval := [⟨6,235,2,4165461,4723366,0,0,0⟩,⟨6,240,2,4723367,4770000,0,0,0⟩]
private def mask_Up_11_3_32 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (251082, 32304552, 11547108, 4927558398)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_32 : checkProfileFor 3301 true 32 11 3 ivs_Up_11_3_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_32) (mask := mask_Up_11_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_154.symm)
    (by intro i hi; unfold mask_Up_11_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_3_32_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_33_6 : statsWU 222 71 35 = (249750, 32007516, 11484282, 4861319370) := by decide +kernel
private def ivs_Up_11_3_33 : List AQInterval := [⟨6,237,2,4296532,4770000,917475954,709186728,0⟩]
private def mask_Up_11_3_33 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (249750, 32007516, 11484282, 4861319370)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_33 : checkProfileFor 3301 true 33 11 3 ivs_Up_11_3_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_33) (mask := mask_Up_11_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_154.symm)
    (by intro i hi; unfold mask_Up_11_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_3_33_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_3_34_6 : statsWU 221 71 35 = (248418, 31711812, 11421456, 4795673082) := by decide +kernel
private def ivs_Up_11_3_34 : List AQInterval := [⟨6,239,2,4427603,4770000,0,0,0⟩]
private def mask_Up_11_3_34 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (248418, 31711812, 11421456, 4795673082)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_3_34 : checkProfileFor 3301 true 34 11 3 ivs_Up_11_3_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_3) (ySt := yStLit) (pSt := pSt_Up_11_3_34) (mask := mask_Up_11_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_154.symm)
    (by intro i hi; unfold mask_Up_11_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_3_34_6.symm)
    (by decide +kernel)

theorem groupUp_11_3_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 11 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_Up_11_3_8, hpr_Up_11_3_8⟩
  | 9 => exact ⟨ivs_Up_11_3_9, hpr_Up_11_3_9⟩
  | 10 => exact ⟨ivs_Up_11_3_10, hpr_Up_11_3_10⟩
  | 11 => exact ⟨ivs_Up_11_3_11, hpr_Up_11_3_11⟩
  | 12 => exact ⟨ivs_Up_11_3_12, hpr_Up_11_3_12⟩
  | 13 => exact ⟨ivs_Up_11_3_13, hpr_Up_11_3_13⟩
  | 14 => exact ⟨ivs_Up_11_3_14, hpr_Up_11_3_14⟩
  | 15 => exact ⟨ivs_Up_11_3_15, hpr_Up_11_3_15⟩
  | 16 => exact ⟨ivs_Up_11_3_16, hpr_Up_11_3_16⟩
  | 17 => exact ⟨ivs_Up_11_3_17, hpr_Up_11_3_17⟩
  | 18 => exact ⟨ivs_Up_11_3_18, hpr_Up_11_3_18⟩
  | 19 => exact ⟨ivs_Up_11_3_19, hpr_Up_11_3_19⟩
  | 20 => exact ⟨ivs_Up_11_3_20, hpr_Up_11_3_20⟩
  | 21 => exact ⟨ivs_Up_11_3_21, hpr_Up_11_3_21⟩
  | 22 => exact ⟨ivs_Up_11_3_22, hpr_Up_11_3_22⟩
  | 23 => exact ⟨ivs_Up_11_3_23, hpr_Up_11_3_23⟩
  | 24 => exact ⟨ivs_Up_11_3_24, hpr_Up_11_3_24⟩
  | 25 => exact ⟨ivs_Up_11_3_25, hpr_Up_11_3_25⟩
  | 26 => exact ⟨ivs_Up_11_3_26, hpr_Up_11_3_26⟩
  | 27 => exact ⟨ivs_Up_11_3_27, hpr_Up_11_3_27⟩
  | 28 => exact ⟨ivs_Up_11_3_28, hpr_Up_11_3_28⟩
  | 29 => exact ⟨ivs_Up_11_3_29, hpr_Up_11_3_29⟩
  | 30 => exact ⟨ivs_Up_11_3_30, hpr_Up_11_3_30⟩
  | 31 => exact ⟨ivs_Up_11_3_31, hpr_Up_11_3_31⟩
  | 32 => exact ⟨ivs_Up_11_3_32, hpr_Up_11_3_32⟩
  | 33 => exact ⟨ivs_Up_11_3_33, hpr_Up_11_3_33⟩
  | 34 => exact ⟨ivs_Up_11_3_34, hpr_Up_11_3_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
