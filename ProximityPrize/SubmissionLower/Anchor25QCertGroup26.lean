import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Hi_10_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB184, yT184)
  | 3 => (yB222, yT222)
  | 4 => (yB255, yT255)
  | 6 => (yB144, yT144)
  | 8 => (yB279, yT279)
  | 15 => (yB183, yT183)
  | 16 => (yB195, yT195)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_10_1_9_0 : statsWU 221 65 32 = (212619, 26844598, 8968333, 4045381846) := by decide +kernel
private theorem hst_Hi_10_1_9_3 : statsWU 207 59 32 = (166005, 19558055, 6357790, 2757840755) := by decide +kernel
private theorem hst_Hi_10_1_9_4 : statsWU 201 53 28 = (132678, 15044526, 4570650, 2054785824) := by decide +kernel
private theorem hst_Hi_10_1_9_8 : statsWU 186 48 24 = (101875, 10664375, 3178700, 1347195625) := by decide +kernel
private def ivs_Hi_10_1_9 : List AQInterval := [⟨0,194,3,1156529,1616224,12425398465,12183300322,0⟩,⟨0,196,3,1616225,1798527,0,0,0⟩,⟨8,163,2,1798528,2193636,2791299361,2710906861,0⟩,⟨4,178,2,2193637,2599067,5296243845,5193148503,0⟩,⟨4,183,2,2599068,2972646,0,0,0⟩,⟨3,191,2,2972647,3365186,3157188230,3032579855,0⟩,⟨0,206,2,3365187,3881321,19969114442,19810762655,0⟩,⟨0,170,0,3881322,4770000,0,0,0⟩]
private def mask_Hi_10_1_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212619, 26844598, 8968333, 4045381846)
  | 3 => (166005, 19558055, 6357790, 2757840755)
  | 4 => (132678, 15044526, 4570650, 2054785824)
  | 8 => (101875, 10664375, 3178700, 1347195625)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_9 : checkProfileFor 0 true 9 10 1 ivs_Hi_10_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_9) (mask := mask_Hi_10_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_255.symm | inr hi => subst hi; exact hyWU_279.symm)
    (by intro i hi; unfold mask_Hi_10_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_1_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_1_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_1_9_4.symm | inr hi => subst hi; exact hst_Hi_10_1_9_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_10_0 : statsWU 220 65 32 = (211497, 26596636, 8919900, 3990582244) := by decide +kernel
private theorem hst_Hi_10_1_10_3 : statsWU 206 59 32 = (165075, 19365545, 6321365, 2717991185) := by decide +kernel
private theorem hst_Hi_10_1_10_4 : statsWU 200 53 28 = (131922, 14892570, 4544064, 2024242668) := by decide +kernel
private theorem hst_Hi_10_1_10_8 : statsWU 185 48 24 = (101250, 10548125, 3158800, 1325573125) := by decide +kernel
private def ivs_Hi_10_1_10 : List AQInterval := [⟨0,196,3,1287600,1750529,5394902641,5156323109,0⟩,⟨8,163,2,1750530,2135578,5980295862,5897670237,0⟩,⟨4,178,2,2135579,2534663,9274239693,9168443163,0⟩,⟨4,182,2,2534664,2908413,0,0,0⟩,⟨3,191,2,2908414,3357864,3157188230,3032579855,0⟩,⟨0,206,2,3357865,3849409,19969114442,19810762655,0⟩,⟨0,169,0,3849410,4770000,0,0,0⟩]
private def mask_Hi_10_1_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211497, 26596636, 8919900, 3990582244)
  | 3 => (165075, 19365545, 6321365, 2717991185)
  | 4 => (131922, 14892570, 4544064, 2024242668)
  | 8 => (101250, 10548125, 3158800, 1325573125)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_10 : checkProfileFor 0 true 10 10 1 ivs_Hi_10_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_10) (mask := mask_Hi_10_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_255.symm | inr hi => subst hi; exact hyWU_279.symm)
    (by intro i hi; unfold mask_Hi_10_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_1_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_1_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_1_10_4.symm | inr hi => subst hi; exact hst_Hi_10_1_10_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_11_0 : statsWU 219 65 32 = (210375, 26349796, 8871467, 3936277444) := by decide +kernel
private theorem hst_Hi_10_1_11_3 : statsWU 205 59 32 = (164145, 19173965, 6284940, 2678525705) := by decide +kernel
private theorem hst_Hi_10_1_11_4 : statsWU 199 53 28 = (131166, 14741370, 4517478, 1994002668) := by decide +kernel
private theorem hst_Hi_10_1_11_8 : statsWU 184 48 24 = (100625, 10432500, 3138900, 1304182500) := by decide +kernel
private def ivs_Hi_10_1_11 : List AQInterval := [⟨0,198,3,1418671,1792622,5771394310,5529407724,0⟩,⟨8,163,2,1792623,2182189,2791299361,2710906861,0⟩,⟨4,178,2,2182190,2585982,5296243845,5193148503,0⟩,⟨4,183,2,2585983,2959880,0,0,0⟩,⟨3,191,2,2959881,3350638,3157188230,3032579855,0⟩,⟨0,205,2,3350639,3763938,19193617291,19036601806,0⟩,⟨0,168,0,3763939,4770000,0,0,0⟩]
private def mask_Hi_10_1_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210375, 26349796, 8871467, 3936277444)
  | 3 => (164145, 19173965, 6284940, 2678525705)
  | 4 => (131166, 14741370, 4517478, 1994002668)
  | 8 => (100625, 10432500, 3138900, 1304182500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_11 : checkProfileFor 0 true 11 10 1 ivs_Hi_10_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_11) (mask := mask_Hi_10_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_255.symm | inr hi => subst hi; exact hyWU_279.symm)
    (by intro i hi; unfold mask_Hi_10_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_1_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_1_11_4.symm | inr hi => subst hi; exact hst_Hi_10_1_11_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_12_0 : statsWU 218 65 32 = (209253, 26104078, 8823034, 3882465202) := by decide +kernel
private theorem hst_Hi_10_1_12_3 : statsWU 204 59 32 = (163215, 18983315, 6248515, 2639442455) := by decide +kernel
private theorem hst_Hi_10_1_12_4 : statsWU 198 53 28 = (130410, 14590926, 4490892, 1964064312) := by decide +kernel
private def ivs_Hi_10_1_12 : List AQInterval := [⟨0,200,3,1549742,1896391,0,0,0⟩,⟨4,175,2,1896392,2277374,12383741766,12277945236,0⟩,⟨4,179,2,2277375,2640832,5579741766,5475746028,0⟩,⟨4,183,2,2640833,2953643,0,0,0⟩,⟨3,191,2,2953644,3342796,3157188230,3032579855,0⟩,⟨0,205,2,3342797,3755190,19193617291,19036601806,0⟩,⟨0,210,2,3755191,4206099,9871114442,9715435259,0⟩,⟨0,169,0,4206100,4770000,0,0,0⟩]
private def mask_Hi_10_1_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209253, 26104078, 8823034, 3882465202)
  | 3 => (163215, 18983315, 6248515, 2639442455)
  | 4 => (130410, 14590926, 4490892, 1964064312)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_12 : checkProfileFor 0 true 12 10 1 ivs_Hi_10_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_12) (mask := mask_Hi_10_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => subst hi; exact hyWU_255.symm)
    (by intro i hi; unfold mask_Hi_10_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_1_12_3.symm | inr hi => subst hi; exact hst_Hi_10_1_12_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_13_0 : statsWU 217 65 32 = (208131, 25859482, 8774601, 3829143274) := by decide +kernel
private theorem hst_Hi_10_1_13_3 : statsWU 203 59 32 = (162285, 18793595, 6212090, 2600739575) := by decide +kernel
private theorem hst_Hi_10_1_13_4 : statsWU 197 53 28 = (129654, 14441238, 4464306, 1934426088) := by decide +kernel
private def ivs_Hi_10_1_13 : List AQInterval := [⟨0,203,3,1680813,1899874,0,0,0⟩,⟨4,175,2,1899875,2270639,12383741766,12277945236,0⟩,⟨4,179,2,2270640,2634609,5579741766,5475746028,0⟩,⟨4,183,2,2634610,2947282,0,0,0⟩,⟨3,191,2,2947283,3334974,3157188230,3032579855,0⟩,⟨0,205,2,3334975,3745737,19193617291,19036601806,0⟩,⟨0,210,2,3745738,4198434,9871114442,9715435259,0⟩,⟨0,168,0,4198435,4770000,0,0,0⟩]
private def mask_Hi_10_1_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208131, 25859482, 8774601, 3829143274)
  | 3 => (162285, 18793595, 6212090, 2600739575)
  | 4 => (129654, 14441238, 4464306, 1934426088)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_13 : checkProfileFor 0 true 13 10 1 ivs_Hi_10_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_13) (mask := mask_Hi_10_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => subst hi; exact hyWU_255.symm)
    (by intro i hi; unfold mask_Hi_10_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_1_13_3.symm | inr hi => subst hi; exact hst_Hi_10_1_13_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_14_0 : statsWU 216 65 32 = (207009, 25616008, 8726168, 3776309416) := by decide +kernel
private theorem hst_Hi_10_1_14_3 : statsWU 202 59 32 = (161355, 18604805, 6175665, 2562415205) := by decide +kernel
private theorem hst_Hi_10_1_14_4 : statsWU 196 53 28 = (128898, 14292306, 4437720, 1905086484) := by decide +kernel
private theorem hst_Hi_10_1_14_8 : statsWU 181 48 24 = (98750, 10089375, 3079200, 1241389375) := by decide +kernel
private def ivs_Hi_10_1_14 : List AQInterval := [⟨8,165,2,1811884,2281365,3166295862,3084415009,0⟩,⟨4,179,2,2281366,2628488,5579741766,5475746028,0⟩,⟨4,183,2,2628489,2940569,0,0,0⟩,⟨3,191,2,2940570,3327261,3157188230,3032579855,0⟩,⟨0,205,2,3327262,3736400,19193617291,19036601806,0⟩,⟨0,210,2,3736401,4190858,9871114442,9715435259,0⟩,⟨0,215,2,4190859,4608295,0,0,0⟩,⟨0,169,0,4608296,4770000,0,0,0⟩]
private def mask_Hi_10_1_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207009, 25616008, 8726168, 3776309416)
  | 3 => (161355, 18604805, 6175665, 2562415205)
  | 4 => (128898, 14292306, 4437720, 1905086484)
  | 8 => (98750, 10089375, 3079200, 1241389375)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_14 : checkProfileFor 0 true 14 10 1 ivs_Hi_10_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_14) (mask := mask_Hi_10_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_255.symm | inr hi => subst hi; exact hyWU_279.symm)
    (by intro i hi; unfold mask_Hi_10_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_1_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_1_14_4.symm | inr hi => subst hi; exact hst_Hi_10_1_14_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_15_0 : statsWU 215 65 32 = (205887, 25373656, 8677735, 3723961384) := by decide +kernel
private theorem hst_Hi_10_1_15_3 : statsWU 201 59 32 = (160425, 18416945, 6139240, 2524467485) := by decide +kernel
private theorem hst_Hi_10_1_15_4 : statsWU 195 53 28 = (128142, 14144130, 4411134, 1876043988) := by decide +kernel
private def ivs_Hi_10_1_15 : List AQInterval := [⟨4,178,2,1942955,2425442,13237235566,13128751743,0⟩,⟨4,181,2,2425443,2792346,2177741766,2074646424,0⟩,⟨3,189,2,2792347,3137586,7340688230,7214972622,0⟩,⟨3,193,2,3137587,3479912,0,0,0⟩,⟨0,207,2,3479913,3930466,14144617291,13988938108,0⟩,⟨0,212,2,3930467,4367023,4822114442,4667771561,0⟩,⟨0,217,2,4367024,4708280,0,0,0⟩,⟨0,169,0,4708281,4770000,0,0,0⟩]
private def mask_Hi_10_1_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205887, 25373656, 8677735, 3723961384)
  | 3 => (160425, 18416945, 6139240, 2524467485)
  | 4 => (128142, 14144130, 4411134, 1876043988)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_15 : checkProfileFor 0 true 15 10 1 ivs_Hi_10_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_15) (mask := mask_Hi_10_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => subst hi; exact hyWU_255.symm)
    (by intro i hi; unfold mask_Hi_10_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_1_15_3.symm | inr hi => subst hi; exact hst_Hi_10_1_15_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_16_0 : statsWU 214 65 32 = (204765, 25132426, 8629302, 3672096934) := by decide +kernel
private theorem hst_Hi_10_1_16_3 : statsWU 200 59 32 = (159495, 18230015, 6102815, 2486894555) := by decide +kernel
private theorem hst_Hi_10_1_16_4 : statsWU 194 53 28 = (127386, 13996710, 4384548, 1847297088) := by decide +kernel
private def ivs_Hi_10_1_16 : List AQInterval := [⟨4,179,2,2074026,2549730,9545737626,9439048640,0⟩,⟨4,182,2,2549731,2869922,0,0,0⟩,⟨3,190,2,2869923,3248646,2674190698,2550689953,0⟩,⟨3,195,2,3248647,3591302,0,0,0⟩,⟨0,208,2,3591303,4051262,8335120150,8182113571,0⟩,⟨0,214,2,4051263,4533710,0,0,0⟩,⟨0,219,2,4533711,4770000,0,0,0⟩]
private def mask_Hi_10_1_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204765, 25132426, 8629302, 3672096934)
  | 3 => (159495, 18230015, 6102815, 2486894555)
  | 4 => (127386, 13996710, 4384548, 1847297088)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_16 : checkProfileFor 0 true 16 10 1 ivs_Hi_10_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_16) (mask := mask_Hi_10_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => subst hi; exact hyWU_255.symm)
    (by intro i hi; unfold mask_Hi_10_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_1_16_3.symm | inr hi => subst hi; exact hst_Hi_10_1_16_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_17_0 : statsWU 213 65 32 = (203643, 24892318, 8580869, 3620713822) := by decide +kernel
private theorem hst_Hi_10_1_17_3 : statsWU 199 59 32 = (158565, 18044015, 6066390, 2449694555) := by decide +kernel
private theorem hst_Hi_10_1_17_4 : statsWU 193 53 28 = (126630, 13850046, 4357962, 1818844272) := by decide +kernel
private def ivs_Hi_10_1_17 : List AQInterval := [⟨4,180,2,2205097,2665826,5857239693,5752347529,0⟩,⟨4,184,2,2665827,2974459,0,0,0⟩,⟨3,191,2,2974460,3304819,3151188230,3026581443,0⟩,⟨3,195,2,3304820,3583990,0,0,0⟩,⟨0,208,2,3583991,3975528,14914114442,14757100545,0⟩,⟨0,213,2,3975529,4462224,0,0,0⟩,⟨0,219,2,4462225,4770000,0,0,0⟩]
private def mask_Hi_10_1_17 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203643, 24892318, 8580869, 3620713822)
  | 3 => (158565, 18044015, 6066390, 2449694555)
  | 4 => (126630, 13850046, 4357962, 1818844272)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_17 : checkProfileFor 0 true 17 10 1 ivs_Hi_10_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_17) (mask := mask_Hi_10_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => subst hi; exact hyWU_255.symm)
    (by intro i hi; unfold mask_Hi_10_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_1_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_1_17_3.symm | inr hi => subst hi; exact hst_Hi_10_1_17_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_18_0 : statsWU 212 65 32 = (202521, 24653332, 8532436, 3569809804) := by decide +kernel
private theorem hst_Hi_10_1_18_3 : statsWU 198 59 32 = (157635, 17858945, 6029965, 2412865625) := by decide +kernel
private theorem hst_Hi_10_1_18_4 : statsWU 192 53 28 = (125874, 13704138, 4331376, 1790684028) := by decide +kernel
private def ivs_Hi_10_1_18 : List AQInterval := [⟨4,182,2,2336168,2827131,2455239693,2351247925,0⟩,⟨3,190,2,2827132,3174088,7784685770,7657876030,0⟩,⟨3,194,2,3174089,3518590,0,0,0⟩,⟨0,207,2,3518591,3904816,14138617291,13982939696,0⟩,⟨0,212,2,3904817,4344443,4820614442,4666271958,0⟩,⟨0,217,2,4344444,4685359,0,0,0⟩,⟨0,222,2,4685360,4770000,0,0,0⟩]
private def mask_Hi_10_1_18 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202521, 24653332, 8532436, 3569809804)
  | 3 => (157635, 17858945, 6029965, 2412865625)
  | 4 => (125874, 13704138, 4331376, 1790684028)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_18 : checkProfileFor 0 true 18 10 1 ivs_Hi_10_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_18) (mask := mask_Hi_10_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => subst hi; exact hyWU_255.symm)
    (by intro i hi; unfold mask_Hi_10_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_1_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_1_18_3.symm | inr hi => subst hi; exact hst_Hi_10_1_18_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_19_0 : statsWU 211 65 32 = (201399, 24415468, 8484003, 3519382636) := by decide +kernel
private theorem hst_Hi_10_1_19_3 : statsWU 197 59 32 = (156705, 17674805, 5993540, 2376405905) := by decide +kernel
private theorem hst_Hi_10_1_19_4 : statsWU 191 53 28 = (125118, 13558986, 4304790, 1762814844) := by decide +kernel
private def ivs_Hi_10_1_19 : List AQInterval := [⟨4,183,2,2467239,2868929,2719237626,2614355387,0⟩,⟨3,190,2,2868930,3224738,2659190698,2535693923,0⟩,⟨3,195,2,3224739,3567714,0,0,0⟩,⟨0,208,2,3567715,3958249,14890114442,14733106897,0⟩,⟨0,212,2,3958250,4379896,0,0,0⟩,⟨0,217,2,4379897,4677357,0,0,0⟩,⟨0,221,2,4677358,4770000,0,0,0⟩]
private def mask_Hi_10_1_19 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201399, 24415468, 8484003, 3519382636)
  | 3 => (156705, 17674805, 5993540, 2376405905)
  | 4 => (125118, 13558986, 4304790, 1762814844)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_19 : checkProfileFor 0 true 19 10 1 ivs_Hi_10_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_19) (mask := mask_Hi_10_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => subst hi; exact hyWU_255.symm)
    (by intro i hi; unfold mask_Hi_10_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_1_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_1_19_3.symm | inr hi => subst hi; exact hst_Hi_10_1_19_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_20_0 : statsWU 210 65 32 = (200277, 24178726, 8435570, 3469430074) := by decide +kernel
private theorem hst_Hi_10_1_20_3 : statsWU 196 59 32 = (155775, 17491595, 5957115, 2340313535) := by decide +kernel
private theorem hst_Hi_10_1_20_4 : statsWU 190 53 28 = (124362, 13414590, 4278204, 1735235208) := by decide +kernel
private def ivs_Hi_10_1_20 : List AQInterval := [⟨4,185,2,2598310,3002658,0,0,0⟩,⟨3,192,2,3002659,3340064,3568185770,3442491997,0⟩,⟨3,196,2,3340065,3610496,0,0,0⟩,⟨0,208,2,3610497,4018470,8329120150,8176115159,0⟩,⟨0,213,2,4018471,4439260,0,0,0⟩,⟨0,218,2,4439261,4718547,0,0,0⟩,⟨0,222,2,4718548,4770000,0,0,0⟩]
private def mask_Hi_10_1_20 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200277, 24178726, 8435570, 3469430074)
  | 3 => (155775, 17491595, 5957115, 2340313535)
  | 4 => (124362, 13414590, 4278204, 1735235208)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_20 : checkProfileFor 0 true 20 10 1 ivs_Hi_10_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_20) (mask := mask_Hi_10_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => subst hi; exact hyWU_255.symm)
    (by intro i hi; unfold mask_Hi_10_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_1_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_1_20_3.symm | inr hi => subst hi; exact hst_Hi_10_1_20_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_21_0 : statsWU 209 65 32 = (199155, 23943106, 8387137, 3419949874) := by decide +kernel
private theorem hst_Hi_10_1_21_3 : statsWU 195 59 32 = (154845, 17309315, 5920690, 2304586655) := by decide +kernel
private def ivs_Hi_10_1_21 : List AQInterval := [⟨3,191,2,2729381,3207394,8098183319,7970317559,0⟩,⟨3,194,2,3207395,3494506,0,0,0⟩,⟨0,207,2,3494507,3878865,14092117291,13936452003,0⟩,⟨0,211,2,3878866,4263028,4031617291,3878614682,0⟩,⟨0,216,2,4263029,4609865,0,0,0⟩,⟨0,221,2,4609866,4770000,0,0,0⟩]
private def mask_Hi_10_1_21 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_10_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199155, 23943106, 8387137, 3419949874)
  | 3 => (154845, 17309315, 5920690, 2304586655)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_21 : checkProfileFor 0 true 21 10 1 ivs_Hi_10_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_21) (mask := mask_Hi_10_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => subst hi; exact hyWU_222.symm)
    (by intro i hi; unfold mask_Hi_10_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_1_21_0.symm | inr hi => subst hi; exact hst_Hi_10_1_21_3.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_22_0 : statsWU 208 65 32 = (198033, 23708608, 8338704, 3370939792) := by decide +kernel
private theorem hst_Hi_10_1_22_3 : statsWU 194 59 32 = (153915, 17127965, 5884265, 2269223405) := by decide +kernel
private def ivs_Hi_10_1_22 : List AQInterval := [⟨3,193,2,2860452,3290570,8861678447,8731676430,0⟩,⟨3,195,2,3290571,3543144,0,0,0⟩,⟨0,208,2,3543145,3933557,14794114442,14637132305,0⟩,⟨0,212,2,3933558,4313585,4769614442,4615285456,0⟩,⟨0,217,2,4313586,4653789,0,0,0⟩,⟨0,221,2,4653790,4770000,0,0,0⟩]
private def mask_Hi_10_1_22 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_10_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198033, 23708608, 8338704, 3370939792)
  | 3 => (153915, 17127965, 5884265, 2269223405)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_22 : checkProfileFor 0 true 22 10 1 ivs_Hi_10_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_22) (mask := mask_Hi_10_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => subst hi; exact hyWU_222.symm)
    (by intro i hi; unfold mask_Hi_10_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_1_22_0.symm | inr hi => subst hi; exact hst_Hi_10_1_22_3.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_23_0 : statsWU 207 65 32 = (196911, 23475232, 8290271, 3322397584) := by decide +kernel
private theorem hst_Hi_10_1_23_3 : statsWU 193 59 32 = (152985, 16947545, 5847840, 2234221925) := by decide +kernel
private def ivs_Hi_10_1_23 : List AQInterval := [⟨3,194,2,2991523,3417158,4255180878,4127363155,0⟩,⟨0,206,2,3417159,3790718,13300120150,13145799501,0⟩,⟨0,211,2,3790719,4247746,3994117291,3841124607,0⟩,⟨0,216,2,4247747,4594416,0,0,0⟩,⟨0,220,2,4594417,4770000,0,0,0⟩]
private def mask_Hi_10_1_23 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_10_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (196911, 23475232, 8290271, 3322397584)
  | 3 => (152985, 16947545, 5847840, 2234221925)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_23 : checkProfileFor 0 true 23 10 1 ivs_Hi_10_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_23) (mask := mask_Hi_10_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => subst hi; exact hyWU_222.symm)
    (by intro i hi; unfold mask_Hi_10_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_1_23_0.symm | inr hi => subst hi; exact hst_Hi_10_1_23_3.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_24_0 : statsWU 206 65 32 = (195789, 23242978, 8241838, 3274321006) := by decide +kernel
private theorem hst_Hi_10_1_24_3 : statsWU 192 59 32 = (152055, 16768055, 5811415, 2199580355) := by decide +kernel
private def ivs_Hi_10_1_24 : List AQInterval := [⟨3,196,2,3122594,3575830,70180878,0,0⟩,⟨0,208,2,3575831,3916616,14672614442,14515664462,0⟩,⟨0,212,2,3916617,4298985,4696114442,4541804909,0⟩,⟨0,216,2,4298986,4586753,0,0,0⟩,⟨0,220,2,4586754,4770000,0,0,0⟩]
private def mask_Hi_10_1_24 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_10_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (195789, 23242978, 8241838, 3274321006)
  | 3 => (152055, 16768055, 5811415, 2199580355)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_24 : checkProfileFor 0 true 24 10 1 ivs_Hi_10_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_24) (mask := mask_Hi_10_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => subst hi; exact hyWU_222.symm)
    (by intro i hi; unfold mask_Hi_10_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_1_24_0.symm | inr hi => subst hi; exact hst_Hi_10_1_24_3.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_25_0 : statsWU 205 65 32 = (194667, 23011846, 8193405, 3226707814) := by decide +kernel
private theorem hst_Hi_10_1_25_3 : statsWU 191 59 32 = (151125, 16589495, 5774990, 2165296835) := by decide +kernel
private def ivs_Hi_10_1_25 : List AQInterval := [⟨3,197,2,3253665,3608392,0,0,0⟩,⟨0,208,2,3608393,3975544,8209120150,8056146919,0⟩,⟨0,213,2,3975545,4400501,0,0,0⟩,⟨0,218,2,4400502,4676390,0,0,0⟩,⟨0,221,2,4676391,4770000,0,0,0⟩]
private def mask_Hi_10_1_25 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_10_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (194667, 23011846, 8193405, 3226707814)
  | 3 => (151125, 16589495, 5774990, 2165296835)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_25 : checkProfileFor 0 true 25 10 1 ivs_Hi_10_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_25) (mask := mask_Hi_10_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => subst hi; exact hyWU_222.symm)
    (by intro i hi; unfold mask_Hi_10_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_1_25_0.symm | inr hi => subst hi; exact hst_Hi_10_1_25_3.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_26_0 : statsWU 204 65 32 = (193545, 22781836, 8144972, 3179555764) := by decide +kernel
private theorem hst_Hi_10_1_26_3 : statsWU 190 59 32 = (150195, 16411865, 5738565, 2131369505) := by decide +kernel
private def ivs_Hi_10_1_26 : List AQInterval := [⟨3,199,2,3384736,3647127,0,0,0⟩,⟨0,209,2,3647128,4034668,8848117291,8693839915,0⟩,⟨0,213,2,4034669,4391955,0,0,0⟩,⟨0,218,2,4391956,4667507,0,0,0⟩,⟨0,221,2,4667508,4770000,0,0,0⟩]
private def mask_Hi_10_1_26 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_10_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (193545, 22781836, 8144972, 3179555764)
  | 3 => (150195, 16411865, 5738565, 2131369505)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_26 : checkProfileFor 0 true 26 10 1 ivs_Hi_10_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_26) (mask := mask_Hi_10_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => subst hi; exact hyWU_222.symm)
    (by intro i hi; unfold mask_Hi_10_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_1_26_0.symm | inr hi => subst hi; exact hst_Hi_10_1_26_3.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_27_0 : statsWU 203 65 32 = (192423, 22552948, 8096539, 3132862612) := by decide +kernel
private def ivs_Hi_10_1_27 : List AQInterval := [⟨0,209,2,3515807,3949842,15028111603,14869940451,0⟩,⟨0,212,2,3949843,4315665,0,0,0⟩,⟨0,217,2,4315666,4611690,0,0,0⟩,⟨0,221,2,4611691,4769011,0,0,0⟩,⟨0,223,2,4769012,4770000,0,0,0⟩]
private def mask_Hi_10_1_27 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_10_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (192423, 22552948, 8096539, 3132862612)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_27 : checkProfileFor 0 true 27 10 1 ivs_Hi_10_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_27) (mask := mask_Hi_10_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_184.symm)
    (by intro i hi; unfold mask_Hi_10_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_1_27_0.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_28_0 : statsWU 202 65 32 = (191301, 22325182, 8048106, 3086626114) := by decide +kernel
private def ivs_Hi_10_1_28 : List AQInterval := [⟨0,211,2,3646878,4136500,9979111603,9822276753,0⟩,⟨0,215,2,4136501,4499889,0,0,0⟩,⟨0,219,2,4499890,4689608,0,0,0⟩,⟨0,221,2,4689609,4755465,0,0,0⟩,⟨0,222,2,4755466,4770000,0,0,0⟩]
private def mask_Hi_10_1_28 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_10_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (191301, 22325182, 8048106, 3086626114)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_28 : checkProfileFor 0 true 28 10 1 ivs_Hi_10_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_28) (mask := mask_Hi_10_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_184.symm)
    (by intro i hi; unfold mask_Hi_10_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_1_28_0.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_29_6 : statsWU 226 72 37 = (261479, 34097683, 12196458, 5271056593) := by decide +kernel
private theorem hst_Hi_10_1_29_16 : statsWU 217 63 33 = (196944, 24377408, 8053056, 3605504848) := by decide +kernel
private def ivs_Hi_10_1_29 : List AQInterval := [⟨16,223,2,3777949,4230854,1126096866,965754521,0⟩,⟨6,233,2,4230855,4671636,16580489630,16373484302,0⟩,⟨6,238,2,4671637,4770000,0,0,0⟩]
private def mask_Hi_10_1_29 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Hi_10_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (261479, 34097683, 12196458, 5271056593)
  | 16 => (196944, 24377408, 8053056, 3605504848)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_29 : checkProfileFor 0 true 29 10 1 ivs_Hi_10_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_29) (mask := mask_Hi_10_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_144.symm | inr hi => subst hi; exact hyWU_195.symm)
    (by intro i hi; unfold mask_Hi_10_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_1_29_6.symm | inr hi => subst hi; exact hst_Hi_10_1_29_16.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_30_6 : statsWU 225 72 37 = (260110, 33788289, 12130968, 5201133549) := by decide +kernel
private theorem hst_Hi_10_1_30_15 : statsWU 216 65 33 = (207009, 25616008, 8726168, 3776309416) := by decide +kernel
private def ivs_Hi_10_1_30 : List AQInterval := [⟨15,224,2,3909020,4309738,8708576806,8538263806,0⟩,⟨6,234,2,4309739,4770000,9494493075,9290730840,0⟩]
private def mask_Hi_10_1_30 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Hi_10_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (260110, 33788289, 12130968, 5201133549)
  | 15 => (207009, 25616008, 8726168, 3776309416)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_30 : checkProfileFor 0 true 30 10 1 ivs_Hi_10_1_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_30) (mask := mask_Hi_10_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_144.symm | inr hi => subst hi; exact hyWU_183.symm)
    (by intro i hi; unfold mask_Hi_10_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_1_30_6.symm | inr hi => subst hi; exact hst_Hi_10_1_30_15.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_31_6 : statsWU 224 72 37 = (258741, 33480264, 12065478, 5131827924) := by decide +kernel
private def ivs_Hi_10_1_31 : List AQInterval := [⟨6,232,2,4040091,4518881,23313986195,23103835039,0⟩,⟨6,237,2,4518882,4770000,4259489630,4055745260,0⟩]
private def mask_Hi_10_1_31 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_10_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (258741, 33480264, 12065478, 5131827924)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_31 : checkProfileFor 0 true 31 10 1 ivs_Hi_10_1_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_31) (mask := mask_Hi_10_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_144.symm)
    (by intro i hi; unfold mask_Hi_10_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_1_31_6.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_32_6 : statsWU 223 72 37 = (257372, 33173608, 11999988, 5063136980) := by decide +kernel
private def ivs_Hi_10_1_32 : List AQInterval := [⟨6,233,2,4171162,4648820,16281989630,16075063305,0⟩,⟨6,238,2,4648821,4770000,5085986195,4880659383,0⟩]
private def mask_Hi_10_1_32 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_10_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (257372, 33173608, 11999988, 5063136980)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_32 : checkProfileFor 0 true 32 10 1 ivs_Hi_10_1_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_32) (mask := mask_Hi_10_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_144.symm)
    (by intro i hi; unfold mask_Hi_10_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_1_32_6.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_33_6 : statsWU 222 72 37 = (256003, 32868321, 11934498, 4995057979) := by decide +kernel
private def ivs_Hi_10_1_33 : List AQInterval := [⟨6,235,2,4302233,4770000,10121489630,9916193784,0⟩]
private def mask_Hi_10_1_33 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_10_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (256003, 32868321, 11934498, 4995057979)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_33 : checkProfileFor 0 true 33 10 1 ivs_Hi_10_1_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_33) (mask := mask_Hi_10_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_144.symm)
    (by intro i hi; unfold mask_Hi_10_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_1_33_6.symm)
    (by decide +kernel)

private theorem hst_Hi_10_1_34_6 : statsWU 221 72 37 = (254634, 32564403, 11869008, 4927588183) := by decide +kernel
private def ivs_Hi_10_1_34 : List AQInterval := [⟨6,237,2,4433304,4770000,11678482770,11470051418,0⟩]
private def mask_Hi_10_1_34 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_10_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (254634, 32564403, 11869008, 4927588183)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_1_34 : checkProfileFor 0 true 34 10 1 ivs_Hi_10_1_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_1) (ySt := yStLit) (pSt := pSt_Hi_10_1_34) (mask := mask_Hi_10_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_144.symm)
    (by intro i hi; unfold mask_Hi_10_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_1_34_6.symm)
    (by decide +kernel)

theorem groupHi_10_1_ok (d : Nat) (hd1 : 9 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 10 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
  | 9 => exact ⟨ivs_Hi_10_1_9, hpr_Hi_10_1_9⟩
  | 10 => exact ⟨ivs_Hi_10_1_10, hpr_Hi_10_1_10⟩
  | 11 => exact ⟨ivs_Hi_10_1_11, hpr_Hi_10_1_11⟩
  | 12 => exact ⟨ivs_Hi_10_1_12, hpr_Hi_10_1_12⟩
  | 13 => exact ⟨ivs_Hi_10_1_13, hpr_Hi_10_1_13⟩
  | 14 => exact ⟨ivs_Hi_10_1_14, hpr_Hi_10_1_14⟩
  | 15 => exact ⟨ivs_Hi_10_1_15, hpr_Hi_10_1_15⟩
  | 16 => exact ⟨ivs_Hi_10_1_16, hpr_Hi_10_1_16⟩
  | 17 => exact ⟨ivs_Hi_10_1_17, hpr_Hi_10_1_17⟩
  | 18 => exact ⟨ivs_Hi_10_1_18, hpr_Hi_10_1_18⟩
  | 19 => exact ⟨ivs_Hi_10_1_19, hpr_Hi_10_1_19⟩
  | 20 => exact ⟨ivs_Hi_10_1_20, hpr_Hi_10_1_20⟩
  | 21 => exact ⟨ivs_Hi_10_1_21, hpr_Hi_10_1_21⟩
  | 22 => exact ⟨ivs_Hi_10_1_22, hpr_Hi_10_1_22⟩
  | 23 => exact ⟨ivs_Hi_10_1_23, hpr_Hi_10_1_23⟩
  | 24 => exact ⟨ivs_Hi_10_1_24, hpr_Hi_10_1_24⟩
  | 25 => exact ⟨ivs_Hi_10_1_25, hpr_Hi_10_1_25⟩
  | 26 => exact ⟨ivs_Hi_10_1_26, hpr_Hi_10_1_26⟩
  | 27 => exact ⟨ivs_Hi_10_1_27, hpr_Hi_10_1_27⟩
  | 28 => exact ⟨ivs_Hi_10_1_28, hpr_Hi_10_1_28⟩
  | 29 => exact ⟨ivs_Hi_10_1_29, hpr_Hi_10_1_29⟩
  | 30 => exact ⟨ivs_Hi_10_1_30, hpr_Hi_10_1_30⟩
  | 31 => exact ⟨ivs_Hi_10_1_31, hpr_Hi_10_1_31⟩
  | 32 => exact ⟨ivs_Hi_10_1_32, hpr_Hi_10_1_32⟩
  | 33 => exact ⟨ivs_Hi_10_1_33, hpr_Hi_10_1_33⟩
  | 34 => exact ⟨ivs_Hi_10_1_34, hpr_Hi_10_1_34⟩
  | _ + 35 => omega

private def pTbl_Up_9_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB179, yT179)
  | 3 => (yB217, yT217)
  | 4 => (yB250, yT250)
  | 8 => (yB276, yT276)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_9_2_7_0 : statsWU 223 66 31 = (220032, 28052832, 9406928, 4266669408) := by decide +kernel
private theorem hst_Up_9_2_7_3 : statsWU 209 60 31 = (172980, 20594230, 6737540, 2932693310) := by decide +kernel
private theorem hst_Up_9_2_7_4 : statsWU 203 54 27 = (138768, 15907164, 4871034, 2194772524) := by decide +kernel
private def ivs_Up_9_2_7 : List AQInterval := [⟨4,173,3,895888,1230062,0,0,0⟩,⟨3,179,3,1230063,1447515,2270526818,2082072506,0⟩,⟨3,183,3,1447516,1617919,0,0,0⟩,⟨0,195,3,1617920,1855477,9107432377,8879675462,0⟩,⟨0,199,3,1855478,2098703,2664928082,2437171167,0⟩,⟨0,204,3,2098704,2338895,0,0,0⟩,⟨0,208,3,2338896,2486165,0,0,0⟩,⟨4,181,2,2486166,2873817,14840741766,14734294950,0⟩,⟨0,168,0,2873818,4770000,0,0,0⟩]
private def mask_Up_9_2_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220032, 28052832, 9406928, 4266669408)
  | 3 => (172980, 20594230, 6737540, 2932693310)
  | 4 => (138768, 15907164, 4871034, 2194772524)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_7 : checkProfileFor 3301 true 7 9 2 ivs_Up_9_2_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_7) (mask := mask_Up_9_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => subst hi; exact hyWU_250.symm)
    (by intro i hi; unfold mask_Up_9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_7_3.symm | inr hi => subst hi; exact hst_Up_9_2_7_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_8_0 : statsWU 222 66 31 = (218880, 27795936, 9356512, 4209381600) := by decide +kernel
private theorem hst_Up_9_2_8_3 : statsWU 208 60 31 = (172019, 20393381, 6699255, 2890715869) := by decide +kernel
private theorem hst_Up_9_2_8_4 : statsWU 202 54 27 = (137984, 15748012, 4842936, 2162464668) := by decide +kernel
private def ivs_Up_9_2_8 : List AQInterval := [⟨3,180,3,1026959,1413313,8774512236,8578547478,0⟩,⟨3,182,3,1413314,1573975,0,0,0⟩,⟨0,195,3,1573976,1800547,17400919535,17165869333,0⟩,⟨0,199,3,1800548,2089335,2660428082,2432672358,0⟩,⟨0,204,3,2089336,2330195,0,0,0⟩,⟨0,208,3,2330196,2475898,0,0,0⟩,⟨4,181,2,2475899,2857599,14840741766,14734294950,0⟩,⟨3,190,2,2857600,3328610,21647685770,21517206956,0⟩,⟨0,169,0,3328611,4770000,0,0,0⟩]
private def mask_Up_9_2_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218880, 27795936, 9356512, 4209381600)
  | 3 => (172019, 20393381, 6699255, 2890715869)
  | 4 => (137984, 15748012, 4842936, 2162464668)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_8 : checkProfileFor 3301 true 8 9 2 ivs_Up_9_2_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_8) (mask := mask_Up_9_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => subst hi; exact hyWU_250.symm)
    (by intro i hi; unfold mask_Up_9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_8_3.symm | inr hi => subst hi; exact hst_Up_9_2_8_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_9_0 : statsWU 221 66 31 = (217728, 27540192, 9306096, 4152606432) := by decide +kernel
private theorem hst_Up_9_2_9_3 : statsWU 207 60 31 = (171058, 20193493, 6660970, 2849139165) := by decide +kernel
private theorem hst_Up_9_2_9_4 : statsWU 201 54 27 = (137200, 15589644, 4814838, 2130474332) := by decide +kernel
private theorem hst_Up_9_2_9_8 : statsWU 186 49 23 = (105300, 11047644, 3346688, 1396484712) := by decide +kernel
private def ivs_Up_9_2_9 : List AQInterval := [⟨3,182,3,1158030,1542556,2795515857,2602571078,0⟩,⟨0,194,3,1542557,1740158,16887923801,16654702975,0⟩,⟨0,198,3,1740159,1987871,10488919535,10255698709,0⟩,⟨0,202,3,1987872,2234590,0,0,0⟩,⟨0,206,3,2234591,2398275,0,0,0⟩,⟨8,169,2,2398276,2740910,3763299361,3682649605,0⟩,⟨4,184,2,2740911,3172199,7375243845,7271598261,0⟩,⟨0,203,2,3172200,3755847,37648117291,37486217515,0⟩,⟨0,170,0,3755848,4770000,0,0,0⟩]
private def mask_Up_9_2_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217728, 27540192, 9306096, 4152606432)
  | 3 => (171058, 20193493, 6660970, 2849139165)
  | 4 => (137200, 15589644, 4814838, 2130474332)
  | 8 => (105300, 11047644, 3346688, 1396484712)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_9 : checkProfileFor 3301 true 9 9 2 ivs_Up_9_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_9) (mask := mask_Up_9_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Up_9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_9_4.symm | inr hi => subst hi; exact hst_Up_9_2_9_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_10_0 : statsWU 220 66 31 = (216576, 27285600, 9255680, 4096341600) := by decide +kernel
private theorem hst_Up_9_2_10_3 : statsWU 206 60 31 = (170097, 19994566, 6622685, 2807961276) := by decide +kernel
private theorem hst_Up_9_2_10_4 : statsWU 200 54 27 = (136416, 15432060, 4786740, 2098799948) := by decide +kernel
private theorem hst_Up_9_2_10_8 : statsWU 185 49 23 = (104652, 10927116, 3325660, 1374066504) := by decide +kernel
private def ivs_Up_9_2_10 : List AQInterval := [⟨3,185,3,1289101,1644326,0,0,0⟩,⟨0,196,3,1644327,1879233,9521428082,9291856480,0⟩,⟨0,200,3,1879234,2118849,3099923801,2870352199,0⟩,⟨0,204,3,2118850,2311644,0,0,0⟩,⟨0,208,3,2311645,2453074,0,0,0⟩,⟨8,170,2,2453075,2790549,4051297609,3969876085,0⟩,⟨4,184,2,2790550,3162718,7375243845,7271598261,0⟩,⟨3,193,2,3162719,3618725,12364188230,12237143069,0⟩,⟨0,169,0,3618726,4770000,0,0,0⟩]
private def mask_Up_9_2_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216576, 27285600, 9255680, 4096341600)
  | 3 => (170097, 19994566, 6622685, 2807961276)
  | 4 => (136416, 15432060, 4786740, 2098799948)
  | 8 => (104652, 10927116, 3325660, 1374066504)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_10 : checkProfileFor 3301 true 10 9 2 ivs_Up_9_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_10) (mask := mask_Up_9_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Up_9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_10_4.symm | inr hi => subst hi; exact hst_Up_9_2_10_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_11_0 : statsWU 219 66 31 = (215424, 27032160, 9205264, 4040584800) := by decide +kernel
private theorem hst_Up_9_2_11_3 : statsWU 205 60 31 = (169136, 19796600, 6584400, 2767180280) := by decide +kernel
private theorem hst_Up_9_2_11_4 : statsWU 199 54 27 = (135632, 15275260, 4758642, 2067439948) := by decide +kernel
private theorem hst_Up_9_2_11_8 : statsWU 184 49 23 = (104004, 10807236, 3304632, 1351888704) := by decide +kernel
private def ivs_Up_9_2_11 : List AQInterval := [⟨3,187,3,1420172,1645144,0,0,0⟩,⟨0,196,3,1645145,1868918,9485428082,9255866008,0⟩,⟨0,200,3,1868919,2110014,3063923801,2834361727,0⟩,⟨0,204,3,2110015,2301884,0,0,0⟩,⟨0,207,3,2301885,2411154,0,0,0⟩,⟨8,169,2,2411155,2721215,3763299361,3682649605,0⟩,⟨4,184,2,2721216,3152454,7375243845,7271598261,0⟩,⟨3,193,2,3152455,3605313,12364188230,12237143069,0⟩,⟨0,168,0,3605314,4770000,0,0,0⟩]
private def mask_Up_9_2_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215424, 27032160, 9205264, 4040584800)
  | 3 => (169136, 19796600, 6584400, 2767180280)
  | 4 => (135632, 15275260, 4758642, 2067439948)
  | 8 => (104004, 10807236, 3304632, 1351888704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_11 : checkProfileFor 3301 true 11 9 2 ivs_Up_9_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_11) (mask := mask_Up_9_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Up_9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_11_4.symm | inr hi => subst hi; exact hst_Up_9_2_11_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_12_0 : statsWU 218 66 31 = (214272, 26779872, 9154848, 3985333728) := by decide +kernel
private theorem hst_Up_9_2_12_3 : statsWU 204 60 31 = (168175, 19599595, 6546115, 2726794255) := by decide +kernel
private theorem hst_Up_9_2_12_4 : statsWU 198 54 27 = (134848, 15119244, 4730544, 2036392764) := by decide +kernel
private theorem hst_Up_9_2_12_8 : statsWU 183 49 23 = (103356, 10688004, 3283604, 1329950016) := by decide +kernel
private def ivs_Up_9_2_12 : List AQInterval := [⟨0,199,3,1551243,1917362,18780902641,18538780281,0⟩,⟨0,201,3,1917363,2145035,3462919535,3231558257,0⟩,⟨0,205,3,2145036,2331428,0,0,0⟩,⟨8,169,2,2331429,2711541,3763299361,3682649605,0⟩,⟨4,184,2,2711542,3142339,7375243845,7271598261,0⟩,⟨3,193,2,3142340,3594784,12364188230,12237143069,0⟩,⟨0,208,2,3594785,4197262,21200620150,21044208502,0⟩,⟨0,170,0,4197263,4770000,0,0,0⟩]
private def mask_Up_9_2_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214272, 26779872, 9154848, 3985333728)
  | 3 => (168175, 19599595, 6546115, 2726794255)
  | 4 => (134848, 15119244, 4730544, 2036392764)
  | 8 => (103356, 10688004, 3283604, 1329950016)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_12 : checkProfileFor 3301 true 12 9 2 ivs_Up_9_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_12) (mask := mask_Up_9_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Up_9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_12_4.symm | inr hi => subst hi; exact hst_Up_9_2_12_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_13_0 : statsWU 217 66 31 = (213120, 26528736, 9104432, 3930586080) := by decide +kernel
private theorem hst_Up_9_2_13_3 : statsWU 203 60 31 = (167214, 19403551, 6507830, 2686801279) := by decide +kernel
private theorem hst_Up_9_2_13_4 : statsWU 197 54 27 = (134064, 14964012, 4702446, 2005656828) := by decide +kernel
private theorem hst_Up_9_2_13_8 : statsWU 182 49 23 = (102708, 10569420, 3262576, 1308249144) := by decide +kernel
private def ivs_Up_9_2_13 : List AQInterval := [⟨0,201,3,1682314,2067001,11447406837,11208891222,0⟩,⟨0,203,3,2067002,2240756,0,0,0⟩,⟨0,206,3,2240757,2354894,0,0,0⟩,⟨8,169,2,2354895,2702033,3763299361,3682649605,0⟩,⟨4,183,2,2702034,3065360,6973245929,6870534089,0⟩,⟨3,192,2,3065361,3519710,11741690698,11615790088,0⟩,⟨3,197,2,3519711,3964157,3715188230,3590432171,0⟩,⟨0,168,0,3964158,4770000,0,0,0⟩]
private def mask_Up_9_2_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213120, 26528736, 9104432, 3930586080)
  | 3 => (167214, 19403551, 6507830, 2686801279)
  | 4 => (134064, 14964012, 4702446, 2005656828)
  | 8 => (102708, 10569420, 3262576, 1308249144)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_13 : checkProfileFor 3301 true 13 9 2 ivs_Up_9_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_13) (mask := mask_Up_9_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Up_9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_13_4.symm | inr hi => subst hi; exact hst_Up_9_2_13_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_14_0 : statsWU 216 66 31 = (211968, 26278752, 9054016, 3876339552) := by decide +kernel
private theorem hst_Up_9_2_14_3 : statsWU 202 60 31 = (166253, 19208468, 6469545, 2647199430) := by decide +kernel
private theorem hst_Up_9_2_14_4 : statsWU 196 54 27 = (133280, 14809564, 4674348, 1975230572) := by decide +kernel
private theorem hst_Up_9_2_14_8 : statsWU 181 49 23 = (102060, 10451484, 3241548, 1286784792) := by decide +kernel
private def ivs_Up_9_2_14 : List AQInterval := [⟨0,203,3,1813385,2204099,4115411052,3880509328,0⟩,⟨0,206,3,2204100,2342886,0,0,0⟩,⟨8,169,2,2342887,2692685,3763299361,3682649605,0⟩,⟨4,183,2,2692686,3055387,6973245929,6870534089,0⟩,⟨4,187,2,3055388,3419261,0,0,0⟩,⟨3,196,2,3419262,3894441,3092690698,2969079190,0⟩,⟨0,211,2,3894442,4411735,16912117291,16755705643,0⟩,⟨0,169,0,4411736,4770000,0,0,0⟩]
private def mask_Up_9_2_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211968, 26278752, 9054016, 3876339552)
  | 3 => (166253, 19208468, 6469545, 2647199430)
  | 4 => (133280, 14809564, 4674348, 1975230572)
  | 8 => (102060, 10451484, 3241548, 1286784792)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_14 : checkProfileFor 3301 true 14 9 2 ivs_Up_9_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_14) (mask := mask_Up_9_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Up_9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_14_4.symm | inr hi => subst hi; exact hst_Up_9_2_14_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_15_0 : statsWU 215 66 31 = (210816, 26029920, 9003600, 3822591840) := by decide +kernel
private theorem hst_Up_9_2_15_3 : statsWU 201 60 31 = (165292, 19014346, 6431260, 2607986786) := by decide +kernel
private theorem hst_Up_9_2_15_4 : statsWU 195 54 27 = (132496, 14655900, 4646250, 1945112428) := by decide +kernel
private theorem hst_Up_9_2_15_8 : statsWU 180 49 23 = (101412, 10334196, 3220520, 1265555664) := by decide +kernel
private def ivs_Up_9_2_15 : List AQInterval := [⟨0,206,3,1944456,2269248,5123398465,4883232918,0⟩,⟨8,168,2,2269249,2560706,6967297609,6885104317,0⟩,⟨4,182,2,2560707,2917088,10903243845,10798664517,0⟩,⟨4,186,2,2917089,3296954,3847243845,3744532005,0⟩,⟨3,194,2,3296955,3694774,7417190698,7292434639,0⟩,⟨3,199,2,3694775,4115327,0,0,0⟩,⟨0,213,2,4115328,4593306,11728117291,11573077675,0⟩,⟨0,169,0,4593307,4770000,0,0,0⟩]
private def mask_Up_9_2_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210816, 26029920, 9003600, 3822591840)
  | 3 => (165292, 19014346, 6431260, 2607986786)
  | 4 => (132496, 14655900, 4646250, 1945112428)
  | 8 => (101412, 10334196, 3220520, 1265555664)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_15 : checkProfileFor 3301 true 15 9 2 ivs_Up_9_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_15) (mask := mask_Up_9_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Up_9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_15_4.symm | inr hi => subst hi; exact hst_Up_9_2_15_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_16_0 : statsWU 214 66 31 = (209664, 25782240, 8953184, 3769340640) := by decide +kernel
private theorem hst_Up_9_2_16_3 : statsWU 200 60 31 = (164331, 18821185, 6392975, 2569161425) := by decide +kernel
private theorem hst_Up_9_2_16_4 : statsWU 194 54 27 = (131712, 14503020, 4618152, 1915300828) := by decide +kernel
private theorem hst_Up_9_2_16_8 : statsWU 179 49 23 = (100764, 10217556, 3199492, 1244560464) := by decide +kernel
private def ivs_Up_9_2_16 : List AQInterval := [⟨0,208,3,2075527,2352895,0,0,0⟩,⟨8,169,2,2352896,2672165,3763299361,3682649605,0⟩,⟨4,183,2,2672166,2971417,11312741766,11207228694,0⟩,⟨4,187,2,2971418,3346218,4256741766,4153096182,0⟩,⟨3,195,2,3346219,3747309,8039688230,7913787620,0⟩,⟨0,209,2,3747310,4180077,22096117291,21938333611,0⟩,⟨0,214,2,4180078,4715142,5648620150,5496324598,0⟩,⟨0,169,0,4715143,4770000,0,0,0⟩]
private def mask_Up_9_2_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209664, 25782240, 8953184, 3769340640)
  | 3 => (164331, 18821185, 6392975, 2569161425)
  | 4 => (131712, 14503020, 4618152, 1915300828)
  | 8 => (100764, 10217556, 3199492, 1244560464)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_16 : checkProfileFor 3301 true 16 9 2 ivs_Up_9_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_16) (mask := mask_Up_9_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Up_9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_16_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_16_4.symm | inr hi => subst hi; exact hst_Up_9_2_16_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_17_0 : statsWU 213 66 31 = (208512, 25535712, 8902768, 3716583648) := by decide +kernel
private theorem hst_Up_9_2_17_3 : statsWU 199 60 31 = (163370, 18628985, 6354690, 2530721425) := by decide +kernel
private theorem hst_Up_9_2_17_4 : statsWU 193 54 27 = (130928, 14350924, 4590054, 1885794204) := by decide +kernel
private theorem hst_Up_9_2_17_8 : statsWU 178 49 23 = (100116, 10101564, 3178464, 1223797896) := by decide +kernel
private def ivs_Up_9_2_17 : List AQInterval := [⟨0,211,3,2206598,2352264,0,0,0⟩,⟨8,169,2,2352265,2661929,3763299361,3682649605,0⟩,⟨4,183,2,2661930,2960869,11311241766,11205729091,0⟩,⟨4,186,2,2960870,3277770,3847243845,3744532005,0⟩,⟨3,194,2,3277771,3673881,7417190698,7292434639,0⟩,⟨3,199,2,3673882,4095435,0,0,0⟩,⟨0,213,2,4095436,4573860,11728117291,11573077675,0⟩,⟨0,219,2,4573861,4770000,0,0,0⟩]
private def mask_Up_9_2_17 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208512, 25535712, 8902768, 3716583648)
  | 3 => (163370, 18628985, 6354690, 2530721425)
  | 4 => (130928, 14350924, 4590054, 1885794204)
  | 8 => (100116, 10101564, 3178464, 1223797896)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_17 : checkProfileFor 3301 true 17 9 2 ivs_Up_9_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_17) (mask := mask_Up_9_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Up_9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_17_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_17_4.symm | inr hi => subst hi; exact hst_Up_9_2_17_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_18_0 : statsWU 212 66 31 = (207360, 25290336, 8852352, 3664318560) := by decide +kernel
private theorem hst_Up_9_2_18_3 : statsWU 198 60 31 = (162409, 18437746, 6316405, 2492664864) := by decide +kernel
private theorem hst_Up_9_2_18_4 : statsWU 192 54 27 = (130144, 14199612, 4561956, 1856590988) := by decide +kernel
private theorem hst_Up_9_2_18_8 : statsWU 177 49 23 = (99468, 9986220, 3157436, 1203266664) := by decide +kernel
private def ivs_Up_9_2_18 : List AQInterval := [⟨8,170,2,2337669,2712860,4045297609,3963877673,0⟩,⟨4,184,2,2712861,3080729,7375243845,7271598261,0⟩,⟨4,188,2,3080730,3444337,319243845,217465749,0⟩,⟨3,196,2,3444338,3853586,3092690698,2969079190,0⟩,⟨0,210,2,3853587,4300913,16016620150,15861580534,0⟩,⟨0,216,2,4300914,4770000,7454614442,7299574826,0⟩]
private def mask_Up_9_2_18 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207360, 25290336, 8852352, 3664318560)
  | 3 => (162409, 18437746, 6316405, 2492664864)
  | 4 => (130144, 14199612, 4561956, 1856590988)
  | 8 => (99468, 9986220, 3157436, 1203266664)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_18 : checkProfileFor 3301 true 18 9 2 ivs_Up_9_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_18) (mask := mask_Up_9_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Up_9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_18_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_18_4.symm | inr hi => subst hi; exact hst_Up_9_2_18_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_19_0 : statsWU 211 66 31 = (206208, 25046112, 8801936, 3612543072) := by decide +kernel
private theorem hst_Up_9_2_19_3 : statsWU 197 60 31 = (161448, 18247468, 6278120, 2454989820) := by decide +kernel
private theorem hst_Up_9_2_19_4 : statsWU 191 54 27 = (129360, 14049084, 4533858, 1827689612) := by decide +kernel
private theorem hst_Up_9_2_19_8 : statsWU 176 49 23 = (98820, 9871524, 3136408, 1182965472) := by decide +kernel
private def ivs_Up_9_2_19 : List AQInterval := [⟨8,172,2,2468740,2800963,4598794121,4515842956,0⟩,⟨4,185,2,2800964,3132786,7778741766,7674164026,0⟩,⟨4,188,2,3132787,3434482,319243845,217465749,0⟩,⟨3,196,2,3434483,3843585,3091190698,2967579587,0⟩,⟨0,210,2,3843586,4289893,16015120150,15860080931,0⟩,⟨0,215,2,4289894,4746126,6544117291,6390449707,0⟩,⟨0,221,2,4746127,4770000,0,0,0⟩]
private def mask_Up_9_2_19 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (206208, 25046112, 8801936, 3612543072)
  | 3 => (161448, 18247468, 6278120, 2454989820)
  | 4 => (129360, 14049084, 4533858, 1827689612)
  | 8 => (98820, 9871524, 3136408, 1182965472)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_19 : checkProfileFor 3301 true 19 9 2 ivs_Up_9_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_19) (mask := mask_Up_9_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Up_9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_19_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_19_4.symm | inr hi => subst hi; exact hst_Up_9_2_19_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_20_0 : statsWU 210 66 31 = (205056, 24803040, 8751520, 3561254880) := by decide +kernel
private theorem hst_Up_9_2_20_3 : statsWU 196 60 31 = (160487, 18058151, 6239835, 2417694371) := by decide +kernel
private theorem hst_Up_9_2_20_4 : statsWU 190 54 27 = (128576, 13899340, 4505760, 1799088508) := by decide +kernel
private def ivs_Up_9_2_20 : List AQInterval := [⟨4,184,2,2599811,2985655,11678739693,11572306772,0⟩,⟨4,187,2,2985656,3306170,4250741766,4147097770,0⟩,⟨3,195,2,3306171,3704918,8009688230,7883795560,0⟩,⟨3,199,2,3704919,4066090,0,0,0⟩,⟨0,213,2,4066091,4543681,11722117291,11567079263,0⟩,⟨0,218,2,4543682,4770000,0,0,0⟩]
private def mask_Up_9_2_20 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205056, 24803040, 8751520, 3561254880)
  | 3 => (160487, 18058151, 6239835, 2417694371)
  | 4 => (128576, 13899340, 4505760, 1799088508)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_20 : checkProfileFor 3301 true 20 9 2 ivs_Up_9_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_20) (mask := mask_Up_9_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => subst hi; exact hyWU_250.symm)
    (by intro i hi; unfold mask_Up_9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_20_3.symm | inr hi => subst hi; exact hst_Up_9_2_20_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_21_0 : statsWU 209 66 31 = (203904, 24561120, 8701104, 3510451680) := by decide +kernel
private theorem hst_Up_9_2_21_3 : statsWU 195 60 31 = (159526, 17869795, 6201550, 2380776595) := by decide +kernel
private theorem hst_Up_9_2_21_4 : statsWU 189 54 27 = (127792, 13750380, 4477662, 1770786108) := by decide +kernel
private def ivs_Up_9_2_21 : List AQInterval := [⟨4,185,2,2730882,3111618,7754741766,7650170378,0⟩,⟨4,188,2,3111619,3413682,317743845,215966146,0⟩,⟨3,196,2,3413683,3822160,3077690698,2954083160,0⟩,⟨0,210,2,3822161,4267080,16001620150,15846584504,0⟩,⟨0,215,2,4267081,4727391,6538117291,6384451295,0⟩,⟨0,221,2,4727392,4770000,0,0,0⟩]
private def mask_Up_9_2_21 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203904, 24561120, 8701104, 3510451680)
  | 3 => (159526, 17869795, 6201550, 2380776595)
  | 4 => (127792, 13750380, 4477662, 1770786108)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_21 : checkProfileFor 3301 true 21 9 2 ivs_Up_9_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_21) (mask := mask_Up_9_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => subst hi; exact hyWU_250.symm)
    (by intro i hi; unfold mask_Up_9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_21_3.symm | inr hi => subst hi; exact hst_Up_9_2_21_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_22_0 : statsWU 208 66 31 = (202752, 24320352, 8650688, 3460131168) := by decide +kernel
private theorem hst_Up_9_2_22_3 : statsWU 194 60 31 = (158565, 17682400, 6163265, 2344234570) := by decide +kernel
private theorem hst_Up_9_2_22_4 : statsWU 188 54 27 = (127008, 13602204, 4449564, 1742780844) := by decide +kernel
private def ivs_Up_9_2_22 : List AQInterval := [⟨4,187,2,2861953,3205648,8504737626,8398324158,0⟩,⟨3,193,2,3205649,3482230,12238188230,12111176417,0⟩,⟨3,197,2,3482231,3873718,3662688230,3537946066,0⟩,⟨0,211,2,3873719,4321974,16859617291,16703219538,0⟩,⟨0,216,2,4321975,4770000,463120150,312197027,0⟩]
private def mask_Up_9_2_22 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202752, 24320352, 8650688, 3460131168)
  | 3 => (158565, 17682400, 6163265, 2344234570)
  | 4 => (127008, 13602204, 4449564, 1742780844)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_22 : checkProfileFor 3301 true 22 9 2 ivs_Up_9_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_22) (mask := mask_Up_9_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => subst hi; exact hyWU_250.symm)
    (by intro i hi; unfold mask_Up_9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_22_3.symm | inr hi => subst hi; exact hst_Up_9_2_22_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_23_0 : statsWU 207 66 31 = (201600, 24080736, 8600272, 3410291040) := by decide +kernel
private theorem hst_Up_9_2_23_3 : statsWU 193 60 31 = (157604, 17495966, 6124980, 2308066374) := by decide +kernel
private theorem hst_Up_9_2_23_4 : statsWU 187 54 27 = (126224, 13454812, 4421466, 1715071148) := by decide +kernel
private def ivs_Up_9_2_23 : List AQInterval := [⟨4,188,2,2993024,3327893,4591239693,4486682597,0⟩,⟨3,195,2,3327894,3672314,7913688230,7787820968,0⟩,⟨3,199,2,3672315,4034643,0,0,0⟩,⟨0,213,2,4034644,4513969,11675617291,11520591570,0⟩,⟨0,218,2,4513970,4770000,0,0,0⟩]
private def mask_Up_9_2_23 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201600, 24080736, 8600272, 3410291040)
  | 3 => (157604, 17495966, 6124980, 2308066374)
  | 4 => (126224, 13454812, 4421466, 1715071148)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_23 : checkProfileFor 3301 true 23 9 2 ivs_Up_9_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_23) (mask := mask_Up_9_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => subst hi; exact hyWU_250.symm)
    (by intro i hi; unfold mask_Up_9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_23_3.symm | inr hi => subst hi; exact hst_Up_9_2_23_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_24_0 : statsWU 206 66 31 = (200448, 23842272, 8549856, 3360928992) := by decide +kernel
private theorem hst_Up_9_2_24_3 : statsWU 192 60 31 = (156643, 17310493, 6086695, 2272270085) := by decide +kernel
private theorem hst_Up_9_2_24_4 : statsWU 186 54 27 = (125440, 13308204, 4393368, 1687655452) := by decide +kernel
private def ivs_Up_9_2_24 : List AQInterval := [⟨4,190,2,3124095,3487105,1063239693,959616341,0⟩,⟨3,197,2,3487106,3853378,3589188230,3464465519,0⟩,⟨0,211,2,3853379,4300390,16786117291,16629738991,0⟩,⟨0,216,2,4300391,4754451,7370614442,7215597058,0⟩,⟨0,221,2,4754452,4770000,0,0,0⟩]
private def mask_Up_9_2_24 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200448, 23842272, 8549856, 3360928992)
  | 3 => (156643, 17310493, 6086695, 2272270085)
  | 4 => (125440, 13308204, 4393368, 1687655452)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_24 : checkProfileFor 3301 true 24 9 2 ivs_Up_9_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_24) (mask := mask_Up_9_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => subst hi; exact hyWU_250.symm)
    (by intro i hi; unfold mask_Up_9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_2_24_3.symm | inr hi => subst hi; exact hst_Up_9_2_24_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_25_0 : statsWU 205 66 31 = (199296, 23604960, 8499440, 3312042720) := by decide +kernel
private theorem hst_Up_9_2_25_3 : statsWU 191 60 31 = (155682, 17125981, 6048410, 2236843781) := by decide +kernel
private def ivs_Up_9_2_25 : List AQInterval := [⟨3,196,2,3255166,3709845,8344185770,8217227949,0⟩,⟨3,199,2,3709846,4013574,0,0,0⟩,⟨0,212,2,4013575,4428406,10748620150,10594974798,0⟩,⟨0,217,2,4428407,4770000,1307617291,1155335634,0⟩]
private def mask_Up_9_2_25 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_9_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199296, 23604960, 8499440, 3312042720)
  | 3 => (155682, 17125981, 6048410, 2236843781)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_25 : checkProfileFor 3301 true 25 9 2 ivs_Up_9_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_25) (mask := mask_Up_9_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_217.symm)
    (by intro i hi; unfold mask_Up_9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_25_0.symm | inr hi => subst hi; exact hst_Up_9_2_25_3.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_26_0 : statsWU 204 66 31 = (198144, 23368800, 8449024, 3263629920) := by decide +kernel
private theorem hst_Up_9_2_26_3 : statsWU 190 60 31 = (154721, 16942430, 6010125, 2201785540) := by decide +kernel
private def ivs_Up_9_2_26 : List AQInterval := [⟨3,197,2,3386237,3752399,8776183319,8648138115,0⟩,⟨3,200,2,3752400,4064335,0,0,0⟩,⟨0,213,2,4064336,4482671,11548117291,11393125315,0⟩,⟨0,218,2,4482672,4770000,0,0,0⟩]
private def mask_Up_9_2_26 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_9_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198144, 23368800, 8449024, 3263629920)
  | 3 => (154721, 16942430, 6010125, 2201785540)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_26 : checkProfileFor 3301 true 26 9 2 ivs_Up_9_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_26) (mask := mask_Up_9_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_217.symm)
    (by intro i hi; unfold mask_Up_9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_26_0.symm | inr hi => subst hi; exact hst_Up_9_2_26_3.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_27_0 : statsWU 203 66 31 = (196992, 23133792, 8398608, 3215688288) := by decide +kernel
private theorem hst_Up_9_2_27_3 : statsWU 189 60 31 = (153760, 16759840, 5971840, 2167093440) := by decide +kernel
private def ivs_Up_9_2_27 : List AQInterval := [⟨3,199,2,3517308,3929181,4451683319,4324782666,0⟩,⟨0,211,2,3929182,4266086,16582117291,16425792983,0⟩,⟨0,215,2,4266087,4669091,6364117291,6210497347,0⟩,⟨0,220,2,4669092,4770000,0,0,0⟩]
private def mask_Up_9_2_27 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_9_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (196992, 23133792, 8398608, 3215688288)
  | 3 => (153760, 16759840, 5971840, 2167093440)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_27 : checkProfileFor 3301 true 27 9 2 ivs_Up_9_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_27) (mask := mask_Up_9_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_217.symm)
    (by intro i hi; unfold mask_Up_9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_27_0.symm | inr hi => subst hi; exact hst_Up_9_2_27_3.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_28_0 : statsWU 202 66 31 = (195840, 22899936, 8348192, 3168215520) := by decide +kernel
private theorem hst_Up_9_2_28_3 : statsWU 188 60 31 = (152799, 16578211, 5933555, 2132765559) := by decide +kernel
private def ivs_Up_9_2_28 : List AQInterval := [⟨3,201,2,3648379,4096870,127183319,1427217,0⟩,⟨0,213,2,4096871,4462386,11398117291,11243165015,0⟩,⟨0,217,2,4462387,4770000,1180117291,1027869379,0⟩]
private def mask_Up_9_2_28 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_9_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (195840, 22899936, 8348192, 3168215520)
  | 3 => (152799, 16578211, 5933555, 2132765559)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_28 : checkProfileFor 3301 true 28 9 2 ivs_Up_9_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_28) (mask := mask_Up_9_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_217.symm)
    (by intro i hi; unfold mask_Up_9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_28_0.symm | inr hi => subst hi; exact hst_Up_9_2_28_3.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_29_0 : statsWU 201 66 31 = (194688, 22667232, 8297776, 3121209312) := by decide +kernel
private theorem hst_Up_9_2_29_3 : statsWU 187 60 31 = (151838, 16397543, 5895270, 2098799975) := by decide +kernel
private def ivs_Up_9_2_29 : List AQInterval := [⟨3,202,2,3779450,4131072,0,0,0⟩,⟨0,214,2,4131073,4585351,5401120150,5248890103,0⟩,⟨0,219,2,4585352,4770000,0,0,0⟩]
private def mask_Up_9_2_29 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_9_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (194688, 22667232, 8297776, 3121209312)
  | 3 => (151838, 16397543, 5895270, 2098799975)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_29 : checkProfileFor 3301 true 29 9 2 ivs_Up_9_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_29) (mask := mask_Up_9_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_217.symm)
    (by intro i hi; unfold mask_Up_9_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_2_29_0.symm | inr hi => subst hi; exact hst_Up_9_2_29_3.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_30_0 : statsWU 200 66 31 = (193536, 22435680, 8247360, 3074667360) := by decide +kernel
private def ivs_Up_9_2_30 : List AQInterval := [⟨0,212,2,3910521,4294577,16982614442,16825053082,0⟩,⟨0,216,2,4294578,4697497,6908614442,6753719334,0⟩,⟨0,220,2,4697498,4770000,0,0,0⟩]
private def mask_Up_9_2_30 (i : Nat) : Bool := (i == 0)
private def pSt_Up_9_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (193536, 22435680, 8247360, 3074667360)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_30 : checkProfileFor 3301 true 30 9 2 ivs_Up_9_2_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_30) (mask := mask_Up_9_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Up_9_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_9_2_30_0.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_31_0 : statsWU 199 66 31 = (192384, 22205280, 8196944, 3028587360) := by decide +kernel
private def ivs_Up_9_2_31 : List AQInterval := [⟨0,214,2,4041592,4490900,11798614442,11642425114,0⟩,⟨0,218,2,4490901,4770000,0,0,0⟩]
private def mask_Up_9_2_31 (i : Nat) : Bool := (i == 0)
private def pSt_Up_9_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (192384, 22205280, 8196944, 3028587360)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_31 : checkProfileFor 3301 true 31 9 2 ivs_Up_9_2_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_31) (mask := mask_Up_9_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Up_9_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_9_2_31_0.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_32_0 : statsWU 198 66 31 = (191232, 21976032, 8146528, 2982967008) := by decide +kernel
private def ivs_Up_9_2_32 : List AQInterval := [⟨0,216,2,4172663,4677796,6614614442,6459797146,0⟩,⟨0,220,2,4677797,4770000,0,0,0⟩]
private def mask_Up_9_2_32 (i : Nat) : Bool := (i == 0)
private def pSt_Up_9_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (191232, 21976032, 8146528, 2982967008)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_32 : checkProfileFor 3301 true 32 9 2 ivs_Up_9_2_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_32) (mask := mask_Up_9_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Up_9_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_9_2_32_0.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_33_0 : statsWU 197 66 31 = (190080, 21747936, 8096112, 2937804000) := by decide +kernel
private def ivs_Up_9_2_33 : List AQInterval := [⟨0,217,2,4303734,4770000,677617291,525502374,0⟩]
private def mask_Up_9_2_33 (i : Nat) : Bool := (i == 0)
private def pSt_Up_9_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (190080, 21747936, 8096112, 2937804000)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_33 : checkProfileFor 3301 true 33 9 2 ivs_Up_9_2_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_33) (mask := mask_Up_9_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Up_9_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_9_2_33_0.symm)
    (by decide +kernel)

private theorem hst_Up_9_2_34_0 : statsWU 196 66 31 = (188928, 21520992, 8045696, 2893096032) := by decide +kernel
private def ivs_Up_9_2_34 : List AQInterval := [⟨0,218,2,4434805,4770000,1250614442,1097216818,0⟩]
private def mask_Up_9_2_34 (i : Nat) : Bool := (i == 0)
private def pSt_Up_9_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (188928, 21520992, 8045696, 2893096032)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_2_34 : checkProfileFor 3301 true 34 9 2 ivs_Up_9_2_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_2) (ySt := yStLit) (pSt := pSt_Up_9_2_34) (mask := mask_Up_9_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Up_9_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_9_2_34_0.symm)
    (by decide +kernel)

theorem groupUp_9_2_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 9 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_Up_9_2_7, hpr_Up_9_2_7⟩
  | 8 => exact ⟨ivs_Up_9_2_8, hpr_Up_9_2_8⟩
  | 9 => exact ⟨ivs_Up_9_2_9, hpr_Up_9_2_9⟩
  | 10 => exact ⟨ivs_Up_9_2_10, hpr_Up_9_2_10⟩
  | 11 => exact ⟨ivs_Up_9_2_11, hpr_Up_9_2_11⟩
  | 12 => exact ⟨ivs_Up_9_2_12, hpr_Up_9_2_12⟩
  | 13 => exact ⟨ivs_Up_9_2_13, hpr_Up_9_2_13⟩
  | 14 => exact ⟨ivs_Up_9_2_14, hpr_Up_9_2_14⟩
  | 15 => exact ⟨ivs_Up_9_2_15, hpr_Up_9_2_15⟩
  | 16 => exact ⟨ivs_Up_9_2_16, hpr_Up_9_2_16⟩
  | 17 => exact ⟨ivs_Up_9_2_17, hpr_Up_9_2_17⟩
  | 18 => exact ⟨ivs_Up_9_2_18, hpr_Up_9_2_18⟩
  | 19 => exact ⟨ivs_Up_9_2_19, hpr_Up_9_2_19⟩
  | 20 => exact ⟨ivs_Up_9_2_20, hpr_Up_9_2_20⟩
  | 21 => exact ⟨ivs_Up_9_2_21, hpr_Up_9_2_21⟩
  | 22 => exact ⟨ivs_Up_9_2_22, hpr_Up_9_2_22⟩
  | 23 => exact ⟨ivs_Up_9_2_23, hpr_Up_9_2_23⟩
  | 24 => exact ⟨ivs_Up_9_2_24, hpr_Up_9_2_24⟩
  | 25 => exact ⟨ivs_Up_9_2_25, hpr_Up_9_2_25⟩
  | 26 => exact ⟨ivs_Up_9_2_26, hpr_Up_9_2_26⟩
  | 27 => exact ⟨ivs_Up_9_2_27, hpr_Up_9_2_27⟩
  | 28 => exact ⟨ivs_Up_9_2_28, hpr_Up_9_2_28⟩
  | 29 => exact ⟨ivs_Up_9_2_29, hpr_Up_9_2_29⟩
  | 30 => exact ⟨ivs_Up_9_2_30, hpr_Up_9_2_30⟩
  | 31 => exact ⟨ivs_Up_9_2_31, hpr_Up_9_2_31⟩
  | 32 => exact ⟨ivs_Up_9_2_32, hpr_Up_9_2_32⟩
  | 33 => exact ⟨ivs_Up_9_2_33, hpr_Up_9_2_33⟩
  | 34 => exact ⟨ivs_Up_9_2_34, hpr_Up_9_2_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
