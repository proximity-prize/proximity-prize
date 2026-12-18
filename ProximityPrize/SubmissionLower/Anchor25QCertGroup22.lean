import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Hi_6_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB165, yT165)
  | 1 => (yB173, yT173)
  | 3 => (yB196, yT196)
  | 4 => (yB236, yT236)
  | 6 => (yB124, yT124)
  | 8 => (yB265, yT265)
  | 13 => (yB138, yT138)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_6_1_5_0 : statsWU 225 69 32 = (240141, 31026050, 10716695, 4767651988) := by decide +kernel
private theorem hst_Hi_6_1_5_3 : statsWU 211 63 32 = (190608, 23018336, 7788000, 3313965424) := by decide +kernel
private theorem hst_Hi_6_1_5_4 : statsWU 205 57 28 = (154425, 17966080, 5716335, 2506802630) := by decide +kernel
private theorem hst_Hi_6_1_5_8 : statsWU 190 52 24 = (119625, 12875275, 4028300, 1664439775) := by decide +kernel
private def ivs_Hi_6_1_5 : List AQInterval := [⟨3,182,5,645449,863595,5567181076,5240594584,0⟩,⟨8,162,4,863596,992851,7454591730,7290535450,0⟩,⟨4,176,4,992852,1153504,11562983538,11354887651,0⟩,⟨4,179,4,1153505,1301172,4754487695,4549844120,0⟩,⟨4,183,4,1301173,1465333,0,0,0⟩,⟨3,191,4,1465334,1642002,2699381404,2453084192,0⟩,⟨3,195,4,1642003,1796497,0,0,0⟩,⟨0,208,4,1796498,1982297,11771246044,11468809856,0⟩,⟨0,168,0,1982298,4770000,0,0,0⟩]
private def mask_Hi_6_1_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_6_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (240141, 31026050, 10716695, 4767651988)
  | 3 => (190608, 23018336, 7788000, 3313965424)
  | 4 => (154425, 17966080, 5716335, 2506802630)
  | 8 => (119625, 12875275, 4028300, 1664439775)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_5 : checkProfileFor 0 true 5 6 1 ivs_Hi_6_1_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_5) (mask := mask_Hi_6_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_236.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Hi_6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_5_4.symm | inr hi => subst hi; exact hst_Hi_6_1_5_8.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_6_0 : statsWU 224 69 32 = (238887, 30743900, 10659352, 4704168238) := by decide +kernel
private theorem hst_Hi_6_1_6_3 : statsWU 210 63 32 = (189552, 22795520, 7743824, 3266951248) := by decide +kernel
private theorem hst_Hi_6_1_6_4 : statsWU 204 57 28 = (153555, 17787730, 5683420, 2470240880) := by decide +kernel
private theorem hst_Hi_6_1_6_8 : statsWU 189 52 24 = (118900, 12737525, 4003350, 1638267275) := by decide +kernel
private def ivs_Hi_6_1_6 : List AQInterval := [⟨3,185,5,776520,917006,0,0,0⟩,⟨8,163,4,917007,1054162,1481602238,1323298488,0⟩,⟨4,177,4,1054163,1185009,11843479392,11633663304,0⟩,⟨4,180,4,1185010,1332629,5037983538,4831614601,0⟩,⟨4,184,4,1332630,1494786,0,0,0⟩,⟨3,191,4,1494787,1634855,2690381404,2444086574,0⟩,⟨3,195,4,1634856,1789930,0,0,0⟩,⟨0,208,4,1789931,1930549,24405723217,24090880779,0⟩,⟨0,211,4,1930550,2095874,14204228894,13894340222,0⟩,⟨0,215,4,2095875,2283791,4826228894,4518822266,0⟩,⟨0,169,0,2283792,4770000,0,0,0⟩]
private def mask_Hi_6_1_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_6_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (238887, 30743900, 10659352, 4704168238)
  | 3 => (189552, 22795520, 7743824, 3266951248)
  | 4 => (153555, 17787730, 5683420, 2470240880)
  | 8 => (118900, 12737525, 4003350, 1638267275)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_6 : checkProfileFor 0 true 6 6 1 ivs_Hi_6_1_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_6) (mask := mask_Hi_6_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_236.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Hi_6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_6_4.symm | inr hi => subst hi; exact hst_Hi_6_1_6_8.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_7_0 : statsWU 223 69 32 = (237633, 30463004, 10602009, 4641247534) := by decide +kernel
private theorem hst_Hi_6_1_7_3 : statsWU 209 63 32 = (188496, 22573760, 7699648, 3220381648) := by decide +kernel
private theorem hst_Hi_6_1_7_4 : statsWU 203 57 28 = (152685, 17610250, 5650505, 2434034960) := by decide +kernel
private theorem hst_Hi_6_1_7_8 : statsWU 188 52 24 = (118175, 12600500, 3978400, 1612369550) := by decide +kernel
private def ivs_Hi_6_1_7 : List AQInterval := [⟨8,166,4,907591,1157827,2000591730,1837978942,0⟩,⟨4,180,4,1157828,1327162,5028983538,4822616983,0⟩,⟨4,183,4,1327163,1454577,0,0,0⟩,⟨3,191,4,1454578,1627590,2673881404,2427590941,0⟩,⟨3,194,4,1627591,1747703,0,0,0⟩,⟨3,197,4,1747704,1848989,0,0,0⟩,⟨0,209,4,1848990,2011004,12543740309,12238822871,0⟩,⟨0,213,4,2011005,2204485,3155240309,2852807694,0⟩,⟨0,217,4,2204486,2363082,0,0,0⟩,⟨0,168,0,2363083,4770000,0,0,0⟩]
private def mask_Hi_6_1_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_6_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (237633, 30463004, 10602009, 4641247534)
  | 3 => (188496, 22573760, 7699648, 3220381648)
  | 4 => (152685, 17610250, 5650505, 2434034960)
  | 8 => (118175, 12600500, 3978400, 1612369550)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_7 : checkProfileFor 0 true 7 6 1 ivs_Hi_6_1_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_7) (mask := mask_Hi_6_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_236.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Hi_6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_7_4.symm | inr hi => subst hi; exact hst_Hi_6_1_7_8.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_8_0 : statsWU 222 69 32 = (236379, 30183362, 10544666, 4578887368) := by decide +kernel
private theorem hst_Hi_6_1_8_3 : statsWU 208 63 32 = (187440, 22353056, 7655472, 3174254512) := by decide +kernel
private theorem hst_Hi_6_1_8_4 : statsWU 202 57 28 = (151815, 17433640, 5617590, 2398183130) := by decide +kernel
private def ivs_Hi_6_1_8 : List AQInterval := [⟨4,180,4,1038662,1268244,12600967036,12386045131,0⟩,⟨4,182,4,1268245,1411761,0,0,0⟩,⟨4,185,4,1411762,1515594,0,0,0⟩,⟨3,192,4,1515595,1658957,3123876468,2875507313,0⟩,⟨3,195,4,1658958,1775680,0,0,0⟩,⟨0,208,4,1775681,1914015,24242223217,23927424052,0⟩,⟨0,211,4,1914016,2081606,14111228894,13801364836,0⟩,⟨0,215,4,2081607,2271416,4760228894,4452839734,0⟩,⟨0,219,4,2271417,2426943,0,0,0⟩,⟨0,208,3,2426944,2734354,44996428082,44757467430,0⟩,⟨0,169,0,2734355,4770000,0,0,0⟩]
private def mask_Hi_6_1_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_6_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (236379, 30183362, 10544666, 4578887368)
  | 3 => (187440, 22353056, 7655472, 3174254512)
  | 4 => (151815, 17433640, 5617590, 2398183130)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_8 : checkProfileFor 0 true 8 6 1 ivs_Hi_6_1_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_8) (mask := mask_Hi_6_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => subst hi; exact hyWU_236.symm)
    (by intro i hi; unfold mask_Hi_6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_8_3.symm | inr hi => subst hi; exact hst_Hi_6_1_8_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_9_0 : statsWU 221 69 32 = (235125, 29904974, 10487323, 4517085232) := by decide +kernel
private theorem hst_Hi_6_1_9_3 : statsWU 207 63 32 = (186384, 22133408, 7611296, 3128567728) := by decide +kernel
private theorem hst_Hi_6_1_9_4 : statsWU 201 57 28 = (150945, 17257900, 5584675, 2362683650) := by decide +kernel
private def ivs_Hi_6_1_9 : List AQInterval := [⟨4,183,4,1169733,1411559,5798471140,5586978918,0⟩,⟨4,185,4,1411560,1509260,0,0,0⟩,⟨3,192,4,1509261,1652002,3069876468,2821521605,0⟩,⟨3,195,4,1652003,1767935,0,0,0⟩,⟨3,198,4,1767936,1862529,0,0,0⟩,⟨0,210,4,1862530,2036803,13253234592,12945859724,0⟩,⟨0,213,4,2036804,2190834,3111740309,2809319207,0⟩,⟨0,217,4,2190835,2349638,0,0,0⟩,⟨0,221,4,2349639,2485929,0,0,0⟩,⟨3,199,3,2485930,2707229,18049030501,17857862297,0⟩,⟨0,168,0,2707230,4770000,0,0,0⟩]
private def mask_Hi_6_1_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_6_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (235125, 29904974, 10487323, 4517085232)
  | 3 => (186384, 22133408, 7611296, 3128567728)
  | 4 => (150945, 17257900, 5584675, 2362683650)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_9 : checkProfileFor 0 true 9 6 1 ivs_Hi_6_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_9) (mask := mask_Hi_6_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => subst hi; exact hyWU_236.symm)
    (by intro i hi; unfold mask_Hi_6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_9_3.symm | inr hi => subst hi; exact hst_Hi_6_1_9_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_10_0 : statsWU 220 69 32 = (233871, 29627840, 10429980, 4455838618) := by decide +kernel
private theorem hst_Hi_6_1_10_1 : statsWU 190 67 32 = (187110, 20791584, 8083548, 2715631974) := by decide +kernel
private theorem hst_Hi_6_1_10_3 : statsWU 206 63 32 = (185328, 21914816, 7567120, 3083319184) := by decide +kernel
private theorem hst_Hi_6_1_10_4 : statsWU 200 57 28 = (150075, 17083030, 5551760, 2327534780) := by decide +kernel
private def ivs_Hi_6_1_10 : List AQInterval := [⟨4,186,4,1300804,1533119,0,0,0⟩,⟨3,192,4,1533120,1644496,2997876468,2749540661,0⟩,⟨3,195,4,1644497,1760204,0,0,0⟩,⟨3,198,4,1760205,1852076,0,0,0⟩,⟨0,209,4,1852077,1986576,12423740309,12118854631,0⟩,⟨0,212,4,1986577,2142387,2309246044,2009314132,0⟩,⟨0,216,4,2142388,2291091,5432223217,5122402432,0⟩,⟨0,219,4,2291092,2413328,0,0,0⟩,⟨0,222,4,2413329,2508083,0,0,0⟩,⟨3,199,3,2508084,2696420,18040030501,17848864679,0⟩,⟨1,191,3,2696421,2986950,5234547393,5053476884,0⟩,⟨0,168,0,2986951,4770000,0,0,0⟩]
private def mask_Hi_6_1_10 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_6_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (233871, 29627840, 10429980, 4455838618)
  | 1 => (187110, 20791584, 8083548, 2715631974)
  | 3 => (185328, 21914816, 7567120, 3083319184)
  | 4 => (150075, 17083030, 5551760, 2327534780)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_10 : checkProfileFor 0 true 10 6 1 ivs_Hi_6_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_10) (mask := mask_Hi_6_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => subst hi; exact hyWU_236.symm)
    (by intro i hi; unfold mask_Hi_6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_10_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_10_3.symm | inr hi => subst hi; exact hst_Hi_6_1_10_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_11_0 : statsWU 219 69 32 = (232617, 29351960, 10372637, 4395145018) := by decide +kernel
private theorem hst_Hi_6_1_11_1 : statsWU 189 67 32 = (185922, 20565864, 8030726, 2672745174) := by decide +kernel
private theorem hst_Hi_6_1_11_3 : statsWU 205 63 32 = (184272, 21697280, 7522944, 3038506768) := by decide +kernel
private theorem hst_Hi_6_1_11_4 : statsWU 199 57 28 = (149205, 16909030, 5518845, 2292734780) := by decide +kernel
private def ivs_Hi_6_1_11 : List AQInterval := [⟨4,189,4,1431875,1587740,0,0,0⟩,⟨3,194,4,1587741,1704936,3762866648,3510429831,0⟩,⟨3,196,4,1704937,1784370,0,0,0⟩,⟨0,208,4,1784371,1884102,23822223217,23507535212,0⟩,⟨0,210,4,1884103,2019894,13089734592,12782402997,0⟩,⟨0,213,4,2019895,2176345,3018740309,2716343821,0⟩,⟨0,217,4,2176346,2335716,0,0,0⟩,⟨0,221,4,2335717,2469591,0,0,0⟩,⟨3,199,3,2469592,2687873,18023530501,17832369046,0⟩,⟨1,191,3,2687874,2921537,15362535478,15174054170,0⟩,⟨1,195,3,2921538,3222902,0,0,0⟩,⟨0,169,0,3222903,4770000,0,0,0⟩]
private def mask_Hi_6_1_11 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_6_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (232617, 29351960, 10372637, 4395145018)
  | 1 => (185922, 20565864, 8030726, 2672745174)
  | 3 => (184272, 21697280, 7522944, 3038506768)
  | 4 => (149205, 16909030, 5518845, 2292734780)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_11 : checkProfileFor 0 true 11 6 1 ivs_Hi_6_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_11) (mask := mask_Hi_6_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => subst hi; exact hyWU_236.symm)
    (by intro i hi; unfold mask_Hi_6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_11_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_11_3.symm | inr hi => subst hi; exact hst_Hi_6_1_11_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_12_0 : statsWU 218 69 32 = (231363, 29077334, 10315294, 4335001924) := by decide +kernel
private theorem hst_Hi_6_1_12_1 : statsWU 188 67 32 = (184734, 20341332, 7977904, 2630308626) := by decide +kernel
private theorem hst_Hi_6_1_12_3 : statsWU 204 63 32 = (183216, 21480800, 7478768, 2994128368) := by decide +kernel
private def ivs_Hi_6_1_12 : List AQInterval := [⟨3,196,4,1562946,1749779,4395856905,4139384583,0⟩,⟨3,197,4,1749780,1803758,0,0,0⟩,⟨0,208,4,1803759,1917783,11549246044,11246868612,0⟩,⟨0,211,4,1917784,2050442,13694228894,13384475202,0⟩,⟨0,214,4,2050443,2207895,3684734592,3379892187,0⟩,⟨0,217,4,2207896,2327860,0,0,0⟩,⟨0,220,4,2327861,2429991,0,0,0⟩,⟨3,198,3,2429992,2630577,17231534197,17042049670,0⟩,⟨1,190,3,2630578,2866565,14161039429,13974444665,0⟩,⟨1,194,3,2866566,3118154,8234535478,8047940714,0⟩,⟨1,199,3,3118155,3408133,0,0,0⟩,⟨0,168,0,3408134,4770000,0,0,0⟩]
private def mask_Hi_6_1_12 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Hi_6_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (231363, 29077334, 10315294, 4335001924)
  | 1 => (184734, 20341332, 7977904, 2630308626)
  | 3 => (183216, 21480800, 7478768, 2994128368)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_12 : checkProfileFor 0 true 12 6 1 ivs_Hi_6_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_12) (mask := mask_Hi_6_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_196.symm)
    (by intro i hi; unfold mask_Hi_6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_12_1.symm | inr hi => subst hi; exact hst_Hi_6_1_12_3.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_13_0 : statsWU 217 69 32 = (230109, 28803962, 10257951, 4275406828) := by decide +kernel
private theorem hst_Hi_6_1_13_1 : statsWU 187 67 32 = (183546, 20117988, 7925082, 2588319954) := by decide +kernel
private theorem hst_Hi_6_1_13_3 : statsWU 203 63 32 = (182160, 21265376, 7434592, 2950181872) := by decide +kernel
private def ivs_Hi_6_1_13 : List AQInterval := [⟨3,200,4,1694017,1825421,0,0,0⟩,⟨0,209,4,1825422,1957208,12146240309,11841428076,0⟩,⟨0,212,4,1957209,2078212,14220723217,13908576409,0⟩,⟨0,214,4,2078213,2200188,3570734592,3265922359,0⟩,⟨0,217,4,2200189,2319980,0,0,0⟩,⟨0,220,4,2319981,2421562,0,0,0⟩,⟨3,198,3,2421563,2620914,17206034197,17016556419,0⟩,⟨3,201,3,2620915,2827887,10895534197,10707726598,0⟩,⟨1,194,3,2827888,3111611,8065035478,7878485575,0⟩,⟨1,198,3,3111612,3356110,0,0,0⟩,⟨0,224,3,3356111,3678231,8469923801,8238930939,0⟩,⟨0,169,0,3678232,4770000,0,0,0⟩]
private def mask_Hi_6_1_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Hi_6_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (230109, 28803962, 10257951, 4275406828)
  | 1 => (183546, 20117988, 7925082, 2588319954)
  | 3 => (182160, 21265376, 7434592, 2950181872)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_13 : checkProfileFor 0 true 13 6 1 ivs_Hi_6_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_13) (mask := mask_Hi_6_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_196.symm)
    (by intro i hi; unfold mask_Hi_6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_13_1.symm | inr hi => subst hi; exact hst_Hi_6_1_13_3.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_14_0 : statsWU 216 69 32 = (228855, 28531844, 10200608, 4216357222) := by decide +kernel
private theorem hst_Hi_6_1_14_1 : statsWU 186 67 32 = (182358, 19895832, 7872260, 2546776782) := by decide +kernel
private theorem hst_Hi_6_1_14_3 : statsWU 202 63 32 = (181104, 21051008, 7390416, 2906665168) := by decide +kernel
private def ivs_Hi_6_1_14 : List AQInterval := [⟨0,211,4,1825088,2031555,13331228894,13021571276,0⟩,⟨0,213,4,2031556,2151966,2741240309,2438917266,0⟩,⟨0,216,4,2151967,2275224,0,0,0⟩,⟨0,219,4,2275225,2380410,0,0,0⟩,⟨0,222,4,2380411,2468045,0,0,0⟩,⟨3,199,3,2468046,2661265,17912530501,17721398424,0⟩,⟨1,191,3,2661266,2898131,14771535478,14583210588,0⟩,⟨1,195,3,2898132,3200006,0,0,0⟩,⟨0,221,3,3200007,3479326,15951923801,15718950703,0⟩,⟨0,226,3,3479327,3812638,0,0,0⟩,⟨0,169,0,3812639,4770000,0,0,0⟩]
private def mask_Hi_6_1_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Hi_6_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (228855, 28531844, 10200608, 4216357222)
  | 1 => (182358, 19895832, 7872260, 2546776782)
  | 3 => (181104, 21051008, 7390416, 2906665168)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_14 : checkProfileFor 0 true 14 6 1 ivs_Hi_6_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_14) (mask := mask_Hi_6_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_196.symm)
    (by intro i hi; unfold mask_Hi_6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_14_1.symm | inr hi => subst hi; exact hst_Hi_6_1_14_3.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_15_0 : statsWU 215 69 32 = (227601, 28260980, 10143265, 4157850598) := by decide +kernel
private theorem hst_Hi_6_1_15_1 : statsWU 185 67 32 = (181170, 19674864, 7819438, 2505676734) := by decide +kernel
private theorem hst_Hi_6_1_15_3 : statsWU 201 63 32 = (180048, 20837696, 7346240, 2863576144) := by decide +kernel
private theorem hst_Hi_6_1_15_4 : statsWU 195 57 28 = (145725, 16221730, 5387185, 2156988680) := by decide +kernel
private def ivs_Hi_6_1_15 : List AQInterval := [⟨0,214,4,1956159,2119941,14963211930,14646387668,0⟩,⟨0,215,4,2119942,2220094,3926228894,3619060466,0⟩,⟨0,218,4,2220095,2337176,0,0,0⟩,⟨0,220,4,2337177,2400736,0,0,0⟩,⟨4,193,3,2400737,2549655,5410117331,5256765759,0⟩,⟨3,200,3,2549656,2759675,10096037905,9909913983,0⟩,⟨1,192,3,2759676,3000849,5693543401,5510766586,0⟩,⟨1,197,3,3000850,3292404,740535478,555924126,0⟩,⟨0,223,3,3292405,3621377,7350928082,7121930939,0⟩,⟨0,228,3,3621378,3898524,0,0,0⟩,⟨0,168,0,3898525,4770000,0,0,0⟩]
private def mask_Hi_6_1_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_6_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (227601, 28260980, 10143265, 4157850598)
  | 1 => (181170, 19674864, 7819438, 2505676734)
  | 3 => (180048, 20837696, 7346240, 2863576144)
  | 4 => (145725, 16221730, 5387185, 2156988680)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_15 : checkProfileFor 0 true 15 6 1 ivs_Hi_6_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_15) (mask := mask_Hi_6_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => subst hi; exact hyWU_236.symm)
    (by intro i hi; unfold mask_Hi_6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_15_3.symm | inr hi => subst hi; exact hst_Hi_6_1_15_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_16_0 : statsWU 214 69 32 = (226347, 27991370, 10085922, 4099884448) := by decide +kernel
private theorem hst_Hi_6_1_16_1 : statsWU 184 67 32 = (179982, 19455084, 7766616, 2465017434) := by decide +kernel
private theorem hst_Hi_6_1_16_3 : statsWU 200 63 32 = (178992, 20625440, 7302064, 2820912688) := by decide +kernel
private theorem hst_Hi_6_1_16_4 : statsWU 194 57 28 = (144855, 16052080, 5354270, 2123906930) := by decide +kernel
private def ivs_Hi_6_1_16 : List AQInterval := [⟨0,217,4,2087230,2275045,4943217562,4631281164,0⟩,⟨0,219,4,2275046,2359264,0,0,0⟩,⟨4,193,3,2359265,2540145,5401117331,5247768141,0⟩,⟨3,200,3,2540146,2751156,10060037905,9873923511,0⟩,⟨1,192,3,2751157,2992681,5497043401,5314318593,0⟩,⟨1,196,3,2992682,3237119,0,0,0⟩,⟨0,222,3,3237120,3567236,6269432377,6042426586,0⟩,⟨0,227,3,3567237,3844826,903923801,674933407,0⟩,⟨1,189,2,3844827,4537331,30386694272,30257277830,0⟩,⟨0,170,0,4537332,4770000,0,0,0⟩]
private def mask_Hi_6_1_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_6_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226347, 27991370, 10085922, 4099884448)
  | 1 => (179982, 19455084, 7766616, 2465017434)
  | 3 => (178992, 20625440, 7302064, 2820912688)
  | 4 => (144855, 16052080, 5354270, 2123906930)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_16 : checkProfileFor 0 true 16 6 1 ivs_Hi_6_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_16) (mask := mask_Hi_6_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => subst hi; exact hyWU_236.symm)
    (by intro i hi; unfold mask_Hi_6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_16_3.symm | inr hi => subst hi; exact hst_Hi_6_1_16_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_17_0 : statsWU 213 69 32 = (225093, 27723014, 10028579, 4042456264) := by decide +kernel
private theorem hst_Hi_6_1_17_1 : statsWU 183 67 32 = (178794, 19236492, 7713794, 2424796506) := by decide +kernel
private theorem hst_Hi_6_1_17_3 : statsWU 199 63 32 = (177936, 20414240, 7257888, 2778672688) := by decide +kernel
private theorem hst_Hi_6_1_17_4 : statsWU 193 57 28 = (143985, 15883300, 5321355, 2091163610) := by decide +kernel
private def ivs_Hi_6_1_17 : List AQInterval := [⟨0,221,4,2218301,2399070,0,0,0⟩,⟨4,193,3,2399071,2530793,5384617331,5231272508,0⟩,⟨3,200,3,2530794,2741617,10010537905,9824436612,0⟩,⟨1,192,3,2741618,2984383,5272043401,5089378143,0⟩,⟨1,196,3,2984384,3228402,0,0,0⟩,⟨0,222,3,3228403,3560353,6243932377,6016933335,0⟩,⟨0,227,3,3560354,3838868,867923801,638942935,0⟩,⟨1,188,2,3838869,4429131,29023196927,28895195393,0⟩,⟨0,169,0,4429132,4770000,0,0,0⟩]
private def mask_Hi_6_1_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_6_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (225093, 27723014, 10028579, 4042456264)
  | 1 => (178794, 19236492, 7713794, 2424796506)
  | 3 => (177936, 20414240, 7257888, 2778672688)
  | 4 => (143985, 15883300, 5321355, 2091163610)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_17 : checkProfileFor 0 true 17 6 1 ivs_Hi_6_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_17) (mask := mask_Hi_6_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => subst hi; exact hyWU_236.symm)
    (by intro i hi; unfold mask_Hi_6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_17_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_17_3.symm | inr hi => subst hi; exact hst_Hi_6_1_17_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_18_0 : statsWU 212 69 32 = (223839, 27455912, 9971236, 3985563538) := by decide +kernel
private theorem hst_Hi_6_1_18_1 : statsWU 182 67 32 = (177606, 19019088, 7660972, 2385011574) := by decide +kernel
private theorem hst_Hi_6_1_18_3 : statsWU 198 63 32 = (176880, 20204096, 7213712, 2736854032) := by decide +kernel
private theorem hst_Hi_6_1_18_4 : statsWU 192 57 28 = (143115, 15715390, 5288440, 2058756980) := by decide +kernel
private def ivs_Hi_6_1_18 : List AQInterval := [⟨0,225,4,2349372,2406478,0,0,0⟩,⟨4,194,3,2406479,2571310,5860114209,5705404103,0⟩,⟨3,201,3,2571311,2785345,10639034197,10451294485,0⟩,⟨1,193,3,2785346,3026734,5896039429,5711632135,0⟩,⟨1,197,3,3026735,3270216,0,0,0⟩,⟨0,222,3,3270217,3553562,6207932377,5980942863,0⟩,⟨0,227,3,3553563,3832679,818423801,589456036,0⟩,⟨1,188,2,3832680,4400135,28955696927,28827713258,0⟩,⟨0,168,0,4400136,4770000,0,0,0⟩]
private def mask_Hi_6_1_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_6_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (223839, 27455912, 9971236, 3985563538)
  | 1 => (177606, 19019088, 7660972, 2385011574)
  | 3 => (176880, 20204096, 7213712, 2736854032)
  | 4 => (143115, 15715390, 5288440, 2058756980)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_18 : checkProfileFor 0 true 18 6 1 ivs_Hi_6_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_18) (mask := mask_Hi_6_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => subst hi; exact hyWU_236.symm)
    (by intro i hi; unfold mask_Hi_6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_18_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_18_3.symm | inr hi => subst hi; exact hst_Hi_6_1_18_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_19_1 : statsWU 181 67 32 = (176418, 18802872, 7608150, 2345660262) := by decide +kernel
private theorem hst_Hi_6_1_19_6 : statsWU 236 76 37 = (302480, 41247100, 14886139, 6660981620) := by decide +kernel
private theorem hst_Hi_6_1_19_13 : statsWU 211 74 33 = (249900, 30813979, 11877033, 4467532867) := by decide +kernel
private def ivs_Hi_6_1_19 : List AQInterval := [⟨6,244,4,2480443,2710894,10026451920,9607710215,0⟩,⟨6,247,4,2710895,2849519,0,0,0⟩,⟨1,194,3,2849520,3064797,6412035478,6225923069,0⟩,⟨1,198,3,3064798,3306979,0,0,0⟩,⟨13,223,3,3306980,3635575,17265869460,17010975213,0⟩,⟨13,229,3,3635576,4027188,443369460,192927568,0⟩,⟨6,253,3,4027189,4396254,72737030,0,0⟩,⟨13,216,2,4396255,4770000,52907581224,52727324168,0⟩]
private def mask_Hi_6_1_19 (i : Nat) : Bool := (i == 1) || ((i == 6) || ((i == 13)))
private def pSt_Hi_6_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (176418, 18802872, 7608150, 2345660262)
  | 6 => (302480, 41247100, 14886139, 6660981620)
  | 13 => (249900, 30813979, 11877033, 4467532867)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_19 : checkProfileFor 0 true 19 6 1 ivs_Hi_6_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_19) (mask := mask_Hi_6_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_124.symm | inr hi => subst hi; exact hyWU_138.symm)
    (by intro i hi; unfold mask_Hi_6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_19_6.symm | inr hi => subst hi; exact hst_Hi_6_1_19_13.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_20_0 : statsWU 210 69 32 = (221331, 26925470, 9856550, 3873374428) := by decide +kernel
private theorem hst_Hi_6_1_20_1 : statsWU 180 67 32 = (175230, 18587844, 7555328, 2306740194) := by decide +kernel
private theorem hst_Hi_6_1_20_3 : statsWU 196 63 32 = (174768, 19786976, 7125360, 2654472304) := by decide +kernel
private def ivs_Hi_6_1_20 : List AQInterval := [⟨3,202,3,2611514,2815066,11065030501,10875710729,0⟩,⟨1,193,3,2815067,3006362,5210539429,5026313564,0⟩,⟨1,197,3,3006363,3247195,0,0,0⟩,⟨0,222,3,3247196,3539735,6093932377,5866973035,0⟩,⟨0,227,3,3539736,3819910,672923801,443994545,0⟩,⟨0,232,3,3819911,4032466,0,0,0⟩,⟨1,190,2,4032467,4597922,23527196927,23400650001,0⟩,⟨1,197,2,4597923,4770000,9002694272,8878937462,0⟩]
private def mask_Hi_6_1_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Hi_6_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (221331, 26925470, 9856550, 3873374428)
  | 1 => (175230, 18587844, 7555328, 2306740194)
  | 3 => (174768, 19786976, 7125360, 2654472304)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_20 : checkProfileFor 0 true 20 6 1 ivs_Hi_6_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_20) (mask := mask_Hi_6_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_196.symm)
    (by intro i hi; unfold mask_Hi_6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_20_1.symm | inr hi => subst hi; exact hst_Hi_6_1_20_3.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_21_0 : statsWU 209 69 32 = (220077, 26662130, 9799207, 3818073028) := by decide +kernel
private theorem hst_Hi_6_1_21_1 : statsWU 179 67 32 = (174042, 18374004, 7502506, 2268248994) := by decide +kernel
private theorem hst_Hi_6_1_21_3 : statsWU 195 63 32 = (173712, 19580000, 7081184, 2613905008) := by decide +kernel
private def ivs_Hi_6_1_21 : List AQInterval := [⟨3,204,3,2742585,2958697,4081034197,3895030169,0⟩,⟨1,196,3,2958698,3183047,0,0,0⟩,⟨0,221,3,3183048,3430474,15354923801,15122108709,0⟩,⟨0,225,3,3430475,3714596,0,0,0⟩,⟨0,230,3,3714597,3944841,0,0,0⟩,⟨1,189,2,3944842,4521491,22183199595,22058067577,0⟩,⟨1,196,2,4521492,4770000,7639196927,7516855025,0⟩]
private def mask_Hi_6_1_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Hi_6_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220077, 26662130, 9799207, 3818073028)
  | 1 => (174042, 18374004, 7502506, 2268248994)
  | 3 => (173712, 19580000, 7081184, 2613905008)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_21 : checkProfileFor 0 true 21 6 1 ivs_Hi_6_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_21) (mask := mask_Hi_6_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_196.symm)
    (by intro i hi; unfold mask_Hi_6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_1_21_1.symm | inr hi => subst hi; exact hst_Hi_6_1_21_3.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_22_0 : statsWU 208 69 32 = (218823, 26400044, 9741864, 3763297054) := by decide +kernel
private theorem hst_Hi_6_1_22_1 : statsWU 178 67 32 = (172854, 18161352, 7449684, 2230184286) := by decide +kernel
private def ivs_Hi_6_1_22 : List AQInterval := [⟨1,196,3,2873656,3168624,0,0,0⟩,⟨0,221,3,3168625,3422506,15185423801,14952653570,0⟩,⟨0,225,3,3422507,3707322,0,0,0⟩,⟨0,230,3,3707323,3937767,0,0,0⟩,⟨1,189,2,3937768,4427897,29726694272,29597452510,0⟩,⟨1,195,2,4427898,4770000,14099694272,13974588456,0⟩]
private def mask_Hi_6_1_22 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_6_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218823, 26400044, 9741864, 3763297054)
  | 1 => (172854, 18161352, 7449684, 2230184286)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_22 : checkProfileFor 0 true 22 6 1 ivs_Hi_6_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_22) (mask := mask_Hi_6_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Hi_6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_22_0.symm | inr hi => subst hi; exact hst_Hi_6_1_22_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_23_0 : statsWU 207 69 32 = (217569, 26139212, 9684521, 3709043998) := by decide +kernel
private theorem hst_Hi_6_1_23_1 : statsWU 177 67 32 = (171666, 17949888, 7396862, 2192543694) := by decide +kernel
private def ivs_Hi_6_1_23 : List AQInterval := [⟨1,200,3,3004727,3338015,35523761,0,0⟩,⟨0,223,3,3338016,3566593,6728428082,6499595694,0⟩,⟨0,227,3,3566594,3801287,306923801,78091413,0⟩,⟨0,232,3,3801288,4008158,0,0,0⟩,⟨1,190,2,4008159,4577211,23174696927,23048243296,0⟩,⟨1,196,2,4577212,4770000,7489196927,7366894725,0⟩]
private def mask_Hi_6_1_23 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_6_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217569, 26139212, 9684521, 3709043998)
  | 1 => (171666, 17949888, 7396862, 2192543694)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_23 : checkProfileFor 0 true 23 6 1 ivs_Hi_6_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_23) (mask := mask_Hi_6_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Hi_6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_23_0.symm | inr hi => subst hi; exact hst_Hi_6_1_23_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_24_0 : statsWU 206 69 32 = (216315, 25879634, 9627178, 3655311352) := by decide +kernel
private theorem hst_Hi_6_1_24_1 : statsWU 176 67 32 = (170478, 17739612, 7344040, 2155324842) := by decide +kernel
private def ivs_Hi_6_1_24 : List AQInterval := [⟨0,220,3,3135798,3357722,13886428082,13655701210,0⟩,⟨0,224,3,3357723,3605440,7464923801,7234196929,0⟩,⟨0,228,3,3605441,3838375,0,0,0⟩,⟨1,188,2,3838376,4343240,28183196927,28055417713,0⟩,⟨1,194,2,4343241,4770000,12619196927,12495536985,0⟩]
private def mask_Hi_6_1_24 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_6_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216315, 25879634, 9627178, 3655311352)
  | 1 => (170478, 17739612, 7344040, 2155324842)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_24 : checkProfileFor 0 true 24 6 1 ivs_Hi_6_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_24) (mask := mask_Hi_6_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Hi_6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_24_0.symm | inr hi => subst hi; exact hst_Hi_6_1_24_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_25_0 : statsWU 205 69 32 = (215061, 25621310, 9569835, 3602096608) := by decide +kernel
private theorem hst_Hi_6_1_25_1 : statsWU 175 67 32 = (169290, 17530524, 7291218, 2118525354) := by decide +kernel
private def ivs_Hi_6_1_25 : List AQInterval := [⟨0,222,3,3266869,3501721,5477432377,5250636202,0⟩,⟨0,226,3,3501722,3734922,0,0,0⟩,⟨0,230,3,3734923,3913461,0,0,0⟩,⟨1,189,2,3913462,4406052,29113194272,28984114883,0⟩,⟨1,195,2,4406053,4770000,13688694272,13563697234,0⟩]
private def mask_Hi_6_1_25 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_6_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215061, 25621310, 9569835, 3602096608)
  | 1 => (169290, 17530524, 7291218, 2118525354)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_25 : checkProfileFor 0 true 25 6 1 ivs_Hi_6_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_25) (mask := mask_Hi_6_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Hi_6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_25_0.symm | inr hi => subst hi; exact hst_Hi_6_1_25_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_26_0 : statsWU 204 69 32 = (213807, 25364240, 9512492, 3549397258) := by decide +kernel
private theorem hst_Hi_6_1_26_1 : statsWU 174 67 32 = (168102, 17322624, 7238396, 2082142854) := by decide +kernel
private def ivs_Hi_6_1_26 : List AQInterval := [⟨0,225,3,3397940,3633573,7818919535,7586405369,0⟩,⟨0,228,3,3633574,3822345,0,0,0⟩,⟨1,188,2,3822346,4326617,27749696927,27622032446,0⟩,⟨1,194,2,4326618,4770000,12325196927,12201614797,0⟩]
private def mask_Hi_6_1_26 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_6_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213807, 25364240, 9512492, 3549397258)
  | 1 => (168102, 17322624, 7238396, 2082142854)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_26 : checkProfileFor 0 true 26 6 1 ivs_Hi_6_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_26) (mask := mask_Hi_6_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Hi_6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_26_0.symm | inr hi => subst hi; exact hst_Hi_6_1_26_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_27_0 : statsWU 203 69 32 = (212553, 25108424, 9455149, 3497210794) := by decide +kernel
private theorem hst_Hi_6_1_27_1 : statsWU 173 67 32 = (166914, 17115912, 7185574, 2046174966) := by decide +kernel
private def ivs_Hi_6_1_27 : List AQInterval := [⟨0,228,3,3529011,3813792,294919535,64396721,0⟩,⟨0,232,3,3813793,3968236,0,0,0⟩,⟨1,189,2,3968237,4476061,21289199595,21164304189,0⟩,⟨1,195,2,4476062,4770000,13304694272,13179798866,0⟩]
private def mask_Hi_6_1_27 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_6_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212553, 25108424, 9455149, 3497210794)
  | 1 => (166914, 17115912, 7185574, 2046174966)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_27 : checkProfileFor 0 true 27 6 1 ivs_Hi_6_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_27) (mask := mask_Hi_6_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Hi_6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_27_0.symm | inr hi => subst hi; exact hst_Hi_6_1_27_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_28_0 : statsWU 202 69 32 = (211299, 24853862, 9397806, 3445534708) := by decide +kernel
private theorem hst_Hi_6_1_28_1 : statsWU 172 67 32 = (165726, 16910388, 7132752, 2010619314) := by decide +kernel
private def ivs_Hi_6_1_28 : List AQInterval := [⟨0,229,3,3660082,3846106,0,0,0⟩,⟨1,188,2,3846107,4309742,27208196927,27080675763,0⟩,⟨1,193,2,4309743,4770000,10801199595,10679080013,0⟩]
private def mask_Hi_6_1_28 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_6_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211299, 24853862, 9397806, 3445534708)
  | 1 => (165726, 16910388, 7132752, 2010619314)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_28 : checkProfileFor 0 true 28 6 1 ivs_Hi_6_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_28) (mask := mask_Hi_6_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Hi_6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_28_0.symm | inr hi => subst hi; exact hst_Hi_6_1_28_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_29_0 : statsWU 201 69 32 = (210045, 24600554, 9340463, 3394366492) := by decide +kernel
private theorem hst_Hi_6_1_29_1 : statsWU 171 67 32 = (164538, 16706052, 7079930, 1975473522) := by decide +kernel
private def ivs_Hi_6_1_29 : List AQInterval := [⟨0,233,3,3791153,3971712,0,0,0⟩,⟨1,189,2,3971713,4460270,20803199595,20678432817,0⟩,⟨1,195,2,4460271,4770000,12818694272,12693927494,0⟩]
private def mask_Hi_6_1_29 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_6_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210045, 24600554, 9340463, 3394366492)
  | 1 => (164538, 16706052, 7079930, 1975473522)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_29 : checkProfileFor 0 true 29 6 1 ivs_Hi_6_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_29) (mask := mask_Hi_6_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Hi_6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_1_29_0.symm | inr hi => subst hi; exact hst_Hi_6_1_29_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_30_1 : statsWU 170 67 32 = (163350, 16502904, 7027108, 1940735214) := by decide +kernel
private def ivs_Hi_6_1_30 : List AQInterval := [⟨1,189,2,3922224,4366523,27530694272,27402033718,0⟩,⟨1,194,2,4366524,4770000,11455196927,11331845057,0⟩]
private def mask_Hi_6_1_30 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_6_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163350, 16502904, 7027108, 1940735214)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_30 : checkProfileFor 0 true 30 6 1 ivs_Hi_6_1_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_30) (mask := mask_Hi_6_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Hi_6_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_6_1_30_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_31_1 : statsWU 169 67 32 = (162162, 16300944, 6974286, 1906402014) := by decide +kernel
private def ivs_Hi_6_1_31 : List AQInterval := [⟨1,190,2,4053295,4519242,21200696927,21074765748,0⟩,⟨1,196,2,4519243,4770000,6109196927,5987259965,0⟩]
private def mask_Hi_6_1_31 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_6_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162162, 16300944, 6974286, 1906402014)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_31 : checkProfileFor 0 true 31 6 1 ivs_Hi_6_1_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_31) (mask := mask_Hi_6_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Hi_6_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_6_1_31_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_32_1 : statsWU 168 67 32 = (160974, 16100172, 6921464, 1872471546) := by decide +kernel
private def ivs_Hi_6_1_32 : List AQInterval := [⟨1,192,2,4184366,4730410,15854696927,15730180656,0⟩,⟨1,198,2,4730411,4770000,763196927,642674873,0⟩]
private def mask_Hi_6_1_32 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_6_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (160974, 16100172, 6921464, 1872471546)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_32 : checkProfileFor 0 true 32 6 1 ivs_Hi_6_1_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_32) (mask := mask_Hi_6_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Hi_6_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_6_1_32_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_33_1 : statsWU 167 67 32 = (159786, 15900588, 6868642, 1838941434) := by decide +kernel
private def ivs_Hi_6_1_33 : List AQInterval := [⟨1,193,2,4315437,4770000,9511199595,9389421433,0⟩]
private def mask_Hi_6_1_33 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_6_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (159786, 15900588, 6868642, 1838941434)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_33 : checkProfileFor 0 true 33 6 1 ivs_Hi_6_1_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_33) (mask := mask_Hi_6_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Hi_6_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_6_1_33_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_1_34_1 : statsWU 166 67 32 = (158598, 15702192, 6815820, 1805809302) := by decide +kernel
private def ivs_Hi_6_1_34 : List AQInterval := [⟨1,195,2,4446508,4770000,11078694272,10954388014,0⟩]
private def mask_Hi_6_1_34 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_6_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (158598, 15702192, 6815820, 1805809302)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_1_34 : checkProfileFor 0 true 34 6 1 ivs_Hi_6_1_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_1) (ySt := yStLit) (pSt := pSt_Hi_6_1_34) (mask := mask_Hi_6_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Hi_6_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_6_1_34_1.symm)
    (by decide +kernel)

theorem groupHi_6_1_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 6 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_Hi_6_1_5, hpr_Hi_6_1_5⟩
  | 6 => exact ⟨ivs_Hi_6_1_6, hpr_Hi_6_1_6⟩
  | 7 => exact ⟨ivs_Hi_6_1_7, hpr_Hi_6_1_7⟩
  | 8 => exact ⟨ivs_Hi_6_1_8, hpr_Hi_6_1_8⟩
  | 9 => exact ⟨ivs_Hi_6_1_9, hpr_Hi_6_1_9⟩
  | 10 => exact ⟨ivs_Hi_6_1_10, hpr_Hi_6_1_10⟩
  | 11 => exact ⟨ivs_Hi_6_1_11, hpr_Hi_6_1_11⟩
  | 12 => exact ⟨ivs_Hi_6_1_12, hpr_Hi_6_1_12⟩
  | 13 => exact ⟨ivs_Hi_6_1_13, hpr_Hi_6_1_13⟩
  | 14 => exact ⟨ivs_Hi_6_1_14, hpr_Hi_6_1_14⟩
  | 15 => exact ⟨ivs_Hi_6_1_15, hpr_Hi_6_1_15⟩
  | 16 => exact ⟨ivs_Hi_6_1_16, hpr_Hi_6_1_16⟩
  | 17 => exact ⟨ivs_Hi_6_1_17, hpr_Hi_6_1_17⟩
  | 18 => exact ⟨ivs_Hi_6_1_18, hpr_Hi_6_1_18⟩
  | 19 => exact ⟨ivs_Hi_6_1_19, hpr_Hi_6_1_19⟩
  | 20 => exact ⟨ivs_Hi_6_1_20, hpr_Hi_6_1_20⟩
  | 21 => exact ⟨ivs_Hi_6_1_21, hpr_Hi_6_1_21⟩
  | 22 => exact ⟨ivs_Hi_6_1_22, hpr_Hi_6_1_22⟩
  | 23 => exact ⟨ivs_Hi_6_1_23, hpr_Hi_6_1_23⟩
  | 24 => exact ⟨ivs_Hi_6_1_24, hpr_Hi_6_1_24⟩
  | 25 => exact ⟨ivs_Hi_6_1_25, hpr_Hi_6_1_25⟩
  | 26 => exact ⟨ivs_Hi_6_1_26, hpr_Hi_6_1_26⟩
  | 27 => exact ⟨ivs_Hi_6_1_27, hpr_Hi_6_1_27⟩
  | 28 => exact ⟨ivs_Hi_6_1_28, hpr_Hi_6_1_28⟩
  | 29 => exact ⟨ivs_Hi_6_1_29, hpr_Hi_6_1_29⟩
  | 30 => exact ⟨ivs_Hi_6_1_30, hpr_Hi_6_1_30⟩
  | 31 => exact ⟨ivs_Hi_6_1_31, hpr_Hi_6_1_31⟩
  | 32 => exact ⟨ivs_Hi_6_1_32, hpr_Hi_6_1_32⟩
  | 33 => exact ⟨ivs_Hi_6_1_33, hpr_Hi_6_1_33⟩
  | 34 => exact ⟨ivs_Hi_6_1_34, hpr_Hi_6_1_34⟩
  | _ + 35 => omega

private def pTbl_Up_5_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB161, yT161)
  | 1 => (yB170, yT170)
  | 3 => (yB191, yT191)
  | 4 => (yB234, yT234)
  | 8 => (yB260, yT260)
  | 12 => (yB181, yT181)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_5_2_3_0 : statsWU 227 70 31 = (247040, 32222400, 11142832, 4996616640) := by decide +kernel
private theorem hst_Up_5_2_3_3 : statsWU 213 64 31 = (198016, 24158224, 8215296, 3511830896) := by decide +kernel
private theorem hst_Up_5_2_3_4 : statsWU 207 58 27 = (160384, 18857888, 6027406, 2657568928) := by decide +kernel
private theorem hst_Up_5_2_3_8 : statsWU 192 53 23 = (123876, 13485868, 4229168, 1762221784) := by decide +kernel
private def ivs_Up_5_2_3 : List AQInterval := [⟨4,171,6,386008,556600,0,0,0⟩,⟨8,158,5,556601,664385,754004999,557289911,0⟩,⟨8,161,5,664386,757769,1101991849,899964107,0⟩,⟨4,175,5,757770,893479,6984862226,6729817119,0⟩,⟨4,178,5,893480,985700,7799346661,7537906678,0⟩,⟨4,181,5,985701,1100996,0,0,0⟩,⟨4,184,5,1100997,1185489,0,0,0⟩,⟨3,191,5,1185490,1305492,6150717516,5838443271,0⟩,⟨3,194,5,1305493,1410549,0,0,0⟩,⟨0,207,5,1410550,1533512,17507032576,17118331464,0⟩,⟨0,168,0,1533513,4770000,0,0,0⟩]
private def mask_Up_5_2_3 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_5_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (247040, 32222400, 11142832, 4996616640)
  | 3 => (198016, 24158224, 8215296, 3511830896)
  | 4 => (160384, 18857888, 6027406, 2657568928)
  | 8 => (123876, 13485868, 4229168, 1762221784)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_3 : checkProfileFor 3301 true 3 5 2 ivs_Up_5_2_3 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_3) (mask := mask_Up_5_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => subst hi; exact hyWU_260.symm)
    (by intro i hi; unfold mask_Up_5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_3_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_3_4.symm | inr hi => subst hi; exact hst_Up_5_2_3_8.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_4_0 : statsWU 226 70 31 = (245760, 31931840, 11083648, 4930659520) := by decide +kernel
private theorem hst_Up_5_2_4_3 : statsWU 212 64 31 = (196928, 23926480, 8169072, 3462469424) := by decide +kernel
private theorem hst_Up_5_2_4_4 : statsWU 206 58 27 = (159488, 18672416, 5992980, 2619176224) := by decide +kernel
private theorem hst_Up_5_2_4_8 : statsWU 191 53 23 = (123132, 13343020, 4203196, 1734794968) := by decide +kernel
private def ivs_Up_5_2_4 : List AQInterval := [⟨8,161,5,517079,694994,8394970221,8182425949,0⟩,⟨8,162,5,694995,777706,1215987490,1012199053,0⟩,⟨4,175,5,777707,885439,6980362226,6725318310,0⟩,⟨4,178,5,885440,978472,7772346661,7510913824,0⟩,⟨4,181,5,978473,1094411,0,0,0⟩,⟨4,184,5,1094412,1177557,0,0,0⟩,⟨3,191,5,1177558,1296981,6110217516,5797953990,0⟩,⟨3,194,5,1296982,1402542,0,0,0⟩,⟨0,207,5,1402543,1521858,17430532576,17041851711,0⟩,⟨0,210,5,1521859,1653952,4409046819,4029466782,0⟩,⟨0,168,0,1653953,4770000,0,0,0⟩]
private def mask_Up_5_2_4 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_5_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (245760, 31931840, 11083648, 4930659520)
  | 3 => (196928, 23926480, 8169072, 3462469424)
  | 4 => (159488, 18672416, 5992980, 2619176224)
  | 8 => (123132, 13343020, 4203196, 1734794968)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_4 : checkProfileFor 3301 true 4 5 2 ivs_Up_5_2_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_4) (mask := mask_Up_5_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => subst hi; exact hyWU_260.symm)
    (by intro i hi; unfold mask_Up_5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_4_4.symm | inr hi => subst hi; exact hst_Up_5_2_4_8.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_5_0 : statsWU 225 70 31 = (244480, 31642560, 11024464, 4865282240) := by decide +kernel
private theorem hst_Up_5_2_5_3 : statsWU 211 64 31 = (195840, 23695824, 8122848, 3413570352) := by decide +kernel
private theorem hst_Up_5_2_5_4 : statsWU 205 58 27 = (158592, 18487840, 5958554, 2581153568) := by decide +kernel
private theorem hst_Up_5_2_5_8 : statsWU 190 53 23 = (122388, 13200916, 4177224, 1707653104) := by decide +kernel
private def ivs_Up_5_2_5 : List AQInterval := [⟨8,164,5,648150,816450,1427478819,1220192018,0⟩,⟨4,176,5,816451,910885,7215857024,6958685585,0⟩,⟨4,179,5,910886,1023477,0,0,0⟩,⟨4,182,5,1023478,1115833,0,0,0⟩,⟨4,185,5,1115834,1193870,0,0,0⟩,⟨3,191,5,1193871,1288581,6053217516,5740969076,0⟩,⟨3,194,5,1288582,1393308,0,0,0⟩,⟨0,207,5,1393309,1512969,17331532576,16942877913,0⟩,⟨0,210,5,1512970,1646201,4368546819,3988977501,0⟩,⟨0,214,5,1646202,1776867,0,0,0⟩,⟨0,207,4,1776868,1975089,43242728894,42925154699,0⟩,⟨0,169,0,1975090,4770000,0,0,0⟩]
private def mask_Up_5_2_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_5_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (244480, 31642560, 11024464, 4865282240)
  | 3 => (195840, 23695824, 8122848, 3413570352)
  | 4 => (158592, 18487840, 5958554, 2581153568)
  | 8 => (122388, 13200916, 4177224, 1707653104)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_5 : checkProfileFor 3301 true 5 5 2 ivs_Up_5_2_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_5) (mask := mask_Up_5_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => subst hi; exact hyWU_260.symm)
    (by intro i hi; unfold mask_Up_5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_5_4.symm | inr hi => subst hi; exact hst_Up_5_2_5_8.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_6_0 : statsWU 224 70 31 = (243200, 31354560, 10965280, 4800482240) := by decide +kernel
private theorem hst_Up_5_2_6_3 : statsWU 210 64 31 = (194752, 23466256, 8076624, 3365131504) := by decide +kernel
private theorem hst_Up_5_2_6_4 : statsWU 204 58 27 = (157696, 18304160, 5924128, 2543499168) := by decide +kernel
private def ivs_Up_5_2_6 : List AQInterval := [⟨4,179,5,779221,990304,7926841504,7663320447,0⟩,⟨4,181,5,990305,1078938,0,0,0⟩,⟨4,184,5,1078939,1161533,0,0,0⟩,⟨3,190,5,1161534,1245974,5499723675,5190066851,0⟩,⟨3,192,5,1245975,1307877,6464211379,6149417772,0⟩,⟨3,194,5,1307878,1383545,0,0,0⟩,⟨0,206,5,1383546,1471475,16475039685,16089433982,0⟩,⟨0,209,5,1471476,1604518,3584053976,3207533618,0⟩,⟨0,213,5,1604519,1725295,6584025494,6195403782,0⟩,⟨0,216,5,1725296,1826724,0,0,0⟩,⟨3,198,4,1826725,2005112,9770386355,9524183232,0⟩,⟨0,168,0,2005113,4770000,0,0,0⟩]
private def mask_Up_5_2_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_5_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (243200, 31354560, 10965280, 4800482240)
  | 3 => (194752, 23466256, 8076624, 3365131504)
  | 4 => (157696, 18304160, 5924128, 2543499168)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_6 : checkProfileFor 3301 true 6 5 2 ivs_Up_5_2_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_6) (mask := mask_Up_5_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => subst hi; exact hyWU_234.symm)
    (by intro i hi; unfold mask_Up_5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_6_3.symm | inr hi => subst hi; exact hst_Up_5_2_6_4.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_7_0 : statsWU 223 70 31 = (241920, 31067840, 10906096, 4736256960) := by decide +kernel
private theorem hst_Up_5_2_7_3 : statsWU 209 64 31 = (193664, 23237776, 8030400, 3317150704) := by decide +kernel
private theorem hst_Up_5_2_7_4 : statsWU 203 58 27 = (156800, 18121376, 5889702, 2506211232) := by decide +kernel
private def ivs_Up_5_2_7 : List AQInterval := [⟨4,182,5,910292,1100174,0,0,0⟩,⟨4,184,5,1100175,1151386,0,0,0⟩,⟨3,190,5,1151387,1235277,5423223675,5113587098,0⟩,⟨3,192,5,1235278,1297631,6339711379,6024950723,0⟩,⟨3,194,5,1297632,1373023,0,0,0⟩,⟨0,206,5,1373024,1460233,16350539685,15964966933,0⟩,⟨0,209,5,1460234,1595203,3527053976,3150548704,0⟩,⟨0,212,5,1595204,1689354,5687032576,5301459824,0⟩,⟨0,215,5,1689355,1789635,0,0,0⟩,⟨0,218,5,1789636,1870543,0,0,0⟩,⟨3,199,4,1870544,2037743,10490381404,10242022174,0⟩,⟨0,213,4,2037744,2251198,22031240309,21723811846,0⟩,⟨0,168,0,2251199,4770000,0,0,0⟩]
private def mask_Up_5_2_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_5_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (241920, 31067840, 10906096, 4736256960)
  | 3 => (193664, 23237776, 8030400, 3317150704)
  | 4 => (156800, 18121376, 5889702, 2506211232)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_7 : checkProfileFor 3301 true 7 5 2 ivs_Up_5_2_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_7) (mask := mask_Up_5_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => subst hi; exact hyWU_234.symm)
    (by intro i hi; unfold mask_Up_5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_7_3.symm | inr hi => subst hi; exact hst_Up_5_2_7_4.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_8_0 : statsWU 222 70 31 = (240640, 30782400, 10846912, 4672603840) := by decide +kernel
private theorem hst_Up_5_2_8_3 : statsWU 208 64 31 = (192576, 23010384, 7984176, 3269625776) := by decide +kernel
private theorem hst_Up_5_2_8_4 : statsWU 202 58 27 = (155904, 17939488, 5855276, 2469287968) := by decide +kernel
private def ivs_Up_5_2_8 : List AQInterval := [⟨4,186,5,1041363,1177173,227331246,0,0⟩,⟨3,191,5,1177174,1254838,5753217516,5441048476,0⟩,⟨3,193,5,1254839,1328286,0,0,0⟩,⟨3,195,5,1328287,1389886,0,0,0⟩,⟨0,207,5,1389887,1480585,16869532576,16481000189,0⟩,⟨0,209,5,1480586,1585292,3450553976,3074068951,0⟩,⟨0,212,5,1585293,1680637,5534032576,5148500318,0⟩,⟨0,215,5,1680638,1779465,0,0,0⟩,⟨0,218,5,1779466,1859840,0,0,0⟩,⟨3,199,4,1859841,2028369,10473881404,10225526541,0⟩,⟨3,203,4,2028370,2221866,2330381404,2084181854,0⟩,⟨0,217,4,2221867,2436358,12431240309,12126352646,0⟩,⟨0,168,0,2436359,4770000,0,0,0⟩]
private def mask_Up_5_2_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_5_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (240640, 30782400, 10846912, 4672603840)
  | 3 => (192576, 23010384, 7984176, 3269625776)
  | 4 => (155904, 17939488, 5855276, 2469287968)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_8 : checkProfileFor 3301 true 8 5 2 ivs_Up_5_2_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_8) (mask := mask_Up_5_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => subst hi; exact hyWU_234.symm)
    (by intro i hi; unfold mask_Up_5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_8_3.symm | inr hi => subst hi; exact hst_Up_5_2_8_4.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_9_0 : statsWU 221 70 31 = (239360, 30498240, 10787728, 4609520320) := by decide +kernel
private theorem hst_Up_5_2_9_3 : statsWU 207 64 31 = (191488, 22784080, 7937952, 3222554544) := by decide +kernel
private theorem hst_Up_5_2_9_8 : statsWU 186 53 23 = (119412, 12639940, 4073336, 1601905408) := by decide +kernel
private def ivs_Up_5_2_9 : List AQInterval := [⟨3,194,5,1172434,1315244,6806199176,6486470462,0⟩,⟨8,172,4,1315245,1415821,3503598726,3343365556,0⟩,⟨0,207,5,1415822,1465729,16650532576,16262058151,0⟩,⟨0,209,5,1465730,1573621,3351553976,2975095153,0⟩,⟨0,212,5,1573622,1670478,5349532576,4964049149,0⟩,⟨0,214,5,1670479,1740146,0,0,0⟩,⟨0,217,5,1740147,1822772,0,0,0⟩,⟨3,198,4,1822773,1975136,9740386355,9494191172,0⟩,⟨3,201,4,1975137,2132617,893391320,651508748,0⟩,⟨0,215,4,2132618,2299704,23916728894,23604269647,0⟩,⟨0,219,4,2299705,2502547,14388728894,14078791391,0⟩,⟨0,223,4,2502548,2690579,4842728894,4535317899,0⟩,⟨0,168,0,2690580,4770000,0,0,0⟩]
private def mask_Up_5_2_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 8)))
private def pSt_Up_5_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (239360, 30498240, 10787728, 4609520320)
  | 3 => (191488, 22784080, 7937952, 3222554544)
  | 8 => (119412, 12639940, 4073336, 1601905408)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_9 : checkProfileFor 3301 true 9 5 2 ivs_Up_5_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_9) (mask := mask_Up_5_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => subst hi; exact hyWU_260.symm)
    (by intro i hi; unfold mask_Up_5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_9_3.symm | inr hi => subst hi; exact hst_Up_5_2_9_8.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_10_0 : statsWU 220 70 31 = (238080, 30215360, 10728544, 4547003840) := by decide +kernel
private theorem hst_Up_5_2_10_3 : statsWU 206 64 31 = (190400, 22558864, 7891728, 3175934832) := by decide +kernel
private theorem hst_Up_5_2_10_4 : statsWU 200 58 27 = (154112, 17578400, 5786424, 2396528288) := by decide +kernel
private theorem hst_Up_5_2_10_8 : statsWU 185 53 23 = (118668, 12501556, 4047364, 1576165984) := by decide +kernel
private def ivs_Up_5_2_10 : List AQInterval := [⟨3,198,5,1303505,1386621,0,0,0⟩,⟨8,173,4,1386622,1441821,3785595223,3623896726,0⟩,⟨0,208,5,1441822,1519310,2600061155,2226651292,0⟩,⟨0,210,5,1519311,1597197,3858546819,3479112481,0⟩,⟨0,212,5,1597198,1659560,5130532576,4745107111,0⟩,⟨0,214,5,1659561,1728089,0,0,0⟩,⟨4,192,4,1728090,1847633,4794983538,4588678915,0⟩,⟨3,199,4,1847634,2008362,10407881404,10159544009,0⟩,⟨3,202,4,2008363,2165277,1580386355,1336350852,0⟩,⟨0,216,4,2165278,2377663,11406746044,11104406327,0⟩,⟨0,220,4,2377664,2574789,1833746044,1533939981,0⟩,⟨0,225,4,2574790,2769622,0,0,0⟩,⟨0,168,0,2769623,4770000,0,0,0⟩]
private def mask_Up_5_2_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_5_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (238080, 30215360, 10728544, 4547003840)
  | 3 => (190400, 22558864, 7891728, 3175934832)
  | 4 => (154112, 17578400, 5786424, 2396528288)
  | 8 => (118668, 12501556, 4047364, 1576165984)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_10 : checkProfileFor 3301 true 10 5 2 ivs_Up_5_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_10) (mask := mask_Up_5_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => subst hi; exact hyWU_260.symm)
    (by intro i hi; unfold mask_Up_5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_10_4.symm | inr hi => subst hi; exact hst_Up_5_2_10_8.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_11_0 : statsWU 219 70 31 = (236800, 29933760, 10669360, 4485051840) := by decide +kernel
private theorem hst_Up_5_2_11_1 : statsWU 189 68 31 = (189696, 21026160, 8288928, 2734664528) := by decide +kernel
private theorem hst_Up_5_2_11_3 : statsWU 205 64 31 = (189312, 22334736, 7845504, 3129764464) := by decide +kernel
private theorem hst_Up_5_2_11_4 : statsWU 199 58 27 = (153216, 17399200, 5751998, 2360688288) := by decide +kernel
private theorem hst_Up_5_2_11_8 : statsWU 184 53 23 = (117924, 12363916, 4021392, 1550702584) := by decide +kernel
private def ivs_Up_5_2_11 : List AQInterval := [⟨8,176,4,1434576,1548121,0,0,0⟩,⟨0,211,5,1548122,1616296,4274039685,3891663180,0⟩,⟨0,213,5,1616297,1684846,0,0,0⟩,⟨4,191,4,1684847,1800740,4310487695,4105961632,0⟩,⟨4,193,4,1800741,1888600,0,0,0⟩,⟨3,200,4,1888601,2038331,11037876468,10787412741,0⟩,⟨3,203,4,2038332,2195448,2247881404,2001703689,0⟩,⟨0,216,4,2195449,2368734,11367746044,11065416649,0⟩,⟨0,220,4,2368735,2567119,1806746044,1506947127,0⟩,⟨0,225,4,2567120,2761642,0,0,0⟩,⟨1,192,3,2761643,3132600,18776543401,18590303952,0⟩,⟨0,169,0,3132601,4770000,0,0,0⟩]
private def mask_Up_5_2_11 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Up_5_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (236800, 29933760, 10669360, 4485051840)
  | 1 => (189696, 21026160, 8288928, 2734664528)
  | 3 => (189312, 22334736, 7845504, 3129764464)
  | 4 => (153216, 17399200, 5751998, 2360688288)
  | 8 => (117924, 12363916, 4021392, 1550702584)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_11 : checkProfileFor 3301 true 11 5 2 ivs_Up_5_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_11) (mask := mask_Up_5_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => subst hi; exact hyWU_260.symm)
    (by intro i hi; unfold mask_Up_5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_11_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_11_4.symm | inr hi => subst hi; exact hst_Up_5_2_11_8.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_12_0 : statsWU 218 70 31 = (235520, 29653440, 10610176, 4423661760) := by decide +kernel
private theorem hst_Up_5_2_12_1 : statsWU 188 68 31 = (188480, 20796336, 8234192, 2691227792) := by decide +kernel
private theorem hst_Up_5_2_12_3 : statsWU 204 64 31 = (188224, 22111696, 7799280, 3084041264) := by decide +kernel
private theorem hst_Up_5_2_12_4 : statsWU 198 58 27 = (152320, 17220896, 5717572, 2325205792) := by decide +kernel
private theorem hst_Up_5_2_12_12 : statsWU 198 66 29 = (189240, 21745975, 8020240, 2951820335) := by decide +kernel
private def ivs_Up_5_2_12 : List AQInterval := [⟨0,215,5,1565647,1687559,6233011416,5838893636,0⟩,⟨4,191,4,1687560,1787459,4283487695,4078968778,0⟩,⟨4,193,4,1787460,1857467,5175979392,4967927969,0⟩,⟨3,199,4,1857468,1985623,10281881404,10033577357,0⟩,⟨3,202,4,1985624,2145972,1514386355,1270368320,0⟩,⟨12,201,4,2145973,2271699,5268871434,5017936071,0⟩,⟨0,218,4,2271700,2441679,13172234592,12864881162,0⟩,⟨0,222,4,2441680,2633770,3663734592,3358897745,0⟩,⟨0,227,4,2633771,2824366,0,0,0⟩,⟨1,193,3,2824367,3161548,19849039429,19660939241,0⟩,⟨0,168,0,3161549,4770000,0,0,0⟩]
private def mask_Up_5_2_12 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 12)))))
private def pSt_Up_5_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (235520, 29653440, 10610176, 4423661760)
  | 1 => (188480, 20796336, 8234192, 2691227792)
  | 3 => (188224, 22111696, 7799280, 3084041264)
  | 4 => (152320, 17220896, 5717572, 2325205792)
  | 12 => (189240, 21745975, 8020240, 2951820335)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_12 : checkProfileFor 3301 true 12 5 2 ivs_Up_5_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_12) (mask := mask_Up_5_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Up_5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_12_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_12_4.symm | inr hi => subst hi; exact hst_Up_5_2_12_12.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_13_0 : statsWU 217 70 31 = (234240, 29374400, 10550992, 4362831040) := by decide +kernel
private theorem hst_Up_5_2_13_1 : statsWU 187 68 31 = (187264, 20567728, 8179456, 2648249488) := by decide +kernel
private theorem hst_Up_5_2_13_3 : statsWU 203 64 31 = (187136, 21889744, 7753056, 3038763056) := by decide +kernel
private theorem hst_Up_5_2_13_4 : statsWU 197 58 27 = (151424, 17043488, 5683146, 2290079008) := by decide +kernel
private def ivs_Up_5_2_13 : List AQInterval := [⟨0,219,5,1696718,1739505,0,0,0⟩,⟨4,192,4,1739506,1812008,4674983538,4468710675,0⟩,⟨4,194,4,1812009,1901905,0,0,0⟩,⟨3,200,4,1901906,2014924,10832376468,10581967130,0⟩,⟨3,202,4,2014925,2134719,1460386355,1216382612,0⟩,⟨3,205,4,2134720,2247299,3453871549,3203462211,0⟩,⟨0,218,4,2247300,2432168,13058234592,12750911334,0⟩,⟨0,222,4,2432169,2625499,3572234592,3267421962,0⟩,⟨0,226,4,2625500,2781487,0,0,0⟩,⟨1,192,3,2781488,3105086,18511043401,18324874221,0⟩,⟨1,198,3,3105087,3508910,4184543401,4002165968,0⟩,⟨0,168,0,3508911,4770000,0,0,0⟩]
private def mask_Up_5_2_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_5_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (234240, 29374400, 10550992, 4362831040)
  | 1 => (187264, 20567728, 8179456, 2648249488)
  | 3 => (187136, 21889744, 7753056, 3038763056)
  | 4 => (151424, 17043488, 5683146, 2290079008)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_13 : checkProfileFor 3301 true 13 5 2 ivs_Up_5_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_13) (mask := mask_Up_5_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => subst hi; exact hyWU_234.symm)
    (by intro i hi; unfold mask_Up_5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_13_3.symm | inr hi => subst hi; exact hst_Up_5_2_13_4.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_14_0 : statsWU 216 70 31 = (232960, 29096640, 10491808, 4302557120) := by decide +kernel
private theorem hst_Up_5_2_14_1 : statsWU 186 68 31 = (186048, 20340336, 8124720, 2605727184) := by decide +kernel
private theorem hst_Up_5_2_14_3 : statsWU 202 64 31 = (186048, 21668880, 7706832, 2993927664) := by decide +kernel
private theorem hst_Up_5_2_14_4 : statsWU 196 58 27 = (150528, 16866976, 5648720, 2255306144) := by decide +kernel
private def ivs_Up_5_2_14 : List AQInterval := [⟨4,196,4,1827789,1954007,0,0,0⟩,⟨3,201,4,1954008,2039117,11307871549,11055383519,0⟩,⟨3,203,4,2039118,2164809,2030381404,1784261254,0⟩,⟨0,216,4,2164810,2337553,11150246044,10847974214,0⟩,⟨0,220,4,2337554,2541221,1641746044,1341990797,0⟩,⟨0,224,4,2541222,2700132,0,0,0⟩,⟨1,191,3,2700133,3043462,17203047393,17018809221,0⟩,⟨1,196,3,3043463,3350874,12383539429,12197415110,0⟩,⟨1,202,3,3350875,3722003,0,0,0⟩,⟨0,169,0,3722004,4770000,0,0,0⟩]
private def mask_Up_5_2_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_5_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (232960, 29096640, 10491808, 4302557120)
  | 1 => (186048, 20340336, 8124720, 2605727184)
  | 3 => (186048, 21668880, 7706832, 2993927664)
  | 4 => (150528, 16866976, 5648720, 2255306144)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_14 : checkProfileFor 3301 true 14 5 2 ivs_Up_5_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_14) (mask := mask_Up_5_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => subst hi; exact hyWU_234.symm)
    (by intro i hi; unfold mask_Up_5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_14_3.symm | inr hi => subst hi; exact hst_Up_5_2_14_4.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_15_0 : statsWU 215 70 31 = (231680, 28820160, 10432624, 4242837440) := by decide +kernel
private theorem hst_Up_5_2_15_1 : statsWU 185 68 31 = (184832, 20114160, 8069984, 2563658448) := by decide +kernel
private theorem hst_Up_5_2_15_3 : statsWU 201 64 31 = (184960, 21449104, 7660608, 2949532912) := by decide +kernel
private def ivs_Up_5_2_15 : List AQInterval := [⟨3,203,4,1958860,2085001,12263361766,12006736996,0⟩,⟨3,204,4,2085002,2191670,2532876468,2284663731,0⟩,⟨0,216,4,2191671,2325091,11036246044,10734004386,0⟩,⟨0,219,4,2325092,2450384,13608728894,13298997831,0⟩,⟨0,222,4,2450385,2609163,3318734592,3013989055,0⟩,⟨0,226,4,2609164,2763034,0,0,0⟩,⟨1,192,3,2763035,3087162,18145043401,17958971089,0⟩,⟨1,197,3,3087163,3447438,2755047393,2574633125,0⟩,⟨1,204,3,3447439,3810791,0,0,0⟩,⟨0,168,0,3810792,4770000,0,0,0⟩]
private def mask_Up_5_2_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Up_5_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (231680, 28820160, 10432624, 4242837440)
  | 1 => (184832, 20114160, 8069984, 2563658448)
  | 3 => (184960, 21449104, 7660608, 2949532912)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_15 : checkProfileFor 3301 true 15 5 2 ivs_Up_5_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_15) (mask := mask_Up_5_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => subst hi; exact hyWU_191.symm)
    (by intro i hi; unfold mask_Up_5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_15_1.symm | inr hi => subst hi; exact hst_Up_5_2_15_3.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_16_0 : statsWU 214 70 31 = (230400, 28544960, 10373440, 4183669440) := by decide +kernel
private theorem hst_Up_5_2_16_1 : statsWU 184 68 31 = (183616, 19889200, 8015248, 2522040848) := by decide +kernel
private theorem hst_Up_5_2_16_3 : statsWU 200 64 31 = (183872, 21230416, 7614384, 2905576624) := by decide +kernel
private def ivs_Up_5_2_16 : List AQInterval := [⟨3,206,4,2089931,2243406,3530366648,3277991366,0⟩,⟨0,218,4,2243407,2401474,12555734592,12248544329,0⟩,⟨0,221,4,2401475,2562070,2294240309,1992035572,0⟩,⟨0,225,4,2562071,2718444,0,0,0⟩,⟨1,191,3,2718445,3024385,16837047393,16652906089,0⟩,⟨1,196,3,3024386,3335762,11962039429,11776026667,0⟩,⟨1,202,3,3335763,3705930,0,0,0⟩,⟨1,187,2,3705931,4493706,44501694272,44368542060,0⟩,⟨0,171,0,4493707,4770000,0,0,0⟩]
private def mask_Up_5_2_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Up_5_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (230400, 28544960, 10373440, 4183669440)
  | 1 => (183616, 19889200, 8015248, 2522040848)
  | 3 => (183872, 21230416, 7614384, 2905576624)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_16 : checkProfileFor 3301 true 16 5 2 ivs_Up_5_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_16) (mask := mask_Up_5_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => subst hi; exact hyWU_191.symm)
    (by intro i hi; unfold mask_Up_5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_2_16_1.symm | inr hi => subst hi; exact hst_Up_5_2_16_3.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_17_0 : statsWU 213 70 31 = (229120, 28271040, 10314256, 4125050560) := by decide +kernel
private theorem hst_Up_5_2_17_1 : statsWU 183 68 31 = (182400, 19665456, 7960512, 2480871952) := by decide +kernel
private def ivs_Up_5_2_17 : List AQInterval := [⟨0,218,4,2221002,2389644,12326234592,12019105070,0⟩,⟨0,221,4,2389645,2552287,2127740309,1825579639,0⟩,⟨0,225,4,2552288,2707900,0,0,0⟩,⟨1,191,3,2707901,3013855,16612047393,16427965639,0⟩,⟨1,196,3,3013856,3328049,11705539429,11519594554,0⟩,⟨1,202,3,3328050,3697440,0,0,0⟩,⟨0,229,3,3697441,4061545,6065428082,5836771168,0⟩,⟨0,167,0,4061546,4770000,0,0,0⟩]
private def mask_Up_5_2_17 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (229120, 28271040, 10314256, 4125050560)
  | 1 => (182400, 19665456, 7960512, 2480871952)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_17 : checkProfileFor 3301 true 17 5 2 ivs_Up_5_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_17) (mask := mask_Up_5_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Up_5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_17_0.symm | inr hi => subst hi; exact hst_Up_5_2_17_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_18_0 : statsWU 212 70 31 = (227840, 27998400, 10255072, 4066978240) := by decide +kernel
private theorem hst_Up_5_2_18_1 : statsWU 182 68 31 = (181184, 19442928, 7905776, 2440149328) := by decide +kernel
private def ivs_Up_5_2_18 : List AQInterval := [⟨0,221,4,2352073,2541967,1931240309,1629131646,0⟩,⟨0,224,4,2541968,2660717,0,0,0⟩,⟨0,227,4,2660718,2764312,0,0,0⟩,⟨1,192,3,2764313,3058693,17374043401,17188175147,0⟩,⟨1,197,3,3058694,3424734,2245047393,2064768105,0⟩,⟨1,203,3,3424735,3737223,0,0,0⟩,⟨0,229,3,3737224,4054098,6029428082,5800780696,0⟩,⟨1,190,2,4054099,4770000,32150696927,32021867648,0⟩]
private def mask_Up_5_2_18 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (227840, 27998400, 10255072, 4066978240)
  | 1 => (181184, 19442928, 7905776, 2440149328)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_18 : checkProfileFor 3301 true 18 5 2 ivs_Up_5_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_18) (mask := mask_Up_5_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Up_5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_18_0.symm | inr hi => subst hi; exact hst_Up_5_2_18_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_19_0 : statsWU 211 70 31 = (226560, 27727040, 10195888, 4009449920) := by decide +kernel
private theorem hst_Up_5_2_19_1 : statsWU 181 68 31 = (179968, 19221616, 7851040, 2399870544) := by decide +kernel
private def ivs_Up_5_2_19 : List AQInterval := [⟨0,224,4,2483144,2636693,3956223217,3646793080,0⟩,⟨0,227,4,2636694,2750570,0,0,0⟩,⟨1,191,3,2750571,2991214,16066047393,15882110147,0⟩,⟨1,195,3,2991215,3265050,10078043401,9894106155,0⟩,⟨1,200,3,3265051,3580066,0,0,0⟩,⟨1,206,3,3580067,3862645,0,0,0⟩,⟨0,232,3,3862646,4221670,0,0,0⟩,⟨1,192,2,4221671,4770000,26678696927,26551315904,0⟩]
private def mask_Up_5_2_19 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226560, 27727040, 10195888, 4009449920)
  | 1 => (179968, 19221616, 7851040, 2399870544)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_19 : checkProfileFor 3301 true 19 5 2 ivs_Up_5_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_19) (mask := mask_Up_5_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Up_5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_19_0.symm | inr hi => subst hi; exact hst_Up_5_2_19_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_20_0 : statsWU 210 70 31 = (225280, 27456960, 10136704, 3952463040) := by decide +kernel
private theorem hst_Up_5_2_20_1 : statsWU 180 68 31 = (178752, 19001520, 7796304, 2360033168) := by decide +kernel
private def ivs_Up_5_2_20 : List AQInterval := [⟨0,228,4,2614215,2763573,0,0,0⟩,⟨1,192,3,2763574,3036639,16688543401,16502856576,0⟩,⟨1,196,3,3036640,3304087,10730539429,10544852604,0⟩,⟨1,201,3,3304088,3620794,0,0,0⟩,⟨0,227,3,3620795,3947112,3573936685,3349354579,0⟩,⟨0,233,3,3947113,4262560,0,0,0⟩,⟨1,192,2,4262561,4770000,26596196927,26468837739,0⟩]
private def mask_Up_5_2_20 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (225280, 27456960, 10136704, 3952463040)
  | 1 => (178752, 19001520, 7796304, 2360033168)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_20 : checkProfileFor 3301 true 20 5 2 ivs_Up_5_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_20) (mask := mask_Up_5_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Up_5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_20_0.symm | inr hi => subst hi; exact hst_Up_5_2_20_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_21_0 : statsWU 209 70 31 = (224000, 27188160, 10077520, 3896015040) := by decide +kernel
private theorem hst_Up_5_2_21_1 : statsWU 179 68 31 = (177536, 18782640, 7741568, 2320634768) := by decide +kernel
private def ivs_Up_5_2_21 : List AQInterval := [⟨1,191,3,2745286,2964070,15380547393,15196791576,0⟩,⟨1,195,3,2964071,3245699,9392543401,9208787584,0⟩,⟨1,200,3,3245700,3561061,0,0,0⟩,⟨1,206,3,3561062,3842665,0,0,0⟩,⟨0,232,3,3842666,4206457,0,0,0⟩,⟨1,192,2,4206458,4770000,26497196927,26369863941,0⟩]
private def mask_Up_5_2_21 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (224000, 27188160, 10077520, 3896015040)
  | 1 => (177536, 18782640, 7741568, 2320634768)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_21 : checkProfileFor 3301 true 21 5 2 ivs_Up_5_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_21) (mask := mask_Up_5_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Up_5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_21_0.symm | inr hi => subst hi; exact hst_Up_5_2_21_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_22_0 : statsWU 208 70 31 = (222720, 26920640, 10018336, 3840103360) := by decide +kernel
private theorem hst_Up_5_2_22_1 : statsWU 178 68 31 = (176320, 18564976, 7686832, 2281672912) := by decide +kernel
private def ivs_Up_5_2_22 : List AQInterval := [⟨1,194,3,2876357,3181751,8084547393,7902722584,0⟩,⟨1,199,3,3181752,3486035,3034039429,2850389611,0⟩,⟨1,204,3,3486036,3742059,0,0,0⟩,⟨0,230,3,3742060,4066363,6870923801,6640354141,0⟩,⟨1,190,2,4066364,4693385,31715696927,31586982778,0⟩,⟨1,197,2,4693386,4770000,8860199595,8738593731,0⟩]
private def mask_Up_5_2_22 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222720, 26920640, 10018336, 3840103360)
  | 1 => (176320, 18564976, 7686832, 2281672912)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_22 : checkProfileFor 3301 true 22 5 2 ivs_Up_5_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_22) (mask := mask_Up_5_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Up_5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_22_0.symm | inr hi => subst hi; exact hst_Up_5_2_22_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_23_0 : statsWU 207 70 31 = (221440, 26654400, 9959152, 3784725440) := by decide +kernel
private theorem hst_Up_5_2_23_1 : statsWU 177 68 31 = (175104, 18348528, 7632096, 2243145168) := by decide +kernel
private def ivs_Up_5_2_23 : List AQInterval := [⟨1,196,3,3007428,3275753,9404539429,9219203552,0⟩,⟨1,200,3,3275754,3539402,0,0,0⟩,⟨1,205,3,3539403,3773824,0,0,0⟩,⟨0,230,3,3773825,4090093,0,0,0⟩,⟨1,190,2,4090094,4685186,31558196927,31429524463,0⟩,⟨1,197,2,4685187,4770000,8792699595,8671111596,0⟩]
private def mask_Up_5_2_23 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (221440, 26654400, 9959152, 3784725440)
  | 1 => (175104, 18348528, 7632096, 2243145168)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_23 : checkProfileFor 3301 true 23 5 2 ivs_Up_5_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_23) (mask := mask_Up_5_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Up_5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_23_0.symm | inr hi => subst hi; exact hst_Up_5_2_23_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_24_0 : statsWU 206 70 31 = (220160, 26389440, 9899968, 3729878720) := by decide +kernel
private theorem hst_Up_5_2_24_1 : statsWU 176 68 31 = (173888, 18133296, 7577360, 2205049104) := by decide +kernel
private def ivs_Up_5_2_24 : List AQInterval := [⟨1,198,3,3138499,3420841,1255043401,1073441309,0⟩,⟨1,203,3,3420842,3670258,0,0,0⟩,⟨0,228,3,3670259,3962769,4374932377,4148427997,0⟩,⟨0,234,3,3962770,4277010,0,0,0⟩,⟨1,192,2,4277011,4770000,26086196927,25958972719,0⟩]
private def mask_Up_5_2_24 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220160, 26389440, 9899968, 3729878720)
  | 1 => (173888, 18133296, 7577360, 2205049104)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_24 : checkProfileFor 3301 true 24 5 2 ivs_Up_5_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_24) (mask := mask_Up_5_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Up_5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_24_0.symm | inr hi => subst hi; exact hst_Up_5_2_24_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_25_0 : statsWU 205 70 31 = (218880, 26125760, 9840784, 3675560640) := by decide +kernel
private theorem hst_Up_5_2_25_1 : statsWU 175 68 31 = (172672, 17919280, 7522624, 2167382288) := by decide +kernel
private def ivs_Up_5_2_25 : List AQInterval := [⟨1,201,3,3269570,3563590,0,0,0⟩,⟨0,226,3,3563591,3805195,12782428082,12551993402,0⟩,⟨0,231,3,3805196,4123646,0,0,0⟩,⟨1,190,2,4123647,4752792,23321702275,23197332894,0⟩,⟨1,198,2,4752793,4770000,9964196927,9841239675,0⟩]
private def mask_Up_5_2_25 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218880, 26125760, 9840784, 3675560640)
  | 1 => (172672, 17919280, 7522624, 2167382288)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_25 : checkProfileFor 3301 true 25 5 2 ivs_Up_5_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_25) (mask := mask_Up_5_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Up_5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_25_0.symm | inr hi => subst hi; exact hst_Up_5_2_25_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_26_0 : statsWU 204 70 31 = (217600, 25863360, 9781600, 3621768640) := by decide +kernel
private theorem hst_Up_5_2_26_1 : statsWU 174 68 31 = (171456, 17706480, 7467888, 2130142288) := by decide +kernel
private def ivs_Up_5_2_26 : List AQInterval := [⟨1,204,3,3400641,3682496,0,0,0⟩,⟨0,229,3,3682497,3991995,5102428082,4874026042,0⟩,⟨0,234,3,3991996,4258923,0,0,0⟩,⟨1,192,2,4258924,4770000,25702196927,25575074351,0⟩]
private def mask_Up_5_2_26 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217600, 25863360, 9781600, 3621768640)
  | 1 => (171456, 17706480, 7467888, 2130142288)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_26 : checkProfileFor 3301 true 26 5 2 ivs_Up_5_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_26) (mask := mask_Up_5_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Up_5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_26_0.symm | inr hi => subst hi; exact hst_Up_5_2_26_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_27_0 : statsWU 203 70 31 = (216320, 25602240, 9722416, 3568500160) := by decide +kernel
private theorem hst_Up_5_2_27_1 : statsWU 173 68 31 = (170240, 17494896, 7413152, 2093326672) := by decide +kernel
private def ivs_Up_5_2_27 : List AQInterval := [⟨0,226,3,3531712,3786673,12300928082,12070620839,0⟩,⟨0,230,3,3786674,4054534,0,0,0⟩,⟨1,190,2,4054535,4651394,30688196927,30559754723,0⟩,⟨1,197,2,4651395,4770000,16247694272,16122019952,0⟩]
private def mask_Up_5_2_27 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216320, 25602240, 9722416, 3568500160)
  | 1 => (170240, 17494896, 7413152, 2093326672)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_27 : checkProfileFor 3301 true 27 5 2 ivs_Up_5_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_27) (mask := mask_Up_5_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Up_5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_27_0.symm | inr hi => subst hi; exact hst_Up_5_2_27_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_28_0 : statsWU 202 70 31 = (215040, 25342400, 9663232, 3515752640) := by decide +kernel
private theorem hst_Up_5_2_28_1 : statsWU 172 68 31 = (169024, 17284528, 7358416, 2056933008) := by decide +kernel
private def ivs_Up_5_2_28 : List AQInterval := [⟨0,228,3,3662783,3928250,3639932377,3413622527,0⟩,⟨0,233,3,3928251,4191703,0,0,0⟩,⟨1,191,2,4191704,4770000,24002699595,23877086016,0⟩]
private def mask_Up_5_2_28 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215040, 25342400, 9663232, 3515752640)
  | 1 => (169024, 17284528, 7358416, 2056933008)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_28 : checkProfileFor 3301 true 28 5 2 ivs_Up_5_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_28) (mask := mask_Up_5_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Up_5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_28_0.symm | inr hi => subst hi; exact hst_Up_5_2_28_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_29_0 : statsWU 201 70 31 = (213760, 25083840, 9604048, 3463523520) := by decide +kernel
private theorem hst_Up_5_2_29_1 : statsWU 171 68 31 = (167808, 17075376, 7303680, 2020958864) := by decide +kernel
private def ivs_Up_5_2_29 : List AQInterval := [⟨0,231,3,3793854,4084878,0,0,0⟩,⟨1,190,2,4084879,4634361,30088196927,29959913523,0⟩,⟨1,196,2,4634362,4770000,14528696927,14404531604,0⟩]
private def mask_Up_5_2_29 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213760, 25083840, 9604048, 3463523520)
  | 1 => (167808, 17075376, 7303680, 2020958864)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_29 : checkProfileFor 3301 true 29 5 2 ivs_Up_5_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_29) (mask := mask_Up_5_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Up_5_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_29_0.symm | inr hi => subst hi; exact hst_Up_5_2_29_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_30_0 : statsWU 200 70 31 = (212480, 24826560, 9544864, 3411810240) := by decide +kernel
private theorem hst_Up_5_2_30_1 : statsWU 170 68 31 = (166592, 16867440, 7248944, 1985401808) := by decide +kernel
private def ivs_Up_5_2_30 : List AQInterval := [⟨0,233,3,3924925,4169201,0,0,0⟩,⟨1,191,2,4169202,4770000,23461199595,23335729333,0⟩]
private def mask_Up_5_2_30 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212480, 24826560, 9544864, 3411810240)
  | 1 => (166592, 16867440, 7248944, 1985401808)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_30 : checkProfileFor 3301 true 30 5 2 ivs_Up_5_2_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_30) (mask := mask_Up_5_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Up_5_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_2_30_0.symm | inr hi => subst hi; exact hst_Up_5_2_30_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_31_1 : statsWU 169 68 31 = (165376, 16660720, 7194208, 1950259408) := by decide +kernel
private def ivs_Up_5_2_31 : List AQInterval := [⟨1,190,2,4055996,4616290,29362196927,29234105671,0⟩,⟨1,196,2,4616291,4770000,13987196927,13863174921,0⟩]
private def mask_Up_5_2_31 (i : Nat) : Bool := (i == 1)
private def pSt_Up_5_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (165376, 16660720, 7194208, 1950259408)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_31 : checkProfileFor 3301 true 31 5 2 ivs_Up_5_2_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_31) (mask := mask_Up_5_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Up_5_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_5_2_31_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_32_1 : statsWU 168 68 31 = (164160, 16455216, 7139472, 1915529232) := by decide +kernel
private def ivs_Up_5_2_32 : List AQInterval := [⟨1,191,2,4187067,4764468,22799699595,22674404410,0⟩,⟨1,198,2,4764469,4770000,8515196927,8392623177,0⟩]
private def mask_Up_5_2_32 (i : Nat) : Bool := (i == 1)
private def pSt_Up_5_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (164160, 16455216, 7139472, 1915529232)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_32 : checkProfileFor 3301 true 32 5 2 ivs_Up_5_2_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_32) (mask := mask_Up_5_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Up_5_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_5_2_32_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_33_1 : statsWU 167 68 31 = (162944, 16250928, 7084736, 1881208848) := by decide +kernel
private def ivs_Up_5_2_33 : List AQInterval := [⟨1,193,2,4318138,4770000,17327699595,17203852666,0⟩]
private def mask_Up_5_2_33 (i : Nat) : Bool := (i == 1)
private def pSt_Up_5_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162944, 16250928, 7084736, 1881208848)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_33 : checkProfileFor 3301 true 33 5 2 ivs_Up_5_2_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_33) (mask := mask_Up_5_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Up_5_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_5_2_33_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_2_34_1 : statsWU 166 68 31 = (161728, 16047856, 7030000, 1847295824) := by decide +kernel
private def ivs_Up_5_2_34 : List AQInterval := [⟨1,194,2,4449209,4770000,18004196927,17879111755,0⟩]
private def mask_Up_5_2_34 (i : Nat) : Bool := (i == 1)
private def pSt_Up_5_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161728, 16047856, 7030000, 1847295824)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_2_34 : checkProfileFor 3301 true 34 5 2 ivs_Up_5_2_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_2) (ySt := yStLit) (pSt := pSt_Up_5_2_34) (mask := mask_Up_5_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Up_5_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_5_2_34_1.symm)
    (by decide +kernel)

theorem groupUp_5_2_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 5 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_Up_5_2_3, hpr_Up_5_2_3⟩
  | 4 => exact ⟨ivs_Up_5_2_4, hpr_Up_5_2_4⟩
  | 5 => exact ⟨ivs_Up_5_2_5, hpr_Up_5_2_5⟩
  | 6 => exact ⟨ivs_Up_5_2_6, hpr_Up_5_2_6⟩
  | 7 => exact ⟨ivs_Up_5_2_7, hpr_Up_5_2_7⟩
  | 8 => exact ⟨ivs_Up_5_2_8, hpr_Up_5_2_8⟩
  | 9 => exact ⟨ivs_Up_5_2_9, hpr_Up_5_2_9⟩
  | 10 => exact ⟨ivs_Up_5_2_10, hpr_Up_5_2_10⟩
  | 11 => exact ⟨ivs_Up_5_2_11, hpr_Up_5_2_11⟩
  | 12 => exact ⟨ivs_Up_5_2_12, hpr_Up_5_2_12⟩
  | 13 => exact ⟨ivs_Up_5_2_13, hpr_Up_5_2_13⟩
  | 14 => exact ⟨ivs_Up_5_2_14, hpr_Up_5_2_14⟩
  | 15 => exact ⟨ivs_Up_5_2_15, hpr_Up_5_2_15⟩
  | 16 => exact ⟨ivs_Up_5_2_16, hpr_Up_5_2_16⟩
  | 17 => exact ⟨ivs_Up_5_2_17, hpr_Up_5_2_17⟩
  | 18 => exact ⟨ivs_Up_5_2_18, hpr_Up_5_2_18⟩
  | 19 => exact ⟨ivs_Up_5_2_19, hpr_Up_5_2_19⟩
  | 20 => exact ⟨ivs_Up_5_2_20, hpr_Up_5_2_20⟩
  | 21 => exact ⟨ivs_Up_5_2_21, hpr_Up_5_2_21⟩
  | 22 => exact ⟨ivs_Up_5_2_22, hpr_Up_5_2_22⟩
  | 23 => exact ⟨ivs_Up_5_2_23, hpr_Up_5_2_23⟩
  | 24 => exact ⟨ivs_Up_5_2_24, hpr_Up_5_2_24⟩
  | 25 => exact ⟨ivs_Up_5_2_25, hpr_Up_5_2_25⟩
  | 26 => exact ⟨ivs_Up_5_2_26, hpr_Up_5_2_26⟩
  | 27 => exact ⟨ivs_Up_5_2_27, hpr_Up_5_2_27⟩
  | 28 => exact ⟨ivs_Up_5_2_28, hpr_Up_5_2_28⟩
  | 29 => exact ⟨ivs_Up_5_2_29, hpr_Up_5_2_29⟩
  | 30 => exact ⟨ivs_Up_5_2_30, hpr_Up_5_2_30⟩
  | 31 => exact ⟨ivs_Up_5_2_31, hpr_Up_5_2_31⟩
  | 32 => exact ⟨ivs_Up_5_2_32, hpr_Up_5_2_32⟩
  | 33 => exact ⟨ivs_Up_5_2_33, hpr_Up_5_2_33⟩
  | 34 => exact ⟨ivs_Up_5_2_34, hpr_Up_5_2_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
