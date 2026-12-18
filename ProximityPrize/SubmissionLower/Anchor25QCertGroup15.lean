import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Lo_8_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (yB174, yT174)
  | 5 => (yB246, yT246)
  | 7 => (yB200, yT200)
  | 9 => (yB273, yT273)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo_8_3_5_2 : statsWU 212 67 31 = (212528, 25969856, 9198608, 3765118224) := by decide +kernel
private theorem hst_Lo_8_3_5_5 : statsWU 205 55 26 = (144585, 16753095, 5161104, 2334853755) := by decide +kernel
private theorem hst_Lo_8_3_5_7 : statsWU 205 63 28 = (182178, 21449676, 7394884, 3003913554) := by decide +kernel
private theorem hst_Lo_8_3_5_9 : statsWU 190 50 22 = (110722, 11864596, 3573970, 1531913574) := by decide +kernel
private def ivs_Lo_8_3_5 : List AQInterval := [⟨9,157,3,642597,1023075,13683687284,13558180895,0⟩,⟨5,171,3,1023076,1266556,25499611095,25342684935,0⟩,⟨5,176,3,1266557,1559860,0,0,0⟩,⟨5,180,3,1559861,1720107,0,0,0⟩,⟨5,183,3,1720108,1806758,0,0,0⟩,⟨7,185,3,1806759,2006084,7887534264,7701854188,0⟩,⟨7,188,3,2006085,2165229,0,0,0⟩,⟨2,196,3,2165230,2382511,1271465154,1059005046,0⟩,⟨2,160,0,2382512,3970000,0,0,0⟩]
private def mask_Lo_8_3_5 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_8_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (212528, 25969856, 9198608, 3765118224)
  | 5 => (144585, 16753095, 5161104, 2334853755)
  | 7 => (182178, 21449676, 7394884, 3003913554)
  | 9 => (110722, 11864596, 3573970, 1531913574)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_5 : checkProfileFor 2550 false 5 8 3 ivs_Lo_8_3_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_5) (mask := mask_Lo_8_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_200.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Lo_8_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_5_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_5_7.symm | inr hi => subst hi; exact hst_Lo_8_3_5_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_6_2 : statsWU 211 67 31 = (211344, 25718848, 9146048, 3711904528) := by decide +kernel
private theorem hst_Lo_8_3_6_5 : statsWU 204 55 26 = (143775, 16587045, 5131575, 2300813505) := by decide +kernel
private theorem hst_Lo_8_3_6_7 : statsWU 204 63 28 = (181134, 21235656, 7351442, 2960039454) := by decide +kernel
private def ivs_Lo_8_3_6 : List AQInterval := [⟨5,170,3,773668,1172847,39495604895,39334828232,0⟩,⟨5,174,3,1172848,1438466,12539611095,12383971215,0⟩,⟨5,178,3,1438467,1644226,0,0,0⟩,⟨5,182,3,1644227,1779819,0,0,0⟩,⟨7,184,3,1779820,1906591,27435526681,27244896015,0⟩,⟨7,186,3,1906592,2050969,9323530464,9136199265,0⟩,⟨7,189,3,2050970,2207004,0,0,0⟩,⟨2,197,3,2207005,2426364,3191460915,2977127364,0⟩,⟨2,200,3,2426365,2564126,0,0,0⟩,⟨2,160,0,2564127,3970000,0,0,0⟩]
private def mask_Lo_8_3_6 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_8_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (211344, 25718848, 9146048, 3711904528)
  | 5 => (143775, 16587045, 5131575, 2300813505)
  | 7 => (181134, 21235656, 7351442, 2960039454)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_6 : checkProfileFor 2550 false 6 8 3 ivs_Lo_8_3_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_6) (mask := mask_Lo_8_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_200.symm)
    (by intro i hi; unfold mask_Lo_8_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_6_5.symm | inr hi => subst hi; exact hst_Lo_8_3_6_7.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_7_2 : statsWU 210 67 31 = (210160, 25469024, 9093488, 3659191664) := by decide +kernel
private theorem hst_Lo_8_3_7_5 : statsWU 203 55 26 = (142965, 16421805, 5102046, 2267104545) := by decide +kernel
private theorem hst_Lo_8_3_7_7 : statsWU 203 63 28 = (180090, 21022680, 7308000, 2916592350) := by decide +kernel
private def ivs_Lo_8_3_7 : List AQInterval := [⟨5,172,3,904739,1307453,25999607990,25841399520,0⟩,⟨5,176,3,1307454,1556021,0,0,0⟩,⟨5,180,3,1556022,1715797,0,0,0⟩,⟨5,183,3,1715798,1801768,0,0,0⟩,⟨7,185,3,1801769,1998005,7819534264,7633860937,0⟩,⟨7,188,3,1998006,2157789,0,0,0⟩,⟨2,196,3,2157790,2374415,1203465154,991011795,0⟩,⟨2,199,3,2374416,2517769,0,0,0⟩,⟨2,202,3,2517770,2637154,0,0,0⟩,⟨5,183,2,2637155,3024982,60563741766,60455211891,0⟩,⟨2,161,0,3024983,3970000,0,0,0⟩]
private def mask_Lo_8_3_7 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_8_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (210160, 25469024, 9093488, 3659191664)
  | 5 => (142965, 16421805, 5102046, 2267104545)
  | 7 => (180090, 21022680, 7308000, 2916592350)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_7 : checkProfileFor 2550 false 7 8 3 ivs_Lo_8_3_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_7) (mask := mask_Lo_8_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_200.symm)
    (by intro i hi; unfold mask_Lo_8_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_7_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_7_5.symm | inr hi => subst hi; exact hst_Lo_8_3_7_7.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_8_2 : statsWU 209 67 31 = (208976, 25220384, 9040928, 3606977264) := by decide +kernel
private theorem hst_Lo_8_3_8_5 : statsWU 202 55 26 = (142155, 16257375, 5072517, 2233725255) := by decide +kernel
private theorem hst_Lo_8_3_8_7 : statsWU 202 63 28 = (179046, 20810748, 7264558, 2873570154) := by decide +kernel
private theorem hst_Lo_8_3_8_9 : statsWU 187 50 22 = (108721, 11486407, 3508006, 1460434519) := by decide +kernel
private def ivs_Lo_8_3_8 : List AQInterval := [⟨5,174,3,1035810,1386354,26995601811,26834841425,0⟩,⟨5,178,3,1386355,1640413,103607990,0,0⟩,⟨5,182,3,1640414,1774917,0,0,0⟩,⟨7,184,3,1774918,1897459,27131526681,26940926187,0⟩,⟨7,186,3,1897460,2043240,9159530464,8972215542,0⟩,⟨7,189,3,2043241,2199416,0,0,0⟩,⟨2,196,3,2199417,2370290,1135465154,923018544,0⟩,⟨2,199,3,2370291,2514071,0,0,0⟩,⟨2,202,3,2514072,2632492,0,0,0⟩,⟨9,172,2,2632493,2887174,22851797609,22769180321,0⟩,⟨2,159,0,2887175,3970000,0,0,0⟩]
private def mask_Lo_8_3_8 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_8_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (208976, 25220384, 9040928, 3606977264)
  | 5 => (142155, 16257375, 5072517, 2233725255)
  | 7 => (179046, 20810748, 7264558, 2873570154)
  | 9 => (108721, 11486407, 3508006, 1460434519)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_8 : checkProfileFor 2550 false 8 8 3 ivs_Lo_8_3_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_8) (mask := mask_Lo_8_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_200.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Lo_8_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_8_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_8_7.symm | inr hi => subst hi; exact hst_Lo_8_3_8_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_9_2 : statsWU 208 67 31 = (207792, 24972928, 8988368, 3555258960) := by decide +kernel
private theorem hst_Lo_8_3_9_5 : statsWU 201 55 26 = (141345, 16093755, 5042988, 2200674015) := by decide +kernel
private theorem hst_Lo_8_3_9_7 : statsWU 201 63 28 = (178002, 20599860, 7221116, 2830970778) := by decide +kernel
private theorem hst_Lo_8_3_9_9 : statsWU 186 50 22 = (108054, 11361678, 3486018, 1437110196) := by decide +kernel
private def ivs_Lo_8_3_9 : List AQInterval := [⟨5,177,3,1166881,1551547,14035601811,13876127705,0⟩,⟨5,180,3,1551548,1711627,0,0,0⟩,⟨5,183,3,1711628,1796780,0,0,0⟩,⟨7,185,3,1796781,1990119,7655534264,7469877214,0⟩,⟨7,188,3,1990120,2150198,0,0,0⟩,⟨2,196,3,2150199,2313731,25391452495,25171572854,0⟩,⟨2,198,3,2313732,2458115,4787456695,4571289401,0⟩,⟨2,201,3,2458116,2591096,0,0,0⟩,⟨9,172,2,2591097,2877627,22851797609,22769180321,0⟩,⟨5,186,2,2877628,3272248,39719743845,39614108100,0⟩,⟨2,160,0,3272249,3970000,0,0,0⟩]
private def mask_Lo_8_3_9 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_8_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (207792, 24972928, 8988368, 3555258960)
  | 5 => (141345, 16093755, 5042988, 2200674015)
  | 7 => (178002, 20599860, 7221116, 2830970778)
  | 9 => (108054, 11361678, 3486018, 1437110196)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_9 : checkProfileFor 2550 false 9 8 3 ivs_Lo_8_3_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_9) (mask := mask_Lo_8_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_200.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Lo_8_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_9_7.symm | inr hi => subst hi; exact hst_Lo_8_3_9_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_10_2 : statsWU 207 67 31 = (206608, 24726656, 8935808, 3504034384) := by decide +kernel
private theorem hst_Lo_8_3_10_5 : statsWU 200 55 26 = (140535, 15930945, 5013459, 2167949205) := by decide +kernel
private theorem hst_Lo_8_3_10_7 : statsWU 200 63 28 = (176958, 20390016, 7177674, 2788792134) := by decide +kernel
private theorem hst_Lo_8_3_10_9 : statsWU 185 50 22 = (107387, 11237616, 3464030, 1414034664) := by decide +kernel
private def ivs_Lo_8_3_10 : List AQInterval := [⟨5,179,3,1297952,1673702,547604895,390693821,0⟩,⟨5,182,3,1673703,1770016,0,0,0⟩,⟨7,184,3,1770017,1888368,26647526681,26456974224,0⟩,⟨7,186,3,1888369,2035652,8855530464,8668245714,0⟩,⟨7,189,3,2035653,2190629,0,0,0⟩,⟨2,196,3,2190630,2362142,907465154,695041173,0⟩,⟨2,199,3,2362143,2505318,0,0,0⟩,⟨2,202,3,2505319,2622763,0,0,0⟩,⟨9,172,2,2622764,2873795,22851797609,22769180321,0⟩,⟨9,175,2,2873796,3175004,5847799361,5767565264,0⟩,⟨2,195,2,3175005,3710403,112531639199,112377232401,0⟩,⟨2,162,0,3710404,3970000,0,0,0⟩]
private def mask_Lo_8_3_10 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_8_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (206608, 24726656, 8935808, 3504034384)
  | 5 => (140535, 15930945, 5013459, 2167949205)
  | 7 => (176958, 20390016, 7177674, 2788792134)
  | 9 => (107387, 11237616, 3464030, 1414034664)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_10 : checkProfileFor 2550 false 10 8 3 ivs_Lo_8_3_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_10) (mask := mask_Lo_8_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_200.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Lo_8_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_10_7.symm | inr hi => subst hi; exact hst_Lo_8_3_10_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_11_2 : statsWU 206 67 31 = (205424, 24481568, 8883248, 3453301168) := by decide +kernel
private theorem hst_Lo_8_3_11_5 : statsWU 199 55 26 = (139725, 15768945, 4983930, 2135549205) := by decide +kernel
private theorem hst_Lo_8_3_11_7 : statsWU 199 63 28 = (175914, 20181216, 7134232, 2747032134) := by decide +kernel
private theorem hst_Lo_8_3_11_9 : statsWU 184 50 22 = (106720, 11114221, 3442042, 1391206589) := by decide +kernel
private def ivs_Lo_8_3_11 : List AQInterval := [⟨5,181,3,1429023,1735453,1443598739,1284154805,0⟩,⟨5,184,3,1735454,1807917,0,0,0⟩,⟨7,185,3,1807918,1982117,7351534264,7165907386,0⟩,⟨7,188,3,1982118,2140628,0,0,0⟩,⟨2,195,3,2140629,2261994,22923456695,22705489403,0⟩,⟨2,197,3,2261995,2406679,2507460915,2293195251,0⟩,⟨2,200,3,2406680,2542566,0,0,0⟩,⟨2,203,3,2542567,2648478,0,0,0⟩,⟨9,172,2,2648479,2869988,22851797609,22769180321,0⟩,⟨9,175,2,2869989,3171019,5847799361,5767565264,0⟩,⟨5,189,2,3171020,3472927,31403741766,31298106021,0⟩,⟨2,160,0,3472928,3970000,0,0,0⟩]
private def mask_Lo_8_3_11 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_8_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (205424, 24481568, 8883248, 3453301168)
  | 5 => (139725, 15768945, 4983930, 2135549205)
  | 7 => (175914, 20181216, 7134232, 2747032134)
  | 9 => (106720, 11114221, 3442042, 1391206589)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_11 : checkProfileFor 2550 false 11 8 3 ivs_Lo_8_3_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_11) (mask := mask_Lo_8_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_200.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Lo_8_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_11_7.symm | inr hi => subst hi; exact hst_Lo_8_3_11_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_12_2 : statsWU 205 67 31 = (204240, 24237664, 8830688, 3403056944) := by decide +kernel
private theorem hst_Lo_8_3_12_5 : statsWU 198 55 26 = (138915, 15607755, 4954401, 2103472395) := by decide +kernel
private theorem hst_Lo_8_3_12_7 : statsWU 198 63 28 = (174870, 19973460, 7090790, 2705688690) := by decide +kernel
private theorem hst_Lo_8_3_12_9 : statsWU 183 50 22 = (106053, 10991493, 3420054, 1368624637) := by decide +kernel
private def ivs_Lo_8_3_12 : List AQInterval := [⟨5,183,3,1560094,1788276,0,0,0⟩,⟨7,184,3,1788277,1879098,25939526681,25749044493,0⟩,⟨7,186,3,1879099,2027982,8371530464,8184293751,0⟩,⟨7,189,3,2027983,2180235,0,0,0⟩,⟨2,196,3,2180236,2353985,519465154,307079682,0⟩,⟨2,199,3,2353986,2496217,0,0,0⟩,⟨2,202,3,2496218,2611440,0,0,0⟩,⟨9,172,2,2611441,2865527,22851797609,22769180321,0⟩,⟨9,175,2,2865528,3104836,15863795862,15781178574,0⟩,⟨5,188,2,3104837,3395403,29999743845,29895072810,0⟩,⟨2,197,2,3395404,3817509,98283639199,98130646515,0⟩,⟨2,160,0,3817510,3970000,0,0,0⟩]
private def mask_Lo_8_3_12 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_8_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (204240, 24237664, 8830688, 3403056944)
  | 5 => (138915, 15607755, 4954401, 2103472395)
  | 7 => (174870, 19973460, 7090790, 2705688690)
  | 9 => (106053, 10991493, 3420054, 1368624637)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_12 : checkProfileFor 2550 false 12 8 3 ivs_Lo_8_3_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_12) (mask := mask_Lo_8_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_200.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Lo_8_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_12_7.symm | inr hi => subst hi; exact hst_Lo_8_3_12_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_13_2 : statsWU 204 67 31 = (203056, 23994944, 8778128, 3353299344) := by decide +kernel
private theorem hst_Lo_8_3_13_5 : statsWU 197 55 26 = (138105, 15447375, 4924872, 2071717155) := by decide +kernel
private theorem hst_Lo_8_3_13_7 : statsWU 197 63 28 = (173826, 19766748, 7047348, 2664759714) := by decide +kernel
private theorem hst_Lo_8_3_13_9 : statsWU 182 50 22 = (105386, 10869432, 3398066, 1346287474) := by decide +kernel
private def ivs_Lo_8_3_13 : List AQInterval := [⟨5,185,3,1691165,1804225,0,0,0⟩,⟨7,186,3,1804226,2023135,8047530464,7860325908,0⟩,⟨7,188,3,2023136,2130368,0,0,0⟩,⟨2,195,3,2130369,2252087,22087456695,21869572376,0⟩,⟨2,197,3,2252088,2398698,1915460915,1701254007,0⟩,⟨2,200,3,2398699,2532701,0,0,0⟩,⟨2,202,3,2532702,2604211,0,0,0⟩,⟨9,172,2,2604212,2861146,22851797609,22769180321,0⟩,⟨9,175,2,2861147,3101222,15863795862,15781178574,0⟩,⟨5,188,2,3101223,3391214,29999743845,29895072810,0⟩,⟨5,191,2,3391215,3645809,21683741766,21579070731,0⟩,⟨2,200,2,3645810,3970000,67003642019,66854873415,0⟩]
private def mask_Lo_8_3_13 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_8_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (203056, 23994944, 8778128, 3353299344)
  | 5 => (138105, 15447375, 4924872, 2071717155)
  | 7 => (173826, 19766748, 7047348, 2664759714)
  | 9 => (105386, 10869432, 3398066, 1346287474)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_13 : checkProfileFor 2550 false 13 8 3 ivs_Lo_8_3_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_13) (mask := mask_Lo_8_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_200.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Lo_8_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_13_7.symm | inr hi => subst hi; exact hst_Lo_8_3_13_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_14_2 : statsWU 203 67 31 = (201872, 23753408, 8725568, 3304026000) := by decide +kernel
private theorem hst_Lo_8_3_14_5 : statsWU 196 55 26 = (137295, 15287805, 4895343, 2040281865) := by decide +kernel
private theorem hst_Lo_8_3_14_7 : statsWU 196 63 28 = (172782, 19561080, 7003906, 2624243118) := by decide +kernel
private theorem hst_Lo_8_3_14_9 : statsWU 181 50 22 = (104719, 10748038, 3376078, 1324193766) := by decide +kernel
private def ivs_Lo_8_3_14 : List AQInterval := [⟨7,189,3,1822236,2135044,11023519170,10831535528,0⟩,⟨2,195,3,2135045,2246836,21563456695,21345624383,0⟩,⟨2,197,3,2246837,2394568,1531460915,1317292119,0⟩,⟨2,200,3,2394569,2527408,0,0,0⟩,⟨2,202,3,2527409,2596518,0,0,0⟩,⟨9,172,2,2596519,2856845,22851797609,22769180321,0⟩,⟨9,175,2,2856846,3097672,15863795862,15781178574,0⟩,⟨5,188,2,3097673,3386438,29999743845,29895072810,0⟩,⟨5,191,2,3386439,3641850,21683741766,21579070731,0⟩,⟨2,200,2,3641851,3970000,66979642019,66830875797,0⟩]
private def mask_Lo_8_3_14 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_8_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (201872, 23753408, 8725568, 3304026000)
  | 5 => (137295, 15287805, 4895343, 2040281865)
  | 7 => (172782, 19561080, 7003906, 2624243118)
  | 9 => (104719, 10748038, 3376078, 1324193766)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_14 : checkProfileFor 2550 false 14 8 3 ivs_Lo_8_3_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_14) (mask := mask_Lo_8_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_200.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Lo_8_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_14_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_14_7.symm | inr hi => subst hi; exact hst_Lo_8_3_14_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_15_2 : statsWU 202 67 31 = (200688, 23513056, 8673008, 3255234544) := by decide +kernel
private theorem hst_Lo_8_3_15_5 : statsWU 195 55 26 = (136485, 15129045, 4865814, 2009164905) := by decide +kernel
private theorem hst_Lo_8_3_15_7 : statsWU 195 63 28 = (171738, 19356456, 6960464, 2584136814) := by decide +kernel
private theorem hst_Lo_8_3_15_9 : statsWU 180 50 22 = (104052, 10627311, 3354090, 1302342179) := by decide +kernel
private def ivs_Lo_8_3_15 : List AQInterval := [⟨7,191,3,1953307,2156237,12387511739,12192442613,0⟩,⟨2,196,3,2156238,2337327,0,0,0⟩,⟨2,199,3,2337328,2481231,0,0,0⟩,⟨2,201,3,2481232,2556585,0,0,0⟩,⟨9,171,2,2556586,2785463,21855799361,21773976470,0⟩,⟨9,174,2,2785464,3039922,14847797609,14765974718,0⟩,⟨9,177,2,3039923,3265840,7859795862,7777972971,0⟩,⟨5,190,2,3265841,3576666,20279743845,20176037520,0⟩,⟨7,194,2,3576667,3936886,51939685711,51809757933,0⟩,⟨2,203,2,3936887,3970000,55659639199,55510876947,0⟩]
private def mask_Lo_8_3_15 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_8_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (200688, 23513056, 8673008, 3255234544)
  | 5 => (136485, 15129045, 4865814, 2009164905)
  | 7 => (171738, 19356456, 6960464, 2584136814)
  | 9 => (104052, 10627311, 3354090, 1302342179)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_15 : checkProfileFor 2550 false 15 8 3 ivs_Lo_8_3_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_15) (mask := mask_Lo_8_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_200.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Lo_8_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_15_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_15_7.symm | inr hi => subst hi; exact hst_Lo_8_3_15_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_16_2 : statsWU 201 67 31 = (199504, 23273888, 8620448, 3206922608) := by decide +kernel
private theorem hst_Lo_8_3_16_5 : statsWU 194 55 26 = (135675, 14971095, 4836285, 1978364655) := by decide +kernel
private theorem hst_Lo_8_3_16_7 : statsWU 194 63 28 = (170694, 19152876, 6917022, 2544438714) := by decide +kernel
private theorem hst_Lo_8_3_16_9 : statsWU 179 50 22 = (103385, 10507251, 3332102, 1280731379) := by decide +kernel
private def ivs_Lo_8_3_16 : List AQInterval := [⟨7,194,3,2084378,2249275,0,0,0⟩,⟨2,197,3,2249276,2384684,555460915,341388987,0⟩,⟨2,200,3,2384685,2513504,0,0,0⟩,⟨2,202,3,2513505,2578872,0,0,0⟩,⟨9,171,2,2578873,2781201,21855799361,21773976470,0⟩,⟨9,174,2,2781202,3036416,14847797609,14765974718,0⟩,⟨9,177,2,3036417,3262354,7859795862,7777972971,0⟩,⟨5,190,2,3262355,3572727,20279743845,20176037520,0⟩,⟨7,194,2,3572728,3933163,51879685711,51749763888,0⟩,⟨2,203,2,3933164,3970000,55599639199,55450882902,0⟩]
private def mask_Lo_8_3_16 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_8_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (199504, 23273888, 8620448, 3206922608)
  | 5 => (135675, 14971095, 4836285, 1978364655)
  | 7 => (170694, 19152876, 6917022, 2544438714)
  | 9 => (103385, 10507251, 3332102, 1280731379)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_16 : checkProfileFor 2550 false 16 8 3 ivs_Lo_8_3_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_16) (mask := mask_Lo_8_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_200.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Lo_8_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_16_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_16_7.symm | inr hi => subst hi; exact hst_Lo_8_3_16_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_17_2 : statsWU 200 67 31 = (198320, 23035904, 8567888, 3159087824) := by decide +kernel
private theorem hst_Lo_8_3_17_5 : statsWU 193 55 26 = (134865, 14813955, 4806756, 1947879495) := by decide +kernel
private theorem hst_Lo_8_3_17_9 : statsWU 178 50 22 = (102718, 10387858, 3310114, 1259360032) := by decide +kernel
private def ivs_Lo_8_3_17 : List AQInterval := [⟨2,200,3,2215449,2496005,4071448316,3852025622,0⟩,⟨9,171,2,2496006,2702098,31831795862,31747593750,0⟩,⟨9,173,2,2702099,2970335,13851799361,13770770867,0⟩,⟨9,176,2,2970336,3207578,6843797609,6762769115,0⟩,⟨5,189,2,3207579,3438271,31403741766,31298106021,0⟩,⟨5,192,2,3438272,3753460,10559743845,10457002230,0⟩,⟨2,201,2,3753461,3970000,69611639199,69461492211,0⟩]
private def mask_Lo_8_3_17 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_8_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198320, 23035904, 8567888, 3159087824)
  | 5 => (134865, 14813955, 4806756, 1947879495)
  | 9 => (102718, 10387858, 3310114, 1259360032)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_17 : checkProfileFor 2550 false 17 8 3 ivs_Lo_8_3_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_17) (mask := mask_Lo_8_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Lo_8_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_17_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_17_5.symm | inr hi => subst hi; exact hst_Lo_8_3_17_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_18_2 : statsWU 199 67 31 = (197136, 22799104, 8515328, 3111727824) := by decide +kernel
private theorem hst_Lo_8_3_18_5 : statsWU 192 55 26 = (134055, 14657625, 4777227, 1917707805) := by decide +kernel
private theorem hst_Lo_8_3_18_9 : statsWU 177 50 22 = (102051, 10269132, 3288126, 1238226804) := by decide +kernel
private def ivs_Lo_8_3_18 : List AQInterval := [⟨2,203,3,2346520,2554738,0,0,0⟩,⟨9,171,2,2554739,2772936,21851799361,21769976867,0⟩,⟨9,174,2,2772937,3029243,14843797609,14761975115,0⟩,⟨9,177,2,3029244,3255591,7855795862,7773973368,0⟩,⟨5,190,2,3255592,3565035,20279743845,20176037520,0⟩,⟨5,193,2,3565036,3808275,11963741766,11860035441,0⟩,⟨2,201,2,3808276,3970000,49791644851,49645708842,0⟩]
private def mask_Lo_8_3_18 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_8_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (197136, 22799104, 8515328, 3111727824)
  | 5 => (134055, 14657625, 4777227, 1917707805)
  | 9 => (102051, 10269132, 3288126, 1238226804)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_18 : checkProfileFor 2550 false 18 8 3 ivs_Lo_8_3_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_18) (mask := mask_Lo_8_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Lo_8_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_18_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_18_5.symm | inr hi => subst hi; exact hst_Lo_8_3_18_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_19_2 : statsWU 198 67 31 = (195952, 22563488, 8462768, 3064840240) := by decide +kernel
private theorem hst_Lo_8_3_19_5 : statsWU 191 55 26 = (133245, 14502105, 4747698, 1887847965) := by decide +kernel
private theorem hst_Lo_8_3_19_9 : statsWU 176 50 22 = (101384, 10151073, 3266138, 1217330361) := by decide +kernel
private def ivs_Lo_8_3_19 : List AQInterval := [⟨2,205,3,2477591,2567224,0,0,0⟩,⟨9,171,2,2567225,2768950,21839799361,21757978058,0⟩,⟨9,174,2,2768951,3025315,14831797609,14749976306,0⟩,⟨9,177,2,3025316,3251952,7843795862,7761974559,0⟩,⟨5,190,2,3251953,3561281,20279743845,20176037520,0⟩,⟨5,193,2,3561282,3804557,11963741766,11860035441,0⟩,⟨2,201,2,3804558,3970000,49707644851,49561717179,0⟩]
private def mask_Lo_8_3_19 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_8_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (195952, 22563488, 8462768, 3064840240)
  | 5 => (133245, 14502105, 4747698, 1887847965)
  | 9 => (101384, 10151073, 3266138, 1217330361)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_19 : checkProfileFor 2550 false 19 8 3 ivs_Lo_8_3_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_19) (mask := mask_Lo_8_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Lo_8_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_19_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_19_5.symm | inr hi => subst hi; exact hst_Lo_8_3_19_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_20_2 : statsWU 197 67 31 = (194768, 22329056, 8410208, 3018422704) := by decide +kernel
private theorem hst_Lo_8_3_20_5 : statsWU 190 55 26 = (132435, 14347395, 4718169, 1858298355) := by decide +kernel
private theorem hst_Lo_8_3_20_9 : statsWU 175 50 22 = (100717, 10033681, 3244150, 1196669369) := by decide +kernel
private def ivs_Lo_8_3_20 : List AQInterval := [⟨9,172,2,2608662,2833028,22771797609,22689188261,0⟩,⟨9,174,2,2833029,3021518,14807797609,14725978688,0⟩,⟨9,177,2,3021519,3248218,7819795862,7737976941,0⟩,⟨5,190,2,3248219,3557589,20279743845,20176037520,0⟩,⟨5,193,2,3557590,3800899,11963741766,11860035441,0⟩,⟨2,201,2,3800900,3970000,49595644851,49449728295,0⟩]
private def mask_Lo_8_3_20 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_8_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (194768, 22329056, 8410208, 3018422704)
  | 5 => (132435, 14347395, 4718169, 1858298355)
  | 9 => (100717, 10033681, 3244150, 1196669369)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_20 : checkProfileFor 2550 false 20 8 3 ivs_Lo_8_3_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_20) (mask := mask_Lo_8_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Lo_8_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_20_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_20_5.symm | inr hi => subst hi; exact hst_Lo_8_3_20_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_21_2 : statsWU 196 67 31 = (193584, 22095808, 8357648, 2972472848) := by decide +kernel
private theorem hst_Lo_8_3_21_5 : statsWU 189 55 26 = (131625, 14193495, 4688640, 1829057355) := by decide +kernel
private theorem hst_Lo_8_3_21_9 : statsWU 174 50 22 = (100050, 9916956, 3222162, 1176242494) := by decide +kernel
private def ivs_Lo_8_3_21 : List AQInterval := [⟨9,174,2,2739733,3017843,14767797609,14685982658,0⟩,⟨9,176,2,3017844,3194355,6803797609,6722773085,0⟩,⟨5,189,2,3194356,3421502,31363741766,31258109991,0⟩,⟨5,192,2,3421503,3738335,10559743845,10457002230,0⟩,⟨2,200,2,3738336,3970000,66139642019,65990959167,0⟩]
private def mask_Lo_8_3_21 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_8_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (193584, 22095808, 8357648, 2972472848)
  | 5 => (131625, 14193495, 4688640, 1829057355)
  | 9 => (100050, 9916956, 3222162, 1176242494)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_21 : checkProfileFor 2550 false 21 8 3 ivs_Lo_8_3_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_21) (mask := mask_Lo_8_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Lo_8_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_21_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_3_21_5.symm | inr hi => subst hi; exact hst_Lo_8_3_21_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_22_2 : statsWU 195 67 31 = (192400, 21863744, 8305088, 2926988304) := by decide +kernel
private theorem hst_Lo_8_3_22_5 : statsWU 188 55 26 = (130815, 14040405, 4659111, 1800123345) := by decide +kernel
private def ivs_Lo_8_3_22 : List AQInterval := [⟨5,186,2,2870804,3128875,39639743845,39534116040,0⟩,⟨5,188,2,3128876,3351041,29959743845,29855076780,0⟩,⟨5,191,2,3351042,3612491,21643741766,21539074701,0⟩,⟨5,194,2,3612492,3909562,839743845,737966940,0⟩,⟨2,202,2,3909563,3970000,51931642019,51784369311,0⟩]
private def mask_Lo_8_3_22 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (192400, 21863744, 8305088, 2926988304)
  | 5 => (130815, 14040405, 4659111, 1800123345)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_22 : checkProfileFor 2550 false 22 8 3 ivs_Lo_8_3_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_22) (mask := mask_Lo_8_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => subst hi; exact hyWU_246.symm)
    (by intro i hi; unfold mask_Lo_8_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_22_2.symm | inr hi => subst hi; exact hst_Lo_8_3_22_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_23_2 : statsWU 194 67 31 = (191216, 21632864, 8252528, 2881966704) := by decide +kernel
private theorem hst_Lo_8_3_23_5 : statsWU 187 55 26 = (130005, 13888125, 4629582, 1771494705) := by decide +kernel
private def ivs_Lo_8_3_23 : List AQInterval := [⟨5,187,2,3001875,3200684,40899741766,40793163543,0⟩,⟨5,189,2,3200685,3413802,31263741766,31158119916,0⟩,⟨5,192,2,3413803,3731185,10543743845,10441003818,0⟩,⟨2,200,2,3731186,3970000,65563642019,65415016335,0⟩]
private def mask_Lo_8_3_23 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (191216, 21632864, 8252528, 2881966704)
  | 5 => (130005, 13888125, 4629582, 1771494705)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_23 : checkProfileFor 2550 false 23 8 3 ivs_Lo_8_3_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_23) (mask := mask_Lo_8_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => subst hi; exact hyWU_246.symm)
    (by intro i hi; unfold mask_Lo_8_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_23_2.symm | inr hi => subst hi; exact hst_Lo_8_3_23_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_24_2 : statsWU 193 67 31 = (190032, 21403168, 8199968, 2837405680) := by decide +kernel
private theorem hst_Lo_8_3_24_5 : statsWU 186 55 26 = (129195, 13736655, 4600053, 1743169815) := by decide +kernel
private def ivs_Lo_8_3_24 : List AQInterval := [⟨5,189,2,3132946,3410122,31179741766,31074128253,0⟩,⟨5,192,2,3410123,3727743,10519743845,10417006200,0⟩,⟨2,200,2,3727744,3970000,65199642019,65051052462,0⟩]
private def mask_Lo_8_3_24 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (190032, 21403168, 8199968, 2837405680)
  | 5 => (129195, 13736655, 4600053, 1743169815)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_24 : checkProfileFor 2550 false 24 8 3 ivs_Lo_8_3_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_24) (mask := mask_Lo_8_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => subst hi; exact hyWU_246.symm)
    (by intro i hi; unfold mask_Lo_8_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_24_2.symm | inr hi => subst hi; exact hst_Lo_8_3_24_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_25_2 : statsWU 192 67 31 = (188848, 21174656, 8147408, 2793302864) := by decide +kernel
private theorem hst_Lo_8_3_25_5 : statsWU 185 55 26 = (128385, 13585995, 4570524, 1715147055) := by decide +kernel
private def ivs_Lo_8_3_25 : List AQInterval := [⟨5,190,2,3264017,3538029,20139743845,20036051415,0⟩,⟨5,193,2,3538030,3783930,11823741766,11720049336,0⟩,⟨2,201,2,3783931,3970000,48475644851,48329839455,0⟩]
private def mask_Lo_8_3_25 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (188848, 21174656, 8147408, 2793302864)
  | 5 => (128385, 13585995, 4570524, 1715147055)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_25 : checkProfileFor 2550 false 25 8 3 ivs_Lo_8_3_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_25) (mask := mask_Lo_8_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => subst hi; exact hyWU_246.symm)
    (by intro i hi; unfold mask_Lo_8_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_25_2.symm | inr hi => subst hi; exact hst_Lo_8_3_25_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_26_7 : statsWU 184 63 28 = (160254, 17174496, 6482602, 2169449574) := by decide +kernel
private def ivs_Lo_8_3_26 : List AQInterval := [⟨7,192,2,3395088,3657844,61283685711,61152830541,0⟩,⟨7,194,2,3657845,3970000,33247690778,33121629780,0⟩]
private def mask_Lo_8_3_26 (i : Nat) : Bool := (i == 7)
private def pSt_Lo_8_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (160254, 17174496, 6482602, 2169449574)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_26 : checkProfileFor 2550 false 26 8 3 ivs_Lo_8_3_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_26) (mask := mask_Lo_8_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_200.symm)
    (by intro i hi; unfold mask_Lo_8_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_8_3_26_7.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_27_2 : statsWU 190 67 31 = (186480, 20721184, 8042288, 2706462384) := by decide +kernel
private theorem hst_Lo_8_3_27_5 : statsWU 183 55 26 = (126765, 13287105, 4511466, 1660001445) := by decide +kernel
private def ivs_Lo_8_3_27 : List AQInterval := [⟨5,193,2,3526159,3777734,11627741766,11524068789,0⟩,⟨2,201,2,3777735,3970000,47691644851,47545917267,0⟩]
private def mask_Lo_8_3_27 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (186480, 20721184, 8042288, 2706462384)
  | 5 => (126765, 13287105, 4511466, 1660001445)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_27 : checkProfileFor 2550 false 27 8 3 ivs_Lo_8_3_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_27) (mask := mask_Lo_8_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => subst hi; exact hyWU_246.symm)
    (by intro i hi; unfold mask_Lo_8_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_27_2.symm | inr hi => subst hi; exact hst_Lo_8_3_27_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_28_2 : statsWU 189 67 31 = (185296, 20496224, 7989728, 2663719984) := by decide +kernel
private theorem hst_Lo_8_3_28_5 : statsWU 182 55 26 = (125955, 13138875, 4481937, 1632875355) := by decide +kernel
private def ivs_Lo_8_3_28 : List AQInterval := [⟨5,194,2,3657230,3889044,615743845,513989172,0⟩,⟨2,202,2,3889045,3970000,49547642019,49400605923,0⟩]
private def mask_Lo_8_3_28 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (185296, 20496224, 7989728, 2663719984)
  | 5 => (125955, 13138875, 4481937, 1632875355)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_28 : checkProfileFor 2550 false 28 8 3 ivs_Lo_8_3_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_28) (mask := mask_Lo_8_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => subst hi; exact hyWU_246.symm)
    (by intro i hi; unfold mask_Lo_8_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_3_28_2.symm | inr hi => subst hi; exact hst_Lo_8_3_28_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_3_29_2 : statsWU 188 67 31 = (184112, 20272448, 7937168, 2621426320) := by decide +kernel
private def ivs_Lo_8_3_29 : List AQInterval := [⟨2,201,2,3788301,3970000,46667644851,46522018899,0⟩]
private def mask_Lo_8_3_29 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_8_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (184112, 20272448, 7937168, 2621426320)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_3_29 : checkProfileFor 2550 false 29 8 3 ivs_Lo_8_3_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_3) (ySt := yStLit) (pSt := pSt_Lo_8_3_29) (mask := mask_Lo_8_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Lo_8_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_8_3_29_2.symm)
    (by decide +kernel)

theorem groupLo_8_3_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 29) :
    ∃ ivs : List AQInterval, checkProfileFor 2550 false d 8 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_Lo_8_3_5, hpr_Lo_8_3_5⟩
  | 6 => exact ⟨ivs_Lo_8_3_6, hpr_Lo_8_3_6⟩
  | 7 => exact ⟨ivs_Lo_8_3_7, hpr_Lo_8_3_7⟩
  | 8 => exact ⟨ivs_Lo_8_3_8, hpr_Lo_8_3_8⟩
  | 9 => exact ⟨ivs_Lo_8_3_9, hpr_Lo_8_3_9⟩
  | 10 => exact ⟨ivs_Lo_8_3_10, hpr_Lo_8_3_10⟩
  | 11 => exact ⟨ivs_Lo_8_3_11, hpr_Lo_8_3_11⟩
  | 12 => exact ⟨ivs_Lo_8_3_12, hpr_Lo_8_3_12⟩
  | 13 => exact ⟨ivs_Lo_8_3_13, hpr_Lo_8_3_13⟩
  | 14 => exact ⟨ivs_Lo_8_3_14, hpr_Lo_8_3_14⟩
  | 15 => exact ⟨ivs_Lo_8_3_15, hpr_Lo_8_3_15⟩
  | 16 => exact ⟨ivs_Lo_8_3_16, hpr_Lo_8_3_16⟩
  | 17 => exact ⟨ivs_Lo_8_3_17, hpr_Lo_8_3_17⟩
  | 18 => exact ⟨ivs_Lo_8_3_18, hpr_Lo_8_3_18⟩
  | 19 => exact ⟨ivs_Lo_8_3_19, hpr_Lo_8_3_19⟩
  | 20 => exact ⟨ivs_Lo_8_3_20, hpr_Lo_8_3_20⟩
  | 21 => exact ⟨ivs_Lo_8_3_21, hpr_Lo_8_3_21⟩
  | 22 => exact ⟨ivs_Lo_8_3_22, hpr_Lo_8_3_22⟩
  | 23 => exact ⟨ivs_Lo_8_3_23, hpr_Lo_8_3_23⟩
  | 24 => exact ⟨ivs_Lo_8_3_24, hpr_Lo_8_3_24⟩
  | 25 => exact ⟨ivs_Lo_8_3_25, hpr_Lo_8_3_25⟩
  | 26 => exact ⟨ivs_Lo_8_3_26, hpr_Lo_8_3_26⟩
  | 27 => exact ⟨ivs_Lo_8_3_27, hpr_Lo_8_3_27⟩
  | 28 => exact ⟨ivs_Lo_8_3_28, hpr_Lo_8_3_28⟩
  | 29 => exact ⟨ivs_Lo_8_3_29, hpr_Lo_8_3_29⟩
  | _ + 30 => omega

private def pTbl_Up_6_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB165, yT165)
  | 1 => (yB173, yT173)
  | 3 => (yB196, yT196)
  | 4 => (yB236, yT236)
  | 6 => (yB124, yT124)
  | 8 => (yB265, yT265)
  | 13 => (yB138, yT138)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_6_1_5_0 : statsWU 225 69 32 = (240141, 31026050, 10716695, 4767651988) := by decide +kernel
private theorem hst_Up_6_1_5_3 : statsWU 211 63 32 = (190608, 23018336, 7788000, 3313965424) := by decide +kernel
private theorem hst_Up_6_1_5_4 : statsWU 205 57 28 = (154425, 17966080, 5716335, 2506802630) := by decide +kernel
private theorem hst_Up_6_1_5_8 : statsWU 190 52 24 = (119625, 12875275, 4028300, 1664439775) := by decide +kernel
private def ivs_Up_6_1_5 : List AQInterval := [⟨3,182,5,644549,850118,5567181076,5240594584,0⟩,⟨8,162,4,850119,996511,7454591730,7290535450,0⟩,⟨4,176,4,996512,1160774,11562983538,11354887651,0⟩,⟨4,179,4,1160775,1310235,4754487695,4549844120,0⟩,⟨4,183,4,1310236,1475618,0,0,0⟩,⟨3,191,4,1475619,1657691,2699381404,2453084192,0⟩,⟨3,195,4,1657692,1813073,0,0,0⟩,⟨0,208,4,1813074,2007918,11771246044,11468809856,0⟩,⟨0,168,0,2007919,4770000,0,0,0⟩]
private def mask_Up_6_1_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_6_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (240141, 31026050, 10716695, 4767651988)
  | 3 => (190608, 23018336, 7788000, 3313965424)
  | 4 => (154425, 17966080, 5716335, 2506802630)
  | 8 => (119625, 12875275, 4028300, 1664439775)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_5 : checkProfileFor 3301 true 5 6 1 ivs_Up_6_1_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_5) (mask := mask_Up_6_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_236.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Up_6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_5_4.symm | inr hi => subst hi; exact hst_Up_6_1_5_8.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_6_0 : statsWU 224 69 32 = (238887, 30743900, 10659352, 4704168238) := by decide +kernel
private theorem hst_Up_6_1_6_3 : statsWU 210 63 32 = (189552, 22795520, 7743824, 3266951248) := by decide +kernel
private theorem hst_Up_6_1_6_4 : statsWU 204 57 28 = (153555, 17787730, 5683420, 2470240880) := by decide +kernel
private theorem hst_Up_6_1_6_8 : statsWU 189 52 24 = (118900, 12737525, 4003350, 1638267275) := by decide +kernel
private def ivs_Up_6_1_6 : List AQInterval := [⟨3,185,5,775620,901346,0,0,0⟩,⟨8,163,4,901347,1057926,1481602238,1323298488,0⟩,⟨4,177,4,1057927,1189703,11843479392,11633663304,0⟩,⟨4,180,4,1189704,1339912,5037983538,4831614601,0⟩,⟨4,183,4,1339913,1468542,0,0,0⟩,⟨3,191,4,1468543,1649255,2690381404,2444086574,0⟩,⟨3,195,4,1649256,1804511,0,0,0⟩,⟨0,208,4,1804512,1998277,11766746044,11464311047,0⟩,⟨0,212,4,1998278,2195001,2366246044,2066299046,0⟩,⟨0,168,0,2195002,4770000,0,0,0⟩]
private def mask_Up_6_1_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_6_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (238887, 30743900, 10659352, 4704168238)
  | 3 => (189552, 22795520, 7743824, 3266951248)
  | 4 => (153555, 17787730, 5683420, 2470240880)
  | 8 => (118900, 12737525, 4003350, 1638267275)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_6 : checkProfileFor 3301 true 6 6 1 ivs_Up_6_1_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_6) (mask := mask_Up_6_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_236.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Up_6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_6_4.symm | inr hi => subst hi; exact hst_Up_6_1_6_8.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_7_0 : statsWU 223 69 32 = (237633, 30463004, 10602009, 4641247534) := by decide +kernel
private theorem hst_Up_6_1_7_3 : statsWU 209 63 32 = (188496, 22573760, 7699648, 3220381648) := by decide +kernel
private theorem hst_Up_6_1_7_4 : statsWU 203 57 28 = (152685, 17610250, 5650505, 2434034960) := by decide +kernel
private theorem hst_Up_6_1_7_8 : statsWU 188 52 24 = (118175, 12600500, 3978400, 1612369550) := by decide +kernel
private def ivs_Up_6_1_7 : List AQInterval := [⟨8,166,4,906691,1159095,2000591730,1837978942,0⟩,⟨4,179,4,1159096,1295675,4748487695,4543845708,0⟩,⟨4,182,4,1295676,1424442,0,0,0⟩,⟨4,185,4,1424443,1528399,0,0,0⟩,⟨3,192,4,1528400,1678026,3162876468,2914496991,0⟩,⟨3,195,4,1678027,1796041,0,0,0⟩,⟨0,208,4,1796042,1988362,11757746044,11455313429,0⟩,⟨0,212,4,1988363,2186463,2361746044,2061800237,0⟩,⟨0,217,4,2186464,2385086,0,0,0⟩,⟨0,168,0,2385087,4770000,0,0,0⟩]
private def mask_Up_6_1_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_6_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (237633, 30463004, 10602009, 4641247534)
  | 3 => (188496, 22573760, 7699648, 3220381648)
  | 4 => (152685, 17610250, 5650505, 2434034960)
  | 8 => (118175, 12600500, 3978400, 1612369550)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_7 : checkProfileFor 3301 true 7 6 1 ivs_Up_6_1_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_7) (mask := mask_Up_6_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_236.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Up_6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_7_4.symm | inr hi => subst hi; exact hst_Up_6_1_7_8.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_8_0 : statsWU 222 69 32 = (236379, 30183362, 10544666, 4578887368) := by decide +kernel
private theorem hst_Up_6_1_8_3 : statsWU 208 63 32 = (187440, 22353056, 7655472, 3174254512) := by decide +kernel
private theorem hst_Up_6_1_8_4 : statsWU 202 57 28 = (151815, 17433640, 5617590, 2398183130) := by decide +kernel
private def ivs_Up_6_1_8 : List AQInterval := [⟨4,180,4,1037762,1267478,12600967036,12386045131,0⟩,⟨4,182,4,1267479,1416305,0,0,0⟩,⟨4,185,4,1416306,1520138,0,0,0⟩,⟨3,192,4,1520139,1668832,3123876468,2875507313,0⟩,⟨3,195,4,1668833,1786358,0,0,0⟩,⟨0,208,4,1786359,1930755,24242223217,23927424052,0⟩,⟨0,211,4,1930756,2099880,14111228894,13801364836,0⟩,⟨0,215,4,2099881,2290581,4760228894,4452839734,0⟩,⟨0,219,4,2290582,2447614,0,0,0⟩,⟨0,209,3,2447615,2828646,46089923801,45848974179,0⟩,⟨0,169,0,2828647,4770000,0,0,0⟩]
private def mask_Up_6_1_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_6_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (236379, 30183362, 10544666, 4578887368)
  | 3 => (187440, 22353056, 7655472, 3174254512)
  | 4 => (151815, 17433640, 5617590, 2398183130)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_8 : checkProfileFor 3301 true 8 6 1 ivs_Up_6_1_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_8) (mask := mask_Up_6_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => subst hi; exact hyWU_236.symm)
    (by intro i hi; unfold mask_Up_6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_8_3.symm | inr hi => subst hi; exact hst_Up_6_1_8_4.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_9_0 : statsWU 221 69 32 = (235125, 29904974, 10487323, 4517085232) := by decide +kernel
private theorem hst_Up_6_1_9_3 : statsWU 207 63 32 = (186384, 22133408, 7611296, 3128567728) := by decide +kernel
private theorem hst_Up_6_1_9_4 : statsWU 201 57 28 = (150945, 17257900, 5584675, 2362683650) := by decide +kernel
private def ivs_Up_6_1_9 : List AQInterval := [⟨4,183,4,1168833,1412364,5798471140,5586978918,0⟩,⟨4,185,4,1412365,1511925,0,0,0⟩,⟨3,192,4,1511926,1659755,3069876468,2821521605,0⟩,⟨3,195,4,1659756,1776305,0,0,0⟩,⟨0,207,4,1776306,1879358,23352728894,23040418919,0⟩,⟨0,210,4,1879359,2053191,13253234592,12945859724,0⟩,⟨0,214,4,2053192,2247235,3902234592,3597334622,0⟩,⟨0,218,4,2247236,2404144,0,0,0⟩,⟨0,222,4,2404145,2535775,0,0,0⟩,⟨3,200,3,2535776,2843310,10153037905,9966898897,0⟩,⟨0,168,0,2843311,4770000,0,0,0⟩]
private def mask_Up_6_1_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_6_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (235125, 29904974, 10487323, 4517085232)
  | 3 => (186384, 22133408, 7611296, 3128567728)
  | 4 => (150945, 17257900, 5584675, 2362683650)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_9 : checkProfileFor 3301 true 9 6 1 ivs_Up_6_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_9) (mask := mask_Up_6_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => subst hi; exact hyWU_236.symm)
    (by intro i hi; unfold mask_Up_6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_9_3.symm | inr hi => subst hi; exact hst_Up_6_1_9_4.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_10_0 : statsWU 220 69 32 = (233871, 29627840, 10429980, 4455838618) := by decide +kernel
private theorem hst_Up_6_1_10_1 : statsWU 190 67 32 = (187110, 20791584, 8083548, 2715631974) := by decide +kernel
private theorem hst_Up_6_1_10_3 : statsWU 206 63 32 = (185328, 21914816, 7567120, 3083319184) := by decide +kernel
private theorem hst_Up_6_1_10_4 : statsWU 200 57 28 = (150075, 17083030, 5551760, 2327534780) := by decide +kernel
private def ivs_Up_6_1_10 : List AQInterval := [⟨4,186,4,1299904,1531815,0,0,0⟩,⟨3,192,4,1531816,1648964,2997876468,2749540661,0⟩,⟨3,195,4,1648965,1766301,0,0,0⟩,⟨3,197,4,1766302,1829451,0,0,0⟩,⟨0,209,4,1829452,2001674,12423740309,12118854631,0⟩,⟨0,212,4,2001675,2159322,2309246044,2009314132,0⟩,⟨0,216,4,2159323,2322635,0,0,0⟩,⟨0,220,4,2322636,2463370,0,0,0⟩,⟨3,198,3,2463371,2677665,17257034197,17067542921,0⟩,⟨1,191,3,2677666,2960165,15506535478,15318016058,0⟩,⟨0,168,0,2960166,4770000,0,0,0⟩]
private def mask_Up_6_1_10 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_6_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (233871, 29627840, 10429980, 4455838618)
  | 1 => (187110, 20791584, 8083548, 2715631974)
  | 3 => (185328, 21914816, 7567120, 3083319184)
  | 4 => (150075, 17083030, 5551760, 2327534780)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_10 : checkProfileFor 3301 true 10 6 1 ivs_Up_6_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_10) (mask := mask_Up_6_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => subst hi; exact hyWU_236.symm)
    (by intro i hi; unfold mask_Up_6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_10_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_10_3.symm | inr hi => subst hi; exact hst_Up_6_1_10_4.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_11_0 : statsWU 219 69 32 = (232617, 29351960, 10372637, 4395145018) := by decide +kernel
private theorem hst_Up_6_1_11_1 : statsWU 189 67 32 = (185922, 20565864, 8030726, 2672745174) := by decide +kernel
private theorem hst_Up_6_1_11_3 : statsWU 205 63 32 = (184272, 21697280, 7522944, 3038506768) := by decide +kernel
private theorem hst_Up_6_1_11_4 : statsWU 199 57 28 = (149205, 16909030, 5518845, 2292734780) := by decide +kernel
private def ivs_Up_6_1_11 : List AQInterval := [⟨4,189,4,1430975,1571581,0,0,0⟩,⟨3,193,4,1571582,1674025,3333871549,3083493971,0⟩,⟨3,195,4,1674026,1753935,0,0,0⟩,⟨3,197,4,1753936,1816304,0,0,0⟩,⟨0,208,4,1816305,1942404,11621246044,11318849556,0⟩,⟨0,211,4,1942405,2070667,13833728894,13523938281,0⟩,⟨0,214,4,2070668,2229126,3776234592,3471367970,0⟩,⟨0,218,4,2229127,2386667,0,0,0⟩,⟨0,221,4,2386668,2484869,0,0,0⟩,⟨3,199,3,2484870,2714356,18023530501,17832369046,0⟩,⟨1,191,3,2714357,3010960,5170047393,4988993955,0⟩,⟨1,196,3,3010961,3305616,271039429,88120885,0⟩,⟨0,169,0,3305617,4770000,0,0,0⟩]
private def mask_Up_6_1_11 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_6_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (232617, 29351960, 10372637, 4395145018)
  | 1 => (185922, 20565864, 8030726, 2672745174)
  | 3 => (184272, 21697280, 7522944, 3038506768)
  | 4 => (149205, 16909030, 5518845, 2292734780)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_11 : checkProfileFor 3301 true 11 6 1 ivs_Up_6_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_11) (mask := mask_Up_6_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => subst hi; exact hyWU_236.symm)
    (by intro i hi; unfold mask_Up_6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_11_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_11_3.symm | inr hi => subst hi; exact hst_Up_6_1_11_4.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_12_0 : statsWU 218 69 32 = (231363, 29077334, 10315294, 4335001924) := by decide +kernel
private theorem hst_Up_6_1_12_1 : statsWU 188 67 32 = (184734, 20341332, 7977904, 2630308626) := by decide +kernel
private theorem hst_Up_6_1_12_3 : statsWU 204 63 32 = (183216, 21480800, 7478768, 2994128368) := by decide +kernel
private def ivs_Up_6_1_12 : List AQInterval := [⟨3,196,4,1562046,1745529,4395856905,4139384583,0⟩,⟨3,197,4,1745530,1800736,0,0,0⟩,⟨0,208,4,1800737,1927470,11549246044,11246868612,0⟩,⟨0,211,4,1927471,2059983,13694228894,13384475202,0⟩,⟨0,214,4,2059984,2220013,3684734592,3379892187,0⟩,⟨0,217,4,2220014,2340845,0,0,0⟩,⟨0,220,4,2340846,2442976,0,0,0⟩,⟨3,198,3,2442977,2655029,17231534197,17042049670,0⟩,⟨1,190,3,2655030,2894174,14161039429,13974444665,0⟩,⟨1,194,3,2894175,3190271,0,0,0⟩,⟨0,221,3,3190272,3532812,15993923801,15760939587,0⟩,⟨0,169,0,3532813,4770000,0,0,0⟩]
private def mask_Up_6_1_12 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Up_6_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (231363, 29077334, 10315294, 4335001924)
  | 1 => (184734, 20341332, 7977904, 2630308626)
  | 3 => (183216, 21480800, 7478768, 2994128368)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_12 : checkProfileFor 3301 true 12 6 1 ivs_Up_6_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_12) (mask := mask_Up_6_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_196.symm)
    (by intro i hi; unfold mask_Up_6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_12_1.symm | inr hi => subst hi; exact hst_Up_6_1_12_3.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_13_0 : statsWU 217 69 32 = (230109, 28803962, 10257951, 4275406828) := by decide +kernel
private theorem hst_Up_6_1_13_1 : statsWU 187 67 32 = (183546, 20117988, 7925082, 2588319954) := by decide +kernel
private theorem hst_Up_6_1_13_3 : statsWU 203 63 32 = (182160, 21265376, 7434592, 2950181872) := by decide +kernel
private def ivs_Up_6_1_13 : List AQInterval := [⟨3,200,4,1693117,1804296,0,0,0⟩,⟨0,208,4,1804297,1909221,11457746044,11155392829,0⟩,⟨0,210,4,1909222,2007778,12836234592,12528970090,0⟩,⟨0,213,4,2007779,2170531,2855240309,2552887094,0⟩,⟨0,216,4,2170532,2293753,0,0,0⟩,⟨0,219,4,2293754,2399954,0,0,0⟩,⟨0,222,4,2399955,2489958,0,0,0⟩,⟨3,199,3,2489959,2692575,17962030501,17770885323,0⟩,⟨1,191,3,2692576,2992152,4988547393,4807541992,0⟩,⟨1,196,3,2992153,3288626,49039429,0,0⟩,⟨0,222,3,3288627,3621165,6299432377,6072418646,0⟩,⟨0,168,0,3621166,4770000,0,0,0⟩]
private def mask_Up_6_1_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Up_6_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (230109, 28803962, 10257951, 4275406828)
  | 1 => (183546, 20117988, 7925082, 2588319954)
  | 3 => (182160, 21265376, 7434592, 2950181872)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_13 : checkProfileFor 3301 true 13 6 1 ivs_Up_6_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_13) (mask := mask_Up_6_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_196.symm)
    (by intro i hi; unfold mask_Up_6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_13_1.symm | inr hi => subst hi; exact hst_Up_6_1_13_3.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_14_0 : statsWU 216 69 32 = (228855, 28531844, 10200608, 4216357222) := by decide +kernel
private theorem hst_Up_6_1_14_1 : statsWU 186 67 32 = (182358, 19895832, 7872260, 2546776782) := by decide +kernel
private theorem hst_Up_6_1_14_3 : statsWU 202 63 32 = (181104, 21051008, 7390416, 2906665168) := by decide +kernel
private theorem hst_Up_6_1_14_4 : statsWU 196 57 28 = (146595, 16392250, 5420100, 2190410600) := by decide +kernel
private def ivs_Up_6_1_14 : List AQInterval := [⟨0,211,4,1824188,2034309,13331228894,13021571276,0⟩,⟨0,213,4,2034310,2159322,2741240309,2438917266,0⟩,⟨0,216,4,2159323,2283025,0,0,0⟩,⟨0,219,4,2283026,2388211,0,0,0⟩,⟨4,193,3,2388212,2575153,5414617331,5261264568,0⟩,⟨3,200,3,2575154,2790697,10121537905,9935407234,0⟩,⟨1,193,3,2790698,3083144,6863539429,6678876070,0⟩,⟨1,198,3,3083145,3373942,0,0,0⟩,⟨0,224,3,3373943,3702625,8453423801,8222435306,0⟩,⟨0,168,0,3702626,4770000,0,0,0⟩]
private def mask_Up_6_1_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_6_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (228855, 28531844, 10200608, 4216357222)
  | 1 => (182358, 19895832, 7872260, 2546776782)
  | 3 => (181104, 21051008, 7390416, 2906665168)
  | 4 => (146595, 16392250, 5420100, 2190410600)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_14 : checkProfileFor 3301 true 14 6 1 ivs_Up_6_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_14) (mask := mask_Up_6_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => subst hi; exact hyWU_236.symm)
    (by intro i hi; unfold mask_Up_6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_14_3.symm | inr hi => subst hi; exact hst_Up_6_1_14_4.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_15_0 : statsWU 215 69 32 = (227601, 28260980, 10143265, 4157850598) := by decide +kernel
private theorem hst_Up_6_1_15_1 : statsWU 185 67 32 = (181170, 19674864, 7819438, 2505676734) := by decide +kernel
private theorem hst_Up_6_1_15_3 : statsWU 201 63 32 = (180048, 20837696, 7346240, 2863576144) := by decide +kernel
private theorem hst_Up_6_1_15_4 : statsWU 195 57 28 = (145725, 16221730, 5387185, 2156988680) := by decide +kernel
private def ivs_Up_6_1_15 : List AQInterval := [⟨0,214,4,1955259,2115295,14963211930,14646387668,0⟩,⟨0,215,4,2115296,2224737,3926228894,3619060466,0⟩,⟨0,218,4,2224738,2342263,0,0,0⟩,⟨0,220,4,2342264,2405823,0,0,0⟩,⟨4,193,3,2405824,2562797,5410117331,5256765759,0⟩,⟨3,200,3,2562798,2779431,10096037905,9909913983,0⟩,⟨1,192,3,2779432,3024455,5693543401,5510766586,0⟩,⟨1,197,3,3024456,3315927,740535478,555924126,0⟩,⟨0,223,3,3315928,3650945,7350928082,7121930939,0⟩,⟨1,186,2,3650946,4333549,34423196927,34293766193,0⟩,⟨0,170,0,4333550,4770000,0,0,0⟩]
private def mask_Up_6_1_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_6_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (227601, 28260980, 10143265, 4157850598)
  | 1 => (181170, 19674864, 7819438, 2505676734)
  | 3 => (180048, 20837696, 7346240, 2863576144)
  | 4 => (145725, 16221730, 5387185, 2156988680)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_15 : checkProfileFor 3301 true 15 6 1 ivs_Up_6_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_15) (mask := mask_Up_6_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => subst hi; exact hyWU_236.symm)
    (by intro i hi; unfold mask_Up_6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_15_3.symm | inr hi => subst hi; exact hst_Up_6_1_15_4.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_16_0 : statsWU 214 69 32 = (226347, 27991370, 10085922, 4099884448) := by decide +kernel
private theorem hst_Up_6_1_16_1 : statsWU 184 67 32 = (179982, 19455084, 7766616, 2465017434) := by decide +kernel
private theorem hst_Up_6_1_16_3 : statsWU 200 63 32 = (178992, 20625440, 7302064, 2820912688) := by decide +kernel
private theorem hst_Up_6_1_16_4 : statsWU 194 57 28 = (144855, 16052080, 5354270, 2123906930) := by decide +kernel
private def ivs_Up_6_1_16 : List AQInterval := [⟨0,217,4,2086330,2274732,4943217562,4631281164,0⟩,⟨0,219,4,2274733,2360259,0,0,0⟩,⟨4,193,3,2360260,2550367,5401117331,5247768141,0⟩,⟨3,200,3,2550368,2768317,10060037905,9873923511,0⟩,⟨1,192,3,2768318,3013984,5497043401,5314318593,0⟩,⟨1,197,3,3013985,3307456,515535478,330983676,0⟩,⟨0,223,3,3307457,3642980,7325428082,7096437688,0⟩,⟨0,228,3,3642981,3921305,0,0,0⟩,⟨1,189,2,3921306,4584473,30386694272,30257277830,0⟩,⟨0,170,0,4584474,4770000,0,0,0⟩]
private def mask_Up_6_1_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_6_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226347, 27991370, 10085922, 4099884448)
  | 1 => (179982, 19455084, 7766616, 2465017434)
  | 3 => (178992, 20625440, 7302064, 2820912688)
  | 4 => (144855, 16052080, 5354270, 2123906930)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_16 : checkProfileFor 3301 true 16 6 1 ivs_Up_6_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_16) (mask := mask_Up_6_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => subst hi; exact hyWU_236.symm)
    (by intro i hi; unfold mask_Up_6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_16_3.symm | inr hi => subst hi; exact hst_Up_6_1_16_4.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_17_0 : statsWU 213 69 32 = (225093, 27723014, 10028579, 4042456264) := by decide +kernel
private theorem hst_Up_6_1_17_1 : statsWU 183 67 32 = (178794, 19236492, 7713794, 2424796506) := by decide +kernel
private theorem hst_Up_6_1_17_3 : statsWU 199 63 32 = (177936, 20414240, 7257888, 2778672688) := by decide +kernel
private theorem hst_Up_6_1_17_4 : statsWU 193 57 28 = (143985, 15883300, 5321355, 2091163610) := by decide +kernel
private def ivs_Up_6_1_17 : List AQInterval := [⟨0,221,4,2217401,2388167,0,0,0⟩,⟨4,193,3,2388168,2538143,5384617331,5231272508,0⟩,⟨3,200,3,2538144,2756531,10010537905,9824436612,0⟩,⟨1,192,3,2756532,3003406,5272043401,5089378143,0⟩,⟨1,196,3,3003407,3248138,0,0,0⟩,⟨0,222,3,3248139,3587523,6243932377,6016933335,0⟩,⟨0,227,3,3587524,3868493,0,0,0⟩,⟨1,188,2,3868494,4477710,29023196927,28895195393,0⟩,⟨0,169,0,4477711,4770000,0,0,0⟩]
private def mask_Up_6_1_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_6_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (225093, 27723014, 10028579, 4042456264)
  | 1 => (178794, 19236492, 7713794, 2424796506)
  | 3 => (177936, 20414240, 7257888, 2778672688)
  | 4 => (143985, 15883300, 5321355, 2091163610)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_17 : checkProfileFor 3301 true 17 6 1 ivs_Up_6_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_17) (mask := mask_Up_6_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => subst hi; exact hyWU_236.symm)
    (by intro i hi; unfold mask_Up_6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_17_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_17_3.symm | inr hi => subst hi; exact hst_Up_6_1_17_4.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_18_0 : statsWU 212 69 32 = (223839, 27455912, 9971236, 3985563538) := by decide +kernel
private theorem hst_Up_6_1_18_1 : statsWU 182 67 32 = (177606, 19019088, 7660972, 2385011574) := by decide +kernel
private theorem hst_Up_6_1_18_3 : statsWU 198 63 32 = (176880, 20204096, 7213712, 2736854032) := by decide +kernel
private theorem hst_Up_6_1_18_4 : statsWU 192 57 28 = (143115, 15715390, 5288440, 2058756980) := by decide +kernel
private def ivs_Up_6_1_18 : List AQInterval := [⟨0,225,4,2348472,2390549,0,0,0⟩,⟨4,193,3,2390550,2522437,5359117331,5205779257,0⟩,⟨3,200,3,2522438,2743237,9946037905,9759953683,0⟩,⟨1,192,3,2743238,2991959,5015543401,4832946030,0⟩,⟨1,196,3,2991960,3236292,0,0,0⟩,⟨0,221,3,3236293,3528339,5181936685,4956928995,0⟩,⟨0,226,3,3528340,3812868,0,0,0⟩,⟨0,232,3,3812869,4073375,0,0,0⟩,⟨1,191,2,4073376,4734347,24973194272,24845210603,0⟩,⟨0,169,0,4734348,4770000,0,0,0⟩]
private def mask_Up_6_1_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_6_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (223839, 27455912, 9971236, 3985563538)
  | 1 => (177606, 19019088, 7660972, 2385011574)
  | 3 => (176880, 20204096, 7213712, 2736854032)
  | 4 => (143115, 15715390, 5288440, 2058756980)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_18 : checkProfileFor 3301 true 18 6 1 ivs_Up_6_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_18) (mask := mask_Up_6_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_196.symm | inr hi => subst hi; exact hyWU_236.symm)
    (by intro i hi; unfold mask_Up_6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_18_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_18_3.symm | inr hi => subst hi; exact hst_Up_6_1_18_4.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_19_1 : statsWU 181 67 32 = (176418, 18802872, 7608150, 2345660262) := by decide +kernel
private theorem hst_Up_6_1_19_6 : statsWU 236 76 37 = (302480, 41247100, 14886139, 6660981620) := by decide +kernel
private theorem hst_Up_6_1_19_13 : statsWU 211 74 33 = (249900, 30813979, 11877033, 4467532867) := by decide +kernel
private def ivs_Up_6_1_19 : List AQInterval := [⟨6,244,4,2479543,2714596,10026451920,9607710215,0⟩,⟨6,247,4,2714597,2855663,0,0,0⟩,⟨1,194,3,2855664,3078739,6412035478,6225923069,0⟩,⟨1,198,3,3078740,3322921,0,0,0⟩,⟨13,223,3,3322922,3661044,17265869460,17010975213,0⟩,⟨13,229,3,3661045,4054395,443369460,192927568,0⟩,⟨6,253,3,4054396,4428536,72737030,0,0⟩,⟨13,216,2,4428537,4770000,52907581224,52727324168,0⟩]
private def mask_Up_6_1_19 (i : Nat) : Bool := (i == 1) || ((i == 6) || ((i == 13)))
private def pSt_Up_6_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (176418, 18802872, 7608150, 2345660262)
  | 6 => (302480, 41247100, 14886139, 6660981620)
  | 13 => (249900, 30813979, 11877033, 4467532867)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_19 : checkProfileFor 3301 true 19 6 1 ivs_Up_6_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_19) (mask := mask_Up_6_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_124.symm | inr hi => subst hi; exact hyWU_138.symm)
    (by intro i hi; unfold mask_Up_6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_19_6.symm | inr hi => subst hi; exact hst_Up_6_1_19_13.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_20_1 : statsWU 180 67 32 = (175230, 18587844, 7555328, 2306740194) := by decide +kernel
private theorem hst_Up_6_1_20_6 : statsWU 235 76 37 = (300960, 40888380, 14809398, 6576323700) := by decide +kernel
private theorem hst_Up_6_1_20_13 : statsWU 210 74 33 = (248472, 30512671, 11807180, 4403956879) := by decide +kernel
private def ivs_Up_6_1_20 : List AQInterval := [⟨6,248,4,2610614,2873768,0,0,0⟩,⟨1,194,3,2873769,3100210,0,0,0⟩,⟨1,198,3,3100211,3310196,0,0,0⟩,⟨13,223,3,3310197,3652539,17069369460,16814527220,0⟩,⟨13,229,3,3652540,4047276,299369460,48965680,0⟩,⟨6,253,3,4047277,4420813,47237030,0,0⟩,⟨1,194,2,4420814,4770000,12985196927,12861440117,0⟩]
private def mask_Up_6_1_20 (i : Nat) : Bool := (i == 1) || ((i == 6) || ((i == 13)))
private def pSt_Up_6_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (175230, 18587844, 7555328, 2306740194)
  | 6 => (300960, 40888380, 14809398, 6576323700)
  | 13 => (248472, 30512671, 11807180, 4403956879)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_20 : checkProfileFor 3301 true 20 6 1 ivs_Up_6_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_20) (mask := mask_Up_6_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_124.symm | inr hi => subst hi; exact hyWU_138.symm)
    (by intro i hi; unfold mask_Up_6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_20_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_20_6.symm | inr hi => subst hi; exact hst_Up_6_1_20_13.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_21_0 : statsWU 209 69 32 = (220077, 26662130, 9799207, 3818073028) := by decide +kernel
private theorem hst_Up_6_1_21_1 : statsWU 179 67 32 = (174042, 18374004, 7502506, 2268248994) := by decide +kernel
private theorem hst_Up_6_1_21_3 : statsWU 195 63 32 = (173712, 19580000, 7081184, 2613905008) := by decide +kernel
private def ivs_Up_6_1_21 : List AQInterval := [⟨3,204,3,2741685,2964632,4081034197,3895030169,0⟩,⟨1,196,3,2964633,3194126,0,0,0⟩,⟨0,221,3,3194127,3447318,15354923801,15122108709,0⟩,⟨0,225,3,3447319,3735075,0,0,0⟩,⟨0,230,3,3735076,3965320,0,0,0⟩,⟨1,189,2,3965321,4564768,22183199595,22058067577,0⟩,⟨1,196,2,4564769,4770000,7639196927,7516855025,0⟩]
private def mask_Up_6_1_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Up_6_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220077, 26662130, 9799207, 3818073028)
  | 1 => (174042, 18374004, 7502506, 2268248994)
  | 3 => (173712, 19580000, 7081184, 2613905008)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_21 : checkProfileFor 3301 true 21 6 1 ivs_Up_6_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_21) (mask := mask_Up_6_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_196.symm)
    (by intro i hi; unfold mask_Up_6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_1_21_1.symm | inr hi => subst hi; exact hst_Up_6_1_21_3.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_22_0 : statsWU 208 69 32 = (218823, 26400044, 9741864, 3763297054) := by decide +kernel
private theorem hst_Up_6_1_22_1 : statsWU 178 67 32 = (172854, 18161352, 7449684, 2230184286) := by decide +kernel
private def ivs_Up_6_1_22 : List AQInterval := [⟨1,196,3,2872756,3177166,0,0,0⟩,⟨0,220,3,3177167,3389328,14252428082,14021604342,0⟩,⟨0,224,3,3389329,3636152,7830923801,7600100061,0⟩,⟨0,228,3,3636153,3871267,0,0,0⟩,⟨1,188,2,3871268,4399383,28520696927,28392828388,0⟩,⟨1,194,2,4399384,4770000,12835196927,12711479817,0⟩]
private def mask_Up_6_1_22 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_6_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218823, 26400044, 9741864, 3763297054)
  | 1 => (172854, 18161352, 7449684, 2230184286)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_22 : checkProfileFor 3301 true 22 6 1 ivs_Up_6_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_22) (mask := mask_Up_6_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Up_6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_22_0.symm | inr hi => subst hi; exact hst_Up_6_1_22_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_23_0 : statsWU 207 69 32 = (217569, 26139212, 9684521, 3709043998) := by decide +kernel
private theorem hst_Up_6_1_23_1 : statsWU 177 67 32 = (171666, 17949888, 7396862, 2192543694) := by decide +kernel
private def ivs_Up_6_1_23 : List AQInterval := [⟨1,200,3,3003827,3342553,35523761,0,0⟩,⟨0,223,3,3342554,3581521,6728428082,6499595694,0⟩,⟨0,227,3,3581522,3817853,306923801,78091413,0⟩,⟨0,232,3,3817854,4024982,0,0,0⟩,⟨1,190,2,4024983,4615065,23174696927,23048243296,0⟩,⟨1,197,2,4615066,4770000,8753694272,8630003364,0⟩]
private def mask_Up_6_1_23 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_6_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217569, 26139212, 9684521, 3709043998)
  | 1 => (171666, 17949888, 7396862, 2192543694)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_23 : checkProfileFor 3301 true 23 6 1 ivs_Up_6_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_23) (mask := mask_Up_6_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Up_6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_23_0.symm | inr hi => subst hi; exact hst_Up_6_1_23_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_24_0 : statsWU 206 69 32 = (216315, 25879634, 9627178, 3655311352) := by decide +kernel
private theorem hst_Up_6_1_24_1 : statsWU 176 67 32 = (170478, 17739612, 7344040, 2155324842) := by decide +kernel
private def ivs_Up_6_1_24 : List AQInterval := [⟨0,220,3,3134898,3367739,13886428082,13655701210,0⟩,⟨0,224,3,3367740,3618002,7464923801,7234196929,0⟩,⟨0,228,3,3618003,3853035,0,0,0⟩,⟨1,188,2,3853036,4379759,28183196927,28055417713,0⟩,⟨1,194,2,4379760,4770000,12619196927,12495536985,0⟩]
private def mask_Up_6_1_24 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_6_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216315, 25879634, 9627178, 3655311352)
  | 1 => (170478, 17739612, 7344040, 2155324842)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_24 : checkProfileFor 3301 true 24 6 1 ivs_Up_6_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_24) (mask := mask_Up_6_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Up_6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_24_0.symm | inr hi => subst hi; exact hst_Up_6_1_24_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_25_0 : statsWU 205 69 32 = (215061, 25621310, 9569835, 3602096608) := by decide +kernel
private theorem hst_Up_6_1_25_1 : statsWU 175 67 32 = (169290, 17530524, 7291218, 2118525354) := by decide +kernel
private def ivs_Up_6_1_25 : List AQInterval := [⟨0,222,3,3265969,3511967,5477432377,5250636202,0⟩,⟨0,226,3,3511968,3747445,0,0,0⟩,⟨0,230,3,3747446,3925984,0,0,0⟩,⟨1,189,2,3925985,4438952,29113194272,28984114883,0⟩,⟨1,195,2,4438953,4770000,13688694272,13563697234,0⟩]
private def mask_Up_6_1_25 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_6_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215061, 25621310, 9569835, 3602096608)
  | 1 => (169290, 17530524, 7291218, 2118525354)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_25 : checkProfileFor 3301 true 25 6 1 ivs_Up_6_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_25) (mask := mask_Up_6_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Up_6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_25_0.symm | inr hi => subst hi; exact hst_Up_6_1_25_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_26_0 : statsWU 204 69 32 = (213807, 25364240, 9512492, 3549397258) := by decide +kernel
private theorem hst_Up_6_1_26_1 : statsWU 174 67 32 = (168102, 17322624, 7238396, 2082142854) := by decide +kernel
private def ivs_Up_6_1_26 : List AQInterval := [⟨0,225,3,3397040,3640859,7818919535,7586405369,0⟩,⟨0,228,3,3640860,3832759,0,0,0⟩,⟨1,188,2,3832760,4358470,27749696927,27622032446,0⟩,⟨1,194,2,4358471,4770000,12325196927,12201614797,0⟩]
private def mask_Up_6_1_26 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_6_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213807, 25364240, 9512492, 3549397258)
  | 1 => (168102, 17322624, 7238396, 2082142854)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_26 : checkProfileFor 3301 true 26 6 1 ivs_Up_6_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_26) (mask := mask_Up_6_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Up_6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_26_0.symm | inr hi => subst hi; exact hst_Up_6_1_26_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_27_0 : statsWU 203 69 32 = (212553, 25108424, 9455149, 3497210794) := by decide +kernel
private theorem hst_Up_6_1_27_1 : statsWU 173 67 32 = (166914, 17115912, 7185574, 2046174966) := by decide +kernel
private def ivs_Up_6_1_27 : List AQInterval := [⟨0,228,3,3528111,3822115,294919535,64396721,0⟩,⟨1,187,2,3822116,4269992,26405699595,26279450022,0⟩,⟨1,193,2,4269993,4770000,18421194272,18294944699,0⟩]
private def mask_Up_6_1_27 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_6_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212553, 25108424, 9455149, 3497210794)
  | 1 => (166914, 17115912, 7185574, 2046174966)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_27 : checkProfileFor 3301 true 27 6 1 ivs_Up_6_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_27) (mask := mask_Up_6_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Up_6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_27_0.symm | inr hi => subst hi; exact hst_Up_6_1_27_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_28_0 : statsWU 202 69 32 = (211299, 24853862, 9397806, 3445534708) := by decide +kernel
private theorem hst_Up_6_1_28_1 : statsWU 172 67 32 = (165726, 16910388, 7132752, 2010619314) := by decide +kernel
private def ivs_Up_6_1_28 : List AQInterval := [⟨0,229,3,3659182,3851064,0,0,0⟩,⟨1,188,2,3851065,4336585,27208196927,27080675763,0⟩,⟨1,193,2,4336586,4770000,10801199595,10679080013,0⟩]
private def mask_Up_6_1_28 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_6_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211299, 24853862, 9397806, 3445534708)
  | 1 => (165726, 16910388, 7132752, 2010619314)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_28 : checkProfileFor 3301 true 28 6 1 ivs_Up_6_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_28) (mask := mask_Up_6_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Up_6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_28_0.symm | inr hi => subst hi; exact hst_Up_6_1_28_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_29_0 : statsWU 201 69 32 = (210045, 24600554, 9340463, 3394366492) := by decide +kernel
private theorem hst_Up_6_1_29_1 : statsWU 171 67 32 = (164538, 16706052, 7079930, 1975473522) := by decide +kernel
private def ivs_Up_6_1_29 : List AQInterval := [⟨0,233,3,3790253,3970676,0,0,0⟩,⟨1,189,2,3970677,4486923,20803199595,20678432817,0⟩,⟨1,195,2,4486924,4770000,5455199595,5334494921,0⟩]
private def mask_Up_6_1_29 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_6_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210045, 24600554, 9340463, 3394366492)
  | 1 => (164538, 16706052, 7079930, 1975473522)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_29 : checkProfileFor 3301 true 29 6 1 ivs_Up_6_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_29) (mask := mask_Up_6_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Up_6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_1_29_0.symm | inr hi => subst hi; exact hst_Up_6_1_29_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_30_1 : statsWU 170 67 32 = (163350, 16502904, 7027108, 1940735214) := by decide +kernel
private def ivs_Up_6_1_30 : List AQInterval := [⟨1,189,2,3921324,4387873,27530694272,27402033718,0⟩,⟨1,194,2,4387874,4770000,11455196927,11331845057,0⟩]
private def mask_Up_6_1_30 (i : Nat) : Bool := (i == 1)
private def pSt_Up_6_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163350, 16502904, 7027108, 1940735214)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_30 : checkProfileFor 3301 true 30 6 1 ivs_Up_6_1_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_30) (mask := mask_Up_6_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Up_6_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_6_1_30_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_31_1 : statsWU 169 67 32 = (162162, 16300944, 6974286, 1906402014) := by decide +kernel
private def ivs_Up_6_1_31 : List AQInterval := [⟨1,190,2,4052395,4540854,21200696927,21074765748,0⟩,⟨1,196,2,4540855,4770000,6109196927,5987259965,0⟩]
private def mask_Up_6_1_31 (i : Nat) : Bool := (i == 1)
private def pSt_Up_6_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162162, 16300944, 6974286, 1906402014)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_31 : checkProfileFor 3301 true 31 6 1 ivs_Up_6_1_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_31) (mask := mask_Up_6_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Up_6_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_6_1_31_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_32_1 : statsWU 168 67 32 = (160974, 16100172, 6921464, 1872471546) := by decide +kernel
private def ivs_Up_6_1_32 : List AQInterval := [⟨1,191,2,4183466,4682406,14857199595,14734006525,0⟩,⟨1,197,2,4682407,4770000,0,0,0⟩]
private def mask_Up_6_1_32 (i : Nat) : Bool := (i == 1)
private def pSt_Up_6_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (160974, 16100172, 6921464, 1872471546)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_32 : checkProfileFor 3301 true 32 6 1 ivs_Up_6_1_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_32) (mask := mask_Up_6_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Up_6_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_6_1_32_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_33_1 : statsWU 167 67 32 = (159786, 15900588, 6868642, 1838941434) := by decide +kernel
private def ivs_Up_6_1_33 : List AQInterval := [⟨1,193,2,4314537,4770000,9511199595,9389421433,0⟩]
private def mask_Up_6_1_33 (i : Nat) : Bool := (i == 1)
private def pSt_Up_6_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (159786, 15900588, 6868642, 1838941434)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_33 : checkProfileFor 3301 true 33 6 1 ivs_Up_6_1_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_33) (mask := mask_Up_6_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Up_6_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_6_1_33_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_1_34_1 : statsWU 166 67 32 = (158598, 15702192, 6815820, 1805809302) := by decide +kernel
private def ivs_Up_6_1_34 : List AQInterval := [⟨1,194,2,4445608,4770000,10129196927,10006196005,0⟩]
private def mask_Up_6_1_34 (i : Nat) : Bool := (i == 1)
private def pSt_Up_6_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (158598, 15702192, 6815820, 1805809302)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_1_34 : checkProfileFor 3301 true 34 6 1 ivs_Up_6_1_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_1) (ySt := yStLit) (pSt := pSt_Up_6_1_34) (mask := mask_Up_6_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Up_6_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_6_1_34_1.symm)
    (by decide +kernel)

theorem groupUp_6_1_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 6 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_Up_6_1_5, hpr_Up_6_1_5⟩
  | 6 => exact ⟨ivs_Up_6_1_6, hpr_Up_6_1_6⟩
  | 7 => exact ⟨ivs_Up_6_1_7, hpr_Up_6_1_7⟩
  | 8 => exact ⟨ivs_Up_6_1_8, hpr_Up_6_1_8⟩
  | 9 => exact ⟨ivs_Up_6_1_9, hpr_Up_6_1_9⟩
  | 10 => exact ⟨ivs_Up_6_1_10, hpr_Up_6_1_10⟩
  | 11 => exact ⟨ivs_Up_6_1_11, hpr_Up_6_1_11⟩
  | 12 => exact ⟨ivs_Up_6_1_12, hpr_Up_6_1_12⟩
  | 13 => exact ⟨ivs_Up_6_1_13, hpr_Up_6_1_13⟩
  | 14 => exact ⟨ivs_Up_6_1_14, hpr_Up_6_1_14⟩
  | 15 => exact ⟨ivs_Up_6_1_15, hpr_Up_6_1_15⟩
  | 16 => exact ⟨ivs_Up_6_1_16, hpr_Up_6_1_16⟩
  | 17 => exact ⟨ivs_Up_6_1_17, hpr_Up_6_1_17⟩
  | 18 => exact ⟨ivs_Up_6_1_18, hpr_Up_6_1_18⟩
  | 19 => exact ⟨ivs_Up_6_1_19, hpr_Up_6_1_19⟩
  | 20 => exact ⟨ivs_Up_6_1_20, hpr_Up_6_1_20⟩
  | 21 => exact ⟨ivs_Up_6_1_21, hpr_Up_6_1_21⟩
  | 22 => exact ⟨ivs_Up_6_1_22, hpr_Up_6_1_22⟩
  | 23 => exact ⟨ivs_Up_6_1_23, hpr_Up_6_1_23⟩
  | 24 => exact ⟨ivs_Up_6_1_24, hpr_Up_6_1_24⟩
  | 25 => exact ⟨ivs_Up_6_1_25, hpr_Up_6_1_25⟩
  | 26 => exact ⟨ivs_Up_6_1_26, hpr_Up_6_1_26⟩
  | 27 => exact ⟨ivs_Up_6_1_27, hpr_Up_6_1_27⟩
  | 28 => exact ⟨ivs_Up_6_1_28, hpr_Up_6_1_28⟩
  | 29 => exact ⟨ivs_Up_6_1_29, hpr_Up_6_1_29⟩
  | 30 => exact ⟨ivs_Up_6_1_30, hpr_Up_6_1_30⟩
  | 31 => exact ⟨ivs_Up_6_1_31, hpr_Up_6_1_31⟩
  | 32 => exact ⟨ivs_Up_6_1_32, hpr_Up_6_1_32⟩
  | 33 => exact ⟨ivs_Up_6_1_33, hpr_Up_6_1_33⟩
  | 34 => exact ⟨ivs_Up_6_1_34, hpr_Up_6_1_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
