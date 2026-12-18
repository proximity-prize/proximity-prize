import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Lo_4_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (yB157, yT157)
  | 5 => (yB227, yT227)
  | 7 => (yB176, yT176)
  | 9 => (yB254, yT254)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo_4_2_2_5 : statsWU 208 59 27 = (165858, 19623604, 6331934, 2779997374) := by decide +kernel
private theorem hst_Lo_4_2_2_9 : statsWU 193 54 23 = (128256, 14057024, 4451484, 1847254336) := by decide +kernel
private def ivs_Lo_4_2_2 : List AQInterval := [⟨5,168,7,259588,419717,37607070939,37234501128,0⟩,⟨5,170,7,419718,488569,6175107133,5820025966,0⟩,⟨5,173,7,488570,555586,7407085349,7043233658,0⟩,⟨5,176,7,555587,617550,0,0,0⟩,⟨9,164,6,617551,706480,1299392847,1058224081,0⟩,⟨9,167,6,706481,772726,2943377186,2695827836,0⟩,⟨5,180,6,772727,863496,17907231555,17600381521,0⟩,⟨5,183,6,863497,939855,20787212906,20472673379,0⟩,⟨5,185,6,939856,1004409,0,0,0⟩,⟨5,188,6,1004410,1077730,0,0,0⟩,⟨5,154,0,1077731,3970000,0,0,0⟩]
private def mask_Lo_4_2_2 (i : Nat) : Bool := (i == 5) || ((i == 9))
private def pSt_Lo_4_2_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (165858, 19623604, 6331934, 2779997374)
  | 9 => (128256, 14057024, 4451484, 1847254336)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_2 : checkProfileFor 2550 false 2 4 2 ivs_Lo_4_2_2 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_2) (mask := mask_Lo_4_2_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => subst hi; exact hyWU_254.symm)
    (by intro i hi; unfold mask_Lo_4_2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_2_2_5.symm | inr hi => subst hi; exact hst_Lo_4_2_2_9.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_3_2 : statsWU 214 71 32 = (236940, 29410480, 10832712, 4313217700) := by decide +kernel
private theorem hst_Lo_4_2_3_5 : statsWU 207 59 27 = (164934, 19431412, 6295856, 2740021438) := by decide +kernel
private theorem hst_Lo_4_2_3_9 : statsWU 192 54 23 = (127488, 13908800, 4424216, 1818647104) := by decide +kernel
private def ivs_Lo_4_2_3 : List AQInterval := [⟨5,173,7,390659,553872,7191085349,6827255096,0⟩,⟨5,176,7,553873,615651,0,0,0⟩,⟨9,164,6,615652,704461,1255392847,1014228448,0⟩,⟨9,167,6,704462,770822,2787377186,2539843319,0⟩,⟨5,180,6,770823,861284,17883231555,17576383903,0⟩,⟨5,183,6,861285,937755,20679212906,20364684098,0⟩,⟨5,185,6,937756,1002325,0,0,0⟩,⟨5,188,6,1002326,1074949,0,0,0⟩,⟨5,190,6,1074950,1116689,0,0,0⟩,⟨9,174,5,1116690,1205691,2291500605,2093013309,0⟩,⟨5,187,5,1205692,1280793,46267351835,46005438231,0⟩,⟨2,159,0,1280794,3970000,0,0,0⟩]
private def mask_Lo_4_2_3 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_4_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (236940, 29410480, 10832712, 4313217700)
  | 5 => (164934, 19431412, 6295856, 2740021438)
  | 9 => (127488, 13908800, 4424216, 1818647104)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_3 : checkProfileFor 2550 false 3 4 2 ivs_Lo_4_2_3 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_3) (mask := mask_Lo_4_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => subst hi; exact hyWU_254.symm)
    (by intro i hi; unfold mask_Lo_4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_2_3_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_2_3_5.symm | inr hi => subst hi; exact hst_Lo_4_2_3_9.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_4_2 : statsWU 213 71 32 = (235620, 29128000, 10770716, 4252766980) := by decide +kernel
private theorem hst_Lo_4_2_4_5 : statsWU 206 59 27 = (164010, 19240144, 6259778, 2700428962) := by decide +kernel
private theorem hst_Lo_4_2_4_9 : statsWU 191 54 23 = (126720, 13761344, 4396948, 1790335552) := by decide +kernel
private def ivs_Lo_4_2_4 : List AQInterval := [⟨5,178,7,521730,638149,8675049540,8296855827,0⟩,⟨9,164,6,638150,702440,1183392847,942235594,0⟩,⟨9,167,6,702441,768973,2575377186,2327864360,0⟩,⟨5,180,6,768974,859100,17839231555,17532388270,0⟩,⟨5,183,6,859101,935704,20523212906,20208699581,0⟩,⟨5,185,6,935705,999936,0,0,0⟩,⟨5,188,6,999937,1072129,0,0,0⟩,⟨5,190,6,1072130,1113615,0,0,0⟩,⟨9,174,5,1113616,1202774,2291500605,2093013309,0⟩,⟨9,176,5,1202775,1261817,4115491849,3913347389,0⟩,⟨2,201,6,1261818,1326154,814951691,398692030,0⟩,⟨2,203,6,1326155,1390201,5582934600,5159416588,0⟩,⟨2,206,6,1390202,1468038,13082909231,12648575351,0⟩,⟨2,159,0,1468039,3970000,0,0,0⟩]
private def mask_Lo_4_2_4 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_4_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (235620, 29128000, 10770716, 4252766980)
  | 5 => (164010, 19240144, 6259778, 2700428962)
  | 9 => (126720, 13761344, 4396948, 1790335552)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_4 : checkProfileFor 2550 false 4 4 2 ivs_Lo_4_2_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_4) (mask := mask_Lo_4_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => subst hi; exact hyWU_254.symm)
    (by intro i hi; unfold mask_Lo_4_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_2_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_2_4_5.symm | inr hi => subst hi; exact hst_Lo_4_2_4_9.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_5_2 : statsWU 212 71 32 = (234300, 28846840, 10708720, 4192879900) := by decide +kernel
private theorem hst_Lo_4_2_5_5 : statsWU 205 59 27 = (163086, 19049800, 6223700, 2661218098) := by decide +kernel
private theorem hst_Lo_4_2_5_9 : statsWU 190 54 23 = (125952, 13614656, 4369680, 1762318144) := by decide +kernel
private def ivs_Lo_4_2_5 : List AQInterval := [⟨9,167,6,652801,767167,2299377186,2051891753,0⟩,⟨5,180,6,767168,856943,17767231555,17460395416,0⟩,⟨5,183,6,856944,933694,20311212906,19996720622,0⟩,⟨5,185,6,933695,997306,0,0,0⟩,⟨5,187,6,997307,1046639,0,0,0⟩,⟨5,189,6,1046640,1090496,0,0,0⟩,⟨9,173,5,1090497,1166108,1435504999,1238847079,0⟩,⟨9,175,5,1166109,1230854,3171496221,2971181137,0⟩,⟨9,177,5,1230855,1284540,5043487490,4839520403,0⟩,⟨2,202,6,1284541,1355413,2738943129,2319093397,0⟩,⟨2,204,6,1355414,1414803,7406926106,6979854944,0⟩,⟨2,207,6,1414804,1486775,14674900854,14237083299,0⟩,⟨2,209,6,1486776,1541835,0,0,0⟩,⟨2,202,5,1541836,1650465,78947101546,78582579719,0⟩,⟨2,159,0,1650466,3970000,0,0,0⟩]
private def mask_Lo_4_2_5 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_4_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (234300, 28846840, 10708720, 4192879900)
  | 5 => (163086, 19049800, 6223700, 2661218098)
  | 9 => (125952, 13614656, 4369680, 1762318144)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_5 : checkProfileFor 2550 false 5 4 2 ivs_Lo_4_2_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_5) (mask := mask_Lo_4_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => subst hi; exact hyWU_254.symm)
    (by intro i hi; unfold mask_Lo_4_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_2_5_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_2_5_5.symm | inr hi => subst hi; exact hst_Lo_4_2_5_9.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_6_2 : statsWU 211 71 32 = (232980, 28567000, 10646724, 4133553820) := by decide +kernel
private theorem hst_Lo_4_2_6_5 : statsWU 204 59 27 = (162162, 18860380, 6187622, 2622386998) := by decide +kernel
private theorem hst_Lo_4_2_6_7 : statsWU 204 67 29 = (200655, 23709855, 8624695, 3313558755) := by decide +kernel
private theorem hst_Lo_4_2_6_9 : statsWU 189 54 23 = (125184, 13468736, 4342412, 1734593344) := by decide +kernel
private def ivs_Lo_4_2_6 : List AQInterval := [⟨5,183,6,783872,931715,20035212906,19720748015,0⟩,⟨5,185,6,931716,994660,0,0,0⟩,⟨5,187,6,994661,1043800,0,0,0⟩,⟨5,189,6,1043801,1087331,0,0,0⟩,⟨9,173,5,1087332,1163251,1431504999,1234847476,0⟩,⟨9,175,5,1163252,1228073,3147496221,2947183519,0⟩,⟨9,177,5,1228074,1281885,4971487490,4767527549,0⟩,⟨2,202,6,1281886,1351096,2210943129,1791145801,0⟩,⟨2,204,6,1351097,1410709,6662926106,6235928786,0⟩,⟨2,206,6,1410710,1461047,11222909231,10788759956,0⟩,⟨2,208,6,1461048,1513496,0,0,0⟩,⟨5,196,5,1513497,1602658,495357024,240046324,0⟩,⟨7,198,5,1602659,1670965,43623211155,43305710008,0⟩,⟨7,200,5,1670966,1772234,8779230150,8472728285,0⟩,⟨2,208,5,1772235,1874189,50235094514,49870630649,0⟩,⟨2,159,0,1874190,3970000,0,0,0⟩]
private def mask_Lo_4_2_6 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_4_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (232980, 28567000, 10646724, 4133553820)
  | 5 => (162162, 18860380, 6187622, 2622386998)
  | 7 => (200655, 23709855, 8624695, 3313558755)
  | 9 => (125184, 13468736, 4342412, 1734593344)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_6 : checkProfileFor 2550 false 6 4 2 ivs_Lo_4_2_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_6) (mask := mask_Lo_4_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => subst hi; exact hyWU_254.symm)
    (by intro i hi; unfold mask_Lo_4_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_2_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_2_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_2_6_7.symm | inr hi => subst hi; exact hst_Lo_4_2_6_9.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_7_2 : statsWU 210 71 32 = (231660, 28288480, 10584728, 4074786100) := by decide +kernel
private theorem hst_Lo_4_2_7_5 : statsWU 203 59 27 = (161238, 18671884, 6151544, 2583933814) := by decide +kernel
private theorem hst_Lo_4_2_7_7 : statsWU 203 67 29 = (199485, 23471175, 8573030, 3264868035) := by decide +kernel
private theorem hst_Lo_4_2_7_9 : statsWU 188 54 23 = (124416, 13323584, 4315144, 1707159616) := by decide +kernel
private def ivs_Lo_4_2_7 : List AQInterval := [⟨5,187,6,914943,1040862,0,0,0⟩,⟨5,189,6,1040863,1083815,0,0,0⟩,⟨9,173,5,1083816,1160436,1419504999,1222848667,0⟩,⟨9,175,5,1160437,1225333,3103496221,2903187886,0⟩,⟨9,177,5,1225334,1279289,4863487490,4659538268,0⟩,⟨2,202,6,1279290,1346613,1578943129,1159208527,0⟩,⟨2,204,6,1346614,1406436,5798926106,5372014538,0⟩,⟨2,206,6,1406437,1457022,10086909231,9652872704,0⟩,⟨2,208,6,1457023,1508233,0,0,0⟩,⟨5,196,5,1508234,1599646,471357024,216048706,0⟩,⟨7,198,5,1599647,1668008,43039211155,42721767970,0⟩,⟨7,200,5,1668009,1769091,8515230150,8208754487,0⟩,⟨2,208,5,1769092,1869048,49551094514,49186698536,0⟩,⟨2,211,5,1869049,2001612,12655108610,12299970672,0⟩,⟨2,159,0,2001613,3970000,0,0,0⟩]
private def mask_Lo_4_2_7 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_4_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (231660, 28288480, 10584728, 4074786100)
  | 5 => (161238, 18671884, 6151544, 2583933814)
  | 7 => (199485, 23471175, 8573030, 3264868035)
  | 9 => (124416, 13323584, 4315144, 1707159616)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_7 : checkProfileFor 2550 false 7 4 2 ivs_Lo_4_2_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_7) (mask := mask_Lo_4_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => subst hi; exact hyWU_254.symm)
    (by intro i hi; unfold mask_Lo_4_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_2_7_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_2_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_2_7_7.symm | inr hi => subst hi; exact hst_Lo_4_2_7_9.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_8_2 : statsWU 209 71 32 = (230340, 28011280, 10522732, 4016574100) := by decide +kernel
private theorem hst_Lo_4_2_8_5 : statsWU 202 59 27 = (160314, 18484312, 6115466, 2545856698) := by decide +kernel
private theorem hst_Lo_4_2_8_7 : statsWU 202 67 29 = (198315, 23233665, 8521365, 3216653505) := by decide +kernel
private theorem hst_Lo_4_2_8_9 : statsWU 187 54 23 = (123648, 13179200, 4287876, 1680015424) := by decide +kernel
private def ivs_Lo_4_2_8 : List AQInterval := [⟨5,192,6,1046014,1106447,0,0,0⟩,⟨9,174,5,1106448,1191551,2207500605,2009021646,0⟩,⟨9,176,5,1191552,1250993,3867491849,3665372003,0⟩,⟨9,178,5,1250994,1297058,5563483146,5357739881,0⟩,⟨5,190,5,1297059,1377432,21235362226,20980058275,0⟩,⟨2,205,6,1377433,1428433,6798917649,6368549402,0⟩,⟨2,207,6,1428434,1475002,10810900854,10373466801,0⟩,⟨5,195,5,1475003,1563656,0,0,0⟩,⟨7,197,5,1563657,1633475,40175217459,39860561214,0⟩,⟨7,199,5,1633476,1729955,5971236534,5667547811,0⟩,⟨2,207,5,1729956,1835811,45999101546,45637849808,0⟩,⟨2,210,5,1835812,1966746,9351115704,8999122006,0⟩,⟨2,214,5,1966747,2085574,20763087515,20398770143,0⟩,⟨2,217,5,2085575,2192476,0,0,0⟩,⟨2,159,0,2192477,3970000,0,0,0⟩]
private def mask_Lo_4_2_8 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_4_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (230340, 28011280, 10522732, 4016574100)
  | 5 => (160314, 18484312, 6115466, 2545856698)
  | 7 => (198315, 23233665, 8521365, 3216653505)
  | 9 => (123648, 13179200, 4287876, 1680015424)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_8 : checkProfileFor 2550 false 8 4 2 ivs_Lo_4_2_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_8) (mask := mask_Lo_4_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => subst hi; exact hyWU_254.symm)
    (by intro i hi; unfold mask_Lo_4_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_2_8_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_2_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_2_8_7.symm | inr hi => subst hi; exact hst_Lo_4_2_8_9.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_9_2 : statsWU 208 71 32 = (229020, 27735400, 10460736, 3958915180) := by decide +kernel
private theorem hst_Lo_4_2_9_5 : statsWU 201 59 27 = (159390, 18297664, 6079388, 2508153802) := by decide +kernel
private theorem hst_Lo_4_2_9_7 : statsWU 201 67 29 = (197145, 22997325, 8469700, 3168912825) := by decide +kernel
private theorem hst_Lo_4_2_9_9 : statsWU 186 54 23 = (122880, 13035584, 4260608, 1653159232) := by decide +kernel
private def ivs_Lo_4_2_9 : List AQInterval := [⟨9,177,5,1177085,1272970,4507487490,4303573601,0⟩,⟨9,178,5,1272971,1298615,0,0,0⟩,⟨5,190,5,1298616,1373319,21163362226,20908065421,0⟩,⟨2,205,6,1373320,1423736,5514917649,5084676839,0⟩,⟨2,207,6,1423737,1469631,9198900854,8761626792,0⟩,⟨5,195,5,1469632,1560595,0,0,0⟩,⟨7,197,5,1560596,1629170,39491217459,39176629101,0⟩,⟨7,199,5,1629171,1726416,5639236534,5335580762,0⟩,⟨2,207,5,1726417,1832783,45207101546,44845928414,0⟩,⟨2,210,5,1832784,1964071,8859115704,8507170837,0⟩,⟨2,214,5,1964072,2083265,19855087515,19490860262,0⟩,⟨2,217,5,2083266,2188634,0,0,0⟩,⟨2,208,4,2188635,2417887,74911289714,74621871156,0⟩,⟨2,159,0,2417888,3970000,0,0,0⟩]
private def mask_Lo_4_2_9 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_4_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (229020, 27735400, 10460736, 3958915180)
  | 5 => (159390, 18297664, 6079388, 2508153802)
  | 7 => (197145, 22997325, 8469700, 3168912825)
  | 9 => (122880, 13035584, 4260608, 1653159232)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_9 : checkProfileFor 2550 false 9 4 2 ivs_Lo_4_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_9) (mask := mask_Lo_4_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => subst hi; exact hyWU_254.symm)
    (by intro i hi; unfold mask_Lo_4_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_2_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_2_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_2_9_7.symm | inr hi => subst hi; exact hst_Lo_4_2_9_9.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_10_2 : statsWU 207 71 32 = (227700, 27460840, 10398740, 3901806700) := by decide +kernel
private theorem hst_Lo_4_2_10_5 : statsWU 200 59 27 = (158466, 18111940, 6043310, 2470823278) := by decide +kernel
private theorem hst_Lo_4_2_10_7 : statsWU 200 67 29 = (195975, 22762155, 8418035, 3121643655) := by decide +kernel
private def ivs_Lo_4_2_10 : List AQInterval := [⟨2,206,6,1308156,1441450,5746909231,5313303449,0⟩,⟨5,194,5,1441451,1521839,0,0,0⟩,⟨5,196,5,1521840,1590855,247357024,0,0⟩,⟨7,198,5,1590856,1655974,40655211155,40338004582,0⟩,⟨7,200,5,1655975,1758730,7283230150,6976876763,0⟩,⟨2,208,5,1758731,1860423,46819094514,46454969687,0⟩,⟨2,211,5,1860424,1993803,10895108610,10540145352,0⟩,⟨2,215,5,1993804,2124712,0,0,0⟩,⟨2,219,5,2124713,2241298,0,0,0⟩,⟨7,203,4,2241299,2393174,40923381566,40673801561,0⟩,⟨2,212,4,2393175,2608039,48511289714,48224491356,0⟩,⟨2,159,0,2608040,3970000,0,0,0⟩]
private def mask_Lo_4_2_10 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_4_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (227700, 27460840, 10398740, 3901806700)
  | 5 => (158466, 18111940, 6043310, 2470823278)
  | 7 => (195975, 22762155, 8418035, 3121643655)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_10 : checkProfileFor 2550 false 10 4 2 ivs_Lo_4_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_10) (mask := mask_Lo_4_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Lo_4_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_2_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_2_10_5.symm | inr hi => subst hi; exact hst_Lo_4_2_10_7.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_11_2 : statsWU 206 71 32 = (226380, 27187600, 10336744, 3845246020) := by decide +kernel
private theorem hst_Lo_4_2_11_5 : statsWU 199 59 27 = (157542, 17927140, 6007232, 2433863278) := by decide +kernel
private theorem hst_Lo_4_2_11_7 : statsWU 199 67 29 = (194805, 22528155, 8366370, 3074843655) := by decide +kernel
private def ivs_Lo_4_2_11 : List AQInterval := [⟨5,195,5,1439227,1554313,0,0,0⟩,⟨5,197,5,1554314,1615492,1311351835,1053900114,0⟩,⟨7,199,5,1615493,1719014,4739236534,4435670087,0⟩,⟨2,207,5,1719015,1826126,43267101546,42906120959,0⟩,⟨2,210,5,1826127,1957893,7591115704,7239296686,0⟩,⟨2,213,5,1957894,2050921,15139094514,14778113927,0⟩,⟨2,216,5,2050922,2150999,0,0,0⟩,⟨2,219,5,2151000,2236256,0,0,0⟩,⟨7,203,4,2236257,2390449,40619381566,40369831733,0⟩,⟨2,212,4,2390450,2600896,48139289714,47852528277,0⟩,⟨2,217,4,2600897,2833357,25483284050,25196522613,0⟩,⟨2,159,0,2833358,3970000,0,0,0⟩]
private def mask_Lo_4_2_11 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_4_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (226380, 27187600, 10336744, 3845246020)
  | 5 => (157542, 17927140, 6007232, 2433863278)
  | 7 => (194805, 22528155, 8366370, 3074843655)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_11 : checkProfileFor 2550 false 11 4 2 ivs_Lo_4_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_11) (mask := mask_Lo_4_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Lo_4_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_2_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_2_11_5.symm | inr hi => subst hi; exact hst_Lo_4_2_11_7.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_12_2 : statsWU 205 71 32 = (225060, 26915680, 10274748, 3789230500) := by decide +kernel
private theorem hst_Lo_4_2_12_7 : statsWU 198 67 29 = (193635, 22295325, 8314705, 3028510485) := by decide +kernel
private def ivs_Lo_4_2_12 : List AQInterval := [⟨7,198,5,1570298,1646784,38459211155,38142222535,0⟩,⟨7,200,5,1646785,1751191,6015230150,5709002612,0⟩,⟨2,208,5,1751192,1853247,44351094514,43987214636,0⟩,⟨2,210,5,1853248,1954295,6799115704,6447375292,0⟩,⟨2,213,5,1954296,2047707,13975094514,13614229454,0⟩,⟨2,216,5,2047708,2146703,0,0,0⟩,⟨2,219,5,2146704,2230834,0,0,0⟩,⟨7,203,4,2230835,2387262,40247381566,39997868654,0⟩,⟨2,212,4,2387263,2598279,47695289714,47408572344,0⟩,⟨2,217,4,2598280,2831155,25039284050,24752566680,0⟩,⟨2,222,4,2831156,3051991,2483278411,2196561041,0⟩,⟨2,160,0,3051992,3970000,0,0,0⟩]
private def mask_Lo_4_2_12 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_4_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (225060, 26915680, 10274748, 3789230500)
  | 7 => (193635, 22295325, 8314705, 3028510485)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_12 : checkProfileFor 2550 false 12 4 2 ivs_Lo_4_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_12) (mask := mask_Lo_4_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Lo_4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_2_12_2.symm | inr hi => subst hi; exact hst_Lo_4_2_12_7.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_13_2 : statsWU 204 71 32 = (223740, 26645080, 10212752, 3733757500) := by decide +kernel
private theorem hst_Lo_4_2_13_7 : statsWU 197 67 29 = (192465, 22063665, 8263040, 2982641805) := by decide +kernel
private def ivs_Lo_4_2_13 : List AQInterval := [⟨7,202,5,1701369,1811897,8679217459,8367687192,0⟩,⟨2,209,5,1811898,1914804,3607122826,3258526654,0⟩,⟨2,212,5,1914805,2015097,10423101546,10065380726,0⟩,⟨2,215,5,2015098,2112680,0,0,0⟩,⟨2,218,5,2112681,2197894,0,0,0⟩,⟨7,202,4,2197895,2341456,37239386664,36992196202,0⟩,⟨2,211,4,2341457,2554606,44043295401,43759198231,0⟩,⟨2,216,4,2554607,2791984,21295289714,21011192544,0⟩,⟨2,221,4,2791985,3014072,0,0,0⟩,⟨2,209,3,3014073,3394676,123259460915,123033210615,0⟩,⟨2,160,0,3394677,3970000,0,0,0⟩]
private def mask_Lo_4_2_13 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_4_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (223740, 26645080, 10212752, 3733757500)
  | 7 => (192465, 22063665, 8263040, 2982641805)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_13 : checkProfileFor 2550 false 13 4 2 ivs_Lo_4_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_13) (mask := mask_Lo_4_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Lo_4_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_2_13_2.symm | inr hi => subst hi; exact hst_Lo_4_2_13_7.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_14_2 : statsWU 203 71 32 = (222420, 26375800, 10150756, 3678824380) := by decide +kernel
private theorem hst_Lo_4_2_14_7 : statsWU 196 67 29 = (191295, 21833175, 8211375, 2937235275) := by decide +kernel
private def ivs_Lo_4_2_14 : List AQInterval := [⟨2,211,5,1832440,1979972,6999108610,6644532030,0⟩,⟨2,214,5,1979973,2077636,0,0,0⟩,⟨2,217,5,2077637,2164187,0,0,0⟩,⟨2,220,5,2164188,2240147,0,0,0⟩,⟨7,203,4,2240148,2380785,39279381566,39029964728,0⟩,⟨2,212,4,2380786,2592997,46559289714,46272685092,0⟩,⟨2,216,4,2592998,2789654,20771289714,20487244551,0⟩,⟨2,221,4,2789655,3011153,0,0,0⟩,⟨2,226,4,3011154,3184362,0,0,0⟩,⟨2,212,3,3184363,3574464,102139460915,101915306775,0⟩,⟨2,160,0,3574465,3970000,0,0,0⟩]
private def mask_Lo_4_2_14 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_4_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (222420, 26375800, 10150756, 3678824380)
  | 7 => (191295, 21833175, 8211375, 2937235275)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_14 : checkProfileFor 2550 false 14 4 2 ivs_Lo_4_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_14) (mask := mask_Lo_4_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Lo_4_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_2_14_2.symm | inr hi => subst hi; exact hst_Lo_4_2_14_7.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_15_2 : statsWU 202 71 32 = (221100, 26107840, 10088760, 3624428500) := by decide +kernel
private theorem hst_Lo_4_2_15_7 : statsWU 195 67 29 = (190125, 21603855, 8159710, 2892288555) := by decide +kernel
private def ivs_Lo_4_2_15 : List AQInterval := [⟨2,215,5,1963511,2089515,13403080551,13036728951,0⟩,⟨2,217,5,2089516,2157018,0,0,0⟩,⟨7,201,4,2157019,2287012,33863391781,33618567836,0⟩,⟨7,204,4,2287013,2417265,41055376489,40803767814,0⟩,⟨2,212,4,2417266,2590291,45855289714,45568754964,0⟩,⟨2,216,4,2590292,2787287,20159289714,19875305292,0⟩,⟨2,221,4,2787288,3007686,0,0,0⟩,⟨2,226,4,3007687,3180895,0,0,0⟩,⟨2,211,3,3180896,3490901,97975465154,97753407174,0⟩,⟨2,159,0,3490902,3970000,0,0,0⟩]
private def mask_Lo_4_2_15 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_4_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (221100, 26107840, 10088760, 3624428500)
  | 7 => (190125, 21603855, 8159710, 2892288555)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_15 : checkProfileFor 2550 false 15 4 2 ivs_Lo_4_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_15) (mask := mask_Lo_4_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Lo_4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_2_15_2.symm | inr hi => subst hi; exact hst_Lo_4_2_15_7.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_16_2 : statsWU 201 71 32 = (219780, 25841200, 10026764, 3570567220) := by decide +kernel
private theorem hst_Lo_4_2_16_7 : statsWU 194 67 29 = (188955, 21375705, 8108045, 2847799305) := by decide +kernel
private def ivs_Lo_4_2_16 : List AQInterval := [⟨2,220,5,2094582,2215574,0,0,0⟩,⟨7,203,4,2215575,2373969,37963381566,37714095341,0⟩,⟨2,211,4,2373970,2545892,42203295401,41919380851,0⟩,⟨2,215,4,2545893,2745608,16507295401,16225931179,0⟩,⟨2,220,4,2745609,2964090,0,0,0⟩,⟨2,225,4,2964091,3144891,0,0,0⟩,⟨2,211,3,3144892,3470616,97591465154,97369445286,0⟩,⟨2,216,3,3470617,3843367,52235469411,52019641155,0⟩,⟨2,160,0,3843368,3970000,0,0,0⟩]
private def mask_Lo_4_2_16 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_4_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (219780, 25841200, 10026764, 3570567220)
  | 7 => (188955, 21375705, 8108045, 2847799305)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_16 : checkProfileFor 2550 false 16 4 2 ivs_Lo_4_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_16) (mask := mask_Lo_4_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Lo_4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_2_16_2.symm | inr hi => subst hi; exact hst_Lo_4_2_16_7.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_17_2 : statsWU 200 71 32 = (218460, 25575880, 9964768, 3517237900) := by decide +kernel
private theorem hst_Lo_4_2_17_7 : statsWU 193 67 29 = (187785, 21148725, 8056380, 2803765185) := by decide +kernel
private def ivs_Lo_4_2_17 : List AQInterval := [⟨7,203,4,2225653,2370335,37159381566,36910175138,0⟩,⟨2,211,4,2370336,2542271,41399295401,41115460648,0⟩,⟨2,215,4,2542272,2743001,15803295401,15522001051,0⟩,⟨2,220,4,2743002,2960437,0,0,0⟩,⟨2,225,4,2960438,3141238,0,0,0⟩,⟨2,210,3,3141239,3415381,93499469411,93279545703,0⟩,⟨2,215,3,3415382,3783982,48211473685,47997741589,0⟩,⟨2,158,0,3783983,3970000,0,0,0⟩]
private def mask_Lo_4_2_17 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_4_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (218460, 25575880, 9964768, 3517237900)
  | 7 => (187785, 21148725, 8056380, 2803765185)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_17 : checkProfileFor 2550 false 17 4 2 ivs_Lo_4_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_17) (mask := mask_Lo_4_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Lo_4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_2_17_2.symm | inr hi => subst hi; exact hst_Lo_4_2_17_7.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_18_2 : statsWU 199 71 32 = (217140, 25311880, 9902772, 3464437900) := by decide +kernel
private def ivs_Lo_4_2_18 : List AQInterval := [⟨2,211,4,2356724,2538473,40487295401,40203551164,0⟩,⟨2,215,4,2538474,2739910,14999295401,14718080848,0⟩,⟨2,220,4,2739911,2956537,0,0,0⟩,⟨2,225,4,2956538,3137338,0,0,0⟩,⟨2,210,3,3137339,3412454,93047469411,92827590564,0⟩,⟨2,215,3,3412455,3781569,47943473685,47729768188,0⟩,⟨2,221,3,3781570,3970000,6187473685,5977912471,0⟩]
private def mask_Lo_4_2_18 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (217140, 25311880, 9902772, 3464437900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_18 : checkProfileFor 2550 false 18 4 2 ivs_Lo_4_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_18) (mask := mask_Lo_4_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Lo_4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_2_18_2.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_19_2 : statsWU 198 71 32 = (215820, 25049200, 9840776, 3412164580) := by decide +kernel
private def ivs_Lo_4_2_19 : List AQInterval := [⟨2,214,4,2487795,2655495,46883278411,46592154341,0⟩,⟨2,218,4,2655496,2850297,21887278411,21598635194,0⟩,⟨2,223,4,2850298,3066876,0,0,0⟩,⟨2,227,4,3066877,3194598,0,0,0⟩,⟨2,211,3,3194599,3461845,96015465154,95793601704,0⟩,⟨2,216,3,3461846,3828474,51259469411,51043738023,0⟩,⟨2,222,3,3828475,3970000,9727469411,9515860074,0⟩]
private def mask_Lo_4_2_19 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (215820, 25049200, 9840776, 3412164580)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_19 : checkProfileFor 2550 false 19 4 2 ivs_Lo_4_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_19) (mask := mask_Lo_4_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Lo_4_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_2_19_2.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_20_2 : statsWU 197 71 32 = (214500, 24787840, 9778780, 3360415300) := by decide +kernel
private def ivs_Lo_4_2_20 : List AQInterval := [⟨2,217,4,2618866,2811383,18043284050,17757261033,0⟩,⟨2,222,4,2811384,3024226,0,0,0⟩,⟨2,226,4,3024227,3159195,0,0,0⟩,⟨2,211,3,3159196,3459184,95331465154,95109669591,0⟩,⟨2,216,3,3459185,3826268,50807469411,50591782884,0⟩,⟨2,222,3,3826269,3970000,9403469411,9191892231,0⟩]
private def mask_Lo_4_2_20 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (214500, 24787840, 9778780, 3360415300)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_20 : checkProfileFor 2550 false 20 4 2 ivs_Lo_4_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_20) (mask := mask_Lo_4_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Lo_4_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_2_20_2.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_21_2 : statsWU 196 71 32 = (213180, 24527800, 9716784, 3309187420) := by decide +kernel
private theorem hst_Lo_4_2_21_7 : statsWU 189 67 29 = (183105, 20252505, 7849720, 2632133205) := by decide +kernel
private def ivs_Lo_4_2_21 : List AQInterval := [⟨2,220,4,2749937,2942313,0,0,0⟩,⟨2,225,4,2942314,3123366,0,0,0⟩,⟨7,205,3,3123367,3391698,59039538080,58850296120,0⟩,⟨2,215,3,3391699,3714950,77603460915,77381741973,0⟩,⟨2,220,3,3714951,3970000,33255465154,33039830634,0⟩]
private def mask_Lo_4_2_21 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_4_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (213180, 24527800, 9716784, 3309187420)
  | 7 => (183105, 20252505, 7849720, 2632133205)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_21 : checkProfileFor 2550 false 21 4 2 ivs_Lo_4_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_21) (mask := mask_Lo_4_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Lo_4_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_2_21_2.symm | inr hi => subst hi; exact hst_Lo_4_2_21_7.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_22_2 : statsWU 195 71 32 = (211860, 24269080, 9654788, 3258478300) := by decide +kernel
private def ivs_Lo_4_2_22 : List AQInterval := [⟨2,224,4,2881008,3081912,0,0,0⟩,⟨2,228,4,3081913,3200888,0,0,0⟩,⟨2,211,3,3200889,3453769,93695465154,93473831964,0⟩,⟨2,216,3,3453770,3821871,49683469411,49467894441,0⟩,⟨2,222,3,3821872,3970000,8567469411,8355975204,0⟩]
private def mask_Lo_4_2_22 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (211860, 24269080, 9654788, 3258478300)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_22 : checkProfileFor 2550 false 22 4 2 ivs_Lo_4_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_22) (mask := mask_Lo_4_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Lo_4_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_2_22_2.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_23_2 : statsWU 194 71 32 = (210540, 24011680, 9592792, 3208285300) := by decide +kernel
private def ivs_Lo_4_2_23 : List AQInterval := [⟨2,227,4,3012079,3166219,0,0,0⟩,⟨2,211,3,3166220,3450967,92731465154,92509927641,0⟩,⟨2,216,3,3450968,3819648,48999469411,48783962328,0⟩,⟨2,222,3,3819649,3970000,8043469411,7832027211,0⟩]
private def mask_Lo_4_2_23 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (210540, 24011680, 9592792, 3208285300)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_23 : checkProfileFor 2550 false 23 4 2 ivs_Lo_4_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_23) (mask := mask_Lo_4_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Lo_4_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_2_23_2.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_24_2 : statsWU 193 71 32 = (209220, 23755600, 9530796, 3158605780) := by decide +kernel
private theorem hst_Lo_4_2_24_7 : statsWU 186 67 29 = (179595, 19592625, 7694725, 2508073425) := by decide +kernel
private def ivs_Lo_4_2_24 : List AQInterval := [⟨7,205,3,3143150,3382715,56983538080,56794500178,0⟩,⟨2,214,3,3382716,3662055,71611465154,71392023801,0⟩,⟨2,219,3,3662056,3970000,27879469411,27666058488,0⟩]
private def mask_Lo_4_2_24 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_4_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (209220, 23755600, 9530796, 3158605780)
  | 7 => (179595, 19592625, 7694725, 2508073425)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_24 : checkProfileFor 2550 false 24 4 2 ivs_Lo_4_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_24) (mask := mask_Lo_4_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Lo_4_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_2_24_2.symm | inr hi => subst hi; exact hst_Lo_4_2_24_7.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_25_2 : statsWU 192 71 32 = (207900, 23500840, 9468800, 3109437100) := by decide +kernel
private def ivs_Lo_4_2_25 : List AQInterval := [⟨2,213,3,3274221,3609826,67519469411,67302124218,0⟩,⟨2,218,3,3609827,3963498,23855473685,23644158922,0⟩,⟨2,224,3,3963499,3970000,0,0,0⟩]
private def mask_Lo_4_2_25 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (207900, 23500840, 9468800, 3109437100)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_25 : checkProfileFor 2550 false 25 4 2 ivs_Lo_4_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_25) (mask := mask_Lo_4_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Lo_4_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_2_25_2.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_26_2 : statsWU 191 71 32 = (206580, 23247400, 9406804, 3060776620) := by decide +kernel
private def ivs_Lo_4_2_26 : List AQInterval := [⟨2,215,3,3405292,3762131,43339473685,43126225135,0⟩,⟨2,221,3,3762132,3970000,32467460915,32250221721,0⟩]
private def mask_Lo_4_2_26 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (206580, 23247400, 9406804, 3060776620)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_26 : checkProfileFor 2550 false 26 4 2 ivs_Lo_4_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_26) (mask := mask_Lo_4_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Lo_4_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_2_26_2.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_27_2 : statsWU 190 71 32 = (205260, 22995280, 9344808, 3012621700) := by decide +kernel
private def ivs_Lo_4_2_27 : List AQInterval := [⟨2,217,3,3536363,3858180,48247465154,48030342678,0⟩,⟨2,223,3,3858181,3970000,8251465154,8038312281,0⟩]
private def mask_Lo_4_2_27 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (205260, 22995280, 9344808, 3012621700)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_27 : checkProfileFor 2550 false 27 4 2 ivs_Lo_4_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_27) (mask := mask_Lo_4_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Lo_4_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_2_27_2.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_28_2 : statsWU 189 71 32 = (203940, 22744480, 9282812, 2964969700) := by decide +kernel
private def ivs_Lo_4_2_28 : List AQInterval := [⟨2,219,3,3667434,3970000,24211469411,23998422537,0⟩]
private def mask_Lo_4_2_28 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (203940, 22744480, 9282812, 2964969700)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_28 : checkProfileFor 2550 false 28 4 2 ivs_Lo_4_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_28) (mask := mask_Lo_4_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Lo_4_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_2_28_2.symm)
    (by decide +kernel)

private theorem hst_Lo_4_2_29_2 : statsWU 188 71 32 = (202620, 22495000, 9220816, 2917817980) := by decide +kernel
private def ivs_Lo_4_2_29 : List AQInterval := [⟨2,221,3,3798505,3970000,135473685,0,0⟩]
private def mask_Lo_4_2_29 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (202620, 22495000, 9220816, 2917817980)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_2_29 : checkProfileFor 2550 false 29 4 2 ivs_Lo_4_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_2) (ySt := yStLit) (pSt := pSt_Lo_4_2_29) (mask := mask_Lo_4_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Lo_4_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_2_29_2.symm)
    (by decide +kernel)

theorem groupLo_4_2_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 29) :
    ∃ ivs : List AQInterval, checkProfileFor 2550 false d 4 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact ⟨ivs_Lo_4_2_2, hpr_Lo_4_2_2⟩
  | 3 => exact ⟨ivs_Lo_4_2_3, hpr_Lo_4_2_3⟩
  | 4 => exact ⟨ivs_Lo_4_2_4, hpr_Lo_4_2_4⟩
  | 5 => exact ⟨ivs_Lo_4_2_5, hpr_Lo_4_2_5⟩
  | 6 => exact ⟨ivs_Lo_4_2_6, hpr_Lo_4_2_6⟩
  | 7 => exact ⟨ivs_Lo_4_2_7, hpr_Lo_4_2_7⟩
  | 8 => exact ⟨ivs_Lo_4_2_8, hpr_Lo_4_2_8⟩
  | 9 => exact ⟨ivs_Lo_4_2_9, hpr_Lo_4_2_9⟩
  | 10 => exact ⟨ivs_Lo_4_2_10, hpr_Lo_4_2_10⟩
  | 11 => exact ⟨ivs_Lo_4_2_11, hpr_Lo_4_2_11⟩
  | 12 => exact ⟨ivs_Lo_4_2_12, hpr_Lo_4_2_12⟩
  | 13 => exact ⟨ivs_Lo_4_2_13, hpr_Lo_4_2_13⟩
  | 14 => exact ⟨ivs_Lo_4_2_14, hpr_Lo_4_2_14⟩
  | 15 => exact ⟨ivs_Lo_4_2_15, hpr_Lo_4_2_15⟩
  | 16 => exact ⟨ivs_Lo_4_2_16, hpr_Lo_4_2_16⟩
  | 17 => exact ⟨ivs_Lo_4_2_17, hpr_Lo_4_2_17⟩
  | 18 => exact ⟨ivs_Lo_4_2_18, hpr_Lo_4_2_18⟩
  | 19 => exact ⟨ivs_Lo_4_2_19, hpr_Lo_4_2_19⟩
  | 20 => exact ⟨ivs_Lo_4_2_20, hpr_Lo_4_2_20⟩
  | 21 => exact ⟨ivs_Lo_4_2_21, hpr_Lo_4_2_21⟩
  | 22 => exact ⟨ivs_Lo_4_2_22, hpr_Lo_4_2_22⟩
  | 23 => exact ⟨ivs_Lo_4_2_23, hpr_Lo_4_2_23⟩
  | 24 => exact ⟨ivs_Lo_4_2_24, hpr_Lo_4_2_24⟩
  | 25 => exact ⟨ivs_Lo_4_2_25, hpr_Lo_4_2_25⟩
  | 26 => exact ⟨ivs_Lo_4_2_26, hpr_Lo_4_2_26⟩
  | 27 => exact ⟨ivs_Lo_4_2_27, hpr_Lo_4_2_27⟩
  | 28 => exact ⟨ivs_Lo_4_2_28, hpr_Lo_4_2_28⟩
  | 29 => exact ⟨ivs_Lo_4_2_29, hpr_Lo_4_2_29⟩
  | _ + 30 => omega

private def pTbl_Hi_9_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB181, yT181)
  | 3 => (yB219, yT219)
  | 4 => (yB252, yT252)
  | 8 => (yB278, yT278)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_9_4_5_0 : statsWU 225 66 29 = (220020, 28271335, 9360925, 4337063975) := by decide +kernel
private theorem hst_Hi_9_4_5_3 : statsWU 211 60 29 = (174720, 20976880, 6803190, 3014713040) := by decide +kernel
private theorem hst_Hi_9_4_5_4 : statsWU 205 54 25 = (139620, 16144765, 4889105, 2248800905) := by decide +kernel
private theorem hst_Hi_9_4_5_8 : statsWU 190 49 21 = (106227, 11357676, 3352734, 1465589994) := by decide +kernel
private def ivs_Hi_9_4_5 : List AQInterval := [⟨4,169,3,635546,1073901,0,0,0⟩,⟨3,177,3,1073902,1319810,7546023149,7354715995,0⟩,⟨3,181,3,1319811,1540925,0,0,0⟩,⟨0,195,3,1540926,1817185,8226919535,7994297385,0⟩,⟨0,199,3,1817186,2043667,0,0,0⟩,⟨0,203,3,2043668,2196568,0,0,0⟩,⟨8,167,2,2196569,2558557,1931799361,1851634342,0⟩,⟨0,169,0,2558558,4770000,0,0,0⟩]
private def mask_Hi_9_4_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_4_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220020, 28271335, 9360925, 4337063975)
  | 3 => (174720, 20976880, 6803190, 3014713040)
  | 4 => (139620, 16144765, 4889105, 2248800905)
  | 8 => (106227, 11357676, 3352734, 1465589994)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_5 : checkProfileFor 0 true 5 9 4 ivs_Hi_9_4_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_5) (mask := mask_Hi_9_4_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Hi_9_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_5_4.symm | inr hi => subst hi; exact hst_Hi_9_4_5_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_6_0 : statsWU 224 66 29 = (218880, 28014835, 9311270, 4279351475) := by decide +kernel
private theorem hst_Hi_9_4_6_3 : statsWU 210 60 29 = (173760, 20774320, 6764965, 2971972880) := by decide +kernel
private theorem hst_Hi_9_4_6_4 : statsWU 204 54 25 = (138840, 15984865, 4861220, 2216021405) := by decide +kernel
private theorem hst_Hi_9_4_6_8 : statsWU 189 49 21 = (105589, 11236456, 3332175, 1442558194) := by decide +kernel
private def ivs_Hi_9_4_6 : List AQInterval := [⟨4,171,3,766617,1124274,0,0,0⟩,⟨3,177,3,1124275,1355172,1129034197,943811465,0⟩,⟨3,181,3,1355173,1535289,0,0,0⟩,⟨0,195,3,1535290,1810801,8210419535,7977801752,0⟩,⟨0,199,3,1810802,2036976,0,0,0⟩,⟨0,203,3,2036977,2188793,0,0,0⟩,⟨8,167,2,2188794,2551345,1931799361,1851634342,0⟩,⟨0,197,2,2551346,3178375,46666117291,46501830751,0⟩,⟨0,171,0,3178376,4770000,0,0,0⟩]
private def mask_Hi_9_4_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218880, 28014835, 9311270, 4279351475)
  | 3 => (173760, 20774320, 6764965, 2971972880)
  | 4 => (138840, 15984865, 4861220, 2216021405)
  | 8 => (105589, 11236456, 3332175, 1442558194)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_6 : checkProfileFor 0 true 6 9 4 ivs_Hi_9_4_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_6) (mask := mask_Hi_9_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Hi_9_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_6_4.symm | inr hi => subst hi; exact hst_Hi_9_4_6_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_7_0 : statsWU 223 66 29 = (217740, 27759475, 9261615, 4222150835) := by decide +kernel
private theorem hst_Hi_9_4_7_3 : statsWU 209 60 29 = (172800, 20572720, 6726740, 2929636880) := by decide +kernel
private theorem hst_Hi_9_4_7_4 : statsWU 203 54 25 = (138060, 15825745, 4833335, 2183560925) := by decide +kernel
private theorem hst_Hi_9_4_7_8 : statsWU 188 49 21 = (104951, 11115874, 3311616, 1419768196) := by decide +kernel
private def ivs_Hi_9_4_7 : List AQInterval := [⟨3,178,3,897688,1347895,7675019495,7482227561,0⟩,⟨3,181,3,1347896,1529179,0,0,0⟩,⟨0,194,3,1529180,1757245,7769423801,7538616338,0⟩,⟨0,198,3,1757246,1982079,1370419535,1139612072,0⟩,⟨0,202,3,1982080,2147720,0,0,0⟩,⟨8,167,2,2147721,2487318,5296295862,5213851269,0⟩,⟨4,181,2,2487319,2840207,12788741766,12682838046,0⟩,⟨0,200,2,2840208,3421836,42392614442,42228327902,0⟩,⟨0,171,0,3421837,4770000,0,0,0⟩]
private def mask_Hi_9_4_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217740, 27759475, 9261615, 4222150835)
  | 3 => (172800, 20572720, 6726740, 2929636880)
  | 4 => (138060, 15825745, 4833335, 2183560925)
  | 8 => (104951, 11115874, 3311616, 1419768196)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_7 : checkProfileFor 0 true 7 9 4 ivs_Hi_9_4_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_7) (mask := mask_Hi_9_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Hi_9_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_7_4.symm | inr hi => subst hi; exact hst_Hi_9_4_7_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_8_0 : statsWU 222 66 29 = (216600, 27505255, 9211960, 4165459775) := by decide +kernel
private theorem hst_Hi_9_4_8_3 : statsWU 208 60 29 = (171840, 20372080, 6688515, 2887703120) := by decide +kernel
private theorem hst_Hi_9_4_8_4 : statsWU 202 54 25 = (137280, 15667405, 4805450, 2151417905) := by decide +kernel
private theorem hst_Hi_9_4_8_8 : statsWU 187 49 21 = (104313, 10995930, 3291057, 1397218724) := by decide +kernel
private def ivs_Hi_9_4_8 : List AQInterval := [⟨3,180,3,1028759,1410928,8003512236,7807751536,0⟩,⟨0,192,3,1410929,1606800,14939419535,14705020810,0⟩,⟨0,196,3,1606801,1840408,8564415285,8330016560,0⟩,⟨0,200,3,1840409,2065393,0,0,0⟩,⟨8,166,2,2065394,2424514,5045797609,4964112874,0⟩,⟨4,181,2,2424515,2832265,12788741766,12682838046,0⟩,⟨4,185,2,2832266,3201704,5768741766,5664696006,0⟩,⟨0,169,0,3201705,4770000,0,0,0⟩]
private def mask_Hi_9_4_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216600, 27505255, 9211960, 4165459775)
  | 3 => (171840, 20372080, 6688515, 2887703120)
  | 4 => (137280, 15667405, 4805450, 2151417905)
  | 8 => (104313, 10995930, 3291057, 1397218724)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_8 : checkProfileFor 0 true 8 9 4 ivs_Hi_9_4_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_8) (mask := mask_Hi_9_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Hi_9_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_8_4.symm | inr hi => subst hi; exact hst_Hi_9_4_8_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_9_0 : statsWU 221 66 29 = (215460, 27252175, 9162305, 4109276015) := by decide +kernel
private theorem hst_Hi_9_4_9_3 : statsWU 207 60 29 = (170880, 20172400, 6650290, 2846169680) := by decide +kernel
private theorem hst_Hi_9_4_9_4 : statsWU 201 54 25 = (136500, 15509845, 4777565, 2119590785) := by decide +kernel
private theorem hst_Hi_9_4_9_8 : statsWU 186 49 21 = (103675, 10876624, 3270498, 1374908502) := by decide +kernel
private def ivs_Hi_9_4_9 : List AQInterval := [⟨3,182,3,1159830,1538711,2036515857,1843771960,0⟩,⟨0,195,3,1538712,1790369,8099419535,7866831130,0⟩,⟨0,199,3,1790370,2009715,1724415285,1491826880,0⟩,⟨0,203,3,2009716,2165613,0,0,0⟩,⟨8,167,2,2165614,2530396,1931799361,1851634342,0⟩,⟨4,182,2,2530397,2951263,8887243845,8783198085,0⟩,⟨4,186,2,2951264,3311106,1867243845,1765056045,0⟩,⟨0,169,0,3311107,4770000,0,0,0⟩]
private def mask_Hi_9_4_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215460, 27252175, 9162305, 4109276015)
  | 3 => (170880, 20172400, 6650290, 2846169680)
  | 4 => (136500, 15509845, 4777565, 2119590785)
  | 8 => (103675, 10876624, 3270498, 1374908502)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_9 : checkProfileFor 0 true 9 9 4 ivs_Hi_9_4_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_9) (mask := mask_Hi_9_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Hi_9_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_9_4.symm | inr hi => subst hi; exact hst_Hi_9_4_9_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_10_0 : statsWU 220 66 29 = (214320, 27000235, 9112650, 4053597275) := by decide +kernel
private theorem hst_Hi_9_4_10_3 : statsWU 206 60 29 = (169920, 19973680, 6612065, 2805034640) := by decide +kernel
private theorem hst_Hi_9_4_10_4 : statsWU 200 54 25 = (135720, 15353065, 4749680, 2088078005) := by decide +kernel
private theorem hst_Hi_9_4_10_8 : statsWU 185 49 21 = (103037, 10757956, 3249939, 1352836254) := by decide +kernel
private def ivs_Hi_9_4_10 : List AQInterval := [⟨3,185,3,1290901,1631493,0,0,0⟩,⟨0,196,3,1631494,1870492,485428082,258248008,0⟩,⟨0,200,3,1870493,2050979,0,0,0⟩,⟨8,166,2,2050980,2411269,5045797609,4964112874,0⟩,⟨4,180,2,2411270,2748798,12397243845,12292269105,0⟩,⟨4,184,2,2748799,3127068,5377243845,5274127065,0⟩,⟨3,193,2,3127069,3573959,11864688230,11737775270,0⟩,⟨0,169,0,3573960,4770000,0,0,0⟩]
private def mask_Hi_9_4_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214320, 27000235, 9112650, 4053597275)
  | 3 => (169920, 19973680, 6612065, 2805034640)
  | 4 => (135720, 15353065, 4749680, 2088078005)
  | 8 => (103037, 10757956, 3249939, 1352836254)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_10 : checkProfileFor 0 true 10 9 4 ivs_Hi_9_4_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_10) (mask := mask_Hi_9_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Hi_9_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_10_4.symm | inr hi => subst hi; exact hst_Hi_9_4_10_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_11_0 : statsWU 219 66 29 = (213180, 26749435, 9062995, 3998421275) := by decide +kernel
private theorem hst_Hi_9_4_11_3 : statsWU 205 60 29 = (168960, 19775920, 6573840, 2764296080) := by decide +kernel
private theorem hst_Hi_9_4_11_4 : statsWU 199 54 25 = (134940, 15197065, 4721795, 2056878005) := by decide +kernel
private theorem hst_Hi_9_4_11_8 : statsWU 184 49 21 = (102399, 10639926, 3229380, 1331000704) := by decide +kernel
private def ivs_Hi_9_4_11 : List AQInterval := [⟨0,197,3,1421972,1776645,16431898465,16188739935,0⟩,⟨0,199,3,1776646,1996213,1578915285,1346365389,0⟩,⟨0,202,3,1996214,2117192,0,0,0⟩,⟨8,166,2,2117193,2404151,5045797609,4964112874,0⟩,⟨8,170,2,2404152,2724593,0,0,0⟩,⟨4,184,2,2724594,3119477,5377243845,5274127065,0⟩,⟨3,193,2,3119478,3564136,11864688230,11737775270,0⟩,⟨0,208,2,3564137,4087859,21872614442,21713758862,0⟩,⟨0,170,0,4087860,4770000,0,0,0⟩]
private def mask_Hi_9_4_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213180, 26749435, 9062995, 3998421275)
  | 3 => (168960, 19775920, 6573840, 2764296080)
  | 4 => (134940, 15197065, 4721795, 2056878005)
  | 8 => (102399, 10639926, 3229380, 1331000704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_11 : checkProfileFor 0 true 11 9 4 ivs_Hi_9_4_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_11) (mask := mask_Hi_9_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Hi_9_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_11_4.symm | inr hi => subst hi; exact hst_Hi_9_4_11_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_12_0 : statsWU 218 66 29 = (212040, 26499775, 9013340, 3943745735) := by decide +kernel
private theorem hst_Hi_9_4_12_3 : statsWU 204 60 29 = (168000, 19579120, 6535615, 2723952080) := by decide +kernel
private theorem hst_Hi_9_4_12_4 : statsWU 198 54 25 = (134160, 15041845, 4693910, 2025989225) := by decide +kernel
private theorem hst_Hi_9_4_12_8 : statsWU 183 49 21 = (101761, 10522534, 3208821, 1309400576) := by decide +kernel
private def ivs_Hi_9_4_12 : List AQInterval := [⟨0,199,3,1553043,1920644,9240902641,9001305201,0⟩,⟨0,201,3,1920645,2074162,0,0,0⟩,⟨8,166,2,2074163,2396971,5045797609,4964112874,0⟩,⟨8,170,2,2396972,2717448,0,0,0⟩,⟨4,184,2,2717449,3111997,5377243845,5274127065,0⟩,⟨3,193,2,3111998,3555782,11864688230,11737775270,0⟩,⟨0,208,2,3555783,4053594,21872614442,21713758862,0⟩,⟨0,169,0,4053595,4770000,0,0,0⟩]
private def mask_Hi_9_4_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212040, 26499775, 9013340, 3943745735)
  | 3 => (168000, 19579120, 6535615, 2723952080)
  | 4 => (134160, 15041845, 4693910, 2025989225)
  | 8 => (101761, 10522534, 3208821, 1309400576)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_12 : checkProfileFor 0 true 12 9 4 ivs_Hi_9_4_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_12) (mask := mask_Hi_9_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Hi_9_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_12_4.symm | inr hi => subst hi; exact hst_Hi_9_4_12_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_13_0 : statsWU 217 66 29 = (210900, 26251255, 8963685, 3889568375) := by decide +kernel
private theorem hst_Hi_9_4_13_3 : statsWU 203 60 29 = (167040, 19383280, 6497390, 2684000720) := by decide +kernel
private theorem hst_Hi_9_4_13_4 : statsWU 197 54 25 = (133380, 14887405, 4666025, 1995410105) := by decide +kernel
private theorem hst_Hi_9_4_13_8 : statsWU 182 49 21 = (101123, 10405780, 3188262, 1288034594) := by decide +kernel
private def ivs_Hi_9_4_13 : List AQInterval := [⟨0,201,3,1684114,2052372,2051406837,1815378030,0⟩,⟨8,166,2,2052373,2389920,5045797609,4964112874,0⟩,⟨8,170,2,2389921,2710428,0,0,0⟩,⟨4,184,2,2710429,3104629,5377243845,5274127065,0⟩,⟨3,192,2,3104630,3481127,11246690698,11120921098,0⟩,⟨3,197,2,3481128,3922386,3224688230,3100061990,0⟩,⟨0,212,2,3922387,4428032,11612614442,11456474342,0⟩,⟨0,170,0,4428033,4770000,0,0,0⟩]
private def mask_Hi_9_4_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210900, 26251255, 8963685, 3889568375)
  | 3 => (167040, 19383280, 6497390, 2684000720)
  | 4 => (133380, 14887405, 4666025, 1995410105)
  | 8 => (101123, 10405780, 3188262, 1288034594)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_13 : checkProfileFor 0 true 13 9 4 ivs_Hi_9_4_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_13) (mask := mask_Hi_9_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Hi_9_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_13_4.symm | inr hi => subst hi; exact hst_Hi_9_4_13_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_14_0 : statsWU 216 66 29 = (209760, 26003875, 8914030, 3835886915) := by decide +kernel
private theorem hst_Hi_9_4_14_3 : statsWU 202 60 29 = (166080, 19188400, 6459165, 2644440080) := by decide +kernel
private theorem hst_Hi_9_4_14_4 : statsWU 196 54 25 = (132600, 14733745, 4638140, 1965139085) := by decide +kernel
private theorem hst_Hi_9_4_14_8 : statsWU 181 49 21 = (100485, 10289664, 3167703, 1266901482) := by decide +kernel
private def ivs_Hi_9_4_14 : List AQInterval := [⟨0,204,3,1815185,2139502,0,0,0⟩,⟨8,167,2,2139503,2439107,5294795862,5212351666,0⟩,⟨4,181,2,2439108,2782931,12788741766,12682838046,0⟩,⟨4,185,2,2782932,3157047,5768741766,5664696006,0⟩,⟨3,193,2,3157048,3538098,11864688230,11737775270,0⟩,⟨0,207,2,3538099,3955717,21016117291,20858619451,0⟩,⟨0,212,2,3955718,4482315,4784620150,4632553270,0⟩,⟨0,170,0,4482316,4770000,0,0,0⟩]
private def mask_Hi_9_4_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209760, 26003875, 8914030, 3835886915)
  | 3 => (166080, 19188400, 6459165, 2644440080)
  | 4 => (132600, 14733745, 4638140, 1965139085)
  | 8 => (100485, 10289664, 3167703, 1266901482)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_14 : checkProfileFor 0 true 14 9 4 ivs_Hi_9_4_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_14) (mask := mask_Hi_9_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Hi_9_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_14_4.symm | inr hi => subst hi; exact hst_Hi_9_4_14_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_15_0 : statsWU 215 66 29 = (208620, 25757635, 8864375, 3782699075) := by decide +kernel
private theorem hst_Hi_9_4_15_3 : statsWU 201 60 29 = (165120, 18994480, 6420940, 2605268240) := by decide +kernel
private theorem hst_Hi_9_4_15_4 : statsWU 195 54 25 = (131820, 14580865, 4610255, 1935174605) := by decide +kernel
private theorem hst_Hi_9_4_15_8 : statsWU 180 49 21 = (99847, 10174186, 3147144, 1245999964) := by decide +kernel
private def ivs_Hi_9_4_15 : List AQInterval := [⟨0,206,3,1946256,2135304,0,0,0⟩,⟨8,167,2,2135305,2432472,5290295862,5207852857,0⟩,⟨8,170,2,2432473,2696763,0,0,0⟩,⟨4,184,2,2696764,3089177,5377243845,5274127065,0⟩,⟨3,192,2,3089178,3463326,11246690698,11120921098,0⟩,⟨3,196,2,3463327,3845653,2606690698,2483207818,0⟩,⟨0,211,2,3845654,4346662,10756117291,10601334931,0⟩,⟨0,168,0,4346663,4770000,0,0,0⟩]
private def mask_Hi_9_4_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208620, 25757635, 8864375, 3782699075)
  | 3 => (165120, 18994480, 6420940, 2605268240)
  | 4 => (131820, 14580865, 4610255, 1935174605)
  | 8 => (99847, 10174186, 3147144, 1245999964)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_15 : checkProfileFor 0 true 15 9 4 ivs_Hi_9_4_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_15) (mask := mask_Hi_9_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Hi_9_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_15_4.symm | inr hi => subst hi; exact hst_Hi_9_4_15_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_16_0 : statsWU 214 66 29 = (207480, 25512535, 8814720, 3730002575) := by decide +kernel
private theorem hst_Hi_9_4_16_3 : statsWU 200 60 29 = (164160, 18801520, 6382715, 2566483280) := by decide +kernel
private theorem hst_Hi_9_4_16_4 : statsWU 194 54 25 = (131040, 14428765, 4582370, 1905515105) := by decide +kernel
private theorem hst_Hi_9_4_16_8 : statsWU 179 49 21 = (99209, 10059346, 3126585, 1225328764) := by decide +kernel
private def ivs_Hi_9_4_16 : List AQInterval := [⟨8,168,2,2077327,2475422,5525794121,5442597610,0⟩,⟨4,181,2,2475423,2765252,12787241766,12681338443,0⟩,⟨4,184,2,2765253,3081211,5377243845,5274127065,0⟩,⟨4,188,2,3081212,3401395,0,0,0⟩,⟨3,196,2,3401396,3771756,8173185770,8046273207,0⟩,⟨0,210,2,3771757,4275953,9914620150,9761195530,0⟩,⟨0,216,2,4275954,4765262,1352614442,1199189822,0⟩,⟨0,169,0,4765263,4770000,0,0,0⟩]
private def mask_Hi_9_4_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207480, 25512535, 8814720, 3730002575)
  | 3 => (164160, 18801520, 6382715, 2566483280)
  | 4 => (131040, 14428765, 4582370, 1905515105)
  | 8 => (99209, 10059346, 3126585, 1225328764)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_16 : checkProfileFor 0 true 16 9 4 ivs_Hi_9_4_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_16) (mask := mask_Hi_9_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Hi_9_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_16_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_16_4.symm | inr hi => subst hi; exact hst_Hi_9_4_16_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_17_0 : statsWU 213 66 29 = (206340, 25268575, 8765065, 3677795135) := by decide +kernel
private theorem hst_Hi_9_4_17_3 : statsWU 199 60 29 = (163200, 18609520, 6344490, 2528083280) := by decide +kernel
private theorem hst_Hi_9_4_17_4 : statsWU 193 54 25 = (130260, 14277445, 4554485, 1876159025) := by decide +kernel
private theorem hst_Hi_9_4_17_8 : statsWU 178 49 21 = (98571, 9945144, 3106026, 1204886606) := by decide +kernel
private def ivs_Hi_9_4_17 : List AQInterval := [⟨8,169,2,2208398,2588474,2410295862,2328615097,0⟩,⟨4,182,2,2588475,2887823,8887243845,8783198085,0⟩,⟨4,186,2,2887824,3250580,1867243845,1765056045,0⟩,⟨3,194,2,3250581,3642026,6926690698,6802064458,0⟩,⟨0,208,2,3642027,4068453,15044620150,14889837790,0⟩,⟨0,213,2,4068454,4520077,5626117291,5472692671,0⟩,⟨0,219,2,4520078,4770000,0,0,0⟩]
private def mask_Hi_9_4_17 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (206340, 25268575, 8765065, 3677795135)
  | 3 => (163200, 18609520, 6344490, 2528083280)
  | 4 => (130260, 14277445, 4554485, 1876159025)
  | 8 => (98571, 9945144, 3106026, 1204886606)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_17 : checkProfileFor 0 true 17 9 4 ivs_Hi_9_4_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_17) (mask := mask_Hi_9_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Hi_9_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_17_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_17_4.symm | inr hi => subst hi; exact hst_Hi_9_4_17_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_18_0 : statsWU 212 66 29 = (205200, 25025755, 8715410, 3626074475) := by decide +kernel
private theorem hst_Hi_9_4_18_3 : statsWU 198 60 29 = (162240, 18418480, 6306265, 2490066320) := by decide +kernel
private theorem hst_Hi_9_4_18_4 : statsWU 192 54 25 = (129480, 14126905, 4526600, 1847104805) := by decide +kernel
private theorem hst_Hi_9_4_18_8 : statsWU 177 49 21 = (97933, 9831580, 3085467, 1184672214) := by decide +kernel
private def ivs_Hi_9_4_18 : List AQInterval := [⟨8,171,2,2339469,2728076,0,0,0⟩,⟨4,184,2,2728077,3065662,5377243845,5274127065,0⟩,⟨4,188,2,3065663,3386454,0,0,0⟩,⟨3,196,2,3386455,3755300,8159685770,8032776780,0⟩,⟨0,210,2,3755301,4186851,16727614442,16570120572,0⟩,⟨0,215,2,4186852,4695935,496117291,344050411,0⟩,⟨0,221,2,4695936,4770000,0,0,0⟩]
private def mask_Hi_9_4_18 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205200, 25025755, 8715410, 3626074475)
  | 3 => (162240, 18418480, 6306265, 2490066320)
  | 4 => (129480, 14126905, 4526600, 1847104805)
  | 8 => (97933, 9831580, 3085467, 1184672214)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_18 : checkProfileFor 0 true 18 9 4 ivs_Hi_9_4_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_18) (mask := mask_Hi_9_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Hi_9_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_18_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_18_4.symm | inr hi => subst hi; exact hst_Hi_9_4_18_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_19_0 : statsWU 211 66 29 = (204060, 24784075, 8665755, 3574838315) := by decide +kernel
private theorem hst_Hi_9_4_19_3 : statsWU 197 60 29 = (161280, 18228400, 6268040, 2452430480) := by decide +kernel
private theorem hst_Hi_9_4_19_4 : statsWU 191 54 25 = (128700, 13977145, 4498715, 1818350885) := by decide +kernel
private theorem hst_Hi_9_4_19_8 : statsWU 176 49 21 = (97295, 9718654, 3064908, 1164684312) := by decide +kernel
private def ivs_Hi_9_4_19 : List AQInterval := [⟨8,173,2,2470540,2806282,0,0,0⟩,⟨4,185,2,2806283,3118567,5762741766,5658697594,0⟩,⟨3,193,2,3118568,3494303,11834688230,11707783210,0⟩,⟨3,197,2,3494304,3875301,3218688230,3094063578,0⟩,⟨0,211,2,3875302,4314611,10750117291,10595336519,0⟩,⟨0,216,2,4314612,4753521,0,0,0⟩,⟨0,222,2,4753522,4770000,0,0,0⟩]
private def mask_Hi_9_4_19 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204060, 24784075, 8665755, 3574838315)
  | 3 => (161280, 18228400, 6268040, 2452430480)
  | 4 => (128700, 13977145, 4498715, 1818350885)
  | 8 => (97295, 9718654, 3064908, 1164684312)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_19 : checkProfileFor 0 true 19 9 4 ivs_Hi_9_4_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_19) (mask := mask_Hi_9_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Hi_9_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_19_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_19_4.symm | inr hi => subst hi; exact hst_Hi_9_4_19_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_20_0 : statsWU 210 66 29 = (202920, 24543535, 8616100, 3524084375) := by decide +kernel
private theorem hst_Hi_9_4_20_3 : statsWU 196 60 29 = (160320, 18039280, 6229815, 2415173840) := by decide +kernel
private theorem hst_Hi_9_4_20_4 : statsWU 190 54 25 = (127920, 13828165, 4470830, 1789895705) := by decide +kernel
private def ivs_Hi_9_4_20 : List AQInterval := [⟨4,184,2,2601611,2983717,9626739693,9520849868,0⟩,⟨4,187,2,2983718,3285319,2252741766,2149626574,0⟩,⟨3,195,2,3285320,3681116,7514688230,7388926570,0⟩,⟨0,209,2,3681117,4108416,15856117291,15699985131,0⟩,⟨0,214,2,4108417,4554939,6467614442,6312836052,0⟩,⟨0,219,2,4554940,4770000,0,0,0⟩]
private def mask_Hi_9_4_20 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202920, 24543535, 8616100, 3524084375)
  | 3 => (160320, 18039280, 6229815, 2415173840)
  | 4 => (127920, 13828165, 4470830, 1789895705)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_20 : checkProfileFor 0 true 20 9 4 ivs_Hi_9_4_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_20) (mask := mask_Hi_9_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => subst hi; exact hyWU_252.symm)
    (by intro i hi; unfold mask_Hi_9_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_20_3.symm | inr hi => subst hi; exact hst_Hi_9_4_20_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_21_0 : statsWU 209 66 29 = (201780, 24304135, 8566445, 3473810375) := by decide +kernel
private theorem hst_Hi_9_4_21_3 : statsWU 195 60 29 = (159360, 17851120, 6191590, 2378294480) := by decide +kernel
private theorem hst_Hi_9_4_21_4 : statsWU 189 54 25 = (127140, 13679965, 4442945, 1761737705) := by decide +kernel
private def ivs_Hi_9_4_21 : List AQInterval := [⟨4,185,2,2732682,3103732,5738741766,5634703946,0⟩,⟨4,188,2,3103733,3363183,0,0,0⟩,⟨3,195,2,3363184,3673220,7492188230,7366432525,0⟩,⟨0,209,2,3673221,4099761,15833617291,15677491086,0⟩,⟨0,214,2,4099762,4547150,6452614442,6297840022,0⟩,⟨0,219,2,4547151,4770000,0,0,0⟩]
private def mask_Hi_9_4_21 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201780, 24304135, 8566445, 3473810375)
  | 3 => (159360, 17851120, 6191590, 2378294480)
  | 4 => (127140, 13679965, 4442945, 1761737705)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_21 : checkProfileFor 0 true 21 9 4 ivs_Hi_9_4_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_21) (mask := mask_Hi_9_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => subst hi; exact hyWU_252.symm)
    (by intro i hi; unfold mask_Hi_9_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_21_3.symm | inr hi => subst hi; exact hst_Hi_9_4_21_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_22_0 : statsWU 208 66 29 = (200640, 24065875, 8516790, 3424014035) := by decide +kernel
private theorem hst_Hi_9_4_22_3 : statsWU 194 60 29 = (158400, 17663920, 6153365, 2341790480) := by decide +kernel
private theorem hst_Hi_9_4_22_4 : statsWU 188 54 25 = (126360, 13532545, 4415060, 1733875325) := by decide +kernel
private def ivs_Hi_9_4_22 : List AQInterval := [⟨4,187,2,2863753,3196962,6452737626,6346867254,0⟩,⟨3,193,2,3196963,3467633,11738688230,11611808618,0⟩,⟨3,197,2,3467634,3851120,3172188230,3047575885,0⟩,⟨0,211,2,3851121,4291027,10703617291,10548848826,0⟩,⟨0,216,2,4291028,4721038,1322614442,1169197762,0⟩,⟨0,222,2,4721039,4770000,0,0,0⟩]
private def mask_Hi_9_4_22 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200640, 24065875, 8516790, 3424014035)
  | 3 => (158400, 17663920, 6153365, 2341790480)
  | 4 => (126360, 13532545, 4415060, 1733875325)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_22 : checkProfileFor 0 true 22 9 4 ivs_Hi_9_4_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_22) (mask := mask_Hi_9_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => subst hi; exact hyWU_252.symm)
    (by intro i hi; unfold mask_Hi_9_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_22_3.symm | inr hi => subst hi; exact hst_Hi_9_4_22_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_23_0 : statsWU 207 66 29 = (199500, 23828755, 8467135, 3374693075) := by decide +kernel
private theorem hst_Hi_9_4_23_3 : statsWU 193 60 29 = (157440, 17477680, 6115140, 2305659920) := by decide +kernel
private theorem hst_Hi_9_4_23_4 : statsWU 187 54 25 = (125580, 13385905, 4387175, 1706307005) := by decide +kernel
private def ivs_Hi_9_4_23 : List AQInterval := [⟨4,188,2,2994824,3314110,2575239693,2471216165,0⟩,⟨3,195,2,3314111,3656140,7418688230,7292951978,0⟩,⟨0,209,2,3656141,4082920,15760117291,15604010539,0⟩,⟨0,214,2,4082921,4532009,6398614442,6243854314,0⟩,⟨0,219,2,4532010,4770000,0,0,0⟩]
private def mask_Hi_9_4_23 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199500, 23828755, 8467135, 3374693075)
  | 3 => (157440, 17477680, 6115140, 2305659920)
  | 4 => (125580, 13385905, 4387175, 1706307005)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_23 : checkProfileFor 0 true 23 9 4 ivs_Hi_9_4_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_23) (mask := mask_Hi_9_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => subst hi; exact hyWU_252.symm)
    (by intro i hi; unfold mask_Hi_9_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_23_3.symm | inr hi => subst hi; exact hst_Hi_9_4_23_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_24_0 : statsWU 206 66 29 = (198360, 23592775, 8417480, 3325845215) := by decide +kernel
private theorem hst_Hi_9_4_24_3 : statsWU 192 60 29 = (156480, 17292400, 6076915, 2269900880) := by decide +kernel
private theorem hst_Hi_9_4_24_4 : statsWU 186 54 25 = (124800, 13240045, 4359290, 1679031185) := by decide +kernel
private def ivs_Hi_9_4_24 : List AQInterval := [⟨4,190,2,3125895,3448749,0,0,0⟩,⟨3,196,2,3448750,3772930,2522690698,2399230050,0⟩,⟨0,210,2,3772931,4209129,9830620150,9677217762,0⟩,⟨0,215,2,4209130,4651549,443617291,291564306,0⟩,⟨0,221,2,4651550,4770000,0,0,0⟩]
private def mask_Hi_9_4_24 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198360, 23592775, 8417480, 3325845215)
  | 3 => (156480, 17292400, 6076915, 2269900880)
  | 4 => (124800, 13240045, 4359290, 1679031185)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_24 : checkProfileFor 0 true 24 9 4 ivs_Hi_9_4_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_24) (mask := mask_Hi_9_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => subst hi; exact hyWU_252.symm)
    (by intro i hi; unfold mask_Hi_9_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_4_24_3.symm | inr hi => subst hi; exact hst_Hi_9_4_24_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_25_0 : statsWU 205 66 29 = (197220, 23357935, 8367825, 3277468175) := by decide +kernel
private theorem hst_Hi_9_4_25_3 : statsWU 191 60 29 = (155520, 17108080, 6038690, 2234511440) := by decide +kernel
private def ivs_Hi_9_4_25 : List AQInterval := [⟨3,196,2,3256966,3698982,7844685770,7717860150,0⟩,⟨0,209,2,3698983,4065385,15638617291,15482542696,0⟩,⟨0,213,2,4065386,4459149,5500117291,5346726019,0⟩,⟨0,218,2,4459150,4770000,0,0,0⟩]
private def mask_Hi_9_4_25 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_9_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (197220, 23357935, 8367825, 3277468175)
  | 3 => (155520, 17108080, 6038690, 2234511440)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_25 : checkProfileFor 0 true 25 9 4 ivs_Hi_9_4_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_25) (mask := mask_Hi_9_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => subst hi; exact hyWU_219.symm)
    (by intro i hi; unfold mask_Hi_9_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_25_0.symm | inr hi => subst hi; exact hst_Hi_9_4_25_3.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_26_0 : statsWU 204 66 29 = (196080, 23124235, 8318170, 3229559675) := by decide +kernel
private theorem hst_Hi_9_4_26_3 : statsWU 190 60 29 = (154560, 16924720, 6000465, 2199489680) := by decide +kernel
private def ivs_Hi_9_4_26 : List AQInterval := [⟨3,197,2,3388037,3744734,8272183319,8144271507,0⟩,⟨0,210,2,3744735,4120262,16313614442,16156230144,0⟩,⟨0,214,2,4120263,4510307,6235114442,6080397587,0⟩,⟨0,219,2,4510308,4770000,0,0,0⟩]
private def mask_Hi_9_4_26 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_9_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (196080, 23124235, 8318170, 3229559675)
  | 3 => (154560, 16924720, 6000465, 2199489680)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_26 : checkProfileFor 0 true 26 9 4 ivs_Hi_9_4_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_26) (mask := mask_Hi_9_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => subst hi; exact hyWU_219.symm)
    (by intro i hi; unfold mask_Hi_9_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_26_0.symm | inr hi => subst hi; exact hst_Hi_9_4_26_3.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_27_0 : statsWU 203 66 29 = (194940, 22891675, 8268515, 3182117435) := by decide +kernel
private theorem hst_Hi_9_4_27_3 : statsWU 189 60 29 = (153600, 16742320, 5962240, 2164833680) := by decide +kernel
private def ivs_Hi_9_4_27 : List AQInterval := [⟨3,199,2,3519108,3919256,3952183319,3825414867,0⟩,⟨0,212,2,3919257,4311762,11183614442,11027587884,0⟩,⟨0,216,2,4311763,4692875,0,0,0⟩,⟨0,221,2,4692876,4770000,0,0,0⟩]
private def mask_Hi_9_4_27 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_9_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (194940, 22891675, 8268515, 3182117435)
  | 3 => (153600, 16742320, 5962240, 2164833680)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_27 : checkProfileFor 0 true 27 9 4 ivs_Hi_9_4_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_27) (mask := mask_Hi_9_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => subst hi; exact hyWU_219.symm)
    (by intro i hi; unfold mask_Hi_9_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_27_0.symm | inr hi => subst hi; exact hst_Hi_9_4_27_3.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_28_0 : statsWU 202 66 29 = (193800, 22660255, 8218860, 3135139175) := by decide +kernel
private theorem hst_Hi_9_4_28_3 : statsWU 188 60 29 = (152640, 16560880, 5924015, 2130541520) := by decide +kernel
private def ivs_Hi_9_4_28 : List AQInterval := [⟨3,201,2,3650179,4076660,0,0,0⟩,⟨0,213,2,4076661,4436364,5296117291,5142780011,0⟩,⟨0,218,2,4436365,4770000,0,0,0⟩]
private def mask_Hi_9_4_28 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_9_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (193800, 22660255, 8218860, 3135139175)
  | 3 => (152640, 16560880, 5924015, 2130541520)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_28 : checkProfileFor 0 true 28 9 4 ivs_Hi_9_4_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_28) (mask := mask_Hi_9_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => subst hi; exact hyWU_219.symm)
    (by intro i hi; unfold mask_Hi_9_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_4_28_0.symm | inr hi => subst hi; exact hst_Hi_9_4_28_3.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_29_0 : statsWU 201 66 29 = (192660, 22429975, 8169205, 3088622615) := by decide +kernel
private def ivs_Hi_9_4_29 : List AQInterval := [⟨0,211,2,3781250,4235006,10210117291,10055479439,0⟩,⟨0,215,2,4235007,4614698,166117291,14137751,0⟩,⟨0,220,2,4614699,4770000,0,0,0⟩]
private def mask_Hi_9_4_29 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_9_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (192660, 22429975, 8169205, 3088622615)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_29 : checkProfileFor 0 true 29 9 4 ivs_Hi_9_4_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_29) (mask := mask_Hi_9_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Hi_9_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_9_4_29_0.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_30_0 : statsWU 200 66 29 = (191520, 22200835, 8119550, 3042565475) := by decide +kernel
private def ivs_Hi_9_4_30 : List AQInterval := [⟨0,213,2,3912321,4344761,11464111603,11306883723,0⟩,⟨0,216,2,4344762,4669074,0,0,0⟩,⟨0,221,2,4669075,4770000,0,0,0⟩]
private def mask_Hi_9_4_30 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_9_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (191520, 22200835, 8119550, 3042565475)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_30 : checkProfileFor 0 true 30 9 4 ivs_Hi_9_4_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_30) (mask := mask_Hi_9_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Hi_9_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_9_4_30_0.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_31_0 : statsWU 199 66 29 = (190380, 21972835, 8069895, 2996965475) := by decide +kernel
private def ivs_Hi_9_4_31 : List AQInterval := [⟨0,214,2,4043392,4472293,5642614442,5488054402,0⟩,⟨0,218,2,4472294,4770000,0,0,0⟩]
private def mask_Hi_9_4_31 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_9_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (190380, 21972835, 8069895, 2996965475)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_31 : checkProfileFor 0 true 31 9 4 ivs_Hi_9_4_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_31) (mask := mask_Hi_9_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Hi_9_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_9_4_31_0.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_32_0 : statsWU 198 66 29 = (189240, 21745975, 8020240, 2951820335) := by decide +kernel
private def ivs_Hi_9_4_32 : List AQInterval := [⟨0,216,2,4174463,4647854,512614442,359412142,0⟩,⟨0,220,2,4647855,4770000,0,0,0⟩]
private def mask_Hi_9_4_32 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_9_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (189240, 21745975, 8020240, 2951820335)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_32 : checkProfileFor 0 true 32 9 4 ivs_Hi_9_4_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_32) (mask := mask_Hi_9_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Hi_9_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_9_4_32_0.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_33_0 : statsWU 197 66 29 = (188100, 21520255, 7970585, 2907127775) := by decide +kernel
private def ivs_Hi_9_4_33 : List AQInterval := [⟨0,217,2,4305534,4700015,0,0,0⟩,⟨0,221,2,4700016,4770000,0,0,0⟩]
private def mask_Hi_9_4_33 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_9_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (188100, 21520255, 7970585, 2907127775)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_33 : checkProfileFor 0 true 33 9 4 ivs_Hi_9_4_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_33) (mask := mask_Hi_9_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Hi_9_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_9_4_33_0.symm)
    (by decide +kernel)

private theorem hst_Hi_9_4_34_0 : statsWU 196 66 29 = (186960, 21295675, 7920930, 2862885515) := by decide +kernel
private def ivs_Hi_9_4_34 : List AQInterval := [⟨0,219,2,4436605,4770000,0,0,0⟩]
private def mask_Hi_9_4_34 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_9_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (186960, 21295675, 7920930, 2862885515)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_4_34 : checkProfileFor 0 true 34 9 4 ivs_Hi_9_4_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_4) (ySt := yStLit) (pSt := pSt_Hi_9_4_34) (mask := mask_Hi_9_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Hi_9_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_9_4_34_0.symm)
    (by decide +kernel)

theorem groupHi_9_4_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 9 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_Hi_9_4_5, hpr_Hi_9_4_5⟩
  | 6 => exact ⟨ivs_Hi_9_4_6, hpr_Hi_9_4_6⟩
  | 7 => exact ⟨ivs_Hi_9_4_7, hpr_Hi_9_4_7⟩
  | 8 => exact ⟨ivs_Hi_9_4_8, hpr_Hi_9_4_8⟩
  | 9 => exact ⟨ivs_Hi_9_4_9, hpr_Hi_9_4_9⟩
  | 10 => exact ⟨ivs_Hi_9_4_10, hpr_Hi_9_4_10⟩
  | 11 => exact ⟨ivs_Hi_9_4_11, hpr_Hi_9_4_11⟩
  | 12 => exact ⟨ivs_Hi_9_4_12, hpr_Hi_9_4_12⟩
  | 13 => exact ⟨ivs_Hi_9_4_13, hpr_Hi_9_4_13⟩
  | 14 => exact ⟨ivs_Hi_9_4_14, hpr_Hi_9_4_14⟩
  | 15 => exact ⟨ivs_Hi_9_4_15, hpr_Hi_9_4_15⟩
  | 16 => exact ⟨ivs_Hi_9_4_16, hpr_Hi_9_4_16⟩
  | 17 => exact ⟨ivs_Hi_9_4_17, hpr_Hi_9_4_17⟩
  | 18 => exact ⟨ivs_Hi_9_4_18, hpr_Hi_9_4_18⟩
  | 19 => exact ⟨ivs_Hi_9_4_19, hpr_Hi_9_4_19⟩
  | 20 => exact ⟨ivs_Hi_9_4_20, hpr_Hi_9_4_20⟩
  | 21 => exact ⟨ivs_Hi_9_4_21, hpr_Hi_9_4_21⟩
  | 22 => exact ⟨ivs_Hi_9_4_22, hpr_Hi_9_4_22⟩
  | 23 => exact ⟨ivs_Hi_9_4_23, hpr_Hi_9_4_23⟩
  | 24 => exact ⟨ivs_Hi_9_4_24, hpr_Hi_9_4_24⟩
  | 25 => exact ⟨ivs_Hi_9_4_25, hpr_Hi_9_4_25⟩
  | 26 => exact ⟨ivs_Hi_9_4_26, hpr_Hi_9_4_26⟩
  | 27 => exact ⟨ivs_Hi_9_4_27, hpr_Hi_9_4_27⟩
  | 28 => exact ⟨ivs_Hi_9_4_28, hpr_Hi_9_4_28⟩
  | 29 => exact ⟨ivs_Hi_9_4_29, hpr_Hi_9_4_29⟩
  | 30 => exact ⟨ivs_Hi_9_4_30, hpr_Hi_9_4_30⟩
  | 31 => exact ⟨ivs_Hi_9_4_31, hpr_Hi_9_4_31⟩
  | 32 => exact ⟨ivs_Hi_9_4_32, hpr_Hi_9_4_32⟩
  | 33 => exact ⟨ivs_Hi_9_4_33, hpr_Hi_9_4_33⟩
  | 34 => exact ⟨ivs_Hi_9_4_34, hpr_Hi_9_4_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
