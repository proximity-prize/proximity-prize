import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Lo_6_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (yB165, yT165)
  | 5 => (yB237, yT237)
  | 7 => (yB187, yT187)
  | 9 => (yB266, yT266)
  | 11 => (yB266, yT266)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo_6_2_4_2 : statsWU 213 69 32 = (225093, 27723014, 10028579, 4042456264) := by decide +kernel
private theorem hst_Lo_6_2_4_5 : statsWU 206 57 27 = (154938, 18103442, 5729080, 2537866212) := by decide +kernel
private theorem hst_Lo_6_2_4_9 : statsWU 191 52 23 = (119520, 12923700, 4011760, 1679211900) := by decide +kernel
private def ivs_Lo_6_2_4 : List AQInterval := [⟨5,173,5,516628,694591,0,0,0⟩,⟨9,159,4,694592,850512,23307588248,23141809385,0⟩,⟨9,162,4,850513,990563,8503591730,8340664518,0⟩,⟨5,176,4,990564,1146645,26027483538,25819864845,0⟩,⟨5,180,4,1146646,1324139,8671483538,8465587428,0⟩,⟨5,184,4,1324140,1471070,0,0,0⟩,⟨5,187,4,1471071,1556363,0,0,0⟩,⟨5,189,4,1556364,1599500,0,0,0⟩,⟨9,170,3,1599501,1755913,42911692488,42785351208,0⟩,⟨5,183,3,1755914,1978867,69275611095,69114340167,0⟩,⟨2,160,0,1978868,3970000,0,0,0⟩]
private def mask_Lo_6_2_4 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_6_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (225093, 27723014, 10028579, 4042456264)
  | 5 => (154938, 18103442, 5729080, 2537866212)
  | 9 => (119520, 12923700, 4011760, 1679211900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_4 : checkProfileFor 2550 false 4 6 2 ivs_Lo_6_2_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_4) (mask := mask_Lo_6_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Lo_6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_4_5.symm | inr hi => subst hi; exact hst_Lo_6_2_4_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_5_2 : statsWU 212 69 32 = (223839, 27455912, 9971236, 3985563538) := by decide +kernel
private theorem hst_Lo_6_2_5_5 : statsWU 205 57 27 = (154070, 17924634, 5696278, 2501031764) := by decide +kernel
private theorem hst_Lo_6_2_5_9 : statsWU 190 52 23 = (118800, 12786180, 3987060, 1652945580) := by decide +kernel
private def ivs_Lo_6_2_5 : List AQInterval := [⟨9,160,4,647699,881299,23655584779,23488394184,0⟩,⟨9,163,4,881300,1020952,8907588248,8743238585,0⟩,⟨5,177,4,1020953,1180953,26767479392,26558141292,0⟩,⟨5,180,4,1180954,1321965,8667483538,8461587825,0⟩,⟨5,184,4,1321966,1468691,0,0,0⟩,⟨5,187,4,1468692,1553914,0,0,0⟩,⟨5,189,4,1553915,1596007,0,0,0⟩,⟨9,170,3,1596008,1718376,42911692488,42785351208,0⟩,⟨2,198,4,1718377,1849382,34623278411,34333371146,0⟩,⟨2,201,4,1849383,2006746,7455284050,7170311892,0⟩,⟨2,160,0,2006747,3970000,0,0,0⟩]
private def mask_Lo_6_2_5 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_6_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (223839, 27455912, 9971236, 3985563538)
  | 5 => (154070, 17924634, 5696278, 2501031764)
  | 9 => (118800, 12786180, 3987060, 1652945580)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_5 : checkProfileFor 2550 false 5 6 2 ivs_Lo_6_2_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_5) (mask := mask_Lo_6_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Lo_6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_5_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_5_5.symm | inr hi => subst hi; exact hst_Lo_6_2_5_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_6_2 : statsWU 211 69 32 = (222585, 27190064, 9913893, 3929203762) := by decide +kernel
private theorem hst_Lo_6_2_6_5 : statsWU 204 57 27 = (153202, 17746694, 5663476, 2464554064) := by decide +kernel
private theorem hst_Lo_6_2_6_7 : statsWU 204 65 29 = (191475, 22537070, 8014240, 3145478780) := by decide +kernel
private theorem hst_Lo_6_2_6_9 : statsWU 189 52 23 = (118080, 12649380, 3962360, 1626953580) := by decide +kernel
private def ivs_Lo_6_2_6 : List AQInterval := [⟨9,163,4,778770,1019198,8835588248,8671245731,0⟩,⟨5,177,4,1019199,1178909,26723479392,26514145659,0⟩,⟨5,180,4,1178910,1319834,8655483538,8449589016,0⟩,⟨5,184,4,1319835,1466340,0,0,0⟩,⟨5,187,4,1466341,1551321,0,0,0⟩,⟨7,189,4,1551322,1654060,26795371434,26543171229,0⟩,⟨7,191,4,1654061,1770726,1303381566,1057733846,0⟩,⟨7,194,4,1770727,1876900,6667366402,6415166197,0⟩,⟨2,201,4,1876901,2003301,7263284050,6978330948,0⟩,⟨2,204,4,2003302,2120717,0,0,0⟩,⟨2,195,3,2120718,2412754,133587456695,133358506001,0⟩,⟨2,161,0,2412755,3970000,0,0,0⟩]
private def mask_Lo_6_2_6 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_6_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (222585, 27190064, 9913893, 3929203762)
  | 5 => (153202, 17746694, 5663476, 2464554064)
  | 7 => (191475, 22537070, 8014240, 3145478780)
  | 9 => (118080, 12649380, 3962360, 1626953580)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_6 : checkProfileFor 2550 false 6 6 2 ivs_Lo_6_2_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_6) (mask := mask_Lo_6_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Lo_6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_6_7.symm | inr hi => subst hi; exact hst_Lo_6_2_6_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_7_2 : statsWU 210 69 32 = (221331, 26925470, 9856550, 3873374428) := by decide +kernel
private theorem hst_Lo_6_2_7_5 : statsWU 203 57 27 = (152334, 17569622, 5630674, 2428431376) := by decide +kernel
private theorem hst_Lo_6_2_7_9 : statsWU 188 52 23 = (117360, 12513300, 3937660, 1601234460) := by decide +kernel
private def ivs_Lo_6_2_7 : List AQInterval := [⟨5,177,4,909841,1176930,26651479392,26442152805,0⟩,⟨5,180,4,1176931,1317746,8631483538,8425591398,0⟩,⟨5,184,4,1317747,1464007,0,0,0⟩,⟨5,187,4,1464008,1548271,0,0,0⟩,⟨5,189,4,1548272,1587522,0,0,0⟩,⟨9,169,3,1587523,1653548,41855695104,41730497184,0⟩,⟨2,196,4,1653549,1750696,29675289714,29390360829,0⟩,⟨2,198,4,1750697,1841281,33947278411,33657438239,0⟩,⟨2,200,4,1841282,1959163,4839289714,4556825802,0⟩,⟨2,203,4,1959164,2069720,11495272798,11205432626,0⟩,⟨2,206,4,2069721,2186391,0,0,0⟩,⟨5,190,3,2186392,2376122,24779617331,24625238323,0⟩,⟨2,159,0,2376123,3970000,0,0,0⟩]
private def mask_Lo_6_2_7 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_6_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (221331, 26925470, 9856550, 3873374428)
  | 5 => (152334, 17569622, 5630674, 2428431376)
  | 9 => (117360, 12513300, 3937660, 1601234460)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_7 : checkProfileFor 2550 false 7 6 2 ivs_Lo_6_2_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_7) (mask := mask_Lo_6_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Lo_6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_7_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_7_5.symm | inr hi => subst hi; exact hst_Lo_6_2_7_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_8_2 : statsWU 209 69 32 = (220077, 26662130, 9799207, 3818073028) := by decide +kernel
private theorem hst_Lo_6_2_8_5 : statsWU 202 57 27 = (151466, 17393418, 5597872, 2392661964) := by decide +kernel
private theorem hst_Lo_6_2_8_9 : statsWU 187 52 23 = (116640, 12377940, 3912960, 1575786780) := by decide +kernel
private def ivs_Lo_6_2_8 : List AQInterval := [⟨5,180,4,1040912,1270282,28623467036,28409039396,0⟩,⟨5,182,4,1270283,1395498,0,0,0⟩,⟨5,185,4,1395499,1491833,0,0,0⟩,⟨5,188,4,1491834,1566859,0,0,0⟩,⟨5,189,4,1566860,1582985,0,0,0⟩,⟨9,169,3,1582986,1644048,41851695104,41726497581,0⟩,⟨2,196,4,1644049,1744850,29371289714,29086391001,0⟩,⟨2,198,4,1744851,1836440,33503278411,33213482306,0⟩,⟨2,200,4,1836441,1955178,4595289714,4312850019,0⟩,⟨2,203,4,1955179,2066146,11051272798,10761476693,0⟩,⟨2,206,4,2066147,2181988,0,0,0⟩,⟨5,190,3,2181989,2363344,24779617331,24625238323,0⟩,⟨5,193,3,2363345,2551926,10891617331,10738616707,0⟩,⟨2,159,0,2551927,3970000,0,0,0⟩]
private def mask_Lo_6_2_8 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_6_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (220077, 26662130, 9799207, 3818073028)
  | 5 => (151466, 17393418, 5597872, 2392661964)
  | 9 => (116640, 12377940, 3912960, 1575786780)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_8 : checkProfileFor 2550 false 8 6 2 ivs_Lo_6_2_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_8) (mask := mask_Lo_6_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Lo_6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_8_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_8_5.symm | inr hi => subst hi; exact hst_Lo_6_2_8_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_9_2 : statsWU 208 69 32 = (218823, 26400044, 9741864, 3763297054) := by decide +kernel
private theorem hst_Lo_6_2_9_5 : statsWU 201 57 27 = (150598, 17218082, 5565070, 2357244092) := by decide +kernel
private theorem hst_Lo_6_2_9_7 : statsWU 201 65 29 = (188145, 21861080, 7871215, 3008250590) := by decide +kernel
private def ivs_Lo_6_2_9 : List AQInterval := [⟨5,183,4,1171983,1409589,10563471140,10352465243,0⟩,⟨5,186,4,1409590,1517527,0,0,0⟩,⟨5,188,4,1517528,1563395,0,0,0⟩,⟨7,189,4,1563396,1638706,25675371434,25423282389,0⟩,⟨7,191,4,1638707,1758306,723381566,477791411,0⟩,⟨7,193,4,1758307,1833642,3919371434,3669441672,0⟩,⟨2,200,4,1833643,1951140,4291289714,4008880191,0⟩,⟨2,203,4,1951141,2062512,10527272798,10237528700,0⟩,⟨2,206,4,2062513,2176712,0,0,0⟩,⟨5,190,3,2176713,2359330,24779617331,24625238323,0⟩,⟨5,193,3,2359331,2548594,10891617331,10738616707,0⟩,⟨2,202,3,2548595,2846012,67407465154,67188441048,0⟩,⟨2,160,0,2846013,3970000,0,0,0⟩]
private def mask_Lo_6_2_9 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_6_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (218823, 26400044, 9741864, 3763297054)
  | 5 => (150598, 17218082, 5565070, 2357244092)
  | 7 => (188145, 21861080, 7871215, 3008250590)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_9 : checkProfileFor 2550 false 9 6 2 ivs_Lo_6_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_9) (mask := mask_Lo_6_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Lo_6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_9_5.symm | inr hi => subst hi; exact hst_Lo_6_2_9_7.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_10_2 : statsWU 207 69 32 = (217569, 26139212, 9684521, 3709043998) := by decide +kernel
private theorem hst_Lo_6_2_10_5 : statsWU 200 57 27 = (149730, 17043614, 5532268, 2322176024) := by decide +kernel
private theorem hst_Lo_6_2_10_7 : statsWU 200 65 29 = (187035, 21637970, 7823540, 2963405480) := by decide +kernel
private def ivs_Lo_6_2_10 : List AQInterval := [⟨5,186,4,1303054,1514805,0,0,0⟩,⟨5,188,4,1514806,1559467,0,0,0⟩,⟨7,189,4,1559468,1632906,25151371434,24899334396,0⟩,⟨7,191,4,1632907,1754038,419381566,173821583,0⟩,⟨7,193,4,1754039,1829626,3475371434,3225485739,0⟩,⟨2,200,4,1829627,1947019,3919289714,3636917112,0⟩,⟨2,203,4,1947020,2058786,9915272798,9625589441,0⟩,⟨2,205,4,2058787,2138609,0,0,0⟩,⟨2,207,4,2138610,2201793,0,0,0⟩,⟨5,190,3,2201794,2355381,24779617331,24625238323,0⟩,⟨5,193,3,2355382,2545314,10891617331,10738616707,0⟩,⟨7,196,3,2545315,2754424,34795538080,34608702337,0⟩,⟨2,205,3,2754425,3032773,47343465154,47126432400,0⟩,⟨2,160,0,3032774,3970000,0,0,0⟩]
private def mask_Lo_6_2_10 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_6_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (217569, 26139212, 9684521, 3709043998)
  | 5 => (149730, 17043614, 5532268, 2322176024)
  | 7 => (187035, 21637970, 7823540, 2963405480)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_10 : checkProfileFor 2550 false 10 6 2 ivs_Lo_6_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_10) (mask := mask_Lo_6_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Lo_6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_10_5.symm | inr hi => subst hi; exact hst_Lo_6_2_10_7.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_11_2 : statsWU 206 69 32 = (216315, 25879634, 9627178, 3655311352) := by decide +kernel
private theorem hst_Lo_6_2_11_5 : statsWU 199 57 27 = (148862, 16870014, 5499466, 2287456024) := by decide +kernel
private theorem hst_Lo_6_2_11_7 : statsWU 199 65 29 = (185925, 21415970, 7775865, 2919005480) := by decide +kernel
private def ivs_Lo_6_2_11 : List AQInterval := [⟨5,189,4,1434125,1566407,0,0,0⟩,⟨7,189,4,1566408,1626767,24539371434,24287395137,0⟩,⟨7,191,4,1626768,1749151,47381566,0,0⟩,⟨7,193,4,1749152,1825460,2951371434,2701537746,0⟩,⟨2,200,4,1825461,1942771,3475289714,3192961179,0⟩,⟨2,203,4,1942772,2054920,9211272798,8921659313,0⟩,⟨2,205,4,2054921,2133114,0,0,0⟩,⟨2,207,4,2133115,2195470,0,0,0⟩,⟨5,190,3,2195471,2351495,24779617331,24625238323,0⟩,⟨5,193,3,2351496,2542085,10891617331,10738616707,0⟩,⟨7,196,3,2542086,2750643,34727538080,34540709086,0⟩,⟨2,205,3,2750644,3018054,47211465154,46994445501,0⟩,⟨2,209,3,3018055,3266311,30255460915,30038441262,0⟩,⟨2,160,0,3266312,3970000,0,0,0⟩]
private def mask_Lo_6_2_11 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_6_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (216315, 25879634, 9627178, 3655311352)
  | 5 => (148862, 16870014, 5499466, 2287456024)
  | 7 => (185925, 21415970, 7775865, 2919005480)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_11 : checkProfileFor 2550 false 11 6 2 ivs_Lo_6_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_11) (mask := mask_Lo_6_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Lo_6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_11_5.symm | inr hi => subst hi; exact hst_Lo_6_2_11_7.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_12_2 : statsWU 205 69 32 = (215061, 25621310, 9569835, 3602096608) := by decide +kernel
private theorem hst_Lo_6_2_12_5 : statsWU 198 57 27 = (147994, 16697282, 5466664, 2253082356) := by decide +kernel
private theorem hst_Lo_6_2_12_7 : statsWU 198 65 29 = (184815, 21195080, 7728190, 2875048370) := by decide +kernel
private theorem hst_Lo_6_2_12_9 : statsWU 183 52 23 = (113760, 11843700, 3814160, 1476681660) := by decide +kernel
private def ivs_Lo_6_2_12 : List AQInterval := [⟨7,192,4,1565196,1710830,27615356414,27357111884,0⟩,⟨7,192,4,1710831,1784999,971376489,723746151,0⟩,⟨7,194,4,1785000,1852526,3707366402,3455459977,0⟩,⟨2,201,4,1852527,1979285,4763284050,4478579073,0⟩,⟨2,204,4,1979286,2093510,0,0,0⟩,⟨2,206,4,2093511,2159014,0,0,0⟩,⟨9,179,3,2159015,2290118,0,0,0⟩,⟨5,192,3,2290119,2444808,27595611095,27438476907,0⟩,⟨5,195,3,2444809,2629304,13719611095,13563854100,0⟩,⟨7,198,3,2629305,2848991,39383530464,39193215810,0⟩,⟨2,207,3,2848992,3109046,52847456695,52626519446,0⟩,⟨2,211,3,3109047,3406147,7215465154,7002415104,0⟩,⟨2,160,0,3406148,3970000,0,0,0⟩]
private def mask_Lo_6_2_12 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_6_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (215061, 25621310, 9569835, 3602096608)
  | 5 => (147994, 16697282, 5466664, 2253082356)
  | 7 => (184815, 21195080, 7728190, 2875048370)
  | 9 => (113760, 11843700, 3814160, 1476681660)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_12 : checkProfileFor 2550 false 12 6 2 ivs_Lo_6_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_12) (mask := mask_Lo_6_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Lo_6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_12_7.symm | inr hi => subst hi; exact hst_Lo_6_2_12_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_13_2 : statsWU 204 69 32 = (213807, 25364240, 9512492, 3549397258) := by decide +kernel
private theorem hst_Lo_6_2_13_5 : statsWU 197 57 27 = (147126, 16525418, 5433862, 2219053284) := by decide +kernel
private theorem hst_Lo_6_2_13_7 : statsWU 197 65 29 = (183705, 20975300, 7680515, 2831531930) := by decide +kernel
private theorem hst_Lo_6_2_13_9 : statsWU 182 52 23 = (113040, 11711940, 3789460, 1452569580) := by decide +kernel
private def ivs_Lo_6_2_13 : List AQInterval := [⟨7,195,4,1696267,1872891,4163361395,3909421933,0⟩,⟨2,201,4,1872892,1973968,4059284050,3774648945,0⟩,⟨2,203,4,1973969,2052272,0,0,0⟩,⟨2,205,4,2052273,2121078,0,0,0⟩,⟨9,178,3,2121079,2227558,7255695104,7133931234,0⟩,⟨5,191,3,2227559,2395334,26163614209,26007858405,0⟩,⟨5,194,3,2395335,2583196,12287614209,12133235598,0⟩,⟨7,197,3,2583197,2796777,36823534264,36634982290,0⟩,⟨2,206,3,2796778,3060924,49663460915,49444515018,0⟩,⟨2,210,3,3060925,3356709,4179469411,3968410713,0⟩,⟨2,215,3,3356710,3604243,0,0,0⟩,⟨2,160,0,3604244,3970000,0,0,0⟩]
private def mask_Lo_6_2_13 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_6_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (213807, 25364240, 9512492, 3549397258)
  | 5 => (147126, 16525418, 5433862, 2219053284)
  | 7 => (183705, 20975300, 7680515, 2831531930)
  | 9 => (113040, 11711940, 3789460, 1452569580)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_13 : checkProfileFor 2550 false 13 6 2 ivs_Lo_6_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_13) (mask := mask_Lo_6_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Lo_6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_13_7.symm | inr hi => subst hi; exact hst_Lo_6_2_13_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_14_2 : statsWU 203 69 32 = (212553, 25108424, 9455149, 3497210794) := by decide +kernel
private theorem hst_Lo_6_2_14_5 : statsWU 196 57 27 = (146258, 16354422, 5401060, 2185367072) := by decide +kernel
private theorem hst_Lo_6_2_14_7 : statsWU 196 65 29 = (182595, 20756630, 7632840, 2788453940) := by decide +kernel
private theorem hst_Lo_6_2_14_9 : statsWU 181 52 23 = (112320, 11580900, 3764760, 1428720300) := by decide +kernel
private def ivs_Lo_6_2_14 : List AQInterval := [⟨2,203,4,1827338,2039806,6471272798,6181931258,0⟩,⟨2,205,4,2039807,2112354,0,0,0⟩,⟨9,178,3,2112355,2224579,7211695104,7089935601,0⟩,⟨5,191,3,2224580,2391753,26139614209,25983860787,0⟩,⟨5,194,3,2391754,2579810,12275614209,12121236789,0⟩,⟨7,197,3,2579811,2793299,36607534264,36419003728,0⟩,⟨2,206,3,2793300,3058065,49339460915,49120547175,0⟩,⟨2,210,3,3058066,3353932,4047469411,3836423814,0⟩,⟨2,215,3,3353933,3601297,0,0,0⟩,⟨2,159,0,3601298,3970000,0,0,0⟩]
private def mask_Lo_6_2_14 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_6_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (212553, 25108424, 9455149, 3497210794)
  | 5 => (146258, 16354422, 5401060, 2185367072)
  | 7 => (182595, 20756630, 7632840, 2788453940)
  | 9 => (112320, 11580900, 3764760, 1428720300)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_14 : checkProfileFor 2550 false 14 6 2 ivs_Lo_6_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_14) (mask := mask_Lo_6_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Lo_6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_14_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_14_7.symm | inr hi => subst hi; exact hst_Lo_6_2_14_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_15_2 : statsWU 202 69 32 = (211299, 24853862, 9397806, 3445534708) := by decide +kernel
private theorem hst_Lo_6_2_15_5 : statsWU 195 57 27 = (145390, 16184294, 5368258, 2152021984) := by decide +kernel
private theorem hst_Lo_6_2_15_7 : statsWU 195 65 29 = (181485, 20539070, 7585165, 2745812180) := by decide +kernel
private theorem hst_Lo_6_2_15_9 : statsWU 180 52 23 = (111600, 11450580, 3740060, 1405132380) := by decide +kernel
private def ivs_Lo_6_2_15 : List AQInterval := [⟨2,206,4,1958409,2103720,9667256128,9370979395,0⟩,⟨9,178,3,2103721,2221350,7143695104,7021942350,0⟩,⟨5,191,3,2221351,2388250,26095614209,25939865154,0⟩,⟨5,194,3,2388251,2576234,12251614209,12097239171,0⟩,⟨7,197,3,2576235,2789835,36339534264,36151030327,0⟩,⟨2,206,3,2789836,3054827,48955460915,48736585287,0⟩,⟨2,210,3,3054828,3351184,3875469411,3664440885,0⟩,⟨2,215,3,3351185,3598268,0,0,0⟩,⟨2,220,3,3598269,3805183,0,0,0⟩,⟨2,159,0,3805184,3970000,0,0,0⟩]
private def mask_Lo_6_2_15 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_6_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (211299, 24853862, 9397806, 3445534708)
  | 5 => (145390, 16184294, 5368258, 2152021984)
  | 7 => (181485, 20539070, 7585165, 2745812180)
  | 9 => (111600, 11450580, 3740060, 1405132380)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_15 : checkProfileFor 2550 false 15 6 2 ivs_Lo_6_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_15) (mask := mask_Lo_6_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Lo_6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_15_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_15_7.symm | inr hi => subst hi; exact hst_Lo_6_2_15_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_16_2 : statsWU 201 69 32 = (210045, 24600554, 9340463, 3394366492) := by decide +kernel
private theorem hst_Lo_6_2_16_5 : statsWU 194 57 27 = (144522, 16015034, 5335456, 2119016284) := by decide +kernel
private theorem hst_Lo_6_2_16_7 : statsWU 194 65 29 = (180375, 20322620, 7537490, 2703604430) := by decide +kernel
private def ivs_Lo_6_2_16 : List AQInterval := [⟨2,210,4,2089480,2153267,0,0,0⟩,⟨5,190,3,2153268,2332081,24695617331,24541246660,0⟩,⟨5,193,3,2332082,2524364,10851617331,10698620677,0⟩,⟨5,196,3,2524365,2693270,0,0,0⟩,⟨7,199,3,2693271,2938375,16351538080,16166532904,0⟩,⟨2,208,3,2938376,3205487,26167465154,25952534118,0⟩,⟨2,213,3,3205488,3480868,12011456695,11794572419,0⟩,⟨2,218,3,3480869,3726672,0,0,0⟩,⟨2,200,2,3726673,3970000,140255642019,140099603154,0⟩]
private def mask_Lo_6_2_16 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_6_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (210045, 24600554, 9340463, 3394366492)
  | 5 => (144522, 16015034, 5335456, 2119016284)
  | 7 => (180375, 20322620, 7537490, 2703604430)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_16 : checkProfileFor 2550 false 16 6 2 ivs_Lo_6_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_16) (mask := mask_Lo_6_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Lo_6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_16_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_16_5.symm | inr hi => subst hi; exact hst_Lo_6_2_16_7.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_17_2 : statsWU 200 69 32 = (208791, 24348500, 9283120, 3343703638) := by decide +kernel
private theorem hst_Lo_6_2_17_5 : statsWU 193 57 27 = (143654, 15846642, 5302654, 2086348236) := by decide +kernel
private theorem hst_Lo_6_2_17_7 : statsWU 193 65 29 = (179265, 20107280, 7489815, 2661828470) := by decide +kernel
private def ivs_Lo_6_2_17 : List AQInterval := [⟨5,191,3,2220551,2381436,25931614209,25775881431,0⟩,⟨5,194,3,2381437,2569311,12139614209,11985250287,0⟩,⟨7,197,3,2569312,2782641,35631534264,35443100596,0⟩,⟨2,205,3,2782642,2997760,45395465154,45178625739,0⟩,⟨2,209,3,2997761,3249734,28439460915,28222621500,0⟩,⟨2,213,3,3249735,3498325,0,0,0⟩,⟨2,218,3,3498326,3722224,0,0,0⟩,⟨2,222,3,3722225,3861609,0,0,0⟩,⟨2,201,2,3861610,3970000,121599644851,121446581898,0⟩]
private def mask_Lo_6_2_17 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_6_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (208791, 24348500, 9283120, 3343703638)
  | 5 => (143654, 15846642, 5302654, 2086348236)
  | 7 => (179265, 20107280, 7489815, 2661828470)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_17 : checkProfileFor 2550 false 17 6 2 ivs_Lo_6_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_17) (mask := mask_Lo_6_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Lo_6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_17_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_17_5.symm | inr hi => subst hi; exact hst_Lo_6_2_17_7.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_18_2 : statsWU 199 69 32 = (207537, 24097700, 9225777, 3293543638) := by decide +kernel
private theorem hst_Lo_6_2_18_5 : statsWU 192 57 27 = (142786, 15679118, 5269852, 2054016104) := by decide +kernel
private theorem hst_Lo_6_2_18_7 : statsWU 192 65 29 = (178155, 19893050, 7442140, 2620482080) := by decide +kernel
private def ivs_Lo_6_2_18 : List AQInterval := [⟨5,193,3,2351622,2517291,10739617331,10586631793,0⟩,⟨5,196,3,2517292,2686162,0,0,0⟩,⟨7,199,3,2686163,2874988,39243526681,39051724071,0⟩,⟨2,207,3,2874989,3148153,22747469411,22534567839,0⟩,⟨2,211,3,3148154,3390262,5719465154,5506563582,0⟩,⟨2,216,3,3390263,3632348,0,0,0⟩,⟨2,220,3,3632349,3793434,0,0,0⟩,⟨2,223,3,3793435,3884516,0,0,0⟩,⟨2,202,2,3884517,3970000,125063642019,124909110960,0⟩]
private def mask_Lo_6_2_18 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_6_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (207537, 24097700, 9225777, 3293543638)
  | 5 => (142786, 15679118, 5269852, 2054016104)
  | 7 => (178155, 19893050, 7442140, 2620482080)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_18 : checkProfileFor 2550 false 18 6 2 ivs_Lo_6_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_18) (mask := mask_Lo_6_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Lo_6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_18_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_18_5.symm | inr hi => subst hi; exact hst_Lo_6_2_18_7.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_19_2 : statsWU 198 69 32 = (206283, 23848154, 9168434, 3243883984) := by decide +kernel
private theorem hst_Lo_6_2_19_7 : statsWU 191 65 29 = (177045, 19679930, 7394465, 2579563040) := by decide +kernel
private theorem hst_Lo_6_2_19_11 : statsWU 161 52 23 = (97920, 9111300, 3270760, 1004705100) := by decide +kernel
private def ivs_Lo_6_2_19 : List AQInterval := [⟨7,195,3,2482693,2598068,53691530464,53499795741,0⟩,⟨7,197,3,2598069,2773621,34655534264,34467197464,0⟩,⟨2,205,3,2773622,2990512,44271465154,44054737296,0⟩,⟨2,209,3,2990513,3244159,27315460915,27098733057,0⟩,⟨2,213,3,3244160,3491251,0,0,0⟩,⟨2,218,3,3491252,3712416,0,0,0⟩,⟨2,222,3,3712417,3850307,0,0,0⟩,⟨11,174,2,3850308,3970000,1379818906,1307787623,0⟩]
private def mask_Lo_6_2_19 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_6_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (206283, 23848154, 9168434, 3243883984)
  | 7 => (177045, 19679930, 7394465, 2579563040)
  | 11 => (97920, 9111300, 3270760, 1004705100)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_19 : checkProfileFor 2550 false 19 6 2 ivs_Lo_6_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_19) (mask := mask_Lo_6_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Lo_6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_19_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_19_7.symm | inr hi => subst hi; exact hst_Lo_6_2_19_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_20_2 : statsWU 197 69 32 = (205029, 23599862, 9111091, 3194722168) := by decide +kernel
private theorem hst_Lo_6_2_20_7 : statsWU 190 65 29 = (175935, 19467920, 7346790, 2539069130) := by decide +kernel
private theorem hst_Lo_6_2_20_11 : statsWU 160 52 23 = (97200, 8995380, 3246060, 986041980) := by decide +kernel
private def ivs_Lo_6_2_20 : List AQInterval := [⟨7,198,3,2613764,2820742,35931530464,35741558421,0⟩,⟨2,206,3,2820743,3037998,45923460915,45704886213,0⟩,⟨2,210,3,3037999,3284574,29043456695,28824881993,0⟩,⟨2,214,3,3284575,3534136,0,0,0⟩,⟨2,219,3,3534137,3746757,0,0,0⟩,⟨2,222,3,3746758,3844025,0,0,0⟩,⟨11,174,2,3844026,3970000,1367818906,1295788814,0⟩]
private def mask_Lo_6_2_20 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_6_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (205029, 23599862, 9111091, 3194722168)
  | 7 => (175935, 19467920, 7346790, 2539069130)
  | 11 => (97200, 8995380, 3246060, 986041980)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_20 : checkProfileFor 2550 false 20 6 2 ivs_Lo_6_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_20) (mask := mask_Lo_6_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Lo_6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_20_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_20_7.symm | inr hi => subst hi; exact hst_Lo_6_2_20_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_21_2 : statsWU 196 69 32 = (203775, 23352824, 9053748, 3146055682) := by decide +kernel
private theorem hst_Lo_6_2_21_7 : statsWU 189 65 29 = (174825, 19257020, 7299115, 2498998130) := by decide +kernel
private theorem hst_Lo_6_2_21_11 : statsWU 159 52 23 = (96480, 8880180, 3221360, 967609980) := by decide +kernel
private def ivs_Lo_6_2_21 : List AQInterval := [⟨7,200,3,2744835,2970969,16295534264,16109019694,0⟩,⟨2,209,3,2970970,3237858,25859460915,25642877565,0⟩,⟨2,213,3,3237859,3483446,0,0,0⟩,⟨2,218,3,3483447,3701102,0,0,0⟩,⟨2,221,3,3701103,3808831,0,0,0⟩,⟨11,174,2,3808832,3970000,1343818906,1271791196,0⟩]
private def mask_Lo_6_2_21 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_6_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (203775, 23352824, 9053748, 3146055682)
  | 7 => (174825, 19257020, 7299115, 2498998130)
  | 11 => (96480, 8880180, 3221360, 967609980)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_21 : checkProfileFor 2550 false 21 6 2 ivs_Lo_6_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_21) (mask := mask_Lo_6_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Lo_6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_21_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_2_21_7.symm | inr hi => subst hi; exact hst_Lo_6_2_21_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_22_2 : statsWU 195 69 32 = (202521, 23107040, 8996405, 3097882018) := by decide +kernel
private theorem hst_Lo_6_2_22_11 : statsWU 158 52 23 = (95760, 8765700, 3196660, 949407660) := by decide +kernel
private def ivs_Lo_6_2_22 : List AQInterval := [⟨2,207,3,2875906,3134204,20487469411,20274792144,0⟩,⟨2,211,3,3134205,3379126,3459465154,3246787887,0⟩,⟨2,216,3,3379127,3612939,0,0,0⟩,⟨2,220,3,3612940,3768842,0,0,0⟩,⟨11,173,2,3768843,3970000,0,0,0⟩]
private def mask_Lo_6_2_22 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_6_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (202521, 23107040, 8996405, 3097882018)
  | 11 => (95760, 8765700, 3196660, 949407660)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_22 : checkProfileFor 2550 false 22 6 2 ivs_Lo_6_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_22) (mask := mask_Lo_6_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Lo_6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_22_2.symm | inr hi => subst hi; exact hst_Lo_6_2_22_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_23_2 : statsWU 194 69 32 = (201267, 22862510, 8939062, 3050198668) := by decide +kernel
private theorem hst_Lo_6_2_23_11 : statsWU 157 52 23 = (95040, 8651940, 3171960, 931433580) := by decide +kernel
private def ivs_Lo_6_2_23 : List AQInterval := [⟨2,210,3,3006977,3275931,26147456695,25929169421,0⟩,⟨2,214,3,3275932,3520321,0,0,0⟩,⟨2,218,3,3520322,3687120,0,0,0⟩,⟨2,221,3,3687121,3792742,0,0,0⟩,⟨11,174,2,3792743,3970000,1243818906,1171801121,0⟩]
private def mask_Lo_6_2_23 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_6_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (201267, 22862510, 8939062, 3050198668)
  | 11 => (95040, 8651940, 3171960, 931433580)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_23 : checkProfileFor 2550 false 23 6 2 ivs_Lo_6_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_23) (mask := mask_Lo_6_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Lo_6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_23_2.symm | inr hi => subst hi; exact hst_Lo_6_2_23_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_24_2 : statsWU 193 69 32 = (200013, 22619234, 8881719, 3003003124) := by decide +kernel
private theorem hst_Lo_6_2_24_11 : statsWU 156 52 23 = (94320, 8538900, 3147260, 913686300) := by decide +kernel
private def ivs_Lo_6_2_24 : List AQInterval := [⟨2,211,3,3138048,3371880,1823465154,1610950260,0⟩,⟨2,216,3,3371881,3600554,0,0,0⟩,⟨2,220,3,3600555,3749237,0,0,0⟩,⟨11,173,2,3749238,3970000,11271817178,11198118098,0⟩]
private def mask_Lo_6_2_24 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_6_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (200013, 22619234, 8881719, 3003003124)
  | 11 => (94320, 8538900, 3147260, 913686300)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_24 : checkProfileFor 2550 false 24 6 2 ivs_Lo_6_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_24) (mask := mask_Lo_6_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Lo_6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_24_2.symm | inr hi => subst hi; exact hst_Lo_6_2_24_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_25_2 : statsWU 192 69 32 = (198759, 22377212, 8824376, 2956292878) := by decide +kernel
private theorem hst_Lo_6_2_25_11 : statsWU 155 52 23 = (93600, 8426580, 3122560, 896164380) := by decide +kernel
private def ivs_Lo_6_2_25 : List AQInterval := [⟨2,214,3,3269119,3508699,0,0,0⟩,⟨2,218,3,3508700,3669217,0,0,0⟩,⟨2,221,3,3669218,3765232,0,0,0⟩,⟨11,173,2,3765233,3970000,0,0,0⟩]
private def mask_Lo_6_2_25 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_6_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198759, 22377212, 8824376, 2956292878)
  | 11 => (93600, 8426580, 3122560, 896164380)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_25 : checkProfileFor 2550 false 25 6 2 ivs_Lo_6_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_25) (mask := mask_Lo_6_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Lo_6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_25_2.symm | inr hi => subst hi; exact hst_Lo_6_2_25_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_26_2 : statsWU 191 69 32 = (197505, 22136444, 8767033, 2910065422) := by decide +kernel
private theorem hst_Lo_6_2_26_11 : statsWU 154 52 23 = (92880, 8314980, 3097860, 878866380) := by decide +kernel
private def ivs_Lo_6_2_26 : List AQInterval := [⟨2,218,3,3400190,3659100,0,0,0⟩,⟨2,221,3,3659101,3747177,0,0,0⟩,⟨11,173,2,3747178,3970000,10871817178,10798157798,0⟩]
private def mask_Lo_6_2_26 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_6_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (197505, 22136444, 8767033, 2910065422)
  | 11 => (92880, 8314980, 3097860, 878866380)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_26 : checkProfileFor 2550 false 26 6 2 ivs_Lo_6_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_26) (mask := mask_Lo_6_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Lo_6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_26_2.symm | inr hi => subst hi; exact hst_Lo_6_2_26_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_27_2 : statsWU 190 69 32 = (196251, 21896930, 8709690, 2864318248) := by decide +kernel
private theorem hst_Lo_6_2_27_11 : statsWU 153 52 23 = (92160, 8204100, 3073160, 861790860) := by decide +kernel
private def ivs_Lo_6_2_27 : List AQInterval := [⟨2,221,3,3531261,3726210,0,0,0⟩,⟨11,173,2,3726211,3970000,10607817178,10534184000,0⟩]
private def mask_Lo_6_2_27 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_6_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (196251, 21896930, 8709690, 2864318248)
  | 11 => (92160, 8204100, 3073160, 861790860)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_27 : checkProfileFor 2550 false 27 6 2 ivs_Lo_6_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_27) (mask := mask_Lo_6_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Lo_6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_2_27_2.symm | inr hi => subst hi; exact hst_Lo_6_2_27_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_28_11 : statsWU 152 52 23 = (91440, 8093940, 3048460, 844936380) := by decide +kernel
private def ivs_Lo_6_2_28 : List AQInterval := [⟨11,172,2,3662332,3917936,8879818906,8807043248,0⟩,⟨11,175,2,3917937,3970000,1967817178,1895041520,0⟩]
private def mask_Lo_6_2_28 (i : Nat) : Bool := (i == 11)
private def pSt_Lo_6_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (91440, 8093940, 3048460, 844936380)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_28 : checkProfileFor 2550 false 28 6 2 ivs_Lo_6_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_28) (mask := mask_Lo_6_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Lo_6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_6_2_28_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_2_29_11 : statsWU 151 52 23 = (90720, 7984500, 3023760, 828301500) := by decide +kernel
private def ivs_Lo_6_2_29 : List AQInterval := [⟨11,174,2,3793403,3970000,239818906,167900768,0⟩]
private def mask_Lo_6_2_29 (i : Nat) : Bool := (i == 11)
private def pSt_Lo_6_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (90720, 7984500, 3023760, 828301500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_2_29 : checkProfileFor 2550 false 29 6 2 ivs_Lo_6_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_2) (ySt := yStLit) (pSt := pSt_Lo_6_2_29) (mask := mask_Lo_6_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Lo_6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_6_2_29_11.symm)
    (by decide +kernel)

theorem groupLo_6_2_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 29) :
    ∃ ivs : List AQInterval, checkProfileFor 2550 false d 6 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_Lo_6_2_4, hpr_Lo_6_2_4⟩
  | 5 => exact ⟨ivs_Lo_6_2_5, hpr_Lo_6_2_5⟩
  | 6 => exact ⟨ivs_Lo_6_2_6, hpr_Lo_6_2_6⟩
  | 7 => exact ⟨ivs_Lo_6_2_7, hpr_Lo_6_2_7⟩
  | 8 => exact ⟨ivs_Lo_6_2_8, hpr_Lo_6_2_8⟩
  | 9 => exact ⟨ivs_Lo_6_2_9, hpr_Lo_6_2_9⟩
  | 10 => exact ⟨ivs_Lo_6_2_10, hpr_Lo_6_2_10⟩
  | 11 => exact ⟨ivs_Lo_6_2_11, hpr_Lo_6_2_11⟩
  | 12 => exact ⟨ivs_Lo_6_2_12, hpr_Lo_6_2_12⟩
  | 13 => exact ⟨ivs_Lo_6_2_13, hpr_Lo_6_2_13⟩
  | 14 => exact ⟨ivs_Lo_6_2_14, hpr_Lo_6_2_14⟩
  | 15 => exact ⟨ivs_Lo_6_2_15, hpr_Lo_6_2_15⟩
  | 16 => exact ⟨ivs_Lo_6_2_16, hpr_Lo_6_2_16⟩
  | 17 => exact ⟨ivs_Lo_6_2_17, hpr_Lo_6_2_17⟩
  | 18 => exact ⟨ivs_Lo_6_2_18, hpr_Lo_6_2_18⟩
  | 19 => exact ⟨ivs_Lo_6_2_19, hpr_Lo_6_2_19⟩
  | 20 => exact ⟨ivs_Lo_6_2_20, hpr_Lo_6_2_20⟩
  | 21 => exact ⟨ivs_Lo_6_2_21, hpr_Lo_6_2_21⟩
  | 22 => exact ⟨ivs_Lo_6_2_22, hpr_Lo_6_2_22⟩
  | 23 => exact ⟨ivs_Lo_6_2_23, hpr_Lo_6_2_23⟩
  | 24 => exact ⟨ivs_Lo_6_2_24, hpr_Lo_6_2_24⟩
  | 25 => exact ⟨ivs_Lo_6_2_25, hpr_Lo_6_2_25⟩
  | 26 => exact ⟨ivs_Lo_6_2_26, hpr_Lo_6_2_26⟩
  | 27 => exact ⟨ivs_Lo_6_2_27, hpr_Lo_6_2_27⟩
  | 28 => exact ⟨ivs_Lo_6_2_28, hpr_Lo_6_2_28⟩
  | 29 => exact ⟨ivs_Lo_6_2_29, hpr_Lo_6_2_29⟩
  | _ + 30 => omega

private def pTbl_Hi_11_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB193, yT193)
  | 3 => (yB232, yT232)
  | 4 => (yB264, yT264)
  | 6 => (yB155, yT155)
  | 8 => (yB287, yT287)
  | 10 => (yB212, yT212)
  | 14 => (yB287, yT287)
  | 15 => (yB192, yT192)
  | 16 => (yB205, yT205)
  | 17 => (yB186, yT186)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_11_4_7_0 : statsWU 223 64 29 = (207360, 26339670, 8581740, 4001668650) := by decide +kernel
private theorem hst_Hi_11_4_7_3 : statsWU 209 58 29 = (162900, 19317675, 6137705, 2747700675) := by decide +kernel
private theorem hst_Hi_11_4_7_4 : statsWU 203 52 25 = (129584, 14793142, 4379882, 2038757266) := by decide +kernel
private def ivs_Hi_11_4_7 : List AQInterval := [⟨0,190,3,891086,1167271,0,0,0⟩,⟨4,167,2,1167272,1623134,12320741766,12214961910,0⟩,⟨4,172,2,1623135,2085971,2335243845,2232932181,0⟩,⟨4,178,2,2085972,2448290,0,0,0⟩,⟨3,186,2,2448291,2869609,2504685770,2379273470,0⟩,⟨0,201,2,2869610,3395226,9136117291,8981763691,0⟩,⟨0,169,0,3395227,4770000,0,0,0⟩]
private def mask_Hi_11_4_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207360, 26339670, 8581740, 4001668650)
  | 3 => (162900, 19317675, 6137705, 2747700675)
  | 4 => (129584, 14793142, 4379882, 2038757266)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_7 : checkProfileFor 0 true 7 11 4 ivs_Hi_11_4_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_7) (mask := mask_Hi_11_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_232.symm | inr hi => subst hi; exact hyWU_264.symm)
    (by intro i hi; unfold mask_Hi_11_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_4_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_4_7_3.symm | inr hi => subst hi; exact hst_Hi_11_4_7_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_8_0 : statsWU 222 64 29 = (206280, 26098830, 8536015, 3947961330) := by decide +kernel
private theorem hst_Hi_11_4_8_3 : statsWU 208 58 29 = (162000, 19129575, 6103050, 2708387775) := by decide +kernel
private theorem hst_Hi_11_4_8_4 : statsWU 202 52 25 = (128856, 14645358, 4354779, 2008757114) := by decide +kernel
private theorem hst_Hi_11_4_8_8 : statsWU 187 47 21 = (97713, 10254321, 2970968, 1301379849) := by decide +kernel
private def ivs_Hi_11_4_8 : List AQInterval := [⟨8,157,2,1022157,1568473,2654792386,2571666938,0⟩,⟨4,172,2,1568474,2032310,5935239693,5830326885,0⟩,⟨4,177,2,2032311,2395374,0,0,0⟩,⟨3,185,2,2395375,2804025,2144688230,2020347830,0⟩,⟨0,200,2,2804026,3260043,14582614442,14425688282,0⟩,⟨0,205,2,3260044,3741299,0,0,0⟩,⟨0,170,0,3741300,4770000,0,0,0⟩]
private def mask_Hi_11_4_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_11_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (206280, 26098830, 8536015, 3947961330)
  | 3 => (162000, 19129575, 6103050, 2708387775)
  | 4 => (128856, 14645358, 4354779, 2008757114)
  | 8 => (97713, 10254321, 2970968, 1301379849)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_8 : checkProfileFor 0 true 8 11 4 ivs_Hi_11_4_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_8) (mask := mask_Hi_11_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_232.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_264.symm | inr hi => subst hi; exact hyWU_287.symm)
    (by intro i hi; unfold mask_Hi_11_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_4_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_4_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_4_8_4.symm | inr hi => subst hi; exact hst_Hi_11_4_8_8.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_9_0 : statsWU 221 64 29 = (205200, 25859070, 8490290, 3894734610) := by decide +kernel
private theorem hst_Hi_11_4_9_3 : statsWU 207 58 29 = (161100, 18942375, 6068395, 2669450175) := by decide +kernel
private theorem hst_Hi_11_4_9_4 : statsWU 201 52 25 = (128128, 14498302, 4329676, 1979051802) := by decide +kernel
private def ivs_Hi_11_4_9 : List AQInterval := [⟨4,170,2,1153228,1789211,12842735566,12734356154,0⟩,⟨4,174,2,1789212,2192657,2659239693,2555193933,0⟩,⟨3,183,2,2192658,2620502,6194688230,6069275930,0⟩,⟨3,188,2,2620503,2999995,0,0,0⟩,⟨0,202,2,2999996,3441636,9722614442,9566974562,0⟩,⟨0,207,2,3441637,3857047,0,0,0⟩,⟨0,170,0,3857048,4770000,0,0,0⟩]
private def mask_Hi_11_4_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205200, 25859070, 8490290, 3894734610)
  | 3 => (161100, 18942375, 6068395, 2669450175)
  | 4 => (128128, 14498302, 4329676, 1979051802)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_9 : checkProfileFor 0 true 9 11 4 ivs_Hi_11_4_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_9) (mask := mask_Hi_11_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_232.symm | inr hi => subst hi; exact hyWU_264.symm)
    (by intro i hi; unfold mask_Hi_11_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_4_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_4_9_3.symm | inr hi => subst hi; exact hst_Hi_11_4_9_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_10_0 : statsWU 220 64 29 = (204120, 25620390, 8444565, 3841986330) := by decide +kernel
private theorem hst_Hi_11_4_10_3 : statsWU 206 58 29 = (160200, 18756075, 6033740, 2630886075) := by decide +kernel
private theorem hst_Hi_11_4_10_4 : statsWU 200 52 25 = (127400, 14351974, 4304573, 1949639874) := by decide +kernel
private def ivs_Hi_11_4_10 : List AQInterval := [⟨4,171,2,1284299,1906386,9385237626,9278591119,0⟩,⟨4,176,2,1906387,2333502,0,0,0⟩,⟨3,185,2,2333503,2790062,2144688230,2020347830,0⟩,⟨0,200,2,2790063,3244141,14582614442,14425688282,0⟩,⟨0,205,2,3244142,3726413,0,0,0⟩,⟨0,189,1,3726414,4770000,89357807932,89257906852,0⟩]
private def mask_Hi_11_4_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204120, 25620390, 8444565, 3841986330)
  | 3 => (160200, 18756075, 6033740, 2630886075)
  | 4 => (127400, 14351974, 4304573, 1949639874)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_10 : checkProfileFor 0 true 10 11 4 ivs_Hi_11_4_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_10) (mask := mask_Hi_11_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_232.symm | inr hi => subst hi; exact hyWU_264.symm)
    (by intro i hi; unfold mask_Hi_11_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_4_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_4_10_3.symm | inr hi => subst hi; exact hst_Hi_11_4_10_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_11_0 : statsWU 219 64 29 = (203040, 25382790, 8398840, 3789714330) := by decide +kernel
private theorem hst_Hi_11_4_11_3 : statsWU 205 58 29 = (159300, 18570675, 5999085, 2592693675) := by decide +kernel
private theorem hst_Hi_11_4_11_4 : statsWU 199 52 25 = (126672, 14206374, 4279470, 1920519874) := by decide +kernel
private def ivs_Hi_11_4_11 : List AQInterval := [⟨4,173,2,1415370,2000213,9740733514,9632360454,0⟩,⟨4,177,2,2000214,2379455,0,0,0⟩,⟨3,185,2,2379456,2783229,2144688230,2020347830,0⟩,⟨0,200,2,2783230,3236339,14582614442,14425688282,0⟩,⟨0,205,2,3236340,3719102,0,0,0⟩,⟨0,210,2,3719103,3998347,0,0,0⟩,⟨0,169,0,3998348,4770000,0,0,0⟩]
private def mask_Hi_11_4_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203040, 25382790, 8398840, 3789714330)
  | 3 => (159300, 18570675, 5999085, 2592693675)
  | 4 => (126672, 14206374, 4279470, 1920519874)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_11 : checkProfileFor 0 true 11 11 4 ivs_Hi_11_4_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_11) (mask := mask_Hi_11_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_232.symm | inr hi => subst hi; exact hyWU_264.symm)
    (by intro i hi; unfold mask_Hi_11_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_4_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_4_11_3.symm | inr hi => subst hi; exact hst_Hi_11_4_11_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_12_0 : statsWU 218 64 29 = (201960, 25146270, 8353115, 3737916450) := by decide +kernel
private theorem hst_Hi_11_4_12_3 : statsWU 204 58 29 = (158400, 18386175, 5964430, 2554871175) := by decide +kernel
private theorem hst_Hi_11_4_12_4 : statsWU 198 52 25 = (125944, 14061502, 4254367, 1891690346) := by decide +kernel
private def ivs_Hi_11_4_12 : List AQInterval := [⟨4,174,2,1546441,2115033,6281735566,6175092632,0⟩,⟨4,178,2,2115034,2421044,0,0,0⟩,⟨3,186,2,2421045,2835301,2504685770,2379273470,0⟩,⟨0,200,2,2835302,3227828,14582614442,14425688282,0⟩,⟨0,205,2,3227829,3711879,0,0,0⟩,⟨0,210,2,3711880,3990389,0,0,0⟩,⟨0,190,1,3990390,4770000,81778309359,81680980839,0⟩]
private def mask_Hi_11_4_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201960, 25146270, 8353115, 3737916450)
  | 3 => (158400, 18386175, 5964430, 2554871175)
  | 4 => (125944, 14061502, 4254367, 1891690346)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_12 : checkProfileFor 0 true 12 11 4 ivs_Hi_11_4_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_12) (mask := mask_Hi_11_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_232.symm | inr hi => subst hi; exact hyWU_264.symm)
    (by intro i hi; unfold mask_Hi_11_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_4_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_4_12_3.symm | inr hi => subst hi; exact hst_Hi_11_4_12_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_13_0 : statsWU 217 64 29 = (200880, 24910830, 8307390, 3686590530) := by decide +kernel
private theorem hst_Hi_11_4_13_3 : statsWU 203 58 29 = (157500, 18202575, 5929775, 2517416775) := by decide +kernel
private theorem hst_Hi_11_4_13_4 : statsWU 197 52 25 = (125216, 13917358, 4229264, 1863149834) := by decide +kernel
private def ivs_Hi_11_4_13 : List AQInterval := [⟨4,175,2,1677512,2223431,2828737626,2723826406,0⟩,⟨3,183,2,2223432,2592659,6193188230,6067776327,0⟩,⟨3,188,2,2592660,2972000,0,0,0⟩,⟨0,202,2,2972001,3410281,9722614442,9566974562,0⟩,⟨0,207,2,3410282,3827716,0,0,0⟩,⟨0,212,2,3827717,4068642,0,0,0⟩,⟨3,181,1,4068643,4770000,55498343499,55421523999,0⟩]
private def mask_Hi_11_4_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200880, 24910830, 8307390, 3686590530)
  | 3 => (157500, 18202575, 5929775, 2517416775)
  | 4 => (125216, 13917358, 4229264, 1863149834)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_13 : checkProfileFor 0 true 13 11 4 ivs_Hi_11_4_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_13) (mask := mask_Hi_11_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_232.symm | inr hi => subst hi; exact hyWU_264.symm)
    (by intro i hi; unfold mask_Hi_11_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_4_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_4_13_3.symm | inr hi => subst hi; exact hst_Hi_11_4_13_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_14_0 : statsWU 216 64 29 = (199800, 24676470, 8261665, 3635734410) := by decide +kernel
private theorem hst_Hi_11_4_14_3 : statsWU 202 58 29 = (156600, 18019875, 5895120, 2480328675) := by decide +kernel
private theorem hst_Hi_11_4_14_4 : statsWU 196 52 25 = (124488, 13773942, 4204161, 1834896882) := by decide +kernel
private theorem hst_Hi_11_4_14_14 : statsWU 166 47 21 = (85239, 8046423, 2584043, 910124523) := by decide +kernel
private def ivs_Hi_11_4_14 : List AQInterval := [⟨4,177,2,1808583,2364038,0,0,0⟩,⟨3,185,2,2364039,2763059,2143188230,2018848227,0⟩,⟨0,199,2,2763060,3145222,13994617291,13838977808,0⟩,⟨0,204,2,3145223,3585786,4862614442,4708260842,0⟩,⟨0,209,2,3585787,3926273,0,0,0⟩,⟨0,213,2,3926274,4096533,0,0,0⟩,⟨0,215,2,4096534,4148419,0,0,0⟩,⟨14,155,1,4148420,4770000,14999909020,14959819960,0⟩]
private def mask_Hi_11_4_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Hi_11_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199800, 24676470, 8261665, 3635734410)
  | 3 => (156600, 18019875, 5895120, 2480328675)
  | 4 => (124488, 13773942, 4204161, 1834896882)
  | 14 => (85239, 8046423, 2584043, 910124523)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_14 : checkProfileFor 0 true 14 11 4 ivs_Hi_11_4_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_14) (mask := mask_Hi_11_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_232.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_264.symm | inr hi => subst hi; exact hyWU_287.symm)
    (by intro i hi; unfold mask_Hi_11_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_4_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_4_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_4_14_4.symm | inr hi => subst hi; exact hst_Hi_11_4_14_14.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_15_0 : statsWU 215 64 29 = (198720, 24443190, 8215940, 3585345930) := by decide +kernel
private theorem hst_Hi_11_4_15_3 : statsWU 201 58 29 = (155700, 17838075, 5860465, 2443605075) := by decide +kernel
private theorem hst_Hi_11_4_15_4 : statsWU 195 52 25 = (123760, 13631254, 4179058, 1806930034) := by decide +kernel
private theorem hst_Hi_11_4_15_14 : statsWU 165 47 21 = (84645, 7947819, 2565618, 893756259) := by decide +kernel
private def ivs_Hi_11_4_15 : List AQInterval := [⟨4,179,2,1939654,2446127,0,0,0⟩,⟨3,186,2,2446128,2814944,2489685770,2364277440,0⟩,⟨0,200,2,2814945,3202825,14567614442,14410692252,0⟩,⟨0,204,2,3202826,3578206,4861114442,4706761239,0⟩,⟨0,209,2,3578207,3918609,0,0,0⟩,⟨0,213,2,3918610,4086695,0,0,0⟩,⟨0,215,2,4086696,4136768,0,0,0⟩,⟨14,155,1,4136769,4770000,14999909020,14959819960,0⟩]
private def mask_Hi_11_4_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Hi_11_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198720, 24443190, 8215940, 3585345930)
  | 3 => (155700, 17838075, 5860465, 2443605075)
  | 4 => (123760, 13631254, 4179058, 1806930034)
  | 14 => (84645, 7947819, 2565618, 893756259)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_15 : checkProfileFor 0 true 15 11 4 ivs_Hi_11_4_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_15) (mask := mask_Hi_11_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_232.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_264.symm | inr hi => subst hi; exact hyWU_287.symm)
    (by intro i hi; unfold mask_Hi_11_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_4_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_4_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_4_15_4.symm | inr hi => subst hi; exact hst_Hi_11_4_15_14.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_16_6 : statsWU 239 71 34 = (271985, 37182145, 12523490, 6061039425) := by decide +kernel
private theorem hst_Hi_11_4_16_10 : statsWU 230 61 30 = (198896, 25824240, 7891360, 4035654400) := by decide +kernel
private theorem hst_Hi_11_4_16_16 : statsWU 230 62 30 = (204600, 26613004, 8245008, 4161047044) := by decide +kernel
private def ivs_Hi_11_4_16 : List AQInterval := [⟨10,205,2,2070725,2638586,27407600148,27241604920,0⟩,⟨10,209,2,2638587,3083090,13211605560,13051516104,0⟩,⟨16,214,2,3083091,3547584,2525599645,2365990162,0⟩,⟨6,226,2,3547585,4038618,22304486195,22094602220,0⟩,⟨6,231,2,4038619,4538264,3516989630,3313441775,0⟩,⟨6,237,2,4538265,4770000,0,0,0⟩]
private def mask_Hi_11_4_16 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Hi_11_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (271985, 37182145, 12523490, 6061039425)
  | 10 => (198896, 25824240, 7891360, 4035654400)
  | 16 => (204600, 26613004, 8245008, 4161047044)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_16 : checkProfileFor 0 true 16 11 4 ivs_Hi_11_4_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_16) (mask := mask_Hi_11_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_205.symm)
    (by intro i hi; unfold mask_Hi_11_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_4_16_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_4_16_10.symm | inr hi => subst hi; exact hst_Hi_11_4_16_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_17_6 : statsWU 238 71 34 = (270655, 36864275, 12460805, 5985068495) := by decide +kernel
private theorem hst_Hi_11_4_17_10 : statsWU 229 61 30 = (197904, 25596080, 7851184, 3983177600) := by decide +kernel
private theorem hst_Hi_11_4_17_15 : statsWU 229 64 30 = (214830, 27936580, 8917460, 4354220010) := by decide +kernel
private def ivs_Hi_11_4_17 : List AQInterval := [⟨10,206,2,2201796,2767059,22538602851,22374969376,0⟩,⟨10,211,2,2767060,3253378,8747605560,8588697576,0⟩,⟨15,216,2,3253379,3723581,3761582613,3594884298,0⟩,⟨6,228,2,3723582,4223623,16319486195,16111186250,0⟩,⟨6,234,2,4223624,4746525,0,0,0⟩,⟨6,240,2,4746526,4770000,0,0,0⟩]
private def mask_Hi_11_4_17 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_11_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (270655, 36864275, 12460805, 5985068495)
  | 10 => (197904, 25596080, 7851184, 3983177600)
  | 15 => (214830, 27936580, 8917460, 4354220010)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_17 : checkProfileFor 0 true 17 11 4 ivs_Hi_11_4_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_17) (mask := mask_Hi_11_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_192.symm)
    (by intro i hi; unfold mask_Hi_11_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_4_17_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_4_17_10.symm | inr hi => subst hi; exact hst_Hi_11_4_17_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_18_6 : statsWU 237 71 34 = (269325, 36547735, 12398120, 5909731975) := by decide +kernel
private theorem hst_Hi_11_4_18_10 : statsWU 228 61 30 = (196912, 25368912, 7811008, 3931156128) := by decide +kernel
private theorem hst_Hi_11_4_18_15 : statsWU 228 64 30 = (213745, 27688115, 8871425, 4297321525) := by decide +kernel
private def ivs_Hi_11_4_18 : List AQInterval := [⟨10,208,2,2332867,2948867,18074602851,17912150848,0⟩,⟨10,213,2,2948868,3417952,4283605560,4125879048,0⟩,⟨15,218,2,3417953,3876103,0,0,0⟩,⟨6,230,2,3876104,4401422,10334486195,10127770280,0⟩,⟨6,236,2,4401423,4770000,0,0,0⟩]
private def mask_Hi_11_4_18 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_11_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (269325, 36547735, 12398120, 5909731975)
  | 10 => (196912, 25368912, 7811008, 3931156128)
  | 15 => (213745, 27688115, 8871425, 4297321525)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_18 : checkProfileFor 0 true 18 11 4 ivs_Hi_11_4_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_18) (mask := mask_Hi_11_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_192.symm)
    (by intro i hi; unfold mask_Hi_11_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_4_18_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_4_18_10.symm | inr hi => subst hi; exact hst_Hi_11_4_18_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_19_6 : statsWU 236 71 34 = (267995, 36232525, 12335435, 5835027205) := by decide +kernel
private theorem hst_Hi_11_4_19_10 : statsWU 227 61 30 = (195920, 25142736, 7770832, 3879588000) := by decide +kernel
private theorem hst_Hi_11_4_19_15 : statsWU 227 64 30 = (212660, 27440735, 8825390, 4240918885) := by decide +kernel
private def ivs_Hi_11_4_19 : List AQInterval := [⟨10,209,2,2463938,2999160,18470600148,18306970246,0⟩,⟨10,213,2,2999161,3412005,4283605560,4125879048,0⟩,⟨15,218,2,3412006,3869435,0,0,0⟩,⟨6,230,2,3869436,4394208,10332986195,10126270677,0⟩,⟨6,236,2,4394209,4770000,0,0,0⟩]
private def mask_Hi_11_4_19 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_11_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (267995, 36232525, 12335435, 5835027205)
  | 10 => (195920, 25142736, 7770832, 3879588000)
  | 15 => (212660, 27440735, 8825390, 4240918885)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_19 : checkProfileFor 0 true 19 11 4 ivs_Hi_11_4_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_19) (mask := mask_Hi_11_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_192.symm)
    (by intro i hi; unfold mask_Hi_11_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_4_19_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_4_19_10.symm | inr hi => subst hi; exact hst_Hi_11_4_19_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_20_6 : statsWU 235 71 34 = (266665, 35918645, 12272750, 5760951525) := by decide +kernel
private theorem hst_Hi_11_4_20_10 : statsWU 226 61 30 = (194928, 24917552, 7730656, 3828471232) := by decide +kernel
private theorem hst_Hi_11_4_20_16 : statsWU 226 62 30 = (200508, 25677982, 8076616, 3947389402) := by decide +kernel
private def ivs_Hi_11_4_20 : List AQInterval := [⟨10,211,2,2595009,3172308,14006600148,13844151718,0⟩,⟨16,215,2,3172309,3580790,2960596866,2799768990,0⟩,⟨6,226,2,3580791,4007762,22274486195,22064610160,0⟩,⟨6,231,2,4007763,4509137,3516989630,3313441775,0⟩,⟨6,237,2,4509138,4770000,0,0,0⟩]
private def mask_Hi_11_4_20 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Hi_11_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (266665, 35918645, 12272750, 5760951525)
  | 10 => (194928, 24917552, 7730656, 3828471232)
  | 16 => (200508, 25677982, 8076616, 3947389402)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_20 : checkProfileFor 0 true 20 11 4 ivs_Hi_11_4_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_20) (mask := mask_Hi_11_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_205.symm)
    (by intro i hi; unfold mask_Hi_11_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_4_20_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_4_20_10.symm | inr hi => subst hi; exact hst_Hi_11_4_20_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_21_6 : statsWU 234 71 34 = (265335, 35606095, 12210065, 5687502275) := by decide +kernel
private theorem hst_Hi_11_4_21_10 : statsWU 225 61 30 = (193936, 24693360, 7690480, 3777803840) := by decide +kernel
private theorem hst_Hi_11_4_21_15 : statsWU 225 64 30 = (210490, 26949230, 8733320, 4129592460) := by decide +kernel
private def ivs_Hi_11_4_21 : List AQInterval := [⟨10,212,2,2726080,3287051,9142102851,8982014983,0⟩,⟨15,217,2,3287052,3757056,4282079706,4114089553,0⟩,⟨6,228,2,3757057,4193395,16289486195,16081194190,0⟩,⟨6,233,2,4193396,4655684,0,0,0⟩,⟨6,239,2,4655685,4770000,0,0,0⟩]
private def mask_Hi_11_4_21 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_11_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (265335, 35606095, 12210065, 5687502275)
  | 10 => (193936, 24693360, 7690480, 3777803840)
  | 15 => (210490, 26949230, 8733320, 4129592460)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_21 : checkProfileFor 0 true 21 11 4 ivs_Hi_11_4_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_21) (mask := mask_Hi_11_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_192.symm)
    (by intro i hi; unfold mask_Hi_11_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_4_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_4_21_10.symm | inr hi => subst hi; exact hst_Hi_11_4_21_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_22_6 : statsWU 233 71 34 = (264005, 35294875, 12147380, 5614676795) := by decide +kernel
private theorem hst_Hi_11_4_22_10 : statsWU 224 61 30 = (192944, 24470160, 7650304, 3727583840) := by decide +kernel
private theorem hst_Hi_11_4_22_15 : statsWU 224 64 30 = (209405, 26705105, 8687285, 4074664335) := by decide +kernel
private def ivs_Hi_11_4_22 : List AQInterval := [⟨10,214,2,2857151,3380874,9923597451,9761158946,0⟩,⟨15,218,2,3380875,3805949,4801076806,4631797991,0⟩,⟨6,229,2,3805950,4312672,9486989630,9281861715,0⟩,⟨6,235,2,4312673,4770000,0,0,0⟩]
private def mask_Hi_11_4_22 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_11_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (264005, 35294875, 12147380, 5614676795)
  | 10 => (192944, 24470160, 7650304, 3727583840)
  | 15 => (209405, 26705105, 8687285, 4074664335)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_22 : checkProfileFor 0 true 22 11 4 ivs_Hi_11_4_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_22) (mask := mask_Hi_11_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_192.symm)
    (by intro i hi; unfold mask_Hi_11_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_4_22_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_4_22_10.symm | inr hi => subst hi; exact hst_Hi_11_4_22_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_23_6 : statsWU 232 71 34 = (262675, 34984985, 12084695, 5542472425) := by decide +kernel
private theorem hst_Hi_11_4_23_10 : statsWU 223 61 30 = (191952, 24247952, 7610128, 3677809248) := by decide +kernel
private theorem hst_Hi_11_4_23_17 : statsWU 223 65 30 = (213714, 27197106, 8991860, 4134211584) := by decide +kernel
private def ivs_Hi_11_4_23 : List AQInterval := [⟨10,215,2,2988222,3493773,5063600148,4903518632,0⟩,⟨17,219,2,3493774,3920507,2173071241,2002278665,0⟩,⟨6,230,2,3920508,4365364,10281986195,10075284175,0⟩,⟨6,236,2,4365365,4770000,0,0,0⟩]
private def mask_Hi_11_4_23 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Hi_11_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (262675, 34984985, 12084695, 5542472425)
  | 10 => (191952, 24247952, 7610128, 3677809248)
  | 17 => (213714, 27197106, 8991860, 4134211584)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_23 : checkProfileFor 0 true 23 11 4 ivs_Hi_11_4_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_23) (mask := mask_Hi_11_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Hi_11_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_4_23_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_4_23_10.symm | inr hi => subst hi; exact hst_Hi_11_4_23_17.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_24_6 : statsWU 231 71 34 = (261345, 34676425, 12022010, 5470886505) := by decide +kernel
private theorem hst_Hi_11_4_24_16 : statsWU 222 62 30 = (196416, 24759328, 7908224, 3741146464) := by decide +kernel
private def ivs_Hi_11_4_24 : List AQInterval := [⟨16,217,2,3119293,3660607,3805091326,3641840559,0⟩,⟨6,227,2,3660608,4109066,15402989630,15196295947,0⟩,⟨6,232,2,4109067,4539458,4296986195,4091868205,0⟩,⟨6,238,2,4539459,4770000,0,0,0⟩]
private def mask_Hi_11_4_24 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Hi_11_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (261345, 34676425, 12022010, 5470886505)
  | 16 => (196416, 24759328, 7908224, 3741146464)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_24 : checkProfileFor 0 true 24 11 4 ivs_Hi_11_4_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_24) (mask := mask_Hi_11_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => subst hi; exact hyWU_205.symm)
    (by intro i hi; unfold mask_Hi_11_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_4_24_6.symm | inr hi => subst hi; exact hst_Hi_11_4_24_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_25_6 : statsWU 230 71 34 = (260015, 34369195, 11959325, 5399916375) := by decide +kernel
private theorem hst_Hi_11_4_25_16 : statsWU 221 62 30 = (195393, 24532222, 7866126, 3690728932) := by decide +kernel
private def ivs_Hi_11_4_25 : List AQInterval := [⟨16,218,2,3250364,3748793,0,0,0⟩,⟨6,228,2,3748794,4164401,16139486195,15931233890,0⟩,⟨6,233,2,4164402,4626732,0,0,0⟩,⟨6,239,2,4626733,4770000,0,0,0⟩]
private def mask_Hi_11_4_25 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Hi_11_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (260015, 34369195, 11959325, 5399916375)
  | 16 => (195393, 24532222, 7866126, 3690728932)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_25 : checkProfileFor 0 true 25 11 4 ivs_Hi_11_4_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_25) (mask := mask_Hi_11_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => subst hi; exact hyWU_205.symm)
    (by intro i hi; unfold mask_Hi_11_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_4_25_6.symm | inr hi => subst hi; exact hst_Hi_11_4_25_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_26_6 : statsWU 229 71 34 = (258685, 34063295, 11896640, 5329559375) := by decide +kernel
private theorem hst_Hi_11_4_26_15 : statsWU 220 64 30 = (205065, 25739455, 8503145, 3859801785) := by decide +kernel
private def ivs_Hi_11_4_26 : List AQInterval := [⟨15,220,2,3381435,3878167,5669571030,5497769280,0⟩,⟨6,230,2,3878168,4343996,10154486195,9947817920,0⟩,⟨6,235,2,4343997,4741481,0,0,0⟩,⟨6,240,2,4741482,4770000,0,0,0⟩]
private def mask_Hi_11_4_26 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Hi_11_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (258685, 34063295, 11896640, 5329559375)
  | 15 => (205065, 25739455, 8503145, 3859801785)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_26 : checkProfileFor 0 true 26 11 4 ivs_Hi_11_4_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_26) (mask := mask_Hi_11_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => subst hi; exact hyWU_192.symm)
    (by intro i hi; unfold mask_Hi_11_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_4_26_6.symm | inr hi => subst hi; exact hst_Hi_11_4_26_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_27_6 : statsWU 228 71 34 = (257355, 33758725, 11833955, 5259812845) := by decide +kernel
private theorem hst_Hi_11_4_27_15 : statsWU 219 64 30 = (203980, 25500755, 8457110, 3807287785) := by decide +kernel
private def ivs_Hi_11_4_27 : List AQInterval := [⟨15,221,2,3512506,3990676,298073914,128838769,0⟩,⟨6,231,2,3990677,4458939,3390989630,3187475123,0⟩,⟨6,237,2,4458940,4770000,0,0,0⟩]
private def mask_Hi_11_4_27 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Hi_11_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (257355, 33758725, 11833955, 5259812845)
  | 15 => (203980, 25500755, 8457110, 3807287785)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_27 : checkProfileFor 0 true 27 11 4 ivs_Hi_11_4_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_27) (mask := mask_Hi_11_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => subst hi; exact hyWU_192.symm)
    (by intro i hi; unfold mask_Hi_11_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_4_27_6.symm | inr hi => subst hi; exact hst_Hi_11_4_27_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_28_6 : statsWU 227 71 34 = (256025, 33455485, 11771270, 5190674125) := by decide +kernel
private def ivs_Hi_11_4_28 : List AQInterval := [⟨6,229,2,3643577,4200843,16620982770,16411243303,0⟩,⟨6,234,2,4200844,4666972,0,0,0⟩,⟨6,239,2,4666973,4770000,0,0,0⟩]
private def mask_Hi_11_4_28 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (256025, 33455485, 11771270, 5190674125)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_28 : checkProfileFor 0 true 28 11 4 ivs_Hi_11_4_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_28) (mask := mask_Hi_11_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_155.symm)
    (by intro i hi; unfold mask_Hi_11_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_4_28_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_29_6 : statsWU 226 71 34 = (254695, 33153575, 11708585, 5122140555) := by decide +kernel
private def ivs_Hi_11_4_29 : List AQInterval := [⟨6,231,2,3774648,4380006,10635982770,10427827333,0⟩,⟨6,236,2,4380007,4770000,0,0,0⟩]
private def mask_Hi_11_4_29 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (254695, 33153575, 11708585, 5122140555)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_29 : checkProfileFor 0 true 29 11 4 ivs_Hi_11_4_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_29) (mask := mask_Hi_11_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_155.symm)
    (by intro i hi; unfold mask_Hi_11_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_4_29_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_30_6 : statsWU 225 71 34 = (253365, 32852995, 11645900, 5054209475) := by decide +kernel
private def ivs_Hi_11_4_30 : List AQInterval := [⟨6,232,2,3905719,4425239,11205979356,10996317701,0⟩,⟨6,236,2,4425240,4766912,0,0,0⟩,⟨6,240,2,4766913,4770000,0,0,0⟩]
private def mask_Hi_11_4_30 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (253365, 32852995, 11645900, 5054209475)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_30 : checkProfileFor 0 true 30 11 4 ivs_Hi_11_4_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_30) (mask := mask_Hi_11_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_155.symm)
    (by intro i hi; unfold mask_Hi_11_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_4_30_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_31_6 : statsWU 224 71 34 = (252035, 32553745, 11583215, 4986878225) := by decide +kernel
private def ivs_Hi_11_4_31 : List AQInterval := [⟨6,234,2,4036790,4596211,5220979356,5012901731,0⟩,⟨6,238,2,4596212,4770000,0,0,0⟩]
private def mask_Hi_11_4_31 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (252035, 32553745, 11583215, 4986878225)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_31 : checkProfileFor 0 true 31 11 4 ivs_Hi_11_4_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_31) (mask := mask_Hi_11_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_155.symm)
    (by intro i hi; unfold mask_Hi_11_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_4_31_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_32_6 : statsWU 223 71 34 = (250705, 32255825, 11520530, 4920144145) := by decide +kernel
private def ivs_Hi_11_4_32 : List AQInterval := [⟨6,236,2,4167861,4748992,0,0,0⟩,⟨6,240,2,4748993,4770000,0,0,0⟩]
private def mask_Hi_11_4_32 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (250705, 32255825, 11520530, 4920144145)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_32 : checkProfileFor 0 true 32 11 4 ivs_Hi_11_4_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_32) (mask := mask_Hi_11_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_155.symm)
    (by intro i hi; unfold mask_Hi_11_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_4_32_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_33_6 : statsWU 222 71 34 = (249375, 31959235, 11457845, 4854004575) := by decide +kernel
private def ivs_Hi_11_4_33 : List AQInterval := [⟨6,237,2,4298932,4770000,0,0,0⟩]
private def mask_Hi_11_4_33 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (249375, 31959235, 11457845, 4854004575)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_33 : checkProfileFor 0 true 33 11 4 ivs_Hi_11_4_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_33) (mask := mask_Hi_11_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_155.symm)
    (by intro i hi; unfold mask_Hi_11_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_4_33_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_4_34_6 : statsWU 221 71 34 = (248045, 31663975, 11395160, 4788456855) := by decide +kernel
private def ivs_Hi_11_4_34 : List AQInterval := [⟨6,239,2,4430003,4770000,0,0,0⟩]
private def mask_Hi_11_4_34 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (248045, 31663975, 11395160, 4788456855)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_4_34 : checkProfileFor 0 true 34 11 4 ivs_Hi_11_4_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_4) (ySt := yStLit) (pSt := pSt_Hi_11_4_34) (mask := mask_Hi_11_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_155.symm)
    (by intro i hi; unfold mask_Hi_11_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_4_34_6.symm)
    (by decide +kernel)

theorem groupHi_11_4_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 11 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_Hi_11_4_7, hpr_Hi_11_4_7⟩
  | 8 => exact ⟨ivs_Hi_11_4_8, hpr_Hi_11_4_8⟩
  | 9 => exact ⟨ivs_Hi_11_4_9, hpr_Hi_11_4_9⟩
  | 10 => exact ⟨ivs_Hi_11_4_10, hpr_Hi_11_4_10⟩
  | 11 => exact ⟨ivs_Hi_11_4_11, hpr_Hi_11_4_11⟩
  | 12 => exact ⟨ivs_Hi_11_4_12, hpr_Hi_11_4_12⟩
  | 13 => exact ⟨ivs_Hi_11_4_13, hpr_Hi_11_4_13⟩
  | 14 => exact ⟨ivs_Hi_11_4_14, hpr_Hi_11_4_14⟩
  | 15 => exact ⟨ivs_Hi_11_4_15, hpr_Hi_11_4_15⟩
  | 16 => exact ⟨ivs_Hi_11_4_16, hpr_Hi_11_4_16⟩
  | 17 => exact ⟨ivs_Hi_11_4_17, hpr_Hi_11_4_17⟩
  | 18 => exact ⟨ivs_Hi_11_4_18, hpr_Hi_11_4_18⟩
  | 19 => exact ⟨ivs_Hi_11_4_19, hpr_Hi_11_4_19⟩
  | 20 => exact ⟨ivs_Hi_11_4_20, hpr_Hi_11_4_20⟩
  | 21 => exact ⟨ivs_Hi_11_4_21, hpr_Hi_11_4_21⟩
  | 22 => exact ⟨ivs_Hi_11_4_22, hpr_Hi_11_4_22⟩
  | 23 => exact ⟨ivs_Hi_11_4_23, hpr_Hi_11_4_23⟩
  | 24 => exact ⟨ivs_Hi_11_4_24, hpr_Hi_11_4_24⟩
  | 25 => exact ⟨ivs_Hi_11_4_25, hpr_Hi_11_4_25⟩
  | 26 => exact ⟨ivs_Hi_11_4_26, hpr_Hi_11_4_26⟩
  | 27 => exact ⟨ivs_Hi_11_4_27, hpr_Hi_11_4_27⟩
  | 28 => exact ⟨ivs_Hi_11_4_28, hpr_Hi_11_4_28⟩
  | 29 => exact ⟨ivs_Hi_11_4_29, hpr_Hi_11_4_29⟩
  | 30 => exact ⟨ivs_Hi_11_4_30, hpr_Hi_11_4_30⟩
  | 31 => exact ⟨ivs_Hi_11_4_31, hpr_Hi_11_4_31⟩
  | 32 => exact ⟨ivs_Hi_11_4_32, hpr_Hi_11_4_32⟩
  | 33 => exact ⟨ivs_Hi_11_4_33, hpr_Hi_11_4_33⟩
  | 34 => exact ⟨ivs_Hi_11_4_34, hpr_Hi_11_4_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
