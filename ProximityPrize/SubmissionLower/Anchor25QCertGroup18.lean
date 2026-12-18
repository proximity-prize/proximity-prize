import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Lo_9_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (yB180, yT180)
  | 5 => (yB252, yT252)
  | 7 => (yB208, yT208)
  | 9 => (yB278, yT278)
  | 25 => (yB218, yT218)
  | 30 => (yB219, yT219)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo_9_4_5_2 : statsWU 212 66 30 = (206460, 25180091, 8794762, 3648383335) := by decide +kernel
private theorem hst_Lo_9_4_5_5 : statsWU 205 54 25 = (139620, 16144765, 4889105, 2248800905) := by decide +kernel
private theorem hst_Lo_9_4_5_9 : statsWU 190 49 21 = (106227, 11357676, 3352734, 1465589994) := by decide +kernel
private theorem hst_Lo_9_4_5_30 : statsWU 211 60 29 = (174720, 20976880, 6803190, 3014713040) := by decide +kernel
private def ivs_Lo_9_4_5 : List AQInterval := [⟨5,169,3,640046,1072209,0,0,0⟩,⟨30,177,3,1072210,1305564,20123523149,19932215995,0⟩,⟨30,181,3,1305565,1523427,0,0,0⟩,⟨30,185,3,1523428,1658900,0,0,0⟩,⟨9,162,2,1658901,2031261,28767797609,28684593158,0⟩,⟨9,166,2,2031262,2393625,13455797609,13374112874,0⟩,⟨5,181,2,2393626,2820718,34103741766,33997838046,0⟩,⟨2,161,0,2820719,3970000,0,0,0⟩]
private def mask_Lo_9_4_5 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9) || ((i == 30))))
private def pSt_Lo_9_4_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (206460, 25180091, 8794762, 3648383335)
  | 5 => (139620, 16144765, 4889105, 2248800905)
  | 9 => (106227, 11357676, 3352734, 1465589994)
  | 30 => (174720, 20976880, 6803190, 3014713040)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_5 : checkProfileFor 2550 false 5 9 4 ivs_Lo_9_4_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_5) (mask := mask_Lo_9_4_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_278.symm | inr hi => subst hi; exact hyWU_219.symm)
    (by intro i hi; unfold mask_Lo_9_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_5_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_4_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_4_5_9.symm | inr hi => subst hi; exact hst_Lo_9_4_5_30.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_6_2 : statsWU 211 66 30 = (205313, 24936927, 8744666, 3596832567) := by decide +kernel
private theorem hst_Lo_9_4_6_9 : statsWU 189 49 21 = (105589, 11236456, 3332175, 1442558194) := by decide +kernel
private theorem hst_Lo_9_4_6_30 : statsWU 210 60 29 = (173760, 20774320, 6764965, 2971972880) := by decide +kernel
private def ivs_Lo_9_4_6 : List AQInterval := [⟨30,176,3,771117,1208304,36419515857,36223696401,0⟩,⟨30,179,3,1208305,1430781,4147526818,3959261875,0⟩,⟨30,183,3,1430782,1595202,0,0,0⟩,⟨9,161,2,1595203,1897409,37091795862,37007071695,0⟩,⟨9,164,2,1897410,2214787,21111797609,21029353016,0⟩,⟨9,168,2,2214788,2558827,5799797609,5718872732,0⟩,⟨30,187,2,2558828,3003859,66199688230,66069345190,0⟩,⟨2,161,0,3003860,3970000,0,0,0⟩]
private def mask_Lo_9_4_6 (i : Nat) : Bool := (i == 2) || ((i == 9) || ((i == 30)))
private def pSt_Lo_9_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (205313, 24936927, 8744666, 3596832567)
  | 9 => (105589, 11236456, 3332175, 1442558194)
  | 30 => (173760, 20774320, 6764965, 2971972880)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_6 : checkProfileFor 2550 false 6 9 4 ivs_Lo_9_4_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_6) (mask := mask_Lo_9_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_278.symm | inr hi => subst hi; exact hyWU_219.symm)
    (by intro i hi; unfold mask_Lo_9_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_4_6_9.symm | inr hi => subst hi; exact hst_Lo_9_4_6_30.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_7_2 : statsWU 210 66 30 = (204166, 24694910, 8694570, 3545766980) := by decide +kernel
private theorem hst_Lo_9_4_7_9 : statsWU 188 49 21 = (104951, 11115874, 3311616, 1419768196) := by decide +kernel
private theorem hst_Lo_9_4_7_30 : statsWU 209 60 29 = (172800, 20572720, 6726740, 2929636880) := by decide +kernel
private def ivs_Lo_9_4_7 : List AQInterval := [⟨30,178,3,902188,1342128,20467519495,20274727561,0⟩,⟨30,182,3,1342129,1557320,0,0,0⟩,⟨30,185,3,1557321,1652992,0,0,0⟩,⟨9,162,2,1652993,2025280,28767797609,28684593158,0⟩,⟨9,166,2,2025281,2388161,13455797609,13374112874,0⟩,⟨9,170,2,2388162,2703233,0,0,0⟩,⟨30,189,2,2703234,3170202,54679688230,54550488550,0⟩,⟨2,161,0,3170203,3970000,0,0,0⟩]
private def mask_Lo_9_4_7 (i : Nat) : Bool := (i == 2) || ((i == 9) || ((i == 30)))
private def pSt_Lo_9_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (204166, 24694910, 8694570, 3545766980)
  | 9 => (104951, 11115874, 3311616, 1419768196)
  | 30 => (172800, 20572720, 6726740, 2929636880)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_7 : checkProfileFor 2550 false 7 9 4 ivs_Lo_9_4_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_7) (mask := mask_Lo_9_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_278.symm | inr hi => subst hi; exact hyWU_219.symm)
    (by intro i hi; unfold mask_Lo_9_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_7_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_4_7_9.symm | inr hi => subst hi; exact hst_Lo_9_4_7_30.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_8_2 : statsWU 209 66 30 = (203019, 24454040, 8644474, 3495184280) := by decide +kernel
private theorem hst_Lo_9_4_8_9 : statsWU 187 49 21 = (104313, 10995930, 3291057, 1397218724) := by decide +kernel
private theorem hst_Lo_9_4_8_30 : statsWU 208 60 29 = (171840, 20372080, 6688515, 2887703120) := by decide +kernel
private def ivs_Lo_9_4_8 : List AQInterval := [⟨30,180,3,1033259,1410480,21343512236,21147751536,0⟩,⟨30,183,3,1410481,1589807,0,0,0⟩,⟨9,161,2,1589808,1890832,37091795862,37007071695,0⟩,⟨9,164,2,1890833,2208806,21111797609,21029353016,0⟩,⟨9,168,2,2208807,2553363,5799797609,5718872732,0⟩,⟨9,172,2,2553364,2803518,0,0,0⟩,⟨30,190,2,2803519,3194583,56359685770,56229342730,0⟩,⟨2,160,0,3194584,3970000,0,0,0⟩]
private def mask_Lo_9_4_8 (i : Nat) : Bool := (i == 2) || ((i == 9) || ((i == 30)))
private def pSt_Lo_9_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (203019, 24454040, 8644474, 3495184280)
  | 9 => (104313, 10995930, 3291057, 1397218724)
  | 30 => (171840, 20372080, 6688515, 2887703120)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_8 : checkProfileFor 2550 false 8 9 4 ivs_Lo_9_4_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_8) (mask := mask_Lo_9_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_278.symm | inr hi => subst hi; exact hyWU_219.symm)
    (by intro i hi; unfold mask_Lo_9_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_8_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_4_8_9.symm | inr hi => subst hi; exact hst_Lo_9_4_8_30.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_9_2 : statsWU 208 66 30 = (201872, 24214317, 8594378, 3445082173) := by decide +kernel
private theorem hst_Lo_9_4_9_9 : statsWU 186 49 21 = (103675, 10876624, 3270498, 1374908502) := by decide +kernel
private theorem hst_Lo_9_4_9_30 : statsWU 207 60 29 = (170880, 20172400, 6650290, 2846169680) := by decide +kernel
private def ivs_Lo_9_4_9 : List AQInterval := [⟨30,182,3,1164330,1537566,5431515857,5238771960,0⟩,⟨30,185,3,1537567,1645762,0,0,0⟩,⟨9,161,2,1645763,1949955,28119799361,28037354768,0⟩,⟨9,165,2,1949956,2265242,21779795862,21696591411,0⟩,⟨9,168,2,2265243,2550702,5799797609,5718872732,0⟩,⟨9,172,2,2550703,2800564,0,0,0⟩,⟨30,190,2,2800565,3159334,56359685770,56229342730,0⟩,⟨30,194,2,3159335,3571154,33319685770,33191629450,0⟩,⟨2,161,0,3571155,3970000,0,0,0⟩]
private def mask_Lo_9_4_9 (i : Nat) : Bool := (i == 2) || ((i == 9) || ((i == 30)))
private def pSt_Lo_9_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (201872, 24214317, 8594378, 3445082173)
  | 9 => (103675, 10876624, 3270498, 1374908502)
  | 30 => (170880, 20172400, 6650290, 2846169680)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_9 : checkProfileFor 2550 false 9 9 4 ivs_Lo_9_4_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_9) (mask := mask_Lo_9_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_278.symm | inr hi => subst hi; exact hyWU_219.symm)
    (by intro i hi; unfold mask_Lo_9_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_4_9_9.symm | inr hi => subst hi; exact hst_Lo_9_4_9_30.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_10_2 : statsWU 207 66 30 = (200725, 23975741, 8544282, 3395458365) := by decide +kernel
private theorem hst_Lo_9_4_10_5 : statsWU 200 54 25 = (135720, 15353065, 4749680, 2088078005) := by decide +kernel
private theorem hst_Lo_9_4_10_9 : statsWU 185 49 21 = (103037, 10757956, 3249939, 1352836254) := by decide +kernel
private def ivs_Lo_9_4_10 : List AQInterval := [⟨2,187,3,1295401,1512248,40147440025,39921145261,0⟩,⟨9,160,2,1512249,1817163,36423797609,36339833300,0⟩,⟨9,163,2,1817164,2136851,20463799361,20382114626,0⟩,⟨9,167,2,2136852,2436598,14123795862,14041351269,0⟩,⟨5,181,2,2436599,2762300,34103741766,33997838046,0⟩,⟨5,185,2,2762301,3126607,15383741766,15279696006,0⟩,⟨5,189,2,3126608,3438123,0,0,0⟩,⟨2,160,0,3438124,3970000,0,0,0⟩]
private def mask_Lo_9_4_10 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_9_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (200725, 23975741, 8544282, 3395458365)
  | 5 => (135720, 15353065, 4749680, 2088078005)
  | 9 => (103037, 10757956, 3249939, 1352836254)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_10 : checkProfileFor 2550 false 10 9 4 ivs_Lo_9_4_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_10) (mask := mask_Lo_9_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Lo_9_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_4_10_5.symm | inr hi => subst hi; exact hst_Lo_9_4_10_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_11_2 : statsWU 206 66 30 = (199578, 23738312, 8494186, 3346310562) := by decide +kernel
private theorem hst_Lo_9_4_11_5 : statsWU 199 54 25 = (134940, 15197065, 4721795, 2056878005) := by decide +kernel
private theorem hst_Lo_9_4_11_9 : statsWU 184 49 21 = (102399, 10639926, 3229380, 1331000704) := by decide +kernel
private def ivs_Lo_9_4_11 : List AQInterval := [⟨2,189,3,1426472,1569596,41175431830,40945781622,0⟩,⟨9,161,2,1569597,1881463,37087795862,37003072092,0⟩,⟨9,164,2,1881464,2200241,21111797609,21029353016,0⟩,⟨9,168,2,2200242,2545520,5799797609,5718872732,0⟩,⟨5,182,2,2545521,2881974,23699743845,23595698085,0⟩,⟨5,186,2,2881975,3234980,4979743845,4877556045,0⟩,⟨5,190,2,3234981,3488773,0,0,0⟩,⟨2,198,2,3488774,3900659,40823642019,40677471780,0⟩,⟨2,161,0,3900660,3970000,0,0,0⟩]
private def mask_Lo_9_4_11 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_9_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (199578, 23738312, 8494186, 3346310562)
  | 5 => (134940, 15197065, 4721795, 2056878005)
  | 9 => (102399, 10639926, 3229380, 1331000704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_11 : checkProfileFor 2550 false 11 9 4 ivs_Lo_9_4_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_11) (mask := mask_Lo_9_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Lo_9_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_4_11_5.symm | inr hi => subst hi; exact hst_Lo_9_4_11_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_12_2 : statsWU 205 66 30 = (198431, 23502030, 8444090, 3297636470) := by decide +kernel
private theorem hst_Lo_9_4_12_5 : statsWU 198 54 25 = (134160, 15041845, 4693910, 2025989225) := by decide +kernel
private theorem hst_Lo_9_4_12_9 : statsWU 183 49 21 = (101761, 10522534, 3208821, 1309400576) := by decide +kernel
private def ivs_Lo_9_4_12 : List AQInterval := [⟨2,191,3,1557543,1757337,21879435915,21653322580,0⟩,⟨9,163,2,1757338,2074066,29431795862,29347831950,0⟩,⟨9,166,2,2074067,2374769,13455797609,13374112874,0⟩,⟨9,170,2,2374770,2688720,0,0,0⟩,⟨5,184,2,2688721,3059705,14339743845,14236627065,0⟩,⟨5,188,2,3059706,3373706,0,0,0⟩,⟨2,197,2,3373707,3730147,57031639199,56882740776,0⟩,⟨2,201,2,3730148,3970000,29539639199,29393469357,0⟩]
private def mask_Lo_9_4_12 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_9_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198431, 23502030, 8444090, 3297636470)
  | 5 => (134160, 15041845, 4693910, 2025989225)
  | 9 => (101761, 10522534, 3208821, 1309400576)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_12 : checkProfileFor 2550 false 12 9 4 ivs_Lo_9_4_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_12) (mask := mask_Lo_9_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Lo_9_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_4_12_5.symm | inr hi => subst hi; exact hst_Lo_9_4_12_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_13_2 : statsWU 204 66 30 = (197284, 23266895, 8393994, 3249433795) := by decide +kernel
private theorem hst_Lo_9_4_13_9 : statsWU 182 49 21 = (101123, 10405780, 3188262, 1288034594) := by decide +kernel
private theorem hst_Lo_9_4_13_25 : statsWU 203 60 30 = (167214, 19403551, 6507830, 2686801279) := by decide +kernel
private def ivs_Lo_9_4_13 : List AQInterval := [⟨2,193,3,1688614,1916359,2579440025,2356873885,0⟩,⟨9,165,2,1916360,2254315,21775795862,21692591808,0⟩,⟨9,168,2,2254316,2540283,5799797609,5718872732,0⟩,⟨9,172,2,2540284,2789266,0,0,0⟩,⟨25,189,2,2789267,3053730,54051687734,53922353471,0⟩,⟨25,192,2,3053731,3406664,29343690206,29217789596,0⟩,⟨25,196,2,3406665,3781313,6279690206,6156078698,0⟩,⟨2,201,2,3781314,3970000,10859644851,10717572843,0⟩]
private def mask_Lo_9_4_13 (i : Nat) : Bool := (i == 2) || ((i == 9) || ((i == 25)))
private def pSt_Lo_9_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (197284, 23266895, 8393994, 3249433795)
  | 9 => (101123, 10405780, 3188262, 1288034594)
  | 25 => (167214, 19403551, 6507830, 2686801279)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_13 : checkProfileFor 2550 false 13 9 4 ivs_Lo_9_4_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_13) (mask := mask_Lo_9_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_278.symm | inr hi => subst hi; exact hyWU_218.symm)
    (by intro i hi; unfold mask_Lo_9_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_4_13_9.symm | inr hi => subst hi; exact hst_Lo_9_4_13_25.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_14_2 : statsWU 203 66 30 = (196137, 23032907, 8343898, 3201700243) := by decide +kernel
private theorem hst_Lo_9_4_14_9 : statsWU 181 49 21 = (100485, 10289664, 3167703, 1266901482) := by decide +kernel
private theorem hst_Lo_9_4_14_25 : statsWU 202 60 30 = (166253, 19208468, 6469545, 2647199430) := by decide +kernel
private def ivs_Lo_9_4_14 : List AQInterval := [⟨9,165,2,1819685,2251777,21763795862,21680592999,0⟩,⟨9,168,2,2251778,2537538,5799797609,5718872732,0⟩,⟨9,172,2,2537539,2786571,0,0,0⟩,⟨25,189,2,2786572,3048233,54047687734,53918353868,0⟩,⟨25,192,2,3048234,3402607,29343690206,29217789596,0⟩,⟨25,196,2,3402608,3717434,21131685270,21004640109,0⟩,⟨2,201,2,3717435,3970000,29503639199,29357472930,0⟩]
private def mask_Lo_9_4_14 (i : Nat) : Bool := (i == 2) || ((i == 9) || ((i == 25)))
private def pSt_Lo_9_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (196137, 23032907, 8343898, 3201700243)
  | 9 => (100485, 10289664, 3167703, 1266901482)
  | 25 => (166253, 19208468, 6469545, 2647199430)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_14 : checkProfileFor 2550 false 14 9 4 ivs_Lo_9_4_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_14) (mask := mask_Lo_9_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_278.symm | inr hi => subst hi; exact hyWU_218.symm)
    (by intro i hi; unfold mask_Lo_9_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_14_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_4_14_9.symm | inr hi => subst hi; exact hst_Lo_9_4_14_25.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_15_2 : statsWU 202 66 30 = (194990, 22800066, 8293802, 3154433520) := by decide +kernel
private theorem hst_Lo_9_4_15_5 : statsWU 195 54 25 = (131820, 14580865, 4610255, 1935174605) := by decide +kernel
private theorem hst_Lo_9_4_15_7 : statsWU 195 62 27 = (166320, 18706884, 6623778, 2495740884) := by decide +kernel
private theorem hst_Lo_9_4_15_9 : statsWU 180 49 21 = (99847, 10174186, 3147144, 1245999964) := by decide +kernel
private def ivs_Lo_9_4_15 : List AQInterval := [⟨9,166,2,1950756,2302599,22391794121,22307837752,0⟩,⟨9,169,2,2302600,2588224,6463795862,6382111524,0⟩,⟨5,183,2,2588225,2932637,24743741766,24638767026,0⟩,⟨5,187,2,2932638,3280611,6023741766,5920624986,0⟩,⟨7,191,2,3280612,3652315,22995688239,22869636769,0⟩,⟨2,200,2,3652316,3970000,27019642019,26874841827,0⟩]
private def mask_Lo_9_4_15 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (194990, 22800066, 8293802, 3154433520)
  | 5 => (131820, 14580865, 4610255, 1935174605)
  | 7 => (166320, 18706884, 6623778, 2495740884)
  | 9 => (99847, 10174186, 3147144, 1245999964)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_15 : checkProfileFor 2550 false 15 9 4 ivs_Lo_9_4_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_15) (mask := mask_Lo_9_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_208.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Lo_9_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_15_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_4_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_4_15_7.symm | inr hi => subst hi; exact hst_Lo_9_4_15_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_16_2 : statsWU 201 66 30 = (193843, 22568372, 8243706, 3107631332) := by decide +kernel
private theorem hst_Lo_9_4_16_5 : statsWU 194 54 25 = (131040, 14428765, 4582370, 1905515105) := by decide +kernel
private theorem hst_Lo_9_4_16_7 : statsWU 194 62 27 = (165312, 18510324, 6582576, 2457411684) := by decide +kernel
private theorem hst_Lo_9_4_16_9 : statsWU 179 49 21 = (99209, 10059346, 3126585, 1225328764) := by decide +kernel
private def ivs_Lo_9_4_16 : List AQInterval := [⟨9,168,2,2081827,2470892,14735794121,14652597610,0⟩,⟨5,181,2,2470893,2742211,34099741766,33993838443,0⟩,⟨5,184,2,2742212,3046865,14339743845,14236627065,0⟩,⟨5,188,2,3046866,3361343,0,0,0⟩,⟨7,192,2,3361344,3708656,24879685711,24752443638,0⟩,⟨2,201,2,3708657,3970000,29403639199,29257482855,0⟩]
private def mask_Lo_9_4_16 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (193843, 22568372, 8243706, 3107631332)
  | 5 => (131040, 14428765, 4582370, 1905515105)
  | 7 => (165312, 18510324, 6582576, 2457411684)
  | 9 => (99209, 10059346, 3126585, 1225328764)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_16 : checkProfileFor 2550 false 16 9 4 ivs_Lo_9_4_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_16) (mask := mask_Lo_9_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_208.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Lo_9_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_16_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_4_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_4_16_7.symm | inr hi => subst hi; exact hst_Lo_9_4_16_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_17_2 : statsWU 200 66 30 = (192696, 22337825, 8193610, 3061291385) := by decide +kernel
private theorem hst_Lo_9_4_17_5 : statsWU 193 54 25 = (130260, 14277445, 4554485, 1876159025) := by decide +kernel
private theorem hst_Lo_9_4_17_7 : statsWU 193 62 27 = (164304, 18314772, 6541374, 2419474596) := by decide +kernel
private def ivs_Lo_9_4_17 : List AQInterval := [⟨5,179,2,2212898,2535248,43423741766,43316913036,0⟩,⟨5,182,2,2535249,2863032,23699743845,23595698085,0⟩,⟨5,186,2,2863033,3158894,16447739693,16342765350,0⟩,⟨5,189,2,3158895,3416313,0,0,0⟩,⟨7,192,2,3416314,3771422,8959690778,8836040364,0⟩,⟨2,201,2,3771423,3970000,10819644851,10677576813,0⟩]
private def mask_Lo_9_4_17 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (192696, 22337825, 8193610, 3061291385)
  | 5 => (130260, 14277445, 4554485, 1876159025)
  | 7 => (164304, 18314772, 6541374, 2419474596)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_17 : checkProfileFor 2550 false 17 9 4 ivs_Lo_9_4_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_17) (mask := mask_Lo_9_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_208.symm)
    (by intro i hi; unfold mask_Lo_9_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_17_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_4_17_5.symm | inr hi => subst hi; exact hst_Lo_9_4_17_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_18_2 : statsWU 199 66 30 = (191549, 22108425, 8143514, 3015411385) := by decide +kernel
private theorem hst_Lo_9_4_18_5 : statsWU 192 54 25 = (129480, 14126905, 4526600, 1847104805) := by decide +kernel
private theorem hst_Lo_9_4_18_7 : statsWU 192 62 27 = (163296, 18120228, 6500172, 2381927604) := by decide +kernel
private def ivs_Lo_9_4_18 : List AQInterval := [⟨5,181,2,2343969,2735686,34063741766,33957842016,0⟩,⟨5,184,2,2735687,3040764,14339743845,14236627065,0⟩,⟨5,188,2,3040765,3323242,7087739693,6983694330,0⟩,⟨7,191,2,3323243,3640877,22811688239,22685655031,0⟩,⟨2,200,2,3640878,3970000,26835642019,26690860089,0⟩]
private def mask_Lo_9_4_18 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (191549, 22108425, 8143514, 3015411385)
  | 5 => (129480, 14126905, 4526600, 1847104805)
  | 7 => (163296, 18120228, 6500172, 2381927604)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_18 : checkProfileFor 2550 false 18 9 4 ivs_Lo_9_4_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_18) (mask := mask_Lo_9_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_208.symm)
    (by intro i hi; unfold mask_Lo_9_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_18_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_4_18_5.symm | inr hi => subst hi; exact hst_Lo_9_4_18_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_19_2 : statsWU 198 66 30 = (190402, 21880172, 8093418, 2969989038) := by decide +kernel
private theorem hst_Lo_9_4_19_5 : statsWU 191 54 25 = (128700, 13977145, 4498715, 1818350885) := by decide +kernel
private theorem hst_Lo_9_4_19_7 : statsWU 191 62 27 = (162288, 17926692, 6458970, 2344768692) := by decide +kernel
private def ivs_Lo_9_4_19 : List AQInterval := [⟨5,182,2,2475040,2793160,35031739693,34924920888,0⟩,⟨5,185,2,2793161,3098697,15367741766,15263697594,0⟩,⟨5,189,2,3098698,3410529,0,0,0⟩,⟨7,192,2,3410530,3764535,8859690778,8736050289,0⟩,⟨2,201,2,3764536,3970000,10719644851,10577586738,0⟩]
private def mask_Lo_9_4_19 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (190402, 21880172, 8093418, 2969989038)
  | 5 => (128700, 13977145, 4498715, 1818350885)
  | 7 => (162288, 17926692, 6458970, 2344768692)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_19 : checkProfileFor 2550 false 19 9 4 ivs_Lo_9_4_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_19) (mask := mask_Lo_9_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_208.symm)
    (by intro i hi; unfold mask_Lo_9_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_19_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_4_19_5.symm | inr hi => subst hi; exact hst_Lo_9_4_19_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_20_2 : statsWU 197 66 30 = (189255, 21653066, 8043322, 2925022050) := by decide +kernel
private theorem hst_Lo_9_4_20_5 : statsWU 190 54 25 = (127920, 13828165, 4470830, 1789895705) := by decide +kernel
private theorem hst_Lo_9_4_20_7 : statsWU 190 62 27 = (161280, 17734164, 6417768, 2307995844) := by decide +kernel
private def ivs_Lo_9_4_20 : List AQInterval := [⟨5,184,2,2606111,2975871,25671739693,25565849868,0⟩,⟨5,187,2,2975872,3265548,6007741766,5904626574,0⟩,⟨7,191,2,3265549,3633682,22555688239,22429680439,0⟩,⟨2,200,2,3633683,3970000,26579642019,26434885497,0⟩]
private def mask_Lo_9_4_20 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (189255, 21653066, 8043322, 2925022050)
  | 5 => (127920, 13828165, 4470830, 1789895705)
  | 7 => (161280, 17734164, 6417768, 2307995844)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_20 : checkProfileFor 2550 false 20 9 4 ivs_Lo_9_4_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_20) (mask := mask_Lo_9_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_208.symm)
    (by intro i hi; unfold mask_Lo_9_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_20_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_4_20_5.symm | inr hi => subst hi; exact hst_Lo_9_4_20_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_21_2 : statsWU 196 66 30 = (188108, 21427107, 7993226, 2880508127) := by decide +kernel
private theorem hst_Lo_9_4_21_5 : statsWU 189 54 25 = (127140, 13679965, 4442945, 1761737705) := by decide +kernel
private theorem hst_Lo_9_4_21_7 : statsWU 189 62 27 = (160272, 17542644, 6376566, 2271607044) := by decide +kernel
private def ivs_Lo_9_4_21 : List AQInterval := [⟨5,185,2,2737182,3093232,15303741766,15199703946,0⟩,⟨5,189,2,3093233,3404880,0,0,0⟩,⟨7,192,2,3404881,3691557,24139685711,24012517083,0⟩,⟨2,200,2,3691558,3970000,26399642019,26254903362,0⟩]
private def mask_Lo_9_4_21 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (188108, 21427107, 7993226, 2880508127)
  | 5 => (127140, 13679965, 4442945, 1761737705)
  | 7 => (160272, 17542644, 6376566, 2271607044)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_21 : checkProfileFor 2550 false 21 9 4 ivs_Lo_9_4_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_21) (mask := mask_Lo_9_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_208.symm)
    (by intro i hi; unfold mask_Lo_9_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_21_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_4_21_5.symm | inr hi => subst hi; exact hst_Lo_9_4_21_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_22_2 : statsWU 195 66 30 = (186961, 21202295, 7943130, 2836444975) := by decide +kernel
private theorem hst_Lo_9_4_22_25 : statsWU 194 60 30 = (158565, 17682400, 6163265, 2344234570) := by decide +kernel
private def ivs_Lo_9_4_22 : List AQInterval := [⟨25,191,2,2868253,3237057,42039687734,41911545662,0⟩,⟨25,194,2,3237058,3566697,17671690206,17546948042,0⟩,⟨25,198,2,3566698,3870539,9375685270,9249806892,0⟩,⟨2,202,2,3870540,3970000,12635642019,12492269439,0⟩]
private def mask_Lo_9_4_22 (i : Nat) : Bool := (i == 2) || ((i == 25))
private def pSt_Lo_9_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (186961, 21202295, 7943130, 2836444975)
  | 25 => (158565, 17682400, 6163265, 2344234570)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_22 : checkProfileFor 2550 false 22 9 4 ivs_Lo_9_4_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_22) (mask := mask_Lo_9_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_218.symm)
    (by intro i hi; unfold mask_Lo_9_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_22_2.symm | inr hi => subst hi; exact hst_Lo_9_4_22_25.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_23_2 : statsWU 194 66 30 = (185814, 20978630, 7893034, 2792830300) := by decide +kernel
private theorem hst_Lo_9_4_23_25 : statsWU 193 60 30 = (157604, 17495966, 6124980, 2308066374) := by decide +kernel
private def ivs_Lo_9_4_23 : List AQInterval := [⟨25,192,2,2999324,3302535,43315685270,43186438347,0⟩,⟨25,195,2,3302536,3629701,19119687734,18993820472,0⟩,⟨25,199,2,3629702,3966237,0,0,0⟩,⟨2,204,2,3966238,3970000,0,0,0⟩]
private def mask_Lo_9_4_23 (i : Nat) : Bool := (i == 2) || ((i == 25))
private def pSt_Lo_9_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (185814, 20978630, 7893034, 2792830300)
  | 25 => (157604, 17495966, 6124980, 2308066374)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_23 : checkProfileFor 2550 false 23 9 4 ivs_Lo_9_4_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_23) (mask := mask_Lo_9_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_218.symm)
    (by intro i hi; unfold mask_Lo_9_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_23_2.symm | inr hi => subst hi; exact hst_Lo_9_4_23_25.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_24_2 : statsWU 193 66 30 = (184667, 20756112, 7842938, 2749661808) := by decide +kernel
private theorem hst_Lo_9_4_24_30 : statsWU 192 60 29 = (156480, 17292400, 6076915, 2269900880) := by decide +kernel
private def ivs_Lo_9_4_24 : List AQInterval := [⟨30,194,2,3130395,3498169,32439685770,32311716790,0⟩,⟨30,197,2,3498170,3808475,8263688230,8139095338,0⟩,⟨2,202,2,3808476,3970000,12151642019,12008317476,0⟩]
private def mask_Lo_9_4_24 (i : Nat) : Bool := (i == 2) || ((i == 30))
private def pSt_Lo_9_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (184667, 20756112, 7842938, 2749661808)
  | 30 => (156480, 17292400, 6076915, 2269900880)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_24 : checkProfileFor 2550 false 24 9 4 ivs_Lo_9_4_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_24) (mask := mask_Lo_9_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_219.symm)
    (by intro i hi; unfold mask_Lo_9_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_24_2.symm | inr hi => subst hi; exact hst_Lo_9_4_24_30.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_25_2 : statsWU 192 66 30 = (183520, 20534741, 7792842, 2706937205) := by decide +kernel
private theorem hst_Lo_9_4_25_30 : statsWU 191 60 29 = (155520, 17108080, 6038690, 2234511440) := by decide +kernel
private def ivs_Lo_9_4_25 : List AQInterval := [⟨30,196,2,3261466,3683743,20919685770,20792860150,0⟩,⟨2,200,2,3683744,3970000,25239642019,25095018492,0⟩]
private def mask_Lo_9_4_25 (i : Nat) : Bool := (i == 2) || ((i == 30))
private def pSt_Lo_9_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (183520, 20534741, 7792842, 2706937205)
  | 30 => (155520, 17108080, 6038690, 2234511440)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_25 : checkProfileFor 2550 false 25 9 4 ivs_Lo_9_4_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_25) (mask := mask_Lo_9_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_219.symm)
    (by intro i hi; unfold mask_Lo_9_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_25_2.symm | inr hi => subst hi; exact hst_Lo_9_4_25_30.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_26_2 : statsWU 191 66 30 = (182373, 20314517, 7742746, 2664654197) := by decide +kernel
private def ivs_Lo_9_4_26 : List AQInterval := [⟨2,198,2,3392537,3733194,55047636392,54897820502,0⟩,⟨2,201,2,3733195,3970000,26823639199,26677738920,0⟩]
private def mask_Lo_9_4_26 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_9_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (182373, 20314517, 7742746, 2664654197)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_26 : checkProfileFor 2550 false 26 9 4 ivs_Lo_9_4_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_26) (mask := mask_Lo_9_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Lo_9_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_9_4_26_2.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_27_2 : statsWU 190 66 30 = (181226, 20095440, 7692650, 2622810490) := by decide +kernel
private theorem hst_Lo_9_4_27_7 : statsWU 183 62 27 = (154224, 16414692, 6129354, 2061226356) := by decide +kernel
private def ivs_Lo_9_4_27 : List AQInterval := [⟨7,195,2,3523608,3913309,11691683195,11564751179,0⟩,⟨2,203,2,3913310,3970000,13059639199,12915104997,0⟩]
private def mask_Lo_9_4_27 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_9_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (181226, 20095440, 7692650, 2622810490)
  | 7 => (154224, 16414692, 6129354, 2061226356)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_27 : checkProfileFor 2550 false 27 9 4 ivs_Lo_9_4_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_27) (mask := mask_Lo_9_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_208.symm)
    (by intro i hi; unfold mask_Lo_9_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_4_27_2.symm | inr hi => subst hi; exact hst_Lo_9_4_27_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_28_2 : statsWU 189 66 30 = (180079, 19877510, 7642554, 2581403790) := by decide +kernel
private def ivs_Lo_9_4_28 : List AQInterval := [⟨2,201,2,3654679,3970000,25667639199,25521853653,0⟩]
private def mask_Lo_9_4_28 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_9_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (180079, 19877510, 7642554, 2581403790)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_28 : checkProfileFor 2550 false 28 9 4 ivs_Lo_9_4_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_28) (mask := mask_Lo_9_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Lo_9_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_9_4_28_2.symm)
    (by decide +kernel)

private theorem hst_Lo_9_4_29_2 : statsWU 188 66 30 = (178932, 19660727, 7592458, 2540431803) := by decide +kernel
private def ivs_Lo_9_4_29 : List AQInterval := [⟨2,203,2,3785750,3970000,11903639199,11759219730,0⟩]
private def mask_Lo_9_4_29 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_9_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (178932, 19660727, 7592458, 2540431803)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_4_29 : checkProfileFor 2550 false 29 9 4 ivs_Lo_9_4_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_4) (ySt := yStLit) (pSt := pSt_Lo_9_4_29) (mask := mask_Lo_9_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Lo_9_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_9_4_29_2.symm)
    (by decide +kernel)

theorem groupLo_9_4_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 29) :
    ∃ ivs : List AQInterval, checkProfileFor 2550 false d 9 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_Lo_9_4_5, hpr_Lo_9_4_5⟩
  | 6 => exact ⟨ivs_Lo_9_4_6, hpr_Lo_9_4_6⟩
  | 7 => exact ⟨ivs_Lo_9_4_7, hpr_Lo_9_4_7⟩
  | 8 => exact ⟨ivs_Lo_9_4_8, hpr_Lo_9_4_8⟩
  | 9 => exact ⟨ivs_Lo_9_4_9, hpr_Lo_9_4_9⟩
  | 10 => exact ⟨ivs_Lo_9_4_10, hpr_Lo_9_4_10⟩
  | 11 => exact ⟨ivs_Lo_9_4_11, hpr_Lo_9_4_11⟩
  | 12 => exact ⟨ivs_Lo_9_4_12, hpr_Lo_9_4_12⟩
  | 13 => exact ⟨ivs_Lo_9_4_13, hpr_Lo_9_4_13⟩
  | 14 => exact ⟨ivs_Lo_9_4_14, hpr_Lo_9_4_14⟩
  | 15 => exact ⟨ivs_Lo_9_4_15, hpr_Lo_9_4_15⟩
  | 16 => exact ⟨ivs_Lo_9_4_16, hpr_Lo_9_4_16⟩
  | 17 => exact ⟨ivs_Lo_9_4_17, hpr_Lo_9_4_17⟩
  | 18 => exact ⟨ivs_Lo_9_4_18, hpr_Lo_9_4_18⟩
  | 19 => exact ⟨ivs_Lo_9_4_19, hpr_Lo_9_4_19⟩
  | 20 => exact ⟨ivs_Lo_9_4_20, hpr_Lo_9_4_20⟩
  | 21 => exact ⟨ivs_Lo_9_4_21, hpr_Lo_9_4_21⟩
  | 22 => exact ⟨ivs_Lo_9_4_22, hpr_Lo_9_4_22⟩
  | 23 => exact ⟨ivs_Lo_9_4_23, hpr_Lo_9_4_23⟩
  | 24 => exact ⟨ivs_Lo_9_4_24, hpr_Lo_9_4_24⟩
  | 25 => exact ⟨ivs_Lo_9_4_25, hpr_Lo_9_4_25⟩
  | 26 => exact ⟨ivs_Lo_9_4_26, hpr_Lo_9_4_26⟩
  | 27 => exact ⟨ivs_Lo_9_4_27, hpr_Lo_9_4_27⟩
  | 28 => exact ⟨ivs_Lo_9_4_28, hpr_Lo_9_4_28⟩
  | 29 => exact ⟨ivs_Lo_9_4_29, hpr_Lo_9_4_29⟩
  | _ + 30 => omega

private def pTbl_Up_9_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB178, yT178)
  | 3 => (yB216, yT216)
  | 4 => (yB249, yT249)
  | 8 => (yB275, yT275)
  | 12 => (yB205, yT205)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_9_1_8_0 : statsWU 222 66 32 = (219450, 27868610, 9393560, 4220362300) := by decide +kernel
private theorem hst_Up_9_1_8_3 : statsWU 208 60 32 = (172019, 20393381, 6699255, 2890715869) := by decide +kernel
private theorem hst_Up_9_1_8_4 : statsWU 202 54 28 = (137984, 15748012, 4842936, 2162464668) := by decide +kernel
private def ivs_Up_9_1_8 : List AQInterval := [⟨3,180,3,1026959,1413313,8774512236,8578547478,0⟩,⟨3,182,3,1413314,1573975,0,0,0⟩,⟨0,195,3,1573976,1795251,19713919535,19478257159,0⟩,⟨0,199,3,1795252,2091543,4901428082,4673079240,0⟩,⟨0,204,3,2091544,2354866,0,0,0⟩,⟨0,208,3,2354867,2509562,0,0,0⟩,⟨4,181,2,2509563,2922310,10501245929,10397600345,0⟩,⟨0,201,2,2922311,3595292,44438617291,44274920296,0⟩,⟨0,170,0,3595293,4770000,0,0,0⟩]
private def mask_Up_9_1_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (219450, 27868610, 9393560, 4220362300)
  | 3 => (172019, 20393381, 6699255, 2890715869)
  | 4 => (137984, 15748012, 4842936, 2162464668)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_8 : checkProfileFor 3301 true 8 9 1 ivs_Up_9_1_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_8) (mask := mask_Up_9_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => subst hi; exact hyWU_249.symm)
    (by intro i hi; unfold mask_Up_9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_8_3.symm | inr hi => subst hi; exact hst_Up_9_1_8_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_9_0 : statsWU 221 66 32 = (218295, 27612200, 9342949, 4163439280) := by decide +kernel
private theorem hst_Up_9_1_9_3 : statsWU 207 60 32 = (171058, 20193493, 6660970, 2849139165) := by decide +kernel
private theorem hst_Up_9_1_9_4 : statsWU 201 54 28 = (137200, 15589644, 4814838, 2130474332) := by decide +kernel
private def ivs_Up_9_1_9 : List AQInterval := [⟨3,182,3,1158030,1542556,2795515857,2602571078,0⟩,⟨0,194,3,1542557,1731857,19182923801,18949095565,0⟩,⟨0,197,3,1731858,1939460,12288923801,12056920177,0⟩,⟨0,201,3,1939461,2175933,5889919535,5657915911,0⟩,⟨0,205,3,2175934,2388880,0,0,0⟩,⟨0,209,3,2388881,2529230,0,0,0⟩,⟨4,181,2,2529231,2911713,10501245929,10397600345,0⟩,⟨4,186,2,2911714,3354687,3847243845,3744532005,0⟩,⟨0,168,0,3354688,4770000,0,0,0⟩]
private def mask_Up_9_1_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218295, 27612200, 9342949, 4163439280)
  | 3 => (171058, 20193493, 6660970, 2849139165)
  | 4 => (137200, 15589644, 4814838, 2130474332)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_9 : checkProfileFor 3301 true 9 9 1 ivs_Up_9_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_9) (mask := mask_Up_9_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => subst hi; exact hyWU_249.symm)
    (by intro i hi; unfold mask_Up_9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_9_3.symm | inr hi => subst hi; exact hst_Up_9_1_9_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_10_0 : statsWU 220 66 32 = (217140, 27356945, 9292338, 4107027925) := by decide +kernel
private theorem hst_Up_9_1_10_3 : statsWU 206 60 32 = (170097, 19994566, 6622685, 2807961276) := by decide +kernel
private theorem hst_Up_9_1_10_4 : statsWU 200 54 28 = (136416, 15432060, 4786740, 2098799948) := by decide +kernel
private def ivs_Up_9_1_10 : List AQInterval := [⟨3,185,3,1289101,1644326,0,0,0⟩,⟨0,196,3,1644327,1876125,11780428082,11550258598,0⟩,⟨0,200,3,1876126,2121593,5358923801,5128754317,0⟩,⟨0,204,3,2121594,2336454,0,0,0⟩,⟨0,208,3,2336455,2489494,0,0,0⟩,⟨4,181,2,2489495,2835469,14840741766,14734294950,0⟩,⟨4,185,2,2835470,3223254,7784741766,7680162438,0⟩,⟨3,194,2,3223255,3678628,12998685770,12870496058,0⟩,⟨0,169,0,3678629,4770000,0,0,0⟩]
private def mask_Up_9_1_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217140, 27356945, 9292338, 4107027925)
  | 3 => (170097, 19994566, 6622685, 2807961276)
  | 4 => (136416, 15432060, 4786740, 2098799948)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_10 : checkProfileFor 3301 true 10 9 1 ivs_Up_9_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_10) (mask := mask_Up_9_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => subst hi; exact hyWU_249.symm)
    (by intro i hi; unfold mask_Up_9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_10_3.symm | inr hi => subst hi; exact hst_Up_9_1_10_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_11_0 : statsWU 219 66 32 = (215985, 27102845, 9241727, 4051125925) := by decide +kernel
private theorem hst_Up_9_1_11_3 : statsWU 205 60 32 = (169136, 19796600, 6584400, 2767180280) := by decide +kernel
private theorem hst_Up_9_1_11_4 : statsWU 199 54 28 = (135632, 15275260, 4758642, 2067439948) := by decide +kernel
private def ivs_Up_9_1_11 : List AQInterval := [⟨3,187,3,1420172,1645144,0,0,0⟩,⟨0,196,3,1645145,1865510,11744428082,11514268126,0⟩,⟨0,200,3,1865511,2112551,5322923801,5092763845,0⟩,⟨0,204,3,2112552,2327327,0,0,0⟩,⟨0,208,3,2327328,2478923,0,0,0⟩,⟨4,181,2,2478924,2824292,14840741766,14734294950,0⟩,⟨4,185,2,2824293,3213148,7784741766,7680162438,0⟩,⟨3,193,2,3213149,3605313,12364188230,12237143069,0⟩,⟨0,168,0,3605314,4770000,0,0,0⟩]
private def mask_Up_9_1_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215985, 27102845, 9241727, 4051125925)
  | 3 => (169136, 19796600, 6584400, 2767180280)
  | 4 => (135632, 15275260, 4758642, 2067439948)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_11 : checkProfileFor 3301 true 11 9 1 ivs_Up_9_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_11) (mask := mask_Up_9_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => subst hi; exact hyWU_249.symm)
    (by intro i hi; unfold mask_Up_9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_11_3.symm | inr hi => subst hi; exact hst_Up_9_1_11_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_12_0 : statsWU 218 66 32 = (214830, 26849900, 9191116, 3995730970) := by decide +kernel
private theorem hst_Up_9_1_12_3 : statsWU 204 60 32 = (168175, 19599595, 6546115, 2726794255) := by decide +kernel
private theorem hst_Up_9_1_12_4 : statsWU 198 54 28 = (134848, 15119244, 4730544, 2036392764) := by decide +kernel
private theorem hst_Up_9_1_12_8 : statsWU 183 49 24 = (103675, 10721100, 3299075, 1334060000) := by decide +kernel
private def ivs_Up_9_1_12 : List AQInterval := [⟨0,199,3,1551243,1913149,21165902641,20923149051,0⟩,⟨0,201,3,1913150,2148823,5739919535,5507955611,0⟩,⟨0,205,3,2148824,2360572,0,0,0⟩,⟨0,208,3,2360573,2468376,0,0,0⟩,⟨8,170,2,2468377,2772957,5000797609,4919124784,0⟩,⟨4,184,2,2772958,3142339,7375243845,7271598261,0⟩,⟨3,193,2,3142340,3594784,12364188230,12237143069,0⟩,⟨0,208,2,3594785,4202944,22739620150,22582801180,0⟩,⟨0,170,0,4202945,4770000,0,0,0⟩]
private def mask_Up_9_1_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214830, 26849900, 9191116, 3995730970)
  | 3 => (168175, 19599595, 6546115, 2726794255)
  | 4 => (134848, 15119244, 4730544, 2036392764)
  | 8 => (103675, 10721100, 3299075, 1334060000)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_12 : checkProfileFor 3301 true 12 9 1 ivs_Up_9_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_12) (mask := mask_Up_9_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Up_9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_12_4.symm | inr hi => subst hi; exact hst_Up_9_1_12_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_13_0 : statsWU 217 66 32 = (213675, 26598110, 9140505, 3940840750) := by decide +kernel
private theorem hst_Up_9_1_13_3 : statsWU 203 60 32 = (167214, 19403551, 6507830, 2686801279) := by decide +kernel
private theorem hst_Up_9_1_13_4 : statsWU 197 54 28 = (134064, 14964012, 4702446, 2005656828) := by decide +kernel
private theorem hst_Up_9_1_13_8 : statsWU 182 49 24 = (103025, 10602150, 3277950, 1312292150) := by decide +kernel
private def ivs_Up_9_1_13 : List AQInterval := [⟨0,201,3,1682314,2068526,13796406837,13557269520,0⟩,⟨0,203,3,2068527,2262238,0,0,0⟩,⟨0,207,3,2262239,2426601,0,0,0⟩,⟨8,170,2,2426602,2763379,5000797609,4919124784,0⟩,⟨4,184,2,2763380,3132373,7375243845,7271598261,0⟩,⟨3,193,2,3132374,3584391,12364188230,12237143069,0⟩,⟨3,198,2,3584392,4069061,0,0,0⟩,⟨0,168,0,4069062,4770000,0,0,0⟩]
private def mask_Up_9_1_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213675, 26598110, 9140505, 3940840750)
  | 3 => (167214, 19403551, 6507830, 2686801279)
  | 4 => (134064, 14964012, 4702446, 2005656828)
  | 8 => (103025, 10602150, 3277950, 1312292150)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_13 : checkProfileFor 3301 true 13 9 1 ivs_Up_9_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_13) (mask := mask_Up_9_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Up_9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_13_4.symm | inr hi => subst hi; exact hst_Up_9_1_13_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_14_0 : statsWU 216 66 32 = (212520, 26347475, 9089894, 3886452955) := by decide +kernel
private theorem hst_Up_9_1_14_3 : statsWU 202 60 32 = (166253, 19208468, 6469545, 2647199430) := by decide +kernel
private theorem hst_Up_9_1_14_4 : statsWU 196 54 28 = (133280, 14809564, 4674348, 1975230572) := by decide +kernel
private theorem hst_Up_9_1_14_8 : statsWU 181 49 24 = (102375, 10483850, 3256825, 1290761550) := by decide +kernel
private def ivs_Up_9_1_14 : List AQInterval := [⟨0,203,3,1813385,2209536,6428411052,6192897154,0⟩,⟨0,206,3,2209537,2378545,0,0,0⟩,⟨8,169,2,2378546,2692756,4703799361,4622900686,0⟩,⟨4,183,2,2692757,3055387,6973245929,6870534089,0⟩,⟨4,187,2,3055388,3419261,0,0,0⟩,⟨3,196,2,3419262,3894441,3092690698,2969079190,0⟩,⟨0,211,2,3894442,4415245,18451117291,18294298321,0⟩,⟨0,169,0,4415246,4770000,0,0,0⟩]
private def mask_Up_9_1_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212520, 26347475, 9089894, 3886452955)
  | 3 => (166253, 19208468, 6469545, 2647199430)
  | 4 => (133280, 14809564, 4674348, 1975230572)
  | 8 => (102375, 10483850, 3256825, 1290761550)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_14 : checkProfileFor 3301 true 14 9 1 ivs_Up_9_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_14) (mask := mask_Up_9_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Up_9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_14_4.symm | inr hi => subst hi; exact hst_Up_9_1_14_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_15_0 : statsWU 215 66 32 = (211365, 26097995, 9039283, 3832565275) := by decide +kernel
private theorem hst_Up_9_1_15_3 : statsWU 201 60 32 = (165292, 19014346, 6431260, 2607986786) := by decide +kernel
private theorem hst_Up_9_1_15_4 : statsWU 195 54 28 = (132496, 14655900, 4646250, 1945112428) := by decide +kernel
private theorem hst_Up_9_1_15_8 : statsWU 180 49 24 = (101725, 10366200, 3235700, 1269466900) := by decide +kernel
private def ivs_Up_9_1_15 : List AQInterval := [⟨0,206,3,1944456,2279947,7490398465,7249606452,0⟩,⟨0,207,3,2279948,2400759,0,0,0⟩,⟨8,169,2,2400760,2682406,4703799361,4622900686,0⟩,⟨4,183,2,2682407,2981914,11312741766,11207228694,0⟩,⟨4,187,2,2981915,3355735,4256741766,4153096182,0⟩,⟨3,195,2,3355736,3757415,8039688230,7913787620,0⟩,⟨3,200,2,3757416,4177718,25185770,0,0⟩,⟨0,214,2,4177719,4729490,7147120150,6994427995,0⟩,⟨0,169,0,4729491,4770000,0,0,0⟩]
private def mask_Up_9_1_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211365, 26097995, 9039283, 3832565275)
  | 3 => (165292, 19014346, 6431260, 2607986786)
  | 4 => (132496, 14655900, 4646250, 1945112428)
  | 8 => (101725, 10366200, 3235700, 1269466900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_15 : checkProfileFor 3301 true 15 9 1 ivs_Up_9_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_15) (mask := mask_Up_9_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Up_9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_15_4.symm | inr hi => subst hi; exact hst_Up_9_1_15_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_16_0 : statsWU 214 66 32 = (210210, 25849670, 8988672, 3779175400) := by decide +kernel
private theorem hst_Up_9_1_16_3 : statsWU 200 60 32 = (164331, 18821185, 6392975, 2569161425) := by decide +kernel
private theorem hst_Up_9_1_16_4 : statsWU 194 54 28 = (131712, 14503020, 4618152, 1915300828) := by decide +kernel
private theorem hst_Up_9_1_16_8 : statsWU 179 49 24 = (101075, 10249200, 3214575, 1248406900) := by decide +kernel
private def ivs_Up_9_1_16 : List AQInterval := [⟨0,208,3,2075527,2414525,150902641,0,0⟩,⟨8,169,2,2414526,2671693,4703799361,4622900686,0⟩,⟨4,183,2,2671694,2971417,11312741766,11207228694,0⟩,⟨4,187,2,2971418,3346218,4256741766,4153096182,0⟩,⟨3,195,2,3346219,3747309,8039688230,7913787620,0⟩,⟨3,200,2,3747310,4168178,25185770,0,0⟩,⟨0,214,2,4168179,4720103,7147120150,6994427995,0⟩,⟨0,169,0,4720104,4770000,0,0,0⟩]
private def mask_Up_9_1_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210210, 25849670, 8988672, 3779175400)
  | 3 => (164331, 18821185, 6392975, 2569161425)
  | 4 => (131712, 14503020, 4618152, 1915300828)
  | 8 => (101075, 10249200, 3214575, 1248406900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_16 : checkProfileFor 3301 true 16 9 1 ivs_Up_9_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_16) (mask := mask_Up_9_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Up_9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_16_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_16_4.symm | inr hi => subst hi; exact hst_Up_9_1_16_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_17_0 : statsWU 213 66 32 = (209055, 25602500, 8938061, 3726281020) := by decide +kernel
private theorem hst_Up_9_1_17_3 : statsWU 199 60 32 = (163370, 18628985, 6354690, 2530721425) := by decide +kernel
private theorem hst_Up_9_1_17_4 : statsWU 193 54 28 = (130928, 14350924, 4590054, 1885794204) := by decide +kernel
private theorem hst_Up_9_1_17_8 : statsWU 178 49 24 = (100425, 10132850, 3193450, 1227580250) := by decide +kernel
private def ivs_Up_9_1_17 : List AQInterval := [⟨0,210,3,2206598,2412075,0,0,0⟩,⟨8,169,2,2412076,2661179,4703799361,4622900686,0⟩,⟨4,183,2,2661180,2960869,11311241766,11205729091,0⟩,⟨4,186,2,2960870,3277770,3847243845,3744532005,0⟩,⟨3,194,2,3277771,3673881,7417190698,7292434639,0⟩,⟨3,199,2,3673882,4095435,0,0,0⟩,⟨0,213,2,4095436,4577131,13253617291,13098173926,0⟩,⟨0,219,2,4577132,4770000,0,0,0⟩]
private def mask_Up_9_1_17 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209055, 25602500, 8938061, 3726281020)
  | 3 => (163370, 18628985, 6354690, 2530721425)
  | 4 => (130928, 14350924, 4590054, 1885794204)
  | 8 => (100425, 10132850, 3193450, 1227580250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_17 : checkProfileFor 3301 true 17 9 1 ivs_Up_9_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_17) (mask := mask_Up_9_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Up_9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_17_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_17_4.symm | inr hi => subst hi; exact hst_Up_9_1_17_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_18_0 : statsWU 212 66 32 = (207900, 25356485, 8887450, 3673879825) := by decide +kernel
private theorem hst_Up_9_1_18_3 : statsWU 198 60 32 = (162409, 18437746, 6316405, 2492664864) := by decide +kernel
private theorem hst_Up_9_1_18_4 : statsWU 192 54 28 = (130144, 14199612, 4561956, 1856590988) := by decide +kernel
private theorem hst_Up_9_1_18_8 : statsWU 177 49 24 = (99775, 10017150, 3172325, 1206985650) := by decide +kernel
private def ivs_Up_9_1_18 : List AQInterval := [⟨0,213,3,2337669,2426809,0,0,0⟩,⟨8,170,2,2426810,2713260,4994797609,4913126372,0⟩,⟨4,184,2,2713261,3080729,7375243845,7271598261,0⟩,⟨4,188,2,3080730,3444337,319243845,217465749,0⟩,⟨3,196,2,3444338,3853586,3092690698,2969079190,0⟩,⟨0,210,2,3853587,4300698,17542120150,17386676785,0⟩,⟨0,215,2,4300699,4759912,8056117291,7902049531,0⟩,⟨0,221,2,4759913,4770000,0,0,0⟩]
private def mask_Up_9_1_18 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207900, 25356485, 8887450, 3673879825)
  | 3 => (162409, 18437746, 6316405, 2492664864)
  | 4 => (130144, 14199612, 4561956, 1856590988)
  | 8 => (99775, 10017150, 3172325, 1206985650)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_18 : checkProfileFor 3301 true 18 9 1 ivs_Up_9_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_18) (mask := mask_Up_9_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Up_9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_18_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_18_4.symm | inr hi => subst hi; exact hst_Up_9_1_18_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_19_0 : statsWU 211 66 32 = (206745, 25111625, 8836839, 3621969505) := by decide +kernel
private theorem hst_Up_9_1_19_3 : statsWU 197 60 32 = (161448, 18247468, 6278120, 2454989820) := by decide +kernel
private theorem hst_Up_9_1_19_4 : statsWU 191 54 28 = (129360, 14049084, 4533858, 1827689612) := by decide +kernel
private theorem hst_Up_9_1_19_8 : statsWU 176 49 24 = (99125, 9902100, 3151200, 1186621800) := by decide +kernel
private def ivs_Up_9_1_19 : List AQInterval := [⟨8,172,2,2468740,2803727,5566294121,5483086891,0⟩,⟨4,185,2,2803728,3132786,7778741766,7674164026,0⟩,⟨4,188,2,3132787,3434482,319243845,217465749,0⟩,⟨3,196,2,3434483,3843585,3091190698,2967579587,0⟩,⟨0,210,2,3843586,4289449,17540620150,17385177182,0⟩,⟨0,215,2,4289450,4750221,8056117291,7902049531,0⟩,⟨0,221,2,4750222,4770000,0,0,0⟩]
private def mask_Up_9_1_19 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (206745, 25111625, 8836839, 3621969505)
  | 3 => (161448, 18247468, 6278120, 2454989820)
  | 4 => (129360, 14049084, 4533858, 1827689612)
  | 8 => (99125, 9902100, 3151200, 1186621800)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_19 : checkProfileFor 3301 true 19 9 1 ivs_Up_9_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_19) (mask := mask_Up_9_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Up_9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_19_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_19_4.symm | inr hi => subst hi; exact hst_Up_9_1_19_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_20_0 : statsWU 210 66 32 = (205590, 24867920, 8786228, 3570547750) := by decide +kernel
private theorem hst_Up_9_1_20_3 : statsWU 196 60 32 = (160487, 18058151, 6239835, 2417694371) := by decide +kernel
private theorem hst_Up_9_1_20_4 : statsWU 190 54 28 = (128576, 13899340, 4505760, 1799088508) := by decide +kernel
private def ivs_Up_9_1_20 : List AQInterval := [⟨4,184,2,2599811,2985655,11678739693,11572306772,0⟩,⟨4,187,2,2985656,3306170,4250741766,4147097770,0⟩,⟨3,195,2,3306171,3704918,8009688230,7883795560,0⟩,⟨3,199,2,3704919,4066090,0,0,0⟩,⟨0,213,2,4066091,4546853,13247617291,13092175514,0⟩,⟨0,218,2,4546854,4770000,0,0,0⟩]
private def mask_Up_9_1_20 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205590, 24867920, 8786228, 3570547750)
  | 3 => (160487, 18058151, 6239835, 2417694371)
  | 4 => (128576, 13899340, 4505760, 1799088508)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_20 : checkProfileFor 3301 true 20 9 1 ivs_Up_9_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_20) (mask := mask_Up_9_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => subst hi; exact hyWU_249.symm)
    (by intro i hi; unfold mask_Up_9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_20_3.symm | inr hi => subst hi; exact hst_Up_9_1_20_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_21_0 : statsWU 209 66 32 = (204435, 24625370, 8735617, 3519612250) := by decide +kernel
private theorem hst_Up_9_1_21_3 : statsWU 195 60 32 = (159526, 17869795, 6201550, 2380776595) := by decide +kernel
private theorem hst_Up_9_1_21_4 : statsWU 189 54 28 = (127792, 13750380, 4477662, 1770786108) := by decide +kernel
private def ivs_Up_9_1_21 : List AQInterval := [⟨4,185,2,2730882,3111618,7754741766,7650170378,0⟩,⟨4,188,2,3111619,3413682,317743845,215966146,0⟩,⟨3,196,2,3413683,3822160,3077690698,2954083160,0⟩,⟨0,210,2,3822161,4266220,17527120150,17371680755,0⟩,⟨0,215,2,4266221,4731225,8050117291,7896051119,0⟩,⟨0,221,2,4731226,4770000,0,0,0⟩]
private def mask_Up_9_1_21 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204435, 24625370, 8735617, 3519612250)
  | 3 => (159526, 17869795, 6201550, 2380776595)
  | 4 => (127792, 13750380, 4477662, 1770786108)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_21 : checkProfileFor 3301 true 21 9 1 ivs_Up_9_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_21) (mask := mask_Up_9_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => subst hi; exact hyWU_249.symm)
    (by intro i hi; unfold mask_Up_9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_21_3.symm | inr hi => subst hi; exact hst_Up_9_1_21_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_22_0 : statsWU 208 66 32 = (203280, 24383975, 8685006, 3469160695) := by decide +kernel
private theorem hst_Up_9_1_22_3 : statsWU 194 60 32 = (158565, 17682400, 6163265, 2344234570) := by decide +kernel
private theorem hst_Up_9_1_22_4 : statsWU 188 54 28 = (127008, 13602204, 4449564, 1742780844) := by decide +kernel
private def ivs_Up_9_1_22 : List AQInterval := [⟨4,187,2,2861953,3205648,8504737626,8398324158,0⟩,⟨3,193,2,3205649,3482230,12238188230,12111176417,0⟩,⟨3,197,2,3482231,3873718,3662688230,3537946066,0⟩,⟨0,211,2,3873719,4321856,18398617291,18241812216,0⟩,⟨0,216,2,4321857,4770000,1948120150,1796803997,0⟩]
private def mask_Up_9_1_22 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203280, 24383975, 8685006, 3469160695)
  | 3 => (158565, 17682400, 6163265, 2344234570)
  | 4 => (127008, 13602204, 4449564, 1742780844)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_22 : checkProfileFor 3301 true 22 9 1 ivs_Up_9_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_22) (mask := mask_Up_9_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => subst hi; exact hyWU_249.symm)
    (by intro i hi; unfold mask_Up_9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_22_3.symm | inr hi => subst hi; exact hst_Up_9_1_22_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_23_0 : statsWU 207 66 32 = (202125, 24143735, 8634395, 3419190775) := by decide +kernel
private theorem hst_Up_9_1_23_3 : statsWU 193 60 32 = (157604, 17495966, 6124980, 2308066374) := by decide +kernel
private theorem hst_Up_9_1_23_4 : statsWU 187 54 28 = (126224, 13454812, 4421466, 1715071148) := by decide +kernel
private def ivs_Up_9_1_23 : List AQInterval := [⟨4,188,2,2993024,3327893,4591239693,4486682597,0⟩,⟨3,195,2,3327894,3672314,7913688230,7787820968,0⟩,⟨3,199,2,3672315,4034643,0,0,0⟩,⟨0,213,2,4034644,4516733,13201117291,13045687821,0⟩,⟨0,218,2,4516734,4770000,0,0,0⟩]
private def mask_Up_9_1_23 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202125, 24143735, 8634395, 3419190775)
  | 3 => (157604, 17495966, 6124980, 2308066374)
  | 4 => (126224, 13454812, 4421466, 1715071148)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_23 : checkProfileFor 3301 true 23 9 1 ivs_Up_9_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_23) (mask := mask_Up_9_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => subst hi; exact hyWU_249.symm)
    (by intro i hi; unfold mask_Up_9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_23_3.symm | inr hi => subst hi; exact hst_Up_9_1_23_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_24_0 : statsWU 206 66 32 = (200970, 23904650, 8583784, 3369700180) := by decide +kernel
private theorem hst_Up_9_1_24_3 : statsWU 192 60 32 = (156643, 17310493, 6086695, 2272270085) := by decide +kernel
private theorem hst_Up_9_1_24_4 : statsWU 186 54 28 = (125440, 13308204, 4393368, 1687655452) := by decide +kernel
private def ivs_Up_9_1_24 : List AQInterval := [⟨4,190,2,3124095,3487105,1063239693,959616341,0⟩,⟨3,197,2,3487106,3853378,3589188230,3464465519,0⟩,⟨0,211,2,3853379,4299817,18325117291,18168331669,0⟩,⟨0,216,2,4299818,4757858,8896114442,8740693309,0⟩,⟨0,221,2,4757859,4770000,0,0,0⟩]
private def mask_Up_9_1_24 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200970, 23904650, 8583784, 3369700180)
  | 3 => (156643, 17310493, 6086695, 2272270085)
  | 4 => (125440, 13308204, 4393368, 1687655452)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_24 : checkProfileFor 3301 true 24 9 1 ivs_Up_9_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_24) (mask := mask_Up_9_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => subst hi; exact hyWU_249.symm)
    (by intro i hi; unfold mask_Up_9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_1_24_3.symm | inr hi => subst hi; exact hst_Up_9_1_24_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_25_0 : statsWU 205 66 32 = (199815, 23666720, 8533173, 3320686600) := by decide +kernel
private theorem hst_Up_9_1_25_3 : statsWU 191 60 32 = (155682, 17125981, 6048410, 2236843781) := by decide +kernel
private def ivs_Up_9_1_25 : List AQInterval := [⟨3,196,2,3255166,3709845,8344185770,8217227949,0⟩,⟨3,199,2,3709846,4013574,0,0,0⟩,⟨0,212,2,4013575,4430215,12260620150,12106574622,0⟩,⟨0,217,2,4430216,4770000,2806117291,2653439031,0⟩]
private def mask_Up_9_1_25 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_9_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199815, 23666720, 8533173, 3320686600)
  | 3 => (155682, 17125981, 6048410, 2236843781)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_25 : checkProfileFor 3301 true 25 9 1 ivs_Up_9_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_25) (mask := mask_Up_9_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_216.symm)
    (by intro i hi; unfold mask_Up_9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_25_0.symm | inr hi => subst hi; exact hst_Up_9_1_25_3.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_26_0 : statsWU 204 66 32 = (198660, 23429945, 8482562, 3272147725) := by decide +kernel
private theorem hst_Up_9_1_26_3 : statsWU 190 60 32 = (154721, 16942430, 6010125, 2201785540) := by decide +kernel
private def ivs_Up_9_1_26 : List AQInterval := [⟨3,197,2,3386237,3752399,8776183319,8648138115,0⟩,⟨3,200,2,3752400,4064335,0,0,0⟩,⟨0,213,2,4064336,4485185,13073617291,12918221566,0⟩,⟨0,218,2,4485186,4770000,0,0,0⟩]
private def mask_Up_9_1_26 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_9_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198660, 23429945, 8482562, 3272147725)
  | 3 => (154721, 16942430, 6010125, 2201785540)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_26 : checkProfileFor 3301 true 26 9 1 ivs_Up_9_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_26) (mask := mask_Up_9_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_216.symm)
    (by intro i hi; unfold mask_Up_9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_26_0.symm | inr hi => subst hi; exact hst_Up_9_1_26_3.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_27_0 : statsWU 203 66 32 = (197505, 23194325, 8431951, 3224081245) := by decide +kernel
private theorem hst_Up_9_1_27_3 : statsWU 189 60 32 = (153760, 16759840, 5971840, 2167093440) := by decide +kernel
private def ivs_Up_9_1_27 : List AQInterval := [⟨3,199,2,3517308,3929181,4451683319,4324782666,0⟩,⟨0,211,2,3929182,4264810,18121117291,17964385661,0⟩,⟨0,215,2,4264811,4672999,7876117291,7722097171,0⟩,⟨0,220,2,4673000,4770000,0,0,0⟩]
private def mask_Up_9_1_27 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_9_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (197505, 23194325, 8431951, 3224081245)
  | 3 => (153760, 16759840, 5971840, 2167093440)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_27 : checkProfileFor 3301 true 27 9 1 ivs_Up_9_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_27) (mask := mask_Up_9_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_216.symm)
    (by intro i hi; unfold mask_Up_9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_27_0.symm | inr hi => subst hi; exact hst_Up_9_1_27_3.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_28_0 : statsWU 202 66 32 = (196350, 22959860, 8381340, 3176484850) := by decide +kernel
private theorem hst_Up_9_1_28_3 : statsWU 188 60 32 = (152799, 16578211, 5933555, 2132765559) := by decide +kernel
private def ivs_Up_9_1_28 : List AQInterval := [⟨3,201,2,3648379,4096870,127183319,1427217,0⟩,⟨0,213,2,4096871,4464774,12923617291,12768261266,0⟩,⟨0,217,2,4464775,4770000,2678617291,2525972776,0⟩]
private def mask_Up_9_1_28 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_9_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (196350, 22959860, 8381340, 3176484850)
  | 3 => (152799, 16578211, 5933555, 2132765559)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_28 : checkProfileFor 3301 true 28 9 1 ivs_Up_9_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_28) (mask := mask_Up_9_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_216.symm)
    (by intro i hi; unfold mask_Up_9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_28_0.symm | inr hi => subst hi; exact hst_Up_9_1_28_3.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_29_0 : statsWU 201 66 32 = (195195, 22726550, 8330729, 3129356230) := by decide +kernel
private theorem hst_Up_9_1_29_3 : statsWU 187 60 32 = (151838, 16397543, 5895270, 2098799975) := by decide +kernel
private def ivs_Up_9_1_29 : List AQInterval := [⟨3,202,2,3779450,4131072,0,0,0⟩,⟨0,214,2,4131073,4589815,6899620150,6746993500,0⟩,⟨0,219,2,4589816,4770000,0,0,0⟩]
private def mask_Up_9_1_29 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_9_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (195195, 22726550, 8330729, 3129356230)
  | 3 => (151838, 16397543, 5895270, 2098799975)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_29 : checkProfileFor 3301 true 29 9 1 ivs_Up_9_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_29) (mask := mask_Up_9_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_216.symm)
    (by intro i hi; unfold mask_Up_9_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_29_0.symm | inr hi => subst hi; exact hst_Up_9_1_29_3.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_30_0 : statsWU 200 66 32 = (194040, 22494395, 8280118, 3082693075) := by decide +kernel
private theorem hst_Up_9_1_30_12 : statsWU 180 62 30 = (153450, 16101679, 6140108, 1990317769) := by decide +kernel
private def ivs_Up_9_1_30 : List AQInterval := [⟨12,199,2,3910521,4300237,2102683195,1976355016,0⟩,⟨0,216,2,4300238,4700391,8434114442,8278815585,0⟩,⟨0,220,2,4700392,4770000,0,0,0⟩]
private def mask_Up_9_1_30 (i : Nat) : Bool := (i == 0) || ((i == 12))
private def pSt_Up_9_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (194040, 22494395, 8280118, 3082693075)
  | 12 => (153450, 16101679, 6140108, 1990317769)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_30 : checkProfileFor 3301 true 30 9 1 ivs_Up_9_1_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_30) (mask := mask_Up_9_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_205.symm)
    (by intro i hi; unfold mask_Up_9_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_1_30_0.symm | inr hi => subst hi; exact hst_Up_9_1_30_12.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_31_0 : statsWU 199 66 32 = (192885, 22263395, 8229507, 3036493075) := by decide +kernel
private def ivs_Up_9_1_31 : List AQInterval := [⟨0,214,2,4041592,4493697,13337614442,13181017792,0⟩,⟨0,218,2,4493698,4770000,0,0,0⟩]
private def mask_Up_9_1_31 (i : Nat) : Bool := (i == 0)
private def pSt_Up_9_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (192885, 22263395, 8229507, 3036493075)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_31 : checkProfileFor 3301 true 31 9 1 ivs_Up_9_1_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_31) (mask := mask_Up_9_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Up_9_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_9_1_31_0.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_32_0 : statsWU 198 66 32 = (191730, 22033550, 8178896, 2990753920) := by decide +kernel
private def ivs_Up_9_1_32 : List AQInterval := [⟨0,215,2,4172663,4622694,7373617291,7219730166,0⟩,⟨0,220,2,4622695,4770000,0,0,0⟩]
private def mask_Up_9_1_32 (i : Nat) : Bool := (i == 0)
private def pSt_Up_9_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (191730, 22033550, 8178896, 2990753920)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_32 : checkProfileFor 3301 true 32 9 1 ivs_Up_9_1_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_32) (mask := mask_Up_9_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Up_9_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_9_1_32_0.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_33_0 : statsWU 197 66 32 = (190575, 21804860, 8128285, 2945473300) := by decide +kernel
private def ivs_Up_9_1_33 : List AQInterval := [⟨0,217,2,4303734,4770000,2176117291,2023605771,0⟩]
private def mask_Up_9_1_33 (i : Nat) : Bool := (i == 0)
private def pSt_Up_9_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (190575, 21804860, 8128285, 2945473300)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_33 : checkProfileFor 3301 true 33 9 1 ivs_Up_9_1_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_33) (mask := mask_Up_9_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Up_9_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_9_1_33_0.symm)
    (by decide +kernel)

private theorem hst_Up_9_1_34_0 : statsWU 196 66 32 = (189420, 21577325, 8077674, 2900648905) := by decide +kernel
private def ivs_Up_9_1_34 : List AQInterval := [⟨0,218,2,4434805,4770000,2762614442,2608816642,0⟩]
private def mask_Up_9_1_34 (i : Nat) : Bool := (i == 0)
private def pSt_Up_9_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (189420, 21577325, 8077674, 2900648905)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_1_34 : checkProfileFor 3301 true 34 9 1 ivs_Up_9_1_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_1) (ySt := yStLit) (pSt := pSt_Up_9_1_34) (mask := mask_Up_9_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Up_9_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_9_1_34_0.symm)
    (by decide +kernel)

theorem groupUp_9_1_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 9 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_Up_9_1_8, hpr_Up_9_1_8⟩
  | 9 => exact ⟨ivs_Up_9_1_9, hpr_Up_9_1_9⟩
  | 10 => exact ⟨ivs_Up_9_1_10, hpr_Up_9_1_10⟩
  | 11 => exact ⟨ivs_Up_9_1_11, hpr_Up_9_1_11⟩
  | 12 => exact ⟨ivs_Up_9_1_12, hpr_Up_9_1_12⟩
  | 13 => exact ⟨ivs_Up_9_1_13, hpr_Up_9_1_13⟩
  | 14 => exact ⟨ivs_Up_9_1_14, hpr_Up_9_1_14⟩
  | 15 => exact ⟨ivs_Up_9_1_15, hpr_Up_9_1_15⟩
  | 16 => exact ⟨ivs_Up_9_1_16, hpr_Up_9_1_16⟩
  | 17 => exact ⟨ivs_Up_9_1_17, hpr_Up_9_1_17⟩
  | 18 => exact ⟨ivs_Up_9_1_18, hpr_Up_9_1_18⟩
  | 19 => exact ⟨ivs_Up_9_1_19, hpr_Up_9_1_19⟩
  | 20 => exact ⟨ivs_Up_9_1_20, hpr_Up_9_1_20⟩
  | 21 => exact ⟨ivs_Up_9_1_21, hpr_Up_9_1_21⟩
  | 22 => exact ⟨ivs_Up_9_1_22, hpr_Up_9_1_22⟩
  | 23 => exact ⟨ivs_Up_9_1_23, hpr_Up_9_1_23⟩
  | 24 => exact ⟨ivs_Up_9_1_24, hpr_Up_9_1_24⟩
  | 25 => exact ⟨ivs_Up_9_1_25, hpr_Up_9_1_25⟩
  | 26 => exact ⟨ivs_Up_9_1_26, hpr_Up_9_1_26⟩
  | 27 => exact ⟨ivs_Up_9_1_27, hpr_Up_9_1_27⟩
  | 28 => exact ⟨ivs_Up_9_1_28, hpr_Up_9_1_28⟩
  | 29 => exact ⟨ivs_Up_9_1_29, hpr_Up_9_1_29⟩
  | 30 => exact ⟨ivs_Up_9_1_30, hpr_Up_9_1_30⟩
  | 31 => exact ⟨ivs_Up_9_1_31, hpr_Up_9_1_31⟩
  | 32 => exact ⟨ivs_Up_9_1_32, hpr_Up_9_1_32⟩
  | 33 => exact ⟨ivs_Up_9_1_33, hpr_Up_9_1_33⟩
  | 34 => exact ⟨ivs_Up_9_1_34, hpr_Up_9_1_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
