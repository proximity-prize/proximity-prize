import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Lo_7_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (yB168, yT168)
  | 5 => (yB239, yT239)
  | 7 => (yB192, yT192)
  | 9 => (yB268, yT268)
  | 11 => (yB268, yT268)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo_7_1_6_2 : statsWU 211 68 33 = (217872, 26564370, 9587626, 3836306598) := by decide +kernel
private theorem hst_Lo_7_1_6_5 : statsWU 204 56 28 = (148857, 17208542, 5415634, 2388397950) := by decide +kernel
private theorem hst_Lo_7_1_6_9 : statsWU 189 51 24 = (115150, 12308800, 3808350, 1582124250) := by decide +kernel
private def ivs_Lo_7_1_6 : List AQInterval := [⟨5,175,4,776219,1022373,0,0,0⟩,⟨5,177,4,1022374,1059698,0,0,0⟩,⟨9,161,3,1059699,1211946,46735692488,46608971676,0⟩,⟨9,163,3,1211947,1371696,34815695104,34691195904,0⟩,⟨9,166,3,1371697,1563750,23615695104,23492307504,0⟩,⟨5,180,3,1563751,1759234,38915611095,38757353397,0⟩,⟨5,183,3,1759235,1946209,25459611095,25302688905,0⟩,⟨5,187,3,1946210,2163371,13039607990,12882685800,0⟩,⟨5,190,3,2163372,2326489,0,0,0⟩,⟨2,198,3,2326490,2531044,68899456695,68676926285,0⟩,⟨2,160,0,2531045,3970000,0,0,0⟩]
private def mask_Lo_7_1_6 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_7_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (217872, 26564370, 9587626, 3836306598)
  | 5 => (148857, 17208542, 5415634, 2388397950)
  | 9 => (115150, 12308800, 3808350, 1582124250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_6 : checkProfileFor 2550 false 6 7 1 ivs_Lo_7_1_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_6) (mask := mask_Lo_7_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_239.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Lo_7_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_1_6_5.symm | inr hi => subst hi; exact hst_Lo_7_1_6_9.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_7_2 : statsWU 210 68 33 = (216648, 26306106, 9532359, 3781812894) := by decide +kernel
private theorem hst_Lo_7_1_7_5 : statsWU 203 56 28 = (148016, 17036978, 5384372, 2353398894) := by decide +kernel
private theorem hst_Lo_7_1_7_9 : statsWU 188 51 24 = (114450, 12176500, 3784700, 1557119550) := by decide +kernel
private def ivs_Lo_7_1_7 : List AQInterval := [⟨5,178,4,907290,1064547,0,0,0⟩,⟨9,161,3,1064548,1208665,46711692488,46584974058,0⟩,⟨9,163,3,1208666,1368895,34811695104,34687196301,0⟩,⟨9,166,3,1368896,1561335,23615695104,23492307504,0⟩,⟨5,180,3,1561336,1756312,38915611095,38757353397,0⟩,⟨5,183,3,1756313,1943518,25459611095,25302688905,0⟩,⟨5,187,3,1943519,2160672,13039607990,12882685800,0⟩,⟨5,190,3,2160673,2323765,0,0,0⟩,⟨2,198,3,2323766,2490250,68767456695,68544939386,0⟩,⟨2,201,3,2490251,2711648,49315456695,49094869997,0⟩,⟨2,160,0,2711649,3970000,0,0,0⟩]
private def mask_Lo_7_1_7 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_7_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (216648, 26306106, 9532359, 3781812894)
  | 5 => (148016, 17036978, 5384372, 2353398894)
  | 9 => (114450, 12176500, 3784700, 1557119550)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_7 : checkProfileFor 2550 false 7 7 1 ivs_Lo_7_1_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_7) (mask := mask_Lo_7_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_239.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Lo_7_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_7_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_1_7_5.symm | inr hi => subst hi; exact hst_Lo_7_1_7_9.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_8_2 : statsWU 209 68 33 = (215424, 26049066, 9477092, 3727834494) := by decide +kernel
private theorem hst_Lo_7_1_8_5 : statsWU 202 56 28 = (147175, 16866255, 5353110, 2318742125) := by decide +kernel
private theorem hst_Lo_7_1_8_7 : statsWU 202 64 30 = (185535, 21608860, 7674515, 2985655260) := by decide +kernel
private theorem hst_Lo_7_1_8_9 : statsWU 187 51 24 = (113750, 12044900, 3761050, 1532378750) := by decide +kernel
private def ivs_Lo_7_1_8 : List AQInterval := [⟨5,181,4,1038361,1072948,0,0,0⟩,⟨9,162,3,1072949,1252408,47371689881,47243870967,0⟩,⟨9,164,3,1252409,1413502,35511692488,35386085658,0⟩,⟨9,167,3,1413503,1602907,24335692488,24211194876,0⟩,⟨5,181,3,1602908,1798428,39935607990,39776016372,0⟩,⟨5,184,3,1798429,2026788,10035617331,9882701665,0⟩,⟨5,188,3,2026789,2235736,0,0,0⟩,⟨5,191,3,2235737,2358543,0,0,0⟩,⟨7,194,3,2358544,2593414,20575534264,20388594904,0⟩,⟨2,203,3,2593415,2847674,27123460915,26906752113,0⟩,⟨2,160,0,2847675,3970000,0,0,0⟩]
private def mask_Lo_7_1_8 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_7_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (215424, 26049066, 9477092, 3727834494)
  | 5 => (147175, 16866255, 5353110, 2318742125)
  | 7 => (185535, 21608860, 7674515, 2985655260)
  | 9 => (113750, 12044900, 3761050, 1532378750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_8 : checkProfileFor 2550 false 8 7 1 ivs_Lo_7_1_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_8) (mask := mask_Lo_7_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_239.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Lo_7_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_8_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_1_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_1_8_7.symm | inr hi => subst hi; exact hst_Lo_7_1_8_9.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_9_2 : statsWU 208 68 33 = (214200, 25793250, 9421825, 3674368950) := by decide +kernel
private theorem hst_Lo_7_1_9_5 : statsWU 201 56 28 = (146334, 16696373, 5321848, 2284425961) := by decide +kernel
private theorem hst_Lo_7_1_9_7 : statsWU 201 64 30 = (184450, 21389690, 7628480, 2941382920) := by decide +kernel
private theorem hst_Lo_7_1_9_9 : statsWU 186 51 24 = (113050, 11914000, 3737400, 1507900450) := by decide +kernel
private def ivs_Lo_7_1_9 : List AQInterval := [⟨9,165,3,1169432,1453765,36171689881,36044982567,0⟩,⟨9,167,3,1453766,1641187,11035700359,10915647559,0⟩,⟨5,181,3,1641188,1841727,23491617331,23337366157,0⟩,⟨5,185,3,1841728,2071655,11003614209,10849363035,0⟩,⟨5,189,3,2071656,2276996,0,0,0⟩,⟨5,192,3,2276997,2388052,0,0,0⟩,⟨7,194,3,2388053,2589906,20531534264,20344599271,0⟩,⟨2,203,3,2589907,2844332,27027460915,26810761641,0⟩,⟨2,207,3,2844333,3074716,10147456695,9930757421,0⟩,⟨2,160,0,3074717,3970000,0,0,0⟩]
private def mask_Lo_7_1_9 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_7_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (214200, 25793250, 9421825, 3674368950)
  | 5 => (146334, 16696373, 5321848, 2284425961)
  | 7 => (184450, 21389690, 7628480, 2941382920)
  | 9 => (113050, 11914000, 3737400, 1507900450)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_9 : checkProfileFor 2550 false 9 7 1 ivs_Lo_7_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_9) (mask := mask_Lo_7_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_239.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Lo_7_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_1_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_1_9_7.symm | inr hi => subst hi; exact hst_Lo_7_1_9_9.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_10_2 : statsWU 207 68 33 = (212976, 25538658, 9366558, 3621413814) := by decide +kernel
private theorem hst_Lo_7_1_10_5 : statsWU 200 56 28 = (145493, 16527332, 5290586, 2250448720) := by decide +kernel
private theorem hst_Lo_7_1_10_7 : statsWU 200 64 30 = (183365, 21171605, 7582445, 2897547835) := by decide +kernel
private def ivs_Lo_7_1_10 : List AQInterval := [⟨7,188,4,1300503,1484189,3351356414,3095520086,0⟩,⟨5,179,3,1484190,1697340,37899614209,37742693607,0⟩,⟨5,182,3,1697341,1889375,24455614209,24300027924,0⟩,⟨5,186,3,1889376,2112803,11999611095,11844024810,0⟩,⟨5,190,3,2112804,2315844,0,0,0⟩,⟨7,193,3,2315845,2477692,41811526681,41619469197,0⟩,⟨7,196,3,2477693,2678836,24623526681,24433175106,0⟩,⟨2,204,3,2678837,2884873,29427456695,29208843881,0⟩,⟨2,208,3,2884874,3134416,0,0,0⟩,⟨2,160,0,3134417,3970000,0,0,0⟩]
private def mask_Lo_7_1_10 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_7_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (212976, 25538658, 9366558, 3621413814)
  | 5 => (145493, 16527332, 5290586, 2250448720)
  | 7 => (183365, 21171605, 7582445, 2897547835)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_10 : checkProfileFor 2550 false 10 7 1 ivs_Lo_7_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_10) (mask := mask_Lo_7_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_239.symm | inr hi => subst hi; exact hyWU_192.symm)
    (by intro i hi; unfold mask_Lo_7_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_1_10_5.symm | inr hi => subst hi; exact hst_Lo_7_1_10_7.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_11_2 : statsWU 206 68 33 = (211752, 25285290, 9311291, 3568966638) := by decide +kernel
private theorem hst_Lo_7_1_11_5 : statsWU 199 56 28 = (144652, 16359132, 5259324, 2216808720) := by decide +kernel
private theorem hst_Lo_7_1_11_7 : statsWU 199 64 30 = (182280, 20954605, 7536410, 2854147835) := by decide +kernel
private def ivs_Lo_7_1_11 : List AQInterval := [⟨5,179,3,1431574,1633303,54103604895,53941378388,0⟩,⟨5,181,3,1633304,1836530,23487617331,23333366554,0⟩,⟨5,185,3,1836531,2066438,10999614209,10845363432,0⟩,⟨5,189,3,2066439,2271840,0,0,0⟩,⟨5,192,3,2271841,2382005,0,0,0⟩,⟨7,194,3,2382006,2582719,20367534264,20180615548,0⟩,⟨2,202,3,2582720,2788427,24267465154,24052722693,0⟩,⟨2,206,3,2788428,3026961,7311460915,7096718454,0⟩,⟨2,210,3,3026962,3220347,0,0,0⟩,⟨2,195,2,3220348,3822617,157647639199,157488754638,0⟩,⟨2,162,0,3822618,3970000,0,0,0⟩]
private def mask_Lo_7_1_11 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_7_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (211752, 25285290, 9311291, 3568966638)
  | 5 => (144652, 16359132, 5259324, 2216808720)
  | 7 => (182280, 20954605, 7536410, 2854147835)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_11 : checkProfileFor 2550 false 11 7 1 ivs_Lo_7_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_11) (mask := mask_Lo_7_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_239.symm | inr hi => subst hi; exact hyWU_192.symm)
    (by intro i hi; unfold mask_Lo_7_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_1_11_5.symm | inr hi => subst hi; exact hst_Lo_7_1_11_7.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_12_2 : statsWU 205 68 33 = (210528, 25033146, 9256024, 3517024974) := by decide +kernel
private theorem hst_Lo_7_1_12_5 : statsWU 198 56 28 = (143811, 16191773, 5228062, 2183504279) := by decide +kernel
private theorem hst_Lo_7_1_12_7 : statsWU 198 64 30 = (181195, 20738690, 7490375, 2811180750) := by decide +kernel
private def ivs_Lo_7_1_12 : List AQInterval := [⟨5,182,3,1562645,1828680,40647604895,40486713896,0⟩,⟨5,185,3,1828681,2063909,10987614209,10833364623,0⟩,⟨5,189,3,2063910,2269296,0,0,0⟩,⟨5,192,3,2269297,2379044,0,0,0⟩,⟨7,194,3,2379045,2578628,20235534264,20048628649,0⟩,⟨2,202,3,2578629,2785078,24095465154,23880739764,0⟩,⟨2,206,3,2785079,3023906,7139460915,6924735525,0⟩,⟨2,210,3,3023907,3216831,0,0,0⟩,⟨2,214,3,3216832,3374269,0,0,0⟩,⟨2,197,2,3374270,3970000,142959639199,142802212422,0⟩]
private def mask_Lo_7_1_12 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_7_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (210528, 25033146, 9256024, 3517024974)
  | 5 => (143811, 16191773, 5228062, 2183504279)
  | 7 => (181195, 20738690, 7490375, 2811180750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_12 : checkProfileFor 2550 false 12 7 1 ivs_Lo_7_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_12) (mask := mask_Lo_7_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_239.symm | inr hi => subst hi; exact hyWU_192.symm)
    (by intro i hi; unfold mask_Lo_7_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_1_12_5.symm | inr hi => subst hi; exact hst_Lo_7_1_12_7.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_13_2 : statsWU 204 68 33 = (209304, 24782226, 9200757, 3465586374) := by decide +kernel
private theorem hst_Lo_7_1_13_5 : statsWU 197 56 28 = (142970, 16025255, 5196800, 2150533715) := by decide +kernel
private theorem hst_Lo_7_1_13_7 : statsWU 197 64 30 = (180110, 20523860, 7444340, 2768644410) := by decide +kernel
private def ivs_Lo_7_1_13 : List AQInterval := [⟨5,184,3,1693716,1971423,26247607990,26089374906,0⟩,⟨5,187,3,1971424,2176599,0,0,0⟩,⟨5,191,3,2176600,2345287,0,0,0⟩,⟨7,193,3,2345288,2518906,18139538080,17954355445,0⟩,⟨2,201,3,2518907,2726425,21539469411,21326687733,0⟩,⟨2,205,3,2726426,2974898,4511465154,4298683476,0⟩,⟨2,209,3,2974899,3169644,0,0,0⟩,⟨2,213,3,3169645,3333940,0,0,0⟩,⟨2,216,3,3333941,3421468,0,0,0⟩,⟨2,197,2,3421469,3970000,121603644851,121450581501,0⟩]
private def mask_Lo_7_1_13 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_7_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (209304, 24782226, 9200757, 3465586374)
  | 5 => (142970, 16025255, 5196800, 2150533715)
  | 7 => (180110, 20523860, 7444340, 2768644410)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_13 : checkProfileFor 2550 false 13 7 1 ivs_Lo_7_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_13) (mask := mask_Lo_7_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_239.symm | inr hi => subst hi; exact hyWU_192.symm)
    (by intro i hi; unfold mask_Lo_7_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_1_13_5.symm | inr hi => subst hi; exact hst_Lo_7_1_13_7.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_14_2 : statsWU 203 68 33 = (208080, 24532530, 9145490, 3414648390) := by decide +kernel
private theorem hst_Lo_7_1_14_5 : statsWU 196 56 28 = (142129, 15859578, 5165538, 2117895346) := by decide +kernel
private theorem hst_Lo_7_1_14_7 : statsWU 196 64 30 = (179025, 20310115, 7398305, 2726536645) := by decide +kernel
private theorem hst_Lo_7_1_14_11 : statsWU 166 51 24 = (99050, 9443000, 3264400, 1071303450) := by decide +kernel
private def ivs_Lo_7_1_14 : List AQInterval := [⟨5,186,3,1824787,2103072,11851611095,11696039499,0⟩,⟨5,189,3,2103073,2264197,0,0,0⟩,⟨5,192,3,2264198,2373170,0,0,0⟩,⟨7,194,3,2373171,2570452,19847534264,19660667158,0⟩,⟨2,202,3,2570453,2778080,23611465154,23396787801,0⟩,⟨2,206,3,2778081,3017523,6655460915,6440783562,0⟩,⟨2,210,3,3017524,3209450,0,0,0⟩,⟨2,214,3,3209451,3364528,0,0,0⟩,⟨11,169,2,3364529,3600236,12111817178,12038034728,0⟩,⟨2,199,2,3600237,3970000,106915644851,106764039285,0⟩]
private def mask_Lo_7_1_14 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 11))))
private def pSt_Lo_7_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (208080, 24532530, 9145490, 3414648390)
  | 5 => (142129, 15859578, 5165538, 2117895346)
  | 7 => (179025, 20310115, 7398305, 2726536645)
  | 11 => (99050, 9443000, 3264400, 1071303450)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_14 : checkProfileFor 2550 false 14 7 1 ivs_Lo_7_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_14) (mask := mask_Lo_7_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_239.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Lo_7_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_14_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_1_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_1_14_7.symm | inr hi => subst hi; exact hst_Lo_7_1_14_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_15_2 : statsWU 202 68 33 = (206856, 24284058, 9090223, 3364208574) := by decide +kernel
private theorem hst_Lo_7_1_15_5 : statsWU 195 56 28 = (141288, 15694742, 5134276, 2085587490) := by decide +kernel
private theorem hst_Lo_7_1_15_7 : statsWU 195 64 30 = (177940, 20097455, 7352270, 2684855285) := by decide +kernel
private theorem hst_Lo_7_1_15_11 : statsWU 165 51 24 = (98350, 9326800, 3240750, 1052014250) := by decide +kernel
private def ivs_Lo_7_1_15 : List AQInterval := [⟨5,188,3,1955858,2177976,13563604895,13405401983,0⟩,⟨5,191,3,2177977,2339518,0,0,0⟩,⟨7,193,3,2339519,2510291,17751538080,17566393954,0⟩,⟨7,196,3,2510292,2710752,607538080,424095496,0⟩,⟨2,205,3,2710753,2968250,4027465154,3814731513,0⟩,⟨2,209,3,2968251,3162343,0,0,0⟩,⟨2,213,3,3162344,3323096,0,0,0⟩,⟨2,215,3,3323097,3387444,0,0,0⟩,⟨11,169,2,3387445,3595948,12111817178,12038034728,0⟩,⟨2,199,2,3595949,3970000,106875644851,106724043255,0⟩]
private def mask_Lo_7_1_15 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 11))))
private def pSt_Lo_7_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (206856, 24284058, 9090223, 3364208574)
  | 5 => (141288, 15694742, 5134276, 2085587490)
  | 7 => (177940, 20097455, 7352270, 2684855285)
  | 11 => (98350, 9326800, 3240750, 1052014250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_15 : checkProfileFor 2550 false 15 7 1 ivs_Lo_7_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_15) (mask := mask_Lo_7_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_239.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Lo_7_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_15_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_1_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_1_15_7.symm | inr hi => subst hi; exact hst_Lo_7_1_15_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_16_2 : statsWU 201 68 33 = (205632, 24036810, 9034956, 3314264478) := by decide +kernel
private theorem hst_Lo_7_1_16_5 : statsWU 194 56 28 = (140447, 15530747, 5103014, 2053608465) := by decide +kernel
private theorem hst_Lo_7_1_16_7 : statsWU 194 64 30 = (176855, 19885880, 7306235, 2643598160) := by decide +kernel
private theorem hst_Lo_7_1_16_11 : statsWU 164 51 24 = (97650, 9211300, 3217100, 1032956750) := by decide +kernel
private def ivs_Lo_7_1_16 : List AQInterval := [⟨5,191,3,2086929,2336423,107604895,0,0⟩,⟨7,193,3,2336424,2505860,17483538080,17298420553,0⟩,⟨7,196,3,2505861,2658113,22807526681,22617355344,0⟩,⟨2,204,3,2658114,2866619,27259456695,27041059055,0⟩,⟨2,207,3,2866620,3053654,8199456695,7982950760,0⟩,⟨2,211,3,3053655,3241600,0,0,0⟩,⟨2,214,3,3241601,3352048,0,0,0⟩,⟨11,169,2,3352049,3591749,12107817178,12034035125,0⟩,⟨11,172,2,3591750,3855452,0,0,0⟩,⟨2,202,2,3855453,3970000,95487642019,95336046378,0⟩]
private def mask_Lo_7_1_16 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 11))))
private def pSt_Lo_7_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (205632, 24036810, 9034956, 3314264478)
  | 5 => (140447, 15530747, 5103014, 2053608465)
  | 7 => (176855, 19885880, 7306235, 2643598160)
  | 11 => (97650, 9211300, 3217100, 1032956750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_16 : checkProfileFor 2550 false 16 7 1 ivs_Lo_7_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_16) (mask := mask_Lo_7_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_239.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Lo_7_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_16_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_1_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_1_16_7.symm | inr hi => subst hi; exact hst_Lo_7_1_16_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_17_2 : statsWU 200 68 33 = (204408, 23790786, 8979689, 3264813654) := by decide +kernel
private theorem hst_Lo_7_1_17_7 : statsWU 193 64 30 = (175770, 19675390, 7260200, 2602763100) := by decide +kernel
private theorem hst_Lo_7_1_17_11 : statsWU 163 51 24 = (96950, 9096500, 3193450, 1014129550) := by decide +kernel
private def ivs_Lo_7_1_17 : List AQInterval := [⟨7,193,3,2218000,2445405,39043526681,38851743921,0⟩,⟨7,195,3,2445406,2608574,20579530464,20391082107,0⟩,⟨2,203,3,2608575,2817059,24555460915,24339006987,0⟩,⟨2,206,3,2817060,3007829,5495460915,5280898692,0⟩,⟨2,210,3,3007830,3195840,0,0,0⟩,⟨2,213,3,3195841,3310711,0,0,0⟩,⟨2,215,3,3310712,3373853,0,0,0⟩,⟨11,169,2,3373854,3587654,12095817178,12022036316,0⟩,⟨11,172,2,3587655,3851607,0,0,0⟩,⟨2,201,2,3851608,3970000,92127644851,91977506994,0⟩]
private def mask_Lo_7_1_17 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_7_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (204408, 23790786, 8979689, 3264813654)
  | 7 => (175770, 19675390, 7260200, 2602763100)
  | 11 => (96950, 9096500, 3193450, 1014129550)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_17 : checkProfileFor 2550 false 17 7 1 ivs_Lo_7_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_17) (mask := mask_Lo_7_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Lo_7_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_17_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_1_17_7.symm | inr hi => subst hi; exact hst_Lo_7_1_17_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_18_2 : statsWU 199 68 33 = (203184, 23545986, 8924422, 3215853654) := by decide +kernel
private theorem hst_Lo_7_1_18_7 : statsWU 192 64 30 = (174685, 19465985, 7214165, 2562347935) := by decide +kernel
private theorem hst_Lo_7_1_18_11 : statsWU 162 51 24 = (96250, 8982400, 3169800, 995531250) := by decide +kernel
private def ivs_Lo_7_1_18 : List AQInterval := [⟨7,196,3,2349071,2650198,21683526681,21493466901,0⟩,⟨2,204,3,2650199,2859311,25975456695,25757186492,0⟩,⟨2,207,3,2859312,3047276,7075456695,6859062317,0⟩,⟨2,211,3,3047277,3230227,0,0,0⟩,⟨2,214,3,3230228,3334992,0,0,0⟩,⟨11,169,2,3334993,3583680,12071817178,11998038698,0⟩,⟨11,172,2,3583681,3819447,5191815458,5118036978,0⟩,⟨7,196,2,3819448,3970000,65031690778,64902475218,0⟩]
private def mask_Lo_7_1_18 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_7_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (203184, 23545986, 8924422, 3215853654)
  | 7 => (174685, 19465985, 7214165, 2562347935)
  | 11 => (96250, 8982400, 3169800, 995531250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_18 : checkProfileFor 2550 false 18 7 1 ivs_Lo_7_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_18) (mask := mask_Lo_7_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Lo_7_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_18_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_1_18_7.symm | inr hi => subst hi; exact hst_Lo_7_1_18_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_19_2 : statsWU 198 68 33 = (201960, 23302410, 8869155, 3167382030) := by decide +kernel
private theorem hst_Lo_7_1_19_7 : statsWU 191 64 30 = (173600, 19257665, 7168130, 2522350495) := by decide +kernel
private theorem hst_Lo_7_1_19_11 : statsWU 161 51 24 = (95550, 8869000, 3146150, 977160450) := by decide +kernel
private def ivs_Lo_7_1_19 : List AQInterval := [⟨7,197,3,2480142,2686244,22527522916,22335884664,0⟩,⟨2,204,3,2686245,2855428,25203456695,24985263113,0⟩,⟨2,207,3,2855429,3043904,6391456695,6175130204,0⟩,⟨2,210,3,3043905,3184562,0,0,0⟩,⟨2,213,3,3184563,3294581,0,0,0⟩,⟨11,168,2,3294582,3516014,10583818906,10510874126,0⟩,⟨11,171,2,3516015,3764821,3671817178,3598872398,0⟩,⟨7,195,2,3764822,3970000,62207693327,62079770002,0⟩]
private def mask_Lo_7_1_19 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_7_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (201960, 23302410, 8869155, 3167382030)
  | 7 => (173600, 19257665, 7168130, 2522350495)
  | 11 => (95550, 8869000, 3146150, 977160450)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_19 : checkProfileFor 2550 false 19 7 1 ivs_Lo_7_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_19) (mask := mask_Lo_7_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Lo_7_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_19_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_1_19_7.symm | inr hi => subst hi; exact hst_Lo_7_1_19_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_20_2 : statsWU 197 68 33 = (200736, 23060058, 8813888, 3119396334) := by decide +kernel
private theorem hst_Lo_7_1_20_7 : statsWU 190 64 30 = (172515, 19050430, 7122095, 2482768610) := by decide +kernel
private theorem hst_Lo_7_1_20_11 : statsWU 160 51 24 = (94850, 8756300, 3122500, 959015750) := by decide +kernel
private def ivs_Lo_7_1_20 : List AQInterval := [⟨2,205,3,2611213,2892751,26159452495,25939496630,0⟩,⟨2,208,3,2892752,3094190,0,0,0⟩,⟨2,211,3,3094191,3217092,0,0,0⟩,⟨2,214,3,3217093,3314058,0,0,0⟩,⟨11,169,2,3314059,3576081,11971817178,11898048623,0⟩,⟨11,172,2,3576082,3812087,5091815458,5018046903,0⟩,⟨7,196,2,3812088,3970000,64887690778,64758489510,0⟩]
private def mask_Lo_7_1_20 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_7_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (200736, 23060058, 8813888, 3119396334)
  | 7 => (172515, 19050430, 7122095, 2482768610)
  | 11 => (94850, 8756300, 3122500, 959015750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_20 : checkProfileFor 2550 false 20 7 1 ivs_Lo_7_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_20) (mask := mask_Lo_7_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Lo_7_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_20_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_1_20_7.symm | inr hi => subst hi; exact hst_Lo_7_1_20_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_21_2 : statsWU 196 68 33 = (199512, 22818930, 8758621, 3071894118) := by decide +kernel
private theorem hst_Lo_7_1_21_7 : statsWU 189 64 30 = (171430, 18844280, 7076060, 2443600110) := by decide +kernel
private theorem hst_Lo_7_1_21_11 : statsWU 159 51 24 = (94150, 8644300, 3098850, 941095750) := by decide +kernel
private def ivs_Lo_7_1_21 : List AQInterval := [⟨2,207,3,2742284,3036564,4755456695,4539292577,0⟩,⟨2,210,3,3036565,3171522,0,0,0⟩,⟨2,213,3,3171523,3274163,0,0,0⟩,⟨11,168,2,3274164,3508082,10483818906,10410884051,0⟩,⟨11,171,2,3508083,3757201,3571817178,3498882323,0⟩,⟨11,174,2,3757202,3952871,0,0,0⟩,⟨7,197,2,3952872,3970000,49127693327,49001068192,0⟩]
private def mask_Lo_7_1_21 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_7_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (199512, 22818930, 8758621, 3071894118)
  | 7 => (171430, 18844280, 7076060, 2443600110)
  | 11 => (94150, 8644300, 3098850, 941095750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_21 : checkProfileFor 2550 false 21 7 1 ivs_Lo_7_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_21) (mask := mask_Lo_7_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Lo_7_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_21_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_1_21_7.symm | inr hi => subst hi; exact hst_Lo_7_1_21_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_22_2 : statsWU 195 68 33 = (198288, 22579026, 8703354, 3024872934) := by decide +kernel
private theorem hst_Lo_7_1_22_11 : statsWU 158 51 24 = (93450, 8533000, 3075200, 923399050) := by decide +kernel
private def ivs_Lo_7_1_22 : List AQInterval := [⟨2,209,3,2873355,3124379,0,0,0⟩,⟨2,212,3,3124380,3232223,0,0,0⟩,⟨11,168,2,3232224,3504192,10399818906,10326892388,0⟩,⟨11,171,2,3504193,3753523,3487817178,3414890660,0⟩,⟨11,174,2,3753524,3948493,0,0,0⟩,⟨2,202,2,3948494,3970000,73787647695,73640459151,0⟩]
private def mask_Lo_7_1_22 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_7_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198288, 22579026, 8703354, 3024872934)
  | 11 => (93450, 8533000, 3075200, 923399050)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_22 : checkProfileFor 2550 false 22 7 1 ivs_Lo_7_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_22) (mask := mask_Lo_7_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Lo_7_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_22_2.symm | inr hi => subst hi; exact hst_Lo_7_1_22_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_23_2 : statsWU 194 68 33 = (197064, 22340346, 8648087, 2978330334) := by decide +kernel
private theorem hst_Lo_7_1_23_11 : statsWU 157 51 24 = (92750, 8422400, 3051550, 905924250) := by decide +kernel
private def ivs_Lo_7_1_23 : List AQInterval := [⟨2,213,3,3004426,3244424,0,0,0⟩,⟨11,168,2,3244425,3499580,10287818906,10214903504,0⟩,⟨11,171,2,3499581,3749888,3375817178,3302901776,0⟩,⟨11,174,2,3749889,3943255,0,0,0⟩,⟨2,202,2,3943256,3970000,73607647695,73460477016,0⟩]
private def mask_Lo_7_1_23 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_7_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (197064, 22340346, 8648087, 2978330334)
  | 11 => (92750, 8422400, 3051550, 905924250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_23 : checkProfileFor 2550 false 23 7 1 ivs_Lo_7_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_23) (mask := mask_Lo_7_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Lo_7_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_23_2.symm | inr hi => subst hi; exact hst_Lo_7_1_23_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_24_2 : statsWU 193 68 33 = (195840, 22102890, 8592820, 2932263870) := by decide +kernel
private theorem hst_Lo_7_1_24_11 : statsWU 156 51 24 = (92050, 8312500, 3027900, 888669950) := by decide +kernel
private def ivs_Lo_7_1_24 : List AQInterval := [⟨2,215,3,3135497,3238152,0,0,0⟩,⟨11,168,2,3238153,3494642,10143818906,10070917796,0⟩,⟨11,171,2,3494643,3746252,3231817178,3158916068,0⟩,⟨11,174,2,3746253,3937678,0,0,0⟩,⟨2,202,2,3937679,3970000,93807642019,93656213118,0⟩]
private def mask_Lo_7_1_24 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_7_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (195840, 22102890, 8592820, 2932263870)
  | 11 => (92050, 8312500, 3027900, 888669950)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_24 : checkProfileFor 2550 false 24 7 1 ivs_Lo_7_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_24) (mask := mask_Lo_7_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Lo_7_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_24_2.symm | inr hi => subst hi; exact hst_Lo_7_1_24_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_25_2 : statsWU 192 68 33 = (194616, 21866658, 8537553, 2886671094) := by decide +kernel
private theorem hst_Lo_7_1_25_11 : statsWU 155 51 24 = (91350, 8203300, 3004250, 871634750) := by decide +kernel
private def ivs_Lo_7_1_25 : List AQInterval := [⟨11,168,2,3266568,3489547,9963818906,9890935661,0⟩,⟨11,171,2,3489548,3742571,3051817178,2978933933,0⟩,⟨11,174,2,3742572,3931679,0,0,0⟩,⟨2,202,2,3931680,3970000,93387642019,93236254803,0⟩]
private def mask_Lo_7_1_25 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_7_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (194616, 21866658, 8537553, 2886671094)
  | 11 => (91350, 8203300, 3004250, 871634750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_25 : checkProfileFor 2550 false 25 7 1 ivs_Lo_7_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_25) (mask := mask_Lo_7_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Lo_7_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_25_2.symm | inr hi => subst hi; exact hst_Lo_7_1_25_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_26_11 : statsWU 154 51 24 = (90650, 8094800, 2980600, 854817250) := by decide +kernel
private def ivs_Lo_7_1_26 : List AQInterval := [⟨11,170,2,3397639,3607739,12175815458,12101343816,0⟩,⟨11,172,2,3607740,3813460,0,0,0⟩,⟨11,175,2,3813461,3970000,0,0,0⟩]
private def mask_Lo_7_1_26 (i : Nat) : Bool := (i == 11)
private def pSt_Lo_7_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (90650, 8094800, 2980600, 854817250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_26 : checkProfileFor 2550 false 26 7 1 ivs_Lo_7_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_26) (mask := mask_Lo_7_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Lo_7_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_7_1_26_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_27_2 : statsWU 190 68 33 = (192168, 21397866, 8427019, 2796896814) := by decide +kernel
private theorem hst_Lo_7_1_27_11 : statsWU 153 51 24 = (89950, 7987000, 2956950, 838216050) := by decide +kernel
private def ivs_Lo_7_1_27 : List AQInterval := [⟨11,171,2,3528710,3734780,2567817178,2494981970,0⟩,⟨11,174,2,3734781,3917967,0,0,0⟩,⟨2,202,2,3917968,3970000,92363642019,92212356435,0⟩]
private def mask_Lo_7_1_27 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_7_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (192168, 21397866, 8427019, 2796896814)
  | 11 => (89950, 7987000, 2956950, 838216050)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_27 : checkProfileFor 2550 false 27 7 1 ivs_Lo_7_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_27) (mask := mask_Lo_7_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Lo_7_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_27_2.symm | inr hi => subst hi; exact hst_Lo_7_1_27_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_28_2 : statsWU 189 68 33 = (190944, 21165306, 8371752, 2752710414) := by decide +kernel
private theorem hst_Lo_7_1_28_11 : statsWU 152 51 24 = (89250, 7879900, 2933300, 821829750) := by decide +kernel
private def ivs_Lo_7_1_28 : List AQInterval := [⟨11,173,2,3659781,3858256,0,0,0⟩,⟨2,201,2,3858257,3970000,89003644851,88853817051,0⟩]
private def mask_Lo_7_1_28 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_7_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (190944, 21165306, 8371752, 2752710414)
  | 11 => (89250, 7879900, 2933300, 821829750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_28 : checkProfileFor 2550 false 28 7 1 ivs_Lo_7_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_28) (mask := mask_Lo_7_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_168.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Lo_7_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_1_28_2.symm | inr hi => subst hi; exact hst_Lo_7_1_28_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_1_29_11 : statsWU 151 51 24 = (88550, 7773500, 2909650, 805656950) := by decide +kernel
private def ivs_Lo_7_1_29 : List AQInterval := [⟨11,176,2,3790852,3970000,0,0,0⟩]
private def mask_Lo_7_1_29 (i : Nat) : Bool := (i == 11)
private def pSt_Lo_7_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (88550, 7773500, 2909650, 805656950)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_1_29 : checkProfileFor 2550 false 29 7 1 ivs_Lo_7_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_1) (ySt := yStLit) (pSt := pSt_Lo_7_1_29) (mask := mask_Lo_7_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Lo_7_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_7_1_29_11.symm)
    (by decide +kernel)

theorem groupLo_7_1_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 29) :
    ∃ ivs : List AQInterval, checkProfileFor 2550 false d 7 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_Lo_7_1_6, hpr_Lo_7_1_6⟩
  | 7 => exact ⟨ivs_Lo_7_1_7, hpr_Lo_7_1_7⟩
  | 8 => exact ⟨ivs_Lo_7_1_8, hpr_Lo_7_1_8⟩
  | 9 => exact ⟨ivs_Lo_7_1_9, hpr_Lo_7_1_9⟩
  | 10 => exact ⟨ivs_Lo_7_1_10, hpr_Lo_7_1_10⟩
  | 11 => exact ⟨ivs_Lo_7_1_11, hpr_Lo_7_1_11⟩
  | 12 => exact ⟨ivs_Lo_7_1_12, hpr_Lo_7_1_12⟩
  | 13 => exact ⟨ivs_Lo_7_1_13, hpr_Lo_7_1_13⟩
  | 14 => exact ⟨ivs_Lo_7_1_14, hpr_Lo_7_1_14⟩
  | 15 => exact ⟨ivs_Lo_7_1_15, hpr_Lo_7_1_15⟩
  | 16 => exact ⟨ivs_Lo_7_1_16, hpr_Lo_7_1_16⟩
  | 17 => exact ⟨ivs_Lo_7_1_17, hpr_Lo_7_1_17⟩
  | 18 => exact ⟨ivs_Lo_7_1_18, hpr_Lo_7_1_18⟩
  | 19 => exact ⟨ivs_Lo_7_1_19, hpr_Lo_7_1_19⟩
  | 20 => exact ⟨ivs_Lo_7_1_20, hpr_Lo_7_1_20⟩
  | 21 => exact ⟨ivs_Lo_7_1_21, hpr_Lo_7_1_21⟩
  | 22 => exact ⟨ivs_Lo_7_1_22, hpr_Lo_7_1_22⟩
  | 23 => exact ⟨ivs_Lo_7_1_23, hpr_Lo_7_1_23⟩
  | 24 => exact ⟨ivs_Lo_7_1_24, hpr_Lo_7_1_24⟩
  | 25 => exact ⟨ivs_Lo_7_1_25, hpr_Lo_7_1_25⟩
  | 26 => exact ⟨ivs_Lo_7_1_26, hpr_Lo_7_1_26⟩
  | 27 => exact ⟨ivs_Lo_7_1_27, hpr_Lo_7_1_27⟩
  | 28 => exact ⟨ivs_Lo_7_1_28, hpr_Lo_7_1_28⟩
  | 29 => exact ⟨ivs_Lo_7_1_29, hpr_Lo_7_1_29⟩
  | _ + 30 => omega

private def pTbl_Hi_10_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB186, yT186)
  | 1 => (yB198, yT198)
  | 3 => (yB224, yT224)
  | 4 => (yB257, yT257)
  | 6 => (yB146, yT146)
  | 8 => (yB281, yT281)
  | 10 => (yB204, yT204)
  | 15 => (yB185, yT185)
  | 16 => (yB197, yT197)
  | 17 => (yB179, yT179)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_10_3_7_0 : statsWU 223 65 30 = (213714, 27197106, 8991860, 4134211584) := by decide +kernel
private theorem hst_Hi_10_3_7_4 : statsWU 203 53 26 = (134190, 15350706, 4623822, 2116787652) := by decide +kernel
private theorem hst_Hi_10_3_7_8 : statsWU 188 48 22 = (102465, 10828791, 3187317, 1382228217) := by decide +kernel
private def ivs_Hi_10_3_7 : List AQInterval := [⟨0,189,3,894387,1298272,21188394310,20942327358,0⟩,⟨0,191,3,1298273,1560880,0,0,0⟩,⟨0,195,3,1560881,1727128,0,0,0⟩,⟨8,162,2,1727129,2090828,3808297609,3726940399,0⟩,⟨4,177,2,2090829,2495841,8981741766,8876845632,0⟩,⟨4,182,2,2495842,2897132,2470239693,2366243955,0⟩,⟨0,201,2,2897133,3464805,26065117291,25906283149,0⟩,⟨0,170,0,3464806,4770000,0,0,0⟩]
private def mask_Hi_10_3_7 (i : Nat) : Bool := (i == 0) || ((i == 4) || ((i == 8)))
private def pSt_Hi_10_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213714, 27197106, 8991860, 4134211584)
  | 4 => (134190, 15350706, 4623822, 2116787652)
  | 8 => (102465, 10828791, 3187317, 1382228217)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_7 : checkProfileFor 0 true 7 10 3 ivs_Hi_10_3_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_7) (mask := mask_Hi_10_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_257.symm | inr hi => subst hi; exact hyWU_281.symm)
    (by intro i hi; unfold mask_Hi_10_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_7_4.symm | inr hi => subst hi; exact hst_Hi_10_3_7_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_8_0 : statsWU 222 65 30 = (212598, 26948238, 8943810, 4078714020) := by decide +kernel
private theorem hst_Hi_10_3_8_3 : statsWU 208 59 30 = (166935, 19751495, 6394215, 2798076275) := by decide +kernel
private theorem hst_Hi_10_3_8_4 : statsWU 202 53 26 = (133434, 15197238, 4597236, 2085633648) := by decide +kernel
private theorem hst_Hi_10_3_8_8 : statsWU 187 48 22 = (101844, 10712043, 3167606, 1360279593) := by decide +kernel
private def ivs_Hi_10_3_8 : List AQInterval := [⟨0,192,3,1025458,1472648,14492394310,14248099566,0⟩,⟨0,194,3,1472649,1684233,0,0,0⟩,⟨8,162,2,1684234,2085342,3808297609,3726940399,0⟩,⟨4,177,2,2085343,2489200,8981741766,8876845632,0⟩,⟨4,182,2,2489201,2890670,2470239693,2366243955,0⟩,⟨3,190,2,2890671,3310321,2674190698,2550689953,0⟩,⟨0,169,0,3310322,4770000,0,0,0⟩]
private def mask_Hi_10_3_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212598, 26948238, 8943810, 4078714020)
  | 3 => (166935, 19751495, 6394215, 2798076275)
  | 4 => (133434, 15197238, 4597236, 2085633648)
  | 8 => (101844, 10712043, 3167606, 1360279593)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_8 : checkProfileFor 0 true 8 10 3 ivs_Hi_10_3_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_8) (mask := mask_Hi_10_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_257.symm | inr hi => subst hi; exact hyWU_281.symm)
    (by intro i hi; unfold mask_Hi_10_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_8_4.symm | inr hi => subst hi; exact hst_Hi_10_3_8_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_9_0 : statsWU 221 65 30 = (211482, 26700486, 8895760, 4023713076) := by decide +kernel
private theorem hst_Hi_10_3_9_3 : statsWU 207 59 30 = (166005, 19558055, 6357790, 2757840755) := by decide +kernel
private theorem hst_Hi_10_3_9_4 : statsWU 201 53 26 = (132678, 15044526, 4570650, 2054785824) := by decide +kernel
private theorem hst_Hi_10_3_9_8 : statsWU 186 48 22 = (101223, 10595916, 3147895, 1338563844) := by decide +kernel
private def ivs_Hi_10_3_9 : List AQInterval := [⟨0,194,3,1156529,1609519,7529398465,7288596130,0⟩,⟨8,161,2,1609520,1965567,6776795862,6693959430,0⟩,⟨4,176,2,1965568,2359032,12676239693,12569542767,0⟩,⟨4,180,2,2359033,2772015,1894243845,1792048899,0⟩,⟨3,189,2,2772016,3184230,7342188230,7216472225,0⟩,⟨0,204,2,3184231,3665250,21791614442,21632780300,0⟩,⟨0,169,0,3665251,4770000,0,0,0⟩]
private def mask_Hi_10_3_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211482, 26700486, 8895760, 4023713076)
  | 3 => (166005, 19558055, 6357790, 2757840755)
  | 4 => (132678, 15044526, 4570650, 2054785824)
  | 8 => (101223, 10595916, 3147895, 1338563844)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_9 : checkProfileFor 0 true 9 10 3 ivs_Hi_10_3_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_9) (mask := mask_Hi_10_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_257.symm | inr hi => subst hi; exact hyWU_281.symm)
    (by intro i hi; unfold mask_Hi_10_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_9_4.symm | inr hi => subst hi; exact hst_Hi_10_3_9_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_10_0 : statsWU 220 65 30 = (210366, 26453850, 8847710, 3969206520) := by decide +kernel
private theorem hst_Hi_10_3_10_3 : statsWU 206 59 30 = (165075, 19365545, 6321365, 2717991185) := by decide +kernel
private theorem hst_Hi_10_3_10_4 : statsWU 200 53 26 = (131922, 14892570, 4544064, 2024242668) := by decide +kernel
private theorem hst_Hi_10_3_10_8 : statsWU 185 48 22 = (100602, 10480410, 3128184, 1317079728) := by decide +kernel
private def ivs_Hi_10_3_10 : List AQInterval := [⟨0,196,3,1287600,1736470,570902641,333599861,0⟩,⟨8,162,2,1736471,2073837,3808297609,3726940399,0⟩,⟨4,177,2,2073838,2476224,8981741766,8876845632,0⟩,⟨4,181,2,2476225,2823969,2177741766,2074646424,0⟩,⟨3,190,2,2823970,3235795,7837185770,7710362135,0⟩,⟨0,204,2,3235796,3710456,15287620150,15132773476,0⟩,⟨0,169,0,3710457,4770000,0,0,0⟩]
private def mask_Hi_10_3_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210366, 26453850, 8847710, 3969206520)
  | 3 => (165075, 19365545, 6321365, 2717991185)
  | 4 => (131922, 14892570, 4544064, 2024242668)
  | 8 => (100602, 10480410, 3128184, 1317079728)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_10 : checkProfileFor 0 true 10 10 3 ivs_Hi_10_3_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_10) (mask := mask_Hi_10_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_257.symm | inr hi => subst hi; exact hyWU_281.symm)
    (by intro i hi; unfold mask_Hi_10_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_10_4.symm | inr hi => subst hi; exact hst_Hi_10_3_10_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_11_0 : statsWU 219 65 30 = (209250, 26208330, 8799660, 3915192120) := by decide +kernel
private theorem hst_Hi_10_3_11_3 : statsWU 205 59 30 = (164145, 19173965, 6284940, 2678525705) := by decide +kernel
private theorem hst_Hi_10_3_11_4 : statsWU 199 53 26 = (131166, 14741370, 4517478, 1994002668) := by decide +kernel
private theorem hst_Hi_10_3_11_8 : statsWU 184 48 22 = (99981, 10365525, 3108473, 1295826003) := by decide +kernel
private def ivs_Hi_10_3_11 : List AQInterval := [⟨0,198,3,1418671,1772602,875394310,634703532,0⟩,⟨8,163,2,1772603,2124400,3982295862,3900199041,0⟩,⟨4,178,2,2124401,2528392,9274239693,9168443163,0⟩,⟨4,182,2,2528393,2902079,0,0,0⟩,⟨3,191,2,2902080,3350638,3157188230,3032579855,0⟩,⟨0,205,2,3350639,3765137,16021117291,15864941461,0⟩,⟨0,168,0,3765138,4770000,0,0,0⟩]
private def mask_Hi_10_3_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209250, 26208330, 8799660, 3915192120)
  | 3 => (164145, 19173965, 6284940, 2678525705)
  | 4 => (131166, 14741370, 4517478, 1994002668)
  | 8 => (99981, 10365525, 3108473, 1295826003)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_11 : checkProfileFor 0 true 11 10 3 ivs_Hi_10_3_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_11) (mask := mask_Hi_10_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_257.symm | inr hi => subst hi; exact hyWU_281.symm)
    (by intro i hi; unfold mask_Hi_10_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_11_4.symm | inr hi => subst hi; exact hst_Hi_10_3_11_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_12_0 : statsWU 218 65 30 = (208134, 25963926, 8751610, 3861667644) := by decide +kernel
private theorem hst_Hi_10_3_12_3 : statsWU 204 59 30 = (163215, 18983315, 6248515, 2639442455) := by decide +kernel
private theorem hst_Hi_10_3_12_4 : statsWU 198 53 26 = (130410, 14590926, 4490892, 1964064312) := by decide +kernel
private theorem hst_Hi_10_3_12_8 : statsWU 183 48 22 = (99360, 10251261, 3088762, 1274801427) := by decide +kernel
private def ivs_Hi_10_3_12 : List AQInterval := [⟨0,200,3,1549742,1780538,0,0,0⟩,⟨8,163,2,1780539,2118802,3982295862,3900199041,0⟩,⟨4,178,2,2118803,2522222,9274239693,9168443163,0⟩,⟨4,182,2,2522223,2895842,0,0,0⟩,⟨3,191,2,2895843,3342796,3157188230,3032579855,0⟩,⟨0,205,2,3342797,3756878,16021117291,15864941461,0⟩,⟨0,210,2,3756879,4200036,6725614442,6570767768,0⟩,⟨0,169,0,4200037,4770000,0,0,0⟩]
private def mask_Hi_10_3_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208134, 25963926, 8751610, 3861667644)
  | 3 => (163215, 18983315, 6248515, 2639442455)
  | 4 => (130410, 14590926, 4490892, 1964064312)
  | 8 => (99360, 10251261, 3088762, 1274801427)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_12 : checkProfileFor 0 true 12 10 3 ivs_Hi_10_3_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_12) (mask := mask_Hi_10_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_257.symm | inr hi => subst hi; exact hyWU_281.symm)
    (by intro i hi; unfold mask_Hi_10_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_12_4.symm | inr hi => subst hi; exact hst_Hi_10_3_12_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_13_0 : statsWU 217 65 30 = (207018, 25720638, 8703560, 3808630860) := by decide +kernel
private theorem hst_Hi_10_3_13_3 : statsWU 203 59 30 = (162285, 18793595, 6212090, 2600739575) := by decide +kernel
private theorem hst_Hi_10_3_13_4 : statsWU 197 53 26 = (129654, 14441238, 4464306, 1934426088) := by decide +kernel
private theorem hst_Hi_10_3_13_8 : statsWU 182 48 22 = (98739, 10137618, 3069051, 1254004758) := by decide +kernel
private def ivs_Hi_10_3_13 : List AQInterval := [⟨8,164,2,1680813,2164283,4159294121,4076459277,0⟩,⟨4,178,2,2164284,2573308,5296243845,5193148503,0⟩,⟨4,183,2,2573309,2947282,0,0,0⟩,⟨3,191,2,2947283,3334974,3157188230,3032579855,0⟩,⟨0,205,2,3334975,3747785,16021117291,15864941461,0⟩,⟨0,210,2,3747786,4192595,6725614442,6570767768,0⟩,⟨0,168,0,4192596,4770000,0,0,0⟩]
private def mask_Hi_10_3_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207018, 25720638, 8703560, 3808630860)
  | 3 => (162285, 18793595, 6212090, 2600739575)
  | 4 => (129654, 14441238, 4464306, 1934426088)
  | 8 => (98739, 10137618, 3069051, 1254004758)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_13 : checkProfileFor 0 true 13 10 3 ivs_Hi_10_3_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_13) (mask := mask_Hi_10_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_257.symm | inr hi => subst hi; exact hyWU_281.symm)
    (by intro i hi; unfold mask_Hi_10_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_13_4.symm | inr hi => subst hi; exact hst_Hi_10_3_13_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_14_0 : statsWU 216 65 30 = (205902, 25478466, 8655510, 3756079536) := by decide +kernel
private theorem hst_Hi_10_3_14_3 : statsWU 202 59 30 = (161355, 18604805, 6175665, 2562415205) := by decide +kernel
private theorem hst_Hi_10_3_14_4 : statsWU 196 53 26 = (128898, 14292306, 4437720, 1905086484) := by decide +kernel
private theorem hst_Hi_10_3_14_8 : statsWU 181 48 22 = (98118, 10024596, 3049340, 1233434754) := by decide +kernel
private def ivs_Hi_10_3_14 : List AQInterval := [⟨8,165,2,1811884,2269997,1186295862,1104939049,0⟩,⟨4,179,2,2269998,2628488,5579741766,5475746028,0⟩,⟨4,183,2,2628489,2940569,0,0,0⟩,⟨3,191,2,2940570,3327261,3157188230,3032579855,0⟩,⟨0,205,2,3327262,3738803,16021117291,15864941461,0⟩,⟨0,210,2,3738804,4184969,6725614442,6570767768,0⟩,⟨0,215,2,4184970,4552715,0,0,0⟩,⟨0,169,0,4552716,4770000,0,0,0⟩]
private def mask_Hi_10_3_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205902, 25478466, 8655510, 3756079536)
  | 3 => (161355, 18604805, 6175665, 2562415205)
  | 4 => (128898, 14292306, 4437720, 1905086484)
  | 8 => (98118, 10024596, 3049340, 1233434754)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_14 : checkProfileFor 0 true 14 10 3 ivs_Hi_10_3_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_14) (mask := mask_Hi_10_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_257.symm | inr hi => subst hi; exact hyWU_281.symm)
    (by intro i hi; unfold mask_Hi_10_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_14_4.symm | inr hi => subst hi; exact hst_Hi_10_3_14_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_15_0 : statsWU 215 65 30 = (204786, 25237410, 8607460, 3704011440) := by decide +kernel
private theorem hst_Hi_10_3_15_3 : statsWU 201 59 30 = (160425, 18416945, 6139240, 2524467485) := by decide +kernel
private theorem hst_Hi_10_3_15_4 : statsWU 195 53 26 = (128142, 14144130, 4411134, 1876043988) := by decide +kernel
private def ivs_Hi_10_3_15 : List AQInterval := [⟨4,178,2,1942955,2425442,13237235566,13128751743,0⟩,⟨4,181,2,2425443,2792346,2177741766,2074646424,0⟩,⟨3,189,2,2792347,3137586,7340688230,7214972622,0⟩,⟨3,193,2,3137587,3479912,0,0,0⟩,⟨0,207,2,3479913,3928265,10999117291,10844270617,0⟩,⟨0,212,2,3928266,4356385,1703614442,1550096924,0⟩,⟨0,218,2,4356386,4697413,0,0,0⟩,⟨0,169,0,4697414,4770000,0,0,0⟩]
private def mask_Hi_10_3_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204786, 25237410, 8607460, 3704011440)
  | 3 => (160425, 18416945, 6139240, 2524467485)
  | 4 => (128142, 14144130, 4411134, 1876043988)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_15 : checkProfileFor 0 true 15 10 3 ivs_Hi_10_3_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_15) (mask := mask_Hi_10_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => subst hi; exact hyWU_257.symm)
    (by intro i hi; unfold mask_Hi_10_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_15_3.symm | inr hi => subst hi; exact hst_Hi_10_3_15_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_16_0 : statsWU 214 65 30 = (203670, 24997470, 8559410, 3652424340) := by decide +kernel
private theorem hst_Hi_10_3_16_3 : statsWU 200 59 30 = (159495, 18230015, 6102815, 2486894555) := by decide +kernel
private theorem hst_Hi_10_3_16_4 : statsWU 194 53 26 = (127386, 13996710, 4384548, 1847297088) := by decide +kernel
private def ivs_Hi_10_3_16 : List AQInterval := [⟨4,179,2,2074026,2549730,9545737626,9439048640,0⟩,⟨4,182,2,2549731,2869922,0,0,0⟩,⟨3,190,2,2869923,3248646,2674190698,2550689953,0⟩,⟨3,195,2,3248647,3591302,0,0,0⟩,⟨0,208,2,3591303,4046142,5243620150,5091431788,0⟩,⟨0,213,2,4046143,4423221,0,0,0⟩,⟨0,218,2,4423222,4689103,0,0,0⟩,⟨0,168,0,4689104,4770000,0,0,0⟩]
private def mask_Hi_10_3_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203670, 24997470, 8559410, 3652424340)
  | 3 => (159495, 18230015, 6102815, 2486894555)
  | 4 => (127386, 13996710, 4384548, 1847297088)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_16 : checkProfileFor 0 true 16 10 3 ivs_Hi_10_3_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_16) (mask := mask_Hi_10_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => subst hi; exact hyWU_257.symm)
    (by intro i hi; unfold mask_Hi_10_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_16_3.symm | inr hi => subst hi; exact hst_Hi_10_3_16_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_17_0 : statsWU 213 65 30 = (202554, 24758646, 8511360, 3601316004) := by decide +kernel
private theorem hst_Hi_10_3_17_3 : statsWU 199 59 30 = (158565, 18044015, 6066390, 2449694555) := by decide +kernel
private theorem hst_Hi_10_3_17_4 : statsWU 193 53 26 = (126630, 13850046, 4357962, 1818844272) := by decide +kernel
private def ivs_Hi_10_3_17 : List AQInterval := [⟨4,180,2,2205097,2665826,5857239693,5752347529,0⟩,⟨4,184,2,2665827,2974459,0,0,0⟩,⟨3,191,2,2974460,3304819,3151188230,3026581443,0⟩,⟨0,205,2,3304820,3712570,16015117291,15858943049,0⟩,⟨0,210,2,3712571,4161292,6724114442,6569268165,0⟩,⟨0,215,2,4161293,4530206,0,0,0⟩,⟨0,219,2,4530207,4722821,0,0,0⟩,⟨0,194,1,4722822,4770000,78970309359,78873724023,0⟩]
private def mask_Hi_10_3_17 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202554, 24758646, 8511360, 3601316004)
  | 3 => (158565, 18044015, 6066390, 2449694555)
  | 4 => (126630, 13850046, 4357962, 1818844272)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_17 : checkProfileFor 0 true 17 10 3 ivs_Hi_10_3_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_17) (mask := mask_Hi_10_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => subst hi; exact hyWU_257.symm)
    (by intro i hi; unfold mask_Hi_10_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_17_3.symm | inr hi => subst hi; exact hst_Hi_10_3_17_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_18_0 : statsWU 212 65 30 = (201438, 24520938, 8463310, 3550684200) := by decide +kernel
private theorem hst_Hi_10_3_18_3 : statsWU 198 59 30 = (157635, 17858945, 6029965, 2412865625) := by decide +kernel
private theorem hst_Hi_10_3_18_4 : statsWU 192 53 26 = (125874, 13704138, 4331376, 1790684028) := by decide +kernel
private def ivs_Hi_10_3_18 : List AQInterval := [⟨4,182,2,2336168,2827131,2455239693,2351247925,0⟩,⟨3,190,2,2827132,3174088,7784685770,7657876030,0⟩,⟨3,194,2,3174089,3518590,0,0,0⟩,⟨0,207,2,3518591,3903352,10993117291,10838272205,0⟩,⟨0,212,2,3903353,4333337,1702114442,1548597321,0⟩,⟨0,217,2,4333338,4625222,0,0,0⟩,⟨0,221,2,4625223,4770000,0,0,0⟩]
private def mask_Hi_10_3_18 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201438, 24520938, 8463310, 3550684200)
  | 3 => (157635, 17858945, 6029965, 2412865625)
  | 4 => (125874, 13704138, 4331376, 1790684028)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_18 : checkProfileFor 0 true 18 10 3 ivs_Hi_10_3_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_18) (mask := mask_Hi_10_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => subst hi; exact hyWU_257.symm)
    (by intro i hi; unfold mask_Hi_10_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_18_3.symm | inr hi => subst hi; exact hst_Hi_10_3_18_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_19_0 : statsWU 211 65 30 = (200322, 24284346, 8415260, 3500526696) := by decide +kernel
private theorem hst_Hi_10_3_19_1 : statsWU 181 63 30 = (158627, 16761235, 6443908, 2084389873) := by decide +kernel
private theorem hst_Hi_10_3_19_3 : statsWU 197 59 30 = (156705, 17674805, 5993540, 2376405905) := by decide +kernel
private theorem hst_Hi_10_3_19_4 : statsWU 191 53 26 = (125118, 13558986, 4304790, 1762814844) := by decide +kernel
private def ivs_Hi_10_3_19 : List AQInterval := [⟨4,183,2,2467239,2868929,2719237626,2614355387,0⟩,⟨3,190,2,2868930,3224738,2659190698,2535693923,0⟩,⟨3,195,2,3224739,3567714,0,0,0⟩,⟨0,208,2,3567715,3956669,11717614442,11561446552,0⟩,⟨0,212,2,3956670,4339463,0,0,0⟩,⟨0,217,2,4339464,4617138,0,0,0⟩,⟨0,221,2,4617139,4766383,0,0,0⟩,⟨1,173,1,4766384,4770000,51122846474,51048366098,0⟩]
private def mask_Hi_10_3_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_10_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200322, 24284346, 8415260, 3500526696)
  | 1 => (158627, 16761235, 6443908, 2084389873)
  | 3 => (156705, 17674805, 5993540, 2376405905)
  | 4 => (125118, 13558986, 4304790, 1762814844)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_19 : checkProfileFor 0 true 19 10 3 ivs_Hi_10_3_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_19) (mask := mask_Hi_10_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => subst hi; exact hyWU_257.symm)
    (by intro i hi; unfold mask_Hi_10_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_19_3.symm | inr hi => subst hi; exact hst_Hi_10_3_19_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_20_0 : statsWU 210 65 30 = (199206, 24048870, 8367210, 3450841260) := by decide +kernel
private theorem hst_Hi_10_3_20_3 : statsWU 196 59 30 = (155775, 17491595, 5957115, 2340313535) := by decide +kernel
private theorem hst_Hi_10_3_20_4 : statsWU 190 53 26 = (124362, 13414590, 4278204, 1735235208) := by decide +kernel
private def ivs_Hi_10_3_20 : List AQInterval := [⟨4,185,2,2598310,3002658,0,0,0⟩,⟨3,192,2,3002659,3340064,3568185770,3442491997,0⟩,⟨0,205,2,3340065,3684883,15968617291,15812455356,0⟩,⟨0,209,2,3684884,4079160,5962117291,5808603743,0⟩,⟨0,214,2,4079161,4450919,0,0,0⟩,⟨0,219,2,4450920,4695837,0,0,0⟩,⟨0,222,2,4695838,4770000,0,0,0⟩]
private def mask_Hi_10_3_20 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199206, 24048870, 8367210, 3450841260)
  | 3 => (155775, 17491595, 5957115, 2340313535)
  | 4 => (124362, 13414590, 4278204, 1735235208)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_20 : checkProfileFor 0 true 20 10 3 ivs_Hi_10_3_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_20) (mask := mask_Hi_10_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => subst hi; exact hyWU_257.symm)
    (by intro i hi; unfold mask_Hi_10_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_20_3.symm | inr hi => subst hi; exact hst_Hi_10_3_20_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_21_3 : statsWU 195 59 30 = (154845, 17309315, 5920690, 2304586655) := by decide +kernel
private theorem hst_Hi_10_3_21_6 : statsWU 234 72 35 = (272232, 36595254, 12706050, 5848713114) := by decide +kernel
private theorem hst_Hi_10_3_21_10 : statsWU 225 62 31 = (199680, 25471744, 8046608, 3898951424) := by decide +kernel
private theorem hst_Hi_10_3_21_16 : statsWU 225 63 31 = (205392, 26248640, 8406464, 4020027088) := by decide +kernel
private def ivs_Hi_10_3_21 : List AQInterval := [⟨3,191,2,2729381,3207394,8098183319,7970317559,0⟩,⟨10,215,2,3207395,3565300,16595605560,16434620472,0⟩,⟨16,219,2,3565301,3939134,10682596866,10519725234,0⟩,⟨6,230,2,3939135,4393048,29541986195,29330186695,0⟩,⟨6,235,2,4393049,4770000,10100489630,9895199342,0⟩]
private def mask_Hi_10_3_21 (i : Nat) : Bool := (i == 3) || ((i == 6) || ((i == 10) || ((i == 16))))
private def pSt_Hi_10_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (154845, 17309315, 5920690, 2304586655)
  | 6 => (272232, 36595254, 12706050, 5848713114)
  | 10 => (199680, 25471744, 8046608, 3898951424)
  | 16 => (205392, 26248640, 8406464, 4020027088)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_21 : checkProfileFor 0 true 21 10 3 ivs_Hi_10_3_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_21) (mask := mask_Hi_10_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_146.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_197.symm)
    (by intro i hi; unfold mask_Hi_10_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_21_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_21_10.symm | inr hi => subst hi; exact hst_Hi_10_3_21_16.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_22_3 : statsWU 194 59 30 = (153915, 17127965, 5884265, 2269223405) := by decide +kernel
private theorem hst_Hi_10_3_22_6 : statsWU 233 72 35 = (270864, 36275142, 12640632, 5773806906) := by decide +kernel
private theorem hst_Hi_10_3_22_10 : statsWU 224 62 31 = (198656, 25241344, 8004448, 3847111424) := by decide +kernel
private theorem hst_Hi_10_3_22_16 : statsWU 224 63 31 = (204336, 26011040, 8362288, 3966567088) := by decide +kernel
private def ivs_Hi_10_3_22 : List AQInterval := [⟨3,193,2,2860452,3290570,8861678447,8731676430,0⟩,⟨10,216,2,3290571,3682683,11450608274,11292062354,0⟩,⟨16,221,2,3682684,4110332,5930596866,5768982930,0⟩,⟨6,232,2,4110333,4589428,23385986195,23175815983,0⟩,⟨6,237,2,4589429,4770000,3944489630,3740828630,0⟩]
private def mask_Hi_10_3_22 (i : Nat) : Bool := (i == 3) || ((i == 6) || ((i == 10) || ((i == 16))))
private def pSt_Hi_10_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (153915, 17127965, 5884265, 2269223405)
  | 6 => (270864, 36275142, 12640632, 5773806906)
  | 10 => (198656, 25241344, 8004448, 3847111424)
  | 16 => (204336, 26011040, 8362288, 3966567088)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_22 : checkProfileFor 0 true 22 10 3 ivs_Hi_10_3_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_22) (mask := mask_Hi_10_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_146.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_197.symm)
    (by intro i hi; unfold mask_Hi_10_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_22_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_22_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_22_10.symm | inr hi => subst hi; exact hst_Hi_10_3_22_16.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_23_6 : statsWU 232 72 35 = (269496, 35956398, 12575214, 5699539554) := by decide +kernel
private theorem hst_Hi_10_3_23_10 : statsWU 223 62 31 = (197632, 25011968, 7962288, 3795731200) := by decide +kernel
private theorem hst_Hi_10_3_23_15 : statsWU 223 65 31 = (214480, 27294960, 9040496, 4149053440) := by decide +kernel
private def ivs_Hi_10_3_23 : List AQInterval := [⟨10,214,2,2991523,3415263,21718102851,21554686535,0⟩,⟨10,218,2,3415264,3855855,6842608274,6685281938,0⟩,⟨15,223,2,3855856,4303802,7117079706,6948339223,0⟩,⟨6,234,2,4303803,4770000,9110493075,8906832472,0⟩]
private def mask_Hi_10_3_23 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_10_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (269496, 35956398, 12575214, 5699539554)
  | 10 => (197632, 25011968, 7962288, 3795731200)
  | 15 => (214480, 27294960, 9040496, 4149053440)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_23 : checkProfileFor 0 true 23 10 3 ivs_Hi_10_3_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_23) (mask := mask_Hi_10_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_146.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_185.symm)
    (by intro i hi; unfold mask_Hi_10_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_23_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_23_10.symm | inr hi => subst hi; exact hst_Hi_10_3_23_15.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_24_6 : statsWU 231 72 35 = (268128, 35639022, 12509796, 5625908322) := by decide +kernel
private theorem hst_Hi_10_3_24_10 : statsWU 222 62 31 = (196608, 24783616, 7920128, 3744808704) := by decide +kernel
private theorem hst_Hi_10_3_24_17 : statsWU 222 66 31 = (218880, 27795936, 9356512, 4209381600) := by decide +kernel
private def ivs_Hi_10_3_24 : List AQInterval := [⟨10,215,2,3122594,3542643,16580605560,16419624442,0⟩,⟨10,219,2,3542644,3907419,7378105560,7219560037,0⟩,⟨17,223,2,3907420,4303961,10030071241,9857199179,0⟩,⟨6,234,2,4303962,4770000,9105993075,8902333663,0⟩]
private def mask_Hi_10_3_24 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Hi_10_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (268128, 35639022, 12509796, 5625908322)
  | 10 => (196608, 24783616, 7920128, 3744808704)
  | 17 => (218880, 27795936, 9356512, 4209381600)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_24 : checkProfileFor 0 true 24 10 3 ivs_Hi_10_3_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_24) (mask := mask_Hi_10_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_146.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Hi_10_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_24_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_24_10.symm | inr hi => subst hi; exact hst_Hi_10_3_24_17.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_25_6 : statsWU 230 72 35 = (266760, 35323014, 12444378, 5552910474) := by decide +kernel
private theorem hst_Hi_10_3_25_10 : statsWU 221 62 31 = (195584, 24556288, 7877968, 3694341888) := by decide +kernel
private theorem hst_Hi_10_3_25_16 : statsWU 221 63 31 = (201168, 25304576, 8229760, 3809023504) := by decide +kernel
private def ivs_Hi_10_3_25 : List AQInterval := [⟨10,217,2,3253665,3722429,11972605560,11812844026,0⟩,⟨16,221,2,3722430,4089401,5924596866,5762984518,0⟩,⟨6,232,2,4089402,4565421,23289986195,23079841391,0⟩,⟨6,237,2,4565422,4770000,3929489630,3725832600,0⟩]
private def mask_Hi_10_3_25 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Hi_10_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (266760, 35323014, 12444378, 5552910474)
  | 10 => (195584, 24556288, 7877968, 3694341888)
  | 16 => (201168, 25304576, 8229760, 3809023504)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_25 : checkProfileFor 0 true 25 10 3 ivs_Hi_10_3_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_25) (mask := mask_Hi_10_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_146.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_197.symm)
    (by intro i hi; unfold mask_Hi_10_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_25_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_25_10.symm | inr hi => subst hi; exact hst_Hi_10_3_25_16.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_26_6 : statsWU 229 72 35 = (265392, 35008374, 12378960, 5480543274) := by decide +kernel
private theorem hst_Hi_10_3_26_10 : statsWU 220 62 31 = (194560, 24329984, 7835808, 3644328704) := by decide +kernel
private theorem hst_Hi_10_3_26_15 : statsWU 220 65 31 = (211120, 26549040, 8895584, 3983456960) := by decide +kernel
private def ivs_Hi_10_3_26 : List AQInterval := [⟨10,218,2,3384736,3771527,12479602851,12318631658,0⟩,⟨15,222,2,3771528,4221765,6424082613,6256679623,0⟩,⟨6,233,2,4221766,4694336,16172489630,15965592286,0⟩,⟨6,239,2,4694337,4770000,0,0,0⟩]
private def mask_Hi_10_3_26 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_10_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (265392, 35008374, 12378960, 5480543274)
  | 10 => (194560, 24329984, 7835808, 3644328704)
  | 15 => (211120, 26549040, 8895584, 3983456960)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_26 : checkProfileFor 0 true 26 10 3 ivs_Hi_10_3_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_26) (mask := mask_Hi_10_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_146.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_185.symm)
    (by intro i hi; unfold mask_Hi_10_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_26_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_26_10.symm | inr hi => subst hi; exact hst_Hi_10_3_26_15.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_27_6 : statsWU 228 72 35 = (264024, 34695102, 12313542, 5408803986) := by decide +kernel
private theorem hst_Hi_10_3_27_10 : statsWU 219 62 31 = (193536, 24104704, 7793648, 3594767104) := by decide +kernel
private theorem hst_Hi_10_3_27_17 : statsWU 219 66 31 = (215424, 27032160, 9205264, 4040584800) := by decide +kernel
private def ivs_Hi_10_3_27 : List AQInterval := [⟨10,220,2,3515807,3940769,7871602851,7711851242,0⟩,⟨17,224,2,3940770,4337451,10660068279,10485853563,0⟩,⟨6,234,2,4337452,4770000,9059493075,8855845970,0⟩]
private def mask_Hi_10_3_27 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Hi_10_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (264024, 34695102, 12313542, 5408803986)
  | 10 => (193536, 24104704, 7793648, 3594767104)
  | 17 => (215424, 27032160, 9205264, 4040584800)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_27 : checkProfileFor 0 true 27 10 3 ivs_Hi_10_3_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_27) (mask := mask_Hi_10_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_146.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Hi_10_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_27_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_3_27_10.symm | inr hi => subst hi; exact hst_Hi_10_3_27_17.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_28_6 : statsWU 227 72 35 = (262656, 34383198, 12248124, 5337689874) := by decide +kernel
private theorem hst_Hi_10_3_28_16 : statsWU 218 63 31 = (198000, 24607616, 8097232, 3655690192) := by decide +kernel
private def ivs_Hi_10_3_28 : List AQInterval := [⟨16,221,2,3646878,4067472,5878096866,5716496825,0⟩,⟨6,231,2,4067473,4478113,22164989630,21956506271,0⟩,⟨6,236,2,4478114,4770000,10923986195,10717114259,0⟩]
private def mask_Hi_10_3_28 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Hi_10_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (262656, 34383198, 12248124, 5337689874)
  | 16 => (198000, 24607616, 8097232, 3655690192)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_28 : checkProfileFor 0 true 28 10 3 ivs_Hi_10_3_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_28) (mask := mask_Hi_10_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_146.symm | inr hi => subst hi; exact hyWU_197.symm)
    (by intro i hi; unfold mask_Hi_10_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_28_6.symm | inr hi => subst hi; exact hst_Hi_10_3_28_16.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_29_6 : statsWU 226 72 35 = (261288, 34072662, 12182706, 5267198202) := by decide +kernel
private theorem hst_Hi_10_3_29_15 : statsWU 217 65 31 = (207760, 25813200, 8750672, 3822305760) := by decide +kernel
private def ivs_Hi_10_3_29 : List AQInterval := [⟨15,223,2,3777949,4259824,6992579706,6823872174,0⟩,⟨6,234,2,4259825,4732387,16929986195,16721524671,0⟩,⟨6,239,2,4732388,4770000,0,0,0⟩]
private def mask_Hi_10_3_29 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Hi_10_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (261288, 34072662, 12182706, 5267198202)
  | 15 => (207760, 25813200, 8750672, 3822305760)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_29 : checkProfileFor 0 true 29 10 3 ivs_Hi_10_3_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_29) (mask := mask_Hi_10_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_146.symm | inr hi => subst hi; exact hyWU_185.symm)
    (by intro i hi; unfold mask_Hi_10_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_29_6.symm | inr hi => subst hi; exact hst_Hi_10_3_29_15.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_30_6 : statsWU 225 72 35 = (259920, 33763494, 12117288, 5197326234) := by decide +kernel
private theorem hst_Hi_10_3_30_15 : statsWU 216 65 31 = (206640, 25570160, 8702368, 3769566080) := by decide +kernel
private def ivs_Hi_10_3_30 : List AQInterval := [⟨15,224,2,3909020,4307621,7561076806,7391067511,0⟩,⟨6,234,2,4307622,4770000,8931993075,8728379715,0⟩]
private def mask_Hi_10_3_30 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Hi_10_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (259920, 33763494, 12117288, 5197326234)
  | 15 => (206640, 25570160, 8702368, 3769566080)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_30 : checkProfileFor 0 true 30 10 3 ivs_Hi_10_3_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_30) (mask := mask_Hi_10_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_146.symm | inr hi => subst hi; exact hyWU_185.symm)
    (by intro i hi; unfold mask_Hi_10_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_3_30_6.symm | inr hi => subst hi; exact hst_Hi_10_3_30_15.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_31_6 : statsWU 224 72 35 = (258552, 33455694, 12051870, 5128071234) := by decide +kernel
private def ivs_Hi_10_3_31 : List AQInterval := [⟨6,232,2,4040091,4518666,22733486195,22523488678,0⟩,⟨6,237,2,4518667,4770000,3696989630,3493394135,0⟩]
private def mask_Hi_10_3_31 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_10_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (258552, 33455694, 12051870, 5128071234)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_31 : checkProfileFor 0 true 31 10 3 ivs_Hi_10_3_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_31) (mask := mask_Hi_10_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_146.symm)
    (by intro i hi; unfold mask_Hi_10_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_3_31_6.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_32_6 : statsWU 223 72 35 = (257184, 33149262, 11986452, 5059430466) := by decide +kernel
private def ivs_Hi_10_3_32 : List AQInterval := [⟨6,233,2,4171162,4648584,15710489630,15503714562,0⟩,⟨6,238,2,4648585,4770000,4518986195,4313809449,0⟩]
private def mask_Hi_10_3_32 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_10_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (257184, 33149262, 11986452, 5059430466)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_32 : checkProfileFor 0 true 32 10 3 ivs_Hi_10_3_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_32) (mask := mask_Hi_10_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_146.symm)
    (by intro i hi; unfold mask_Hi_10_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_3_32_6.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_33_6 : statsWU 222 72 35 = (255816, 32844198, 11921034, 4991401194) := by decide +kernel
private def ivs_Hi_10_3_33 : List AQInterval := [⟨6,235,2,4302233,4770000,9554489630,9349343850,0⟩]
private def mask_Hi_10_3_33 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_10_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (255816, 32844198, 11921034, 4991401194)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_33 : checkProfileFor 0 true 33 10 3 ivs_Hi_10_3_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_33) (mask := mask_Hi_10_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_146.symm)
    (by intro i hi; unfold mask_Hi_10_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_3_33_6.symm)
    (by decide +kernel)

private theorem hst_Hi_10_3_34_6 : statsWU 221 72 35 = (254448, 32540502, 11855616, 4923980682) := by decide +kernel
private def ivs_Hi_10_3_34 : List AQInterval := [⟨6,237,2,4433304,4770000,11102482770,10894203866,0⟩]
private def mask_Hi_10_3_34 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_10_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (254448, 32540502, 11855616, 4923980682)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_3_34 : checkProfileFor 0 true 34 10 3 ivs_Hi_10_3_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_3) (ySt := yStLit) (pSt := pSt_Hi_10_3_34) (mask := mask_Hi_10_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_146.symm)
    (by intro i hi; unfold mask_Hi_10_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_3_34_6.symm)
    (by decide +kernel)

theorem groupHi_10_3_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 10 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_Hi_10_3_7, hpr_Hi_10_3_7⟩
  | 8 => exact ⟨ivs_Hi_10_3_8, hpr_Hi_10_3_8⟩
  | 9 => exact ⟨ivs_Hi_10_3_9, hpr_Hi_10_3_9⟩
  | 10 => exact ⟨ivs_Hi_10_3_10, hpr_Hi_10_3_10⟩
  | 11 => exact ⟨ivs_Hi_10_3_11, hpr_Hi_10_3_11⟩
  | 12 => exact ⟨ivs_Hi_10_3_12, hpr_Hi_10_3_12⟩
  | 13 => exact ⟨ivs_Hi_10_3_13, hpr_Hi_10_3_13⟩
  | 14 => exact ⟨ivs_Hi_10_3_14, hpr_Hi_10_3_14⟩
  | 15 => exact ⟨ivs_Hi_10_3_15, hpr_Hi_10_3_15⟩
  | 16 => exact ⟨ivs_Hi_10_3_16, hpr_Hi_10_3_16⟩
  | 17 => exact ⟨ivs_Hi_10_3_17, hpr_Hi_10_3_17⟩
  | 18 => exact ⟨ivs_Hi_10_3_18, hpr_Hi_10_3_18⟩
  | 19 => exact ⟨ivs_Hi_10_3_19, hpr_Hi_10_3_19⟩
  | 20 => exact ⟨ivs_Hi_10_3_20, hpr_Hi_10_3_20⟩
  | 21 => exact ⟨ivs_Hi_10_3_21, hpr_Hi_10_3_21⟩
  | 22 => exact ⟨ivs_Hi_10_3_22, hpr_Hi_10_3_22⟩
  | 23 => exact ⟨ivs_Hi_10_3_23, hpr_Hi_10_3_23⟩
  | 24 => exact ⟨ivs_Hi_10_3_24, hpr_Hi_10_3_24⟩
  | 25 => exact ⟨ivs_Hi_10_3_25, hpr_Hi_10_3_25⟩
  | 26 => exact ⟨ivs_Hi_10_3_26, hpr_Hi_10_3_26⟩
  | 27 => exact ⟨ivs_Hi_10_3_27, hpr_Hi_10_3_27⟩
  | 28 => exact ⟨ivs_Hi_10_3_28, hpr_Hi_10_3_28⟩
  | 29 => exact ⟨ivs_Hi_10_3_29, hpr_Hi_10_3_29⟩
  | 30 => exact ⟨ivs_Hi_10_3_30, hpr_Hi_10_3_30⟩
  | 31 => exact ⟨ivs_Hi_10_3_31, hpr_Hi_10_3_31⟩
  | 32 => exact ⟨ivs_Hi_10_3_32, hpr_Hi_10_3_32⟩
  | 33 => exact ⟨ivs_Hi_10_3_33, hpr_Hi_10_3_33⟩
  | 34 => exact ⟨ivs_Hi_10_3_34, hpr_Hi_10_3_34⟩
  | _ + 35 => omega

private def pTbl_Up_11_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB194, yT194)
  | 3 => (yB233, yT233)
  | 4 => (yB265, yT265)
  | 6 => (yB156, yT156)
  | 8 => (yB288, yT288)
  | 10 => (yB213, yT213)
  | 14 => (yB288, yT288)
  | 15 => (yB193, yT193)
  | 16 => (yB206, yT206)
  | 17 => (yB187, yT187)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_11_5_6_0 : statsWU 224 64 28 = (207089, 26408676, 8545082, 4029531324) := by decide +kernel
private theorem hst_Up_11_5_6_3 : statsWU 210 58 28 = (163618, 19484926, 6161804, 2784289304) := by decide +kernel
private theorem hst_Up_11_5_6_4 : statsWU 204 52 24 = (129775, 14879900, 4377600, 2060518150) := by decide +kernel
private def ivs_Up_11_5_6 : List AQInterval := [⟨0,188,3,757615,1012361,0,0,0⟩,⟨4,166,2,1012362,1523938,14089239693,13982168793,0⟩,⟨4,171,2,1523939,1996477,4148741766,4045124766,0⟩,⟨4,176,2,1996478,2334963,0,0,0⟩,⟨3,184,2,2334964,2785033,1279190698,1156059163,0⟩,⟨0,199,2,2785034,3257435,10184617291,10029986188,0⟩,⟨0,169,0,3257436,4770000,0,0,0⟩]
private def mask_Up_11_5_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_5_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207089, 26408676, 8545082, 4029531324)
  | 3 => (163618, 19484926, 6161804, 2784289304)
  | 4 => (129775, 14879900, 4377600, 2060518150)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_6 : checkProfileFor 3301 true 6 11 5 ivs_Up_11_5_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_6) (mask := mask_Up_11_5_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Up_11_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_6_3.symm | inr hi => subst hi; exact hst_Up_11_5_6_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_7_0 : statsWU 223 64 28 = (206016, 26168324, 8499784, 3975692476) := by decide +kernel
private theorem hst_Up_11_5_7_3 : statsWU 209 58 28 = (162719, 19296136, 6127207, 2744643404) := by decide +kernel
private theorem hst_Up_11_5_7_4 : statsWU 203 52 24 = (129050, 14732000, 4352650, 2030346550) := by decide +kernel
private theorem hst_Up_11_5_7_8 : statsWU 188 47 20 = (97314, 10260992, 2945222, 1309003346) := by decide +kernel
private def ivs_Up_11_5_7 : List AQInterval := [⟨8,156,2,888686,1448443,2177790658,2094105440,0⟩,⟨4,170,2,1448444,1928356,4004743845,3901990320,0⟩,⟨4,176,2,1928357,2328091,0,0,0⟩,⟨3,184,2,2328092,2721995,6023685770,5897342108,0⟩,⟨0,199,2,2721996,3248004,10184617291,10029986188,0⟩,⟨0,168,0,3248005,4770000,0,0,0⟩]
private def mask_Up_11_5_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_11_5_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (206016, 26168324, 8499784, 3975692476)
  | 3 => (162719, 19296136, 6127207, 2744643404)
  | 4 => (129050, 14732000, 4352650, 2030346550)
  | 8 => (97314, 10260992, 2945222, 1309003346)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_7 : checkProfileFor 3301 true 7 11 5 ivs_Up_11_5_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_7) (mask := mask_Up_11_5_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_265.symm | inr hi => subst hi; exact hyWU_288.symm)
    (by intro i hi; unfold mask_Up_11_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_7_4.symm | inr hi => subst hi; exact hst_Up_11_5_7_8.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_8_0 : statsWU 222 64 28 = (204943, 25929045, 8454486, 3922333259) := by decide +kernel
private theorem hst_Up_11_5_8_3 : statsWU 208 58 28 = (161820, 19108245, 6092610, 2705374185) := by decide +kernel
private theorem hst_Up_11_5_8_4 : statsWU 202 52 24 = (128325, 14584825, 4327700, 2000470025) := by decide +kernel
private def ivs_Up_11_5_8 : List AQInterval := [⟨4,168,2,1019757,1626443,14417735566,14308939304,0⟩,⟨4,172,2,1626444,2089749,742243845,640353795,0⟩,⟨3,182,2,2089750,2531257,10069185770,9941771399,0⟩,⟨3,187,2,2531258,2967972,0,0,0⟩,⟨0,201,2,2967973,3425064,5356117291,5202764131,0⟩,⟨0,168,0,3425065,4770000,0,0,0⟩]
private def mask_Up_11_5_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204943, 25929045, 8454486, 3922333259)
  | 3 => (161820, 19108245, 6092610, 2705374185)
  | 4 => (128325, 14584825, 4327700, 2000470025)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_8 : checkProfileFor 3301 true 8 11 5 ivs_Up_11_5_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_8) (mask := mask_Up_11_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Up_11_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_8_3.symm | inr hi => subst hi; exact hst_Up_11_5_8_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_9_0 : statsWU 221 64 28 = (203870, 25690839, 8409188, 3869451527) := by decide +kernel
private theorem hst_Up_11_5_9_3 : statsWU 207 58 28 = (160921, 18921253, 6058013, 2666479849) := by decide +kernel
private theorem hst_Up_11_5_9_4 : statsWU 201 52 24 = (127600, 14438375, 4302750, 1970887125) := by decide +kernel
private def ivs_Up_11_5_9 : List AQInterval := [⟨4,170,2,1150828,1798231,11155235566,11047302779,0⟩,⟨4,174,2,1798232,2209184,0,0,0⟩,⟨3,183,2,2209185,2643705,5668188230,5542915277,0⟩,⟨0,198,2,2643706,3098228,15568114442,15410927453,0⟩,⟨0,203,2,3098229,3596108,527617291,375542074,0⟩,⟨0,168,0,3596109,4770000,0,0,0⟩]
private def mask_Up_11_5_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203870, 25690839, 8409188, 3869451527)
  | 3 => (160921, 18921253, 6058013, 2666479849)
  | 4 => (127600, 14438375, 4302750, 1970887125)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_9 : checkProfileFor 3301 true 9 11 5 ivs_Up_11_5_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_9) (mask := mask_Up_11_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Up_11_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_9_3.symm | inr hi => subst hi; exact hst_Up_11_5_9_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_10_0 : statsWU 220 64 28 = (202797, 25453706, 8363890, 3817045134) := by decide +kernel
private theorem hst_Up_11_5_10_3 : statsWU 206 58 28 = (160022, 18735160, 6023416, 2627958598) := by decide +kernel
private theorem hst_Up_11_5_10_4 : statsWU 200 52 24 = (126875, 14292650, 4277800, 1941596400) := by decide +kernel
private def ivs_Up_11_5_10 : List AQInterval := [⟨4,171,2,1281899,1912585,7724737626,7618530598,0⟩,⟨4,175,2,1912586,2256496,0,0,0⟩,⟨3,184,2,2256497,2695313,6023685770,5897342108,0⟩,⟨0,198,2,2695314,3149999,9644620150,9491266990,0⟩,⟨0,203,2,3150000,3586788,527617291,375542074,0⟩,⟨0,209,2,3586789,3924631,0,0,0⟩,⟨0,169,0,3924632,4770000,0,0,0⟩]
private def mask_Up_11_5_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202797, 25453706, 8363890, 3817045134)
  | 3 => (160022, 18735160, 6023416, 2627958598)
  | 4 => (126875, 14292650, 4277800, 1941596400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_10 : checkProfileFor 3301 true 10 11 5 ivs_Up_11_5_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_10) (mask := mask_Up_11_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Up_11_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_10_3.symm | inr hi => subst hi; exact hst_Up_11_5_10_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_11_0 : statsWU 219 64 28 = (201724, 25217646, 8318592, 3765111934) := by decide +kernel
private theorem hst_Up_11_5_11_3 : statsWU 205 58 28 = (159123, 18549966, 5988819, 2589808634) := by decide +kernel
private theorem hst_Up_11_5_11_4 : statsWU 199 52 24 = (126150, 14147650, 4252850, 1912596400) := by decide +kernel
private def ivs_Up_11_5_11 : List AQInterval := [⟨4,173,2,1412970,2002207,8053233514,7945307079,0⟩,⟨4,176,2,2002208,2299740,0,0,0⟩,⟨3,184,2,2299741,2686670,6023685770,5897342108,0⟩,⟨0,198,2,2686671,3077213,15568114442,15410927453,0⟩,⟨0,203,2,3077214,3577580,527617291,375542074,0⟩,⟨0,209,2,3577581,3914421,0,0,0⟩,⟨0,190,1,3914422,4770000,83692307932,83593906321,0⟩]
private def mask_Up_11_5_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201724, 25217646, 8318592, 3765111934)
  | 3 => (159123, 18549966, 5988819, 2589808634)
  | 4 => (126150, 14147650, 4252850, 1912596400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_11 : checkProfileFor 3301 true 11 11 5 ivs_Up_11_5_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_11) (mask := mask_Up_11_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Up_11_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_11_3.symm | inr hi => subst hi; exact hst_Up_11_5_11_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_12_0 : statsWU 218 64 28 = (200651, 24982659, 8273294, 3713649781) := by decide +kernel
private theorem hst_Up_11_5_12_3 : statsWU 204 58 28 = (158224, 18365671, 5954222, 2552028159) := by decide +kernel
private theorem hst_Up_11_5_12_4 : statsWU 198 52 24 = (125425, 14003375, 4227900, 1883885675) := by decide +kernel
private def ivs_Up_11_5_12 : List AQInterval := [⟨4,174,2,1544041,2115110,4621235566,4515032111,0⟩,⟨3,182,2,2115111,2494470,10063185770,9935772987,0⟩,⟨3,186,2,2494471,2852846,1978185770,1852912817,0⟩,⟨0,200,2,2852847,3261359,10739614442,10583705396,0⟩,⟨0,205,2,3261360,3694492,0,0,0⟩,⟨0,210,2,3694493,3948930,0,0,0⟩,⟨0,190,1,3948931,4770000,79394809359,79298111672,0⟩]
private def mask_Up_11_5_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200651, 24982659, 8273294, 3713649781)
  | 3 => (158224, 18365671, 5954222, 2552028159)
  | 4 => (125425, 14003375, 4227900, 1883885675)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_12 : checkProfileFor 3301 true 12 11 5 ivs_Up_11_5_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_12) (mask := mask_Up_11_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Up_11_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_12_3.symm | inr hi => subst hi; exact hst_Up_11_5_12_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_13_0 : statsWU 217 64 28 = (199578, 24748745, 8227996, 3662656529) := by decide +kernel
private theorem hst_Up_11_5_13_3 : statsWU 203 58 28 = (157325, 18182275, 5919625, 2514615375) := by decide +kernel
private theorem hst_Up_11_5_13_4 : statsWU 197 52 24 = (124700, 13859825, 4202950, 1855462775) := by decide +kernel
private def ivs_Up_11_5_13 : List AQInterval := [⟨4,175,2,1675112,2220794,1195237626,1090758739,0⟩,⟨3,183,2,2220795,2607689,5666688230,5541415674,0⟩,⟨3,188,2,2607690,2980197,0,0,0⟩,⟨0,202,2,2980198,3437922,5911114442,5756483339,0⟩,⟨0,207,2,3437923,3796070,0,0,0⟩,⟨0,212,2,3796071,4013689,0,0,0⟩,⟨3,180,1,4013690,4770000,54326844731,54250824392,0⟩]
private def mask_Up_11_5_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199578, 24748745, 8227996, 3662656529)
  | 3 => (157325, 18182275, 5919625, 2514615375)
  | 4 => (124700, 13859825, 4202950, 1855462775)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_13 : checkProfileFor 3301 true 13 11 5 ivs_Up_11_5_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_13) (mask := mask_Up_11_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Up_11_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_13_3.symm | inr hi => subst hi; exact hst_Up_11_5_13_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_14_0 : statsWU 216 64 28 = (198505, 24515904, 8182698, 3612130032) := by decide +kernel
private theorem hst_Up_11_5_14_3 : statsWU 202 58 28 = (156426, 17999778, 5885028, 2477568484) := by decide +kernel
private theorem hst_Up_11_5_14_4 : statsWU 196 52 24 = (123975, 13717000, 4178000, 1827326250) := by decide +kernel
private theorem hst_Up_11_5_14_14 : statsWU 166 47 20 = (84378, 7964852, 2545746, 900917822) := by decide +kernel
private def ivs_Up_11_5_14 : List AQInterval := [⟨4,177,2,1806183,2324603,0,0,0⟩,⟨3,184,2,2324604,2659509,6008685770,5882346078,0⟩,⟨0,198,2,2659510,3046051,15553114442,15395931423,0⟩,⟨0,202,2,3046052,3428433,5909614442,5754983736,0⟩,⟨0,207,2,3428434,3786235,0,0,0⟩,⟨0,211,2,3786236,3966899,0,0,0⟩,⟨0,213,2,3966900,4026196,0,0,0⟩,⟨14,154,1,4026197,4770000,15233909020,15193758028,0⟩]
private def mask_Up_11_5_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Up_11_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198505, 24515904, 8182698, 3612130032)
  | 3 => (156426, 17999778, 5885028, 2477568484)
  | 4 => (123975, 13717000, 4178000, 1827326250)
  | 14 => (84378, 7964852, 2545746, 900917822)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_14 : checkProfileFor 3301 true 14 11 5 ivs_Up_11_5_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_14) (mask := mask_Up_11_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_265.symm | inr hi => subst hi; exact hyWU_288.symm)
    (by intro i hi; unfold mask_Up_11_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_14_4.symm | inr hi => subst hi; exact hst_Up_11_5_14_14.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_15_0 : statsWU 215 64 28 = (197432, 24284136, 8137400, 3562068144) := by decide +kernel
private theorem hst_Up_11_5_15_3 : statsWU 201 58 28 = (155527, 17818180, 5850431, 2440885688) := by decide +kernel
private theorem hst_Up_11_5_15_4 : statsWU 195 52 24 = (123250, 13574900, 4153050, 1799474650) := by decide +kernel
private theorem hst_Up_11_5_15_14 : statsWU 165 47 20 = (83790, 7867244, 2527588, 884714894) := by decide +kernel
private def ivs_Up_11_5_15 : List AQInterval := [⟨4,178,2,1937254,2357481,0,0,0⟩,⟨3,185,2,2357482,2767572,1616688230,1492487574,0⟩,⟨0,199,2,2767573,3167023,10178617291,10023987776,0⟩,⟨0,204,2,3167024,3597386,1081114442,927761679,0⟩,⟨0,209,2,3597387,3874200,0,0,0⟩,⟨0,212,2,3874201,3988516,0,0,0⟩,⟨0,214,2,3988517,4020657,0,0,0⟩,⟨14,154,1,4020658,4707640,15233909020,15193758028,0⟩,⟨0,168,0,4707641,4770000,0,0,0⟩]
private def mask_Up_11_5_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Up_11_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (197432, 24284136, 8137400, 3562068144)
  | 3 => (155527, 17818180, 5850431, 2440885688)
  | 4 => (123250, 13574900, 4153050, 1799474650)
  | 14 => (83790, 7867244, 2527588, 884714894)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_15 : checkProfileFor 3301 true 15 11 5 ivs_Up_11_5_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_15) (mask := mask_Up_11_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_265.symm | inr hi => subst hi; exact hyWU_288.symm)
    (by intro i hi; unfold mask_Up_11_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_15_4.symm | inr hi => subst hi; exact hst_Up_11_5_15_14.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_16_6 : statsWU 239 71 33 = (271167, 37069877, 12466644, 6042779795) := by decide +kernel
private theorem hst_Up_11_5_16_10 : statsWU 230 61 29 = (198495, 25772010, 7867100, 4027508100) := by decide +kernel
private theorem hst_Up_11_5_16_16 : statsWU 230 62 29 = (204000, 26534705, 8208410, 4148829005) := by decide +kernel
private def ivs_Up_11_5_16 : List AQInterval := [⟨10,205,2,2068325,2655261,26143100148,25977439591,0⟩,⟨10,209,2,2655262,3100227,11992105560,11832338865,0⟩,⟨16,214,2,3100228,3566796,757099645,597958225,0⟩,⟨6,226,2,3566797,4076265,19919486195,19710233450,0⟩,⟨6,232,2,4076266,4631687,2018486195,1813971248,0⟩,⟨6,239,2,4631688,4770000,0,0,0⟩]
private def mask_Up_11_5_16 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Up_11_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (271167, 37069877, 12466644, 6042779795)
  | 10 => (198495, 25772010, 7867100, 4027508100)
  | 16 => (204000, 26534705, 8208410, 4148829005)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_16 : checkProfileFor 3301 true 16 11 5 ivs_Up_11_5_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_16) (mask := mask_Up_11_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_206.symm)
    (by intro i hi; unfold mask_Up_11_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_16_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_16_10.symm | inr hi => subst hi; exact hst_Up_11_5_16_16.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_17_6 : statsWU 238 71 33 = (269841, 36752963, 12404237, 5967037349) := by decide +kernel
private theorem hst_Up_11_5_17_10 : statsWU 229 61 29 = (197505, 25544310, 7827045, 3975137100) := by decide +kernel
private theorem hst_Up_11_5_17_15 : statsWU 229 64 29 = (213840, 27807390, 8856090, 4334126130) := by decide +kernel
private def ivs_Up_11_5_17 : List AQInterval := [⟨10,206,2,2199396,2782266,21292102851,21128799283,0⟩,⟨10,211,2,2782267,3268522,7537105560,7378517955,0⟩,⟨15,216,2,3268523,3743280,859082613,693152493,0⟩,⟨6,228,2,3743281,4258029,13952486195,13744812716,0⟩,⟨6,234,2,4258030,4756945,0,0,0⟩,⟨6,240,2,4756946,4770000,0,0,0⟩]
private def mask_Up_11_5_17 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_11_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (269841, 36752963, 12404237, 5967037349)
  | 10 => (197505, 25544310, 7827045, 3975137100)
  | 15 => (213840, 27807390, 8856090, 4334126130)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_17 : checkProfileFor 3301 true 17 11 5 ivs_Up_11_5_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_17) (mask := mask_Up_11_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_193.symm)
    (by intro i hi; unfold mask_Up_11_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_17_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_17_10.symm | inr hi => subst hi; exact hst_Up_11_5_17_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_18_6 : statsWU 237 71 33 = (268515, 36437375, 12341830, 5891927405) := by decide +kernel
private theorem hst_Up_11_5_18_10 : statsWU 228 61 29 = (196515, 25317600, 7786990, 3923220510) := by decide +kernel
private theorem hst_Up_11_5_18_17 : statsWU 228 65 29 = (218115, 28304630, 9158440, 4395432020) := by decide +kernel
private def ivs_Up_11_5_18 : List AQInterval := [⟨10,208,2,2330467,2961782,16837102851,16674978373,0⟩,⟨10,213,2,2961783,3431146,3082105560,2924697045,0⟩,⟨17,218,2,3431147,3892955,0,0,0⟩,⟨6,230,2,3892956,4434693,7985486195,7779391982,0⟩,⟨6,236,2,4434694,4770000,0,0,0⟩]
private def mask_Up_11_5_18 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Up_11_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (268515, 36437375, 12341830, 5891927405)
  | 10 => (196515, 25317600, 7786990, 3923220510)
  | 17 => (218115, 28304630, 9158440, 4395432020)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_18 : checkProfileFor 3301 true 18 11 5 ivs_Up_11_5_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_18) (mask := mask_Up_11_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Up_11_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_18_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_18_10.symm | inr hi => subst hi; exact hst_Up_11_5_18_17.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_19_6 : statsWU 236 71 33 = (267189, 36123113, 12279423, 5817447311) := by decide +kernel
private theorem hst_Up_11_5_19_10 : statsWU 227 61 29 = (195525, 25091880, 7746935, 3871756350) := by decide +kernel
private theorem hst_Up_11_5_19_16 : statsWU 227 62 29 = (200940, 25833965, 8082665, 3988357505) := by decide +kernel
private theorem hst_Up_11_5_19_17 : statsWU 227 65 29 = (217005, 28051550, 9110765, 4337729780) := by decide +kernel
private def ivs_Up_11_5_19 : List AQInterval := [⟨10,209,2,2461538,3009579,17224100148,17060800153,0⟩,⟨16,213,2,3009580,3430686,5768596866,5607025806,0⟩,⟨17,218,2,3430687,3883913,0,0,0⟩,⟨6,230,2,3883914,4425453,7983986195,7777892379,0⟩,⟨6,236,2,4425454,4770000,0,0,0⟩]
private def mask_Up_11_5_19 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16) || ((i == 17))))
private def pSt_Up_11_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (267189, 36123113, 12279423, 5817447311)
  | 10 => (195525, 25091880, 7746935, 3871756350)
  | 16 => (200940, 25833965, 8082665, 3988357505)
  | 17 => (217005, 28051550, 9110765, 4337729780)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_19 : checkProfileFor 3301 true 19 11 5 ivs_Up_11_5_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_19) (mask := mask_Up_11_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_206.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Up_11_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_19_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_19_10.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_19_16.symm | inr hi => subst hi; exact hst_Up_11_5_19_17.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_20_6 : statsWU 235 71 33 = (265863, 35810177, 12217016, 5743594415) := by decide +kernel
private theorem hst_Up_11_5_20_10 : statsWU 226 61 29 = (194535, 24867150, 7706880, 3820742640) := by decide +kernel
private theorem hst_Up_11_5_20_15 : statsWU 226 64 29 = (210600, 27068670, 8718915, 4165695810) := by decide +kernel
private def ivs_Up_11_5_20 : List AQInterval := [⟨10,211,2,2592609,3180505,12769100148,12606979243,0⟩,⟨15,215,2,3180506,3603263,6217079706,6048577423,0⟩,⟨6,226,2,3603264,4102320,12336993075,12132478525,0⟩,⟨6,232,2,4102321,4595630,2016986195,1812471645,0⟩,⟨6,238,2,4595631,4770000,0,0,0⟩]
private def mask_Up_11_5_20 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_11_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (265863, 35810177, 12217016, 5743594415)
  | 10 => (194535, 24867150, 7706880, 3820742640)
  | 15 => (210600, 27068670, 8718915, 4165695810)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_20 : checkProfileFor 3301 true 20 11 5 ivs_Up_11_5_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_20) (mask := mask_Up_11_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_193.symm)
    (by intro i hi; unfold mask_Up_11_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_20_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_20_10.symm | inr hi => subst hi; exact hst_Up_11_5_20_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_21_6 : statsWU 234 71 33 = (264537, 35498567, 12154609, 5670366065) := by decide +kernel
private theorem hst_Up_11_5_21_10 : statsWU 225 61 29 = (193545, 24643410, 7666825, 3770177400) := by decide +kernel
private theorem hst_Up_11_5_21_15 : statsWU 225 64 29 = (209520, 26824590, 8673190, 4110533730) := by decide +kernel
private def ivs_Up_11_5_21 : List AQInterval := [⟨10,212,2,2723680,3293754,7922602851,7762837744,0⟩,⟨15,217,2,3293755,3767505,1357079706,1189863703,0⟩,⟨6,228,2,3767506,4283984,6369993075,6167057791,0⟩,⟨6,234,2,4283985,4720901,0,0,0⟩,⟨6,239,2,4720902,4770000,0,0,0⟩]
private def mask_Up_11_5_21 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_11_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (264537, 35498567, 12154609, 5670366065)
  | 10 => (193545, 24643410, 7666825, 3770177400)
  | 15 => (209520, 26824590, 8673190, 4110533730)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_21 : checkProfileFor 3301 true 21 11 5 ivs_Up_11_5_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_21) (mask := mask_Up_11_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_193.symm)
    (by intro i hi; unfold mask_Up_11_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_21_10.symm | inr hi => subst hi; exact hst_Up_11_5_21_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_22_6 : statsWU 233 71 33 = (263211, 35188283, 12092202, 5597759609) := by decide +kernel
private theorem hst_Up_11_5_22_10 : statsWU 224 61 29 = (192555, 24420660, 7626770, 3720058650) := by decide +kernel
private theorem hst_Up_11_5_22_17 : statsWU 224 65 29 = (213675, 27298970, 8967740, 4167644480) := by decide +kernel
private def ivs_Up_11_5_22 : List AQInterval := [⟨10,214,2,2854751,3384602,8686097451,8523986471,0⟩,⟨17,218,2,3384603,3819122,4235568279,4063053914,0⟩,⟨6,229,2,3819123,4338804,7155989630,6951478653,0⟩,⟨6,235,2,4338805,4768143,0,0,0⟩,⟨6,240,2,4768144,4770000,0,0,0⟩]
private def mask_Up_11_5_22 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Up_11_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (263211, 35188283, 12092202, 5597759609)
  | 10 => (192555, 24420660, 7626770, 3720058650)
  | 17 => (213675, 27298970, 8967740, 4167644480)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_22 : checkProfileFor 3301 true 22 11 5 ivs_Up_11_5_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_22) (mask := mask_Up_11_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Up_11_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_22_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_22_10.symm | inr hi => subst hi; exact hst_Up_11_5_22_17.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_23_6 : statsWU 232 71 33 = (261885, 34879325, 12029795, 5525772395) := by decide +kernel
private theorem hst_Up_11_5_23_10 : statsWU 223 61 29 = (191565, 24198900, 7586715, 3670384410) := by decide +kernel
private theorem hst_Up_11_5_23_17 : statsWU 223 65 29 = (212565, 27050330, 8920065, 4111949120) := by decide +kernel
private def ivs_Up_11_5_23 : List AQInterval := [⟨10,215,2,2985822,3495963,3844100148,3684341393,0⟩,⟨17,219,2,3495964,3910775,0,0,0⟩,⟨6,230,2,3910776,4388935,7932986195,7726905877,0⟩,⟨6,236,2,4388936,4770000,0,0,0⟩]
private def mask_Up_11_5_23 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Up_11_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (261885, 34879325, 12029795, 5525772395)
  | 10 => (191565, 24198900, 7586715, 3670384410)
  | 17 => (212565, 27050330, 8920065, 4111949120)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_23 : checkProfileFor 3301 true 23 11 5 ivs_Up_11_5_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_23) (mask := mask_Up_11_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Up_11_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_23_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_5_23_10.symm | inr hi => subst hi; exact hst_Up_11_5_23_17.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_24_6 : statsWU 231 71 33 = (260559, 34571693, 11967388, 5454401771) := by decide +kernel
private theorem hst_Up_11_5_24_16 : statsWU 222 62 29 = (195840, 24686465, 7873090, 3730159805) := by decide +kernel
private def ivs_Up_11_5_24 : List AQInterval := [⟨16,217,2,3116893,3661374,1996091326,1833319341,0⟩,⟨6,227,2,3661375,4130066,13053989630,12847917649,0⟩,⟨6,232,2,4130067,4572609,0,0,0⟩,⟨6,238,2,4572610,4770000,0,0,0⟩]
private def mask_Up_11_5_24 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Up_11_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (260559, 34571693, 11967388, 5454401771)
  | 16 => (195840, 24686465, 7873090, 3730159805)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_24 : checkProfileFor 3301 true 24 11 5 ivs_Up_11_5_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_24) (mask := mask_Up_11_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => subst hi; exact hyWU_206.symm)
    (by intro i hi; unfold mask_Up_11_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_24_6.symm | inr hi => subst hi; exact hst_Up_11_5_24_16.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_25_6 : statsWU 230 71 33 = (259233, 34265387, 11904981, 5383645085) := by decide +kernel
private theorem hst_Up_11_5_25_15 : statsWU 221 64 29 = (205200, 25859070, 8490290, 3894734610) := by decide +kernel
private def ivs_Up_11_5_25 : List AQInterval := [⟨15,218,2,3247964,3788154,1784576806,1616096358,0⟩,⟨6,229,2,3788155,4310181,7086989630,6882496915,0⟩,⟨6,235,2,4310182,4740496,0,0,0⟩,⟨6,240,2,4740497,4770000,0,0,0⟩]
private def mask_Up_11_5_25 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Up_11_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (259233, 34265387, 11904981, 5383645085)
  | 15 => (205200, 25859070, 8490290, 3894734610)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_25 : checkProfileFor 3301 true 25 11 5 ivs_Up_11_5_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_25) (mask := mask_Up_11_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => subst hi; exact hyWU_193.symm)
    (by intro i hi; unfold mask_Up_11_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_25_6.symm | inr hi => subst hi; exact hst_Up_11_5_25_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_26_6 : statsWU 229 71 33 = (257907, 33960407, 11842574, 5313499685) := by decide +kernel
private theorem hst_Up_11_5_26_17 : statsWU 220 65 29 = (209235, 26311070, 8777040, 3947831180) := by decide +kernel
private def ivs_Up_11_5_26 : List AQInterval := [⟨17,220,2,3379035,3882604,5077062380,4901983395,0⟩,⟨6,230,2,3882605,4361434,7805486195,7599439622,0⟩,⟨6,235,2,4361435,4730581,0,0,0⟩,⟨6,240,2,4730582,4770000,0,0,0⟩]
private def mask_Up_11_5_26 (i : Nat) : Bool := (i == 6) || ((i == 17))
private def pSt_Up_11_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (257907, 33960407, 11842574, 5313499685)
  | 17 => (209235, 26311070, 8777040, 3947831180)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_26 : checkProfileFor 3301 true 26 11 5 ivs_Up_11_5_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_26) (mask := mask_Up_11_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Up_11_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_26_6.symm | inr hi => subst hi; exact hst_Up_11_5_26_17.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_27_6 : statsWU 228 71 33 = (256581, 33656753, 11780167, 5243962919) := by decide +kernel
private theorem hst_Up_11_5_27_17 : statsWU 219 65 29 = (208125, 26066870, 8729365, 3894107180) := by decide +kernel
private def ivs_Up_11_5_27 : List AQInterval := [⟨17,222,2,3510106,4038287,82062380,0,0⟩,⟨6,231,2,4038288,4474337,1077989630,875087297,0⟩,⟨6,237,2,4474338,4770000,0,0,0⟩]
private def mask_Up_11_5_27 (i : Nat) : Bool := (i == 6) || ((i == 17))
private def pSt_Up_11_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (256581, 33656753, 11780167, 5243962919)
  | 17 => (208125, 26066870, 8729365, 3894107180)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_27 : checkProfileFor 3301 true 27 11 5 ivs_Up_11_5_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_27) (mask := mask_Up_11_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Up_11_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_5_27_6.symm | inr hi => subst hi; exact hst_Up_11_5_27_17.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_28_6 : statsWU 227 71 33 = (255255, 33354425, 11717760, 5175032135) := by decide +kernel
private def ivs_Up_11_5_28 : List AQInterval := [⟨6,229,2,3641177,4212788,14235982770,14026874533,0⟩,⟨6,233,2,4212789,4596212,0,0,0⟩,⟨6,238,2,4596213,4770000,0,0,0⟩]
private def mask_Up_11_5_28 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (255255, 33354425, 11717760, 5175032135)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_28 : checkProfileFor 3301 true 28 11 5 ivs_Up_11_5_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_28) (mask := mask_Up_11_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Up_11_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_5_28_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_29_6 : statsWU 226 71 33 = (253929, 33053423, 11655353, 5106704681) := by decide +kernel
private def ivs_Up_11_5_29 : List AQInterval := [⟨6,231,2,3772248,4389392,8268982770,8061453799,0⟩,⟨6,236,2,4389393,4753286,0,0,0⟩,⟨6,240,2,4753287,4770000,0,0,0⟩]
private def mask_Up_11_5_29 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (253929, 33053423, 11655353, 5106704681)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_29 : checkProfileFor 3301 true 29 11 5 ivs_Up_11_5_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_29) (mask := mask_Up_11_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Up_11_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_5_29_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_30_6 : statsWU 225 71 33 = (252603, 32753747, 11592946, 5038977905) := by decide +kernel
private def ivs_Up_11_5_30 : List AQInterval := [⟨6,232,2,3903319,4431533,8820979356,8611948931,0⟩,⟨6,236,2,4431534,4742222,0,0,0⟩,⟨6,240,2,4742223,4770000,0,0,0⟩]
private def mask_Up_11_5_30 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (252603, 32753747, 11592946, 5038977905)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_30 : checkProfileFor 3301 true 30 11 5 ivs_Up_11_5_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_30) (mask := mask_Up_11_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Up_11_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_5_30_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_31_6 : statsWU 224 71 33 = (251277, 32455397, 11530539, 4971849155) := by decide +kernel
private def ivs_Up_11_5_31 : List AQInterval := [⟨6,234,2,4034390,4599002,2853979356,2646528197,0⟩,⟨6,238,2,4599003,4770000,0,0,0⟩]
private def mask_Up_11_5_31 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (251277, 32455397, 11530539, 4971849155)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_31 : checkProfileFor 3301 true 31 11 5 ivs_Up_11_5_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_31) (mask := mask_Up_11_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Up_11_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_5_31_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_32_6 : statsWU 223 71 33 = (249951, 32158373, 11468132, 4905315779) := by decide +kernel
private def ivs_Up_11_5_32 : List AQInterval := [⟨6,236,2,4165461,4718885,0,0,0⟩,⟨6,240,2,4718886,4770000,0,0,0⟩]
private def mask_Up_11_5_32 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (249951, 32158373, 11468132, 4905315779)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_32 : checkProfileFor 3301 true 32 11 5 ivs_Up_11_5_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_32) (mask := mask_Up_11_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Up_11_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_5_32_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_33_6 : statsWU 222 71 33 = (248625, 31862675, 11405725, 4839375125) := by decide +kernel
private def ivs_Up_11_5_33 : List AQInterval := [⟨6,238,2,4296532,4770000,0,0,0⟩]
private def mask_Up_11_5_33 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (248625, 31862675, 11405725, 4839375125)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_33 : checkProfileFor 3301 true 33 11 5 ivs_Up_11_5_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_33) (mask := mask_Up_11_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Up_11_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_5_33_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_5_34_6 : statsWU 221 71 33 = (247299, 31568303, 11343318, 4774024541) := by decide +kernel
private def ivs_Up_11_5_34 : List AQInterval := [⟨6,240,2,4427603,4770000,0,0,0⟩]
private def mask_Up_11_5_34 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (247299, 31568303, 11343318, 4774024541)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_5_34 : checkProfileFor 3301 true 34 11 5 ivs_Up_11_5_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_5) (ySt := yStLit) (pSt := pSt_Up_11_5_34) (mask := mask_Up_11_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Up_11_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_5_34_6.symm)
    (by decide +kernel)

theorem groupUp_11_5_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 11 5 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_Up_11_5_6, hpr_Up_11_5_6⟩
  | 7 => exact ⟨ivs_Up_11_5_7, hpr_Up_11_5_7⟩
  | 8 => exact ⟨ivs_Up_11_5_8, hpr_Up_11_5_8⟩
  | 9 => exact ⟨ivs_Up_11_5_9, hpr_Up_11_5_9⟩
  | 10 => exact ⟨ivs_Up_11_5_10, hpr_Up_11_5_10⟩
  | 11 => exact ⟨ivs_Up_11_5_11, hpr_Up_11_5_11⟩
  | 12 => exact ⟨ivs_Up_11_5_12, hpr_Up_11_5_12⟩
  | 13 => exact ⟨ivs_Up_11_5_13, hpr_Up_11_5_13⟩
  | 14 => exact ⟨ivs_Up_11_5_14, hpr_Up_11_5_14⟩
  | 15 => exact ⟨ivs_Up_11_5_15, hpr_Up_11_5_15⟩
  | 16 => exact ⟨ivs_Up_11_5_16, hpr_Up_11_5_16⟩
  | 17 => exact ⟨ivs_Up_11_5_17, hpr_Up_11_5_17⟩
  | 18 => exact ⟨ivs_Up_11_5_18, hpr_Up_11_5_18⟩
  | 19 => exact ⟨ivs_Up_11_5_19, hpr_Up_11_5_19⟩
  | 20 => exact ⟨ivs_Up_11_5_20, hpr_Up_11_5_20⟩
  | 21 => exact ⟨ivs_Up_11_5_21, hpr_Up_11_5_21⟩
  | 22 => exact ⟨ivs_Up_11_5_22, hpr_Up_11_5_22⟩
  | 23 => exact ⟨ivs_Up_11_5_23, hpr_Up_11_5_23⟩
  | 24 => exact ⟨ivs_Up_11_5_24, hpr_Up_11_5_24⟩
  | 25 => exact ⟨ivs_Up_11_5_25, hpr_Up_11_5_25⟩
  | 26 => exact ⟨ivs_Up_11_5_26, hpr_Up_11_5_26⟩
  | 27 => exact ⟨ivs_Up_11_5_27, hpr_Up_11_5_27⟩
  | 28 => exact ⟨ivs_Up_11_5_28, hpr_Up_11_5_28⟩
  | 29 => exact ⟨ivs_Up_11_5_29, hpr_Up_11_5_29⟩
  | 30 => exact ⟨ivs_Up_11_5_30, hpr_Up_11_5_30⟩
  | 31 => exact ⟨ivs_Up_11_5_31, hpr_Up_11_5_31⟩
  | 32 => exact ⟨ivs_Up_11_5_32, hpr_Up_11_5_32⟩
  | 33 => exact ⟨ivs_Up_11_5_33, hpr_Up_11_5_33⟩
  | 34 => exact ⟨ivs_Up_11_5_34, hpr_Up_11_5_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
