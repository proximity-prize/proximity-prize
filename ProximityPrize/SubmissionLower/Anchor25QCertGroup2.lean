import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Lo_5_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (yB159, yT159)
  | 5 => (yB233, yT233)
  | 7 => (yB180, yT180)
  | 9 => (yB259, yT259)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo_5_1_4_2 : statsWU 213 70 33 = (231268, 28537373, 10459029, 4163812057) := by decide +kernel
private theorem hst_Lo_5_1_4_5 : statsWU 206 58 28 = (160022, 18735160, 6023416, 2627958598) := by decide +kernel
private theorem hst_Lo_5_1_4_9 : statsWU 191 53 24 = (124125, 13451000, 4253325, 1748804750) := by decide +kernel
private def ivs_Lo_5_1_4 : List AQInterval := [⟨5,176,6,519179,682634,0,0,0⟩,⟨9,162,5,682635,777745,19803487490,19598055473,0⟩,⟨5,176,5,777746,904579,27963357024,27705320125,0⟩,⟨5,179,5,904580,1020302,4939367440,4687750825,0⟩,⟨5,183,5,1020303,1140861,8043346661,7783172711,0⟩,⟨5,186,5,1140862,1226499,0,0,0⟩,⟨5,188,5,1226500,1271565,0,0,0⟩,⟨9,171,4,1271566,1372738,21451602238,21291561613,0⟩,⟨9,174,4,1372739,1492615,24419591730,24255084855,0⟩,⟨2,201,5,1492616,1590989,14979108610,14623740015,0⟩,⟨5,189,4,1590990,1708056,39207479392,38996906622,0⟩,⟨2,160,0,1708057,3970000,0,0,0⟩]
private def mask_Lo_5_1_4 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_5_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (231268, 28537373, 10459029, 4163812057)
  | 5 => (160022, 18735160, 6023416, 2627958598)
  | 9 => (124125, 13451000, 4253325, 1748804750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_4 : checkProfileFor 2550 false 4 5 1 ivs_Lo_5_1_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_4) (mask := mask_Lo_5_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Lo_5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_1_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_1_4_5.symm | inr hi => subst hi; exact hst_Lo_5_1_4_9.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_5_2 : statsWU 212 70 33 = (229976, 28262177, 10399036, 4105195309) := by decide +kernel
private theorem hst_Lo_5_1_5_5 : statsWU 205 58 28 = (159123, 18549966, 5988819, 2589808634) := by decide +kernel
private theorem hst_Lo_5_1_5_9 : statsWU 190 53 24 = (123375, 13307750, 4227050, 1721444000) := by decide +kernel
private def ivs_Lo_5_1_5 : List AQInterval := [⟨9,164,5,650250,829300,20655478819,20446519854,0⟩,⟨5,177,5,829301,934118,28667351835,28407185031,0⟩,⟨5,180,5,934119,1051195,5643362226,5389605781,0⟩,⟨5,183,5,1051196,1138899,7971346661,7711179857,0⟩,⟨5,186,5,1138900,1224312,0,0,0⟩,⟨5,188,5,1224313,1268734,0,0,0⟩,⟨9,171,4,1268735,1368601,21451602238,21291561613,0⟩,⟨9,173,4,1368602,1453475,23391595223,23228577098,0⟩,⟨9,175,4,1453476,1559907,6451602238,6293050363,0⟩,⟨2,203,5,1559908,1650666,19379094514,19017693107,0⟩,⟨2,205,5,1650667,1725999,0,0,0⟩,⟨2,208,5,1726000,1817476,0,0,0⟩,⟨2,159,0,1817477,3970000,0,0,0⟩]
private def mask_Lo_5_1_5 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_5_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (229976, 28262177, 10399036, 4105195309)
  | 5 => (159123, 18549966, 5988819, 2589808634)
  | 9 => (123375, 13307750, 4227050, 1721444000)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_5 : checkProfileFor 2550 false 5 5 1 ivs_Lo_5_1_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_5) (mask := mask_Lo_5_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Lo_5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_1_5_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_1_5_5.symm | inr hi => subst hi; exact hst_Lo_5_1_5_9.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_6_2 : statsWU 211 70 33 = (228684, 27988273, 10339043, 4047127661) := by decide +kernel
private theorem hst_Lo_5_1_6_5 : statsWU 204 58 28 = (158224, 18365671, 5954222, 2552028159) := by decide +kernel
private theorem hst_Lo_5_1_6_9 : statsWU 189 53 24 = (122625, 13165250, 4200775, 1694369000) := by decide +kernel
private def ivs_Lo_5_1_6 : List AQInterval := [⟨5,178,5,781321,961954,29287346661,29025064244,0⟩,⟨5,181,5,961955,1080283,6343357024,6087465910,0⟩,⟨5,184,5,1080284,1169883,0,0,0⟩,⟨5,187,5,1169884,1245225,0,0,0⟩,⟨5,189,5,1245226,1283854,0,0,0⟩,⟨9,171,4,1283855,1363948,21451602238,21291561613,0⟩,⟨9,173,4,1363949,1450252,23387595223,23224577495,0⟩,⟨9,175,4,1450253,1556498,6451602238,6293050363,0⟩,⟨2,203,5,1556499,1647130,18795094514,18433751069,0⟩,⟨2,205,5,1647131,1721674,0,0,0⟩,⟨5,192,4,1721675,1840150,19831483538,19624479798,0⟩,⟨5,195,4,1840151,1982970,499487695,296052985,0⟩,⟨2,159,0,1982971,3970000,0,0,0⟩]
private def mask_Lo_5_1_6 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_5_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (228684, 27988273, 10339043, 4047127661)
  | 5 => (158224, 18365671, 5954222, 2552028159)
  | 9 => (122625, 13165250, 4200775, 1694369000)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_6 : checkProfileFor 2550 false 6 5 1 ivs_Lo_5_1_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_6) (mask := mask_Lo_5_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Lo_5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_1_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_1_6_5.symm | inr hi => subst hi; exact hst_Lo_5_1_6_9.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_7_2 : statsWU 210 70 33 = (227392, 27715661, 10279050, 3989606529) := by decide +kernel
private theorem hst_Lo_5_1_7_5 : statsWU 203 58 28 = (157325, 18182275, 5919625, 2514615375) := by decide +kernel
private theorem hst_Lo_5_1_7_7 : statsWU 203 66 30 = (196137, 23032907, 8343898, 3201700243) := by decide +kernel
private theorem hst_Lo_5_1_7_9 : statsWU 188 53 24 = (121875, 13023500, 4174500, 1667578250) := by decide +kernel
private def ivs_Lo_5_1_7 : List AQInterval := [⟨5,182,5,912392,1107616,6983351835,6725337168,0⟩,⟨5,185,5,1107617,1194579,0,0,0⟩,⟨5,187,5,1194580,1242397,0,0,0⟩,⟨5,189,5,1242398,1279679,0,0,0⟩,⟨9,171,4,1279680,1359383,21451602238,21291561613,0⟩,⟨9,173,4,1359384,1447091,23375595223,23212578686,0⟩,⟨9,175,4,1447092,1553152,6451602238,6293050363,0⟩,⟨2,203,5,1553153,1643496,18111094514,17749818956,0⟩,⟨2,205,5,1643497,1716713,0,0,0⟩,⟨5,192,4,1716714,1837444,19827483538,19620480195,0⟩,⟨5,195,4,1837445,1980173,499487695,296052985,0⟩,⟨7,198,4,1980174,2132981,24019386664,23773508287,0⟩,⟨2,207,4,2132982,2308377,61275272798,60980491961,0⟩,⟨2,160,0,2308378,3970000,0,0,0⟩]
private def mask_Lo_5_1_7 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_5_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (227392, 27715661, 10279050, 3989606529)
  | 5 => (157325, 18182275, 5919625, 2514615375)
  | 7 => (196137, 23032907, 8343898, 3201700243)
  | 9 => (121875, 13023500, 4174500, 1667578250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_7 : checkProfileFor 2550 false 7 5 1 ivs_Lo_5_1_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_7) (mask := mask_Lo_5_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Lo_5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_1_7_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_1_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_1_7_7.symm | inr hi => subst hi; exact hst_Lo_5_1_7_9.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_8_2 : statsWU 209 70 33 = (226100, 27444341, 10219057, 3932629329) := by decide +kernel
private theorem hst_Lo_5_1_8_5 : statsWU 202 58 28 = (156426, 17999778, 5885028, 2477568484) := by decide +kernel
private theorem hst_Lo_5_1_8_7 : statsWU 202 66 30 = (194990, 22800066, 8293802, 3154433520) := by decide +kernel
private theorem hst_Lo_5_1_8_9 : statsWU 187 53 24 = (121125, 12882500, 4148225, 1641070250) := by decide +kernel
private def ivs_Lo_5_1_8 : List AQInterval := [⟨5,186,5,1043463,1202563,9571331246,9304885887,0⟩,⟨5,188,5,1202564,1259860,0,0,0⟩,⟨5,189,5,1259861,1275301,0,0,0⟩,⟨9,171,4,1275302,1354898,21447602238,21287562010,0⟩,⟨9,173,4,1354899,1443991,23351595223,23188581068,0⟩,⟨9,175,4,1443992,1549867,6451602238,6293050363,0⟩,⟨2,202,5,1549868,1607678,15231101546,14872903532,0⟩,⟨2,204,5,1607679,1666523,19423087515,19058903138,0⟩,⟨5,191,4,1666524,1796029,18475487695,18270268867,0⟩,⟨5,194,4,1796030,1937492,0,0,0⟩,⟨5,197,4,1937493,2043186,3231479392,3024477240,0⟩,⟨7,199,4,2043187,2173159,26319381566,26071251008,0⟩,⟨2,207,4,2173160,2338011,23599295401,23317227298,0⟩,⟨2,159,0,2338012,3970000,0,0,0⟩]
private def mask_Lo_5_1_8 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_5_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (226100, 27444341, 10219057, 3932629329)
  | 5 => (156426, 17999778, 5885028, 2477568484)
  | 7 => (194990, 22800066, 8293802, 3154433520)
  | 9 => (121125, 12882500, 4148225, 1641070250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_8 : checkProfileFor 2550 false 8 5 1 ivs_Lo_5_1_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_8) (mask := mask_Lo_5_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Lo_5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_1_8_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_1_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_1_8_7.symm | inr hi => subst hi; exact hst_Lo_5_1_8_9.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_9_2 : statsWU 208 70 33 = (224808, 27174313, 10159064, 3876193477) := by decide +kernel
private theorem hst_Lo_5_1_9_5 : statsWU 201 58 28 = (155527, 17818180, 5850431, 2440885688) := by decide +kernel
private theorem hst_Lo_5_1_9_7 : statsWU 201 66 30 = (193843, 22568372, 8243706, 3107631332) := by decide +kernel
private theorem hst_Lo_5_1_9_9 : statsWU 186 53 24 = (120375, 12742250, 4121950, 1614843500) := by decide +kernel
private def ivs_Lo_5_1_9 : List AQInterval := [⟨5,190,5,1174534,1275027,0,0,0⟩,⟨9,171,4,1275028,1350481,21435602238,21275563201,0⟩,⟨9,173,4,1350482,1440568,23307595223,23144585435,0⟩,⟨9,175,4,1440569,1546640,6447602238,6289050760,0⟩,⟨2,202,5,1546641,1602105,14439101546,14080982138,0⟩,⟨2,204,5,1602106,1661328,18391087515,18027005564,0⟩,⟨5,191,4,1661329,1792711,18463487695,18258270058,0⟩,⟨5,194,4,1792712,1934777,0,0,0⟩,⟨5,197,4,1934778,2040189,3207479392,3000479622,0⟩,⟨7,199,4,2040190,2169983,26127381566,25879270064,0⟩,⟨2,207,4,2169984,2334855,23407295401,23125246354,0⟩,⟨2,211,4,2334856,2528756,0,0,0⟩,⟨2,159,0,2528757,3970000,0,0,0⟩]
private def mask_Lo_5_1_9 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_5_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (224808, 27174313, 10159064, 3876193477)
  | 5 => (155527, 17818180, 5850431, 2440885688)
  | 7 => (193843, 22568372, 8243706, 3107631332)
  | 9 => (120375, 12742250, 4121950, 1614843500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_9 : checkProfileFor 2550 false 9 5 1 ivs_Lo_5_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_9) (mask := mask_Lo_5_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Lo_5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_1_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_1_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_1_9_7.symm | inr hi => subst hi; exact hst_Lo_5_1_9_9.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_10_2 : statsWU 207 70 33 = (223516, 26905577, 10099071, 3820296389) := by decide +kernel
private theorem hst_Lo_5_1_10_5 : statsWU 200 58 28 = (154628, 17637481, 5815834, 2404565189) := by decide +kernel
private theorem hst_Lo_5_1_10_7 : statsWU 200 66 30 = (192696, 22337825, 8193610, 3061291385) := by decide +kernel
private theorem hst_Lo_5_1_10_9 : statsWU 185 53 24 = (119625, 12602750, 4095675, 1588896500) := by decide +kernel
private def ivs_Lo_5_1_10 : List AQInterval := [⟨9,173,4,1305605,1436484,23235595223,23072592581,0⟩,⟨9,175,4,1436485,1543464,6435602238,6277051951,0⟩,⟨9,177,4,1543465,1621167,8307595223,8146074185,0⟩,⟨5,190,4,1621168,1747155,17151491862,16948058740,0⟩,⟨5,193,4,1747156,1862687,21071479392,20862706620,0⟩,⟨5,195,4,1862688,1972047,483487695,280054573,0⟩,⟨5,198,4,1972048,2070283,0,0,0⟩,⟨7,200,4,2070284,2207297,28211376489,27961042581,0⟩,⟨2,208,4,2207298,2374354,25951289714,25666730436,0⟩,⟨2,212,4,2374355,2569097,415289714,133264884,0⟩,⟨2,216,4,2569098,2715946,0,0,0⟩,⟨2,159,0,2715947,3970000,0,0,0⟩]
private def mask_Lo_5_1_10 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_5_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (223516, 26905577, 10099071, 3820296389)
  | 5 => (154628, 17637481, 5815834, 2404565189)
  | 7 => (192696, 22337825, 8193610, 3061291385)
  | 9 => (119625, 12602750, 4095675, 1588896500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_10 : checkProfileFor 2550 false 10 5 1 ivs_Lo_5_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_10) (mask := mask_Lo_5_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Lo_5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_1_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_1_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_1_10_7.symm | inr hi => subst hi; exact hst_Lo_5_1_10_9.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_11_2 : statsWU 206 70 33 = (222224, 26638133, 10039078, 3764935481) := by decide +kernel
private theorem hst_Lo_5_1_11_5 : statsWU 199 58 28 = (153729, 17457681, 5781237, 2368605189) := by decide +kernel
private theorem hst_Lo_5_1_11_7 : statsWU 199 66 30 = (191549, 22108425, 8143514, 3015411385) := by decide +kernel
private theorem hst_Lo_5_1_11_9 : statsWU 184 53 24 = (118875, 12464000, 4069400, 1563227750) := by decide +kernel
private def ivs_Lo_5_1_11 : List AQInterval := [⟨9,176,4,1436676,1581265,7319598726,7159566438,0⟩,⟨5,189,4,1581266,1665971,38803479392,38592946719,0⟩,⟨5,191,4,1665972,1786235,18395487695,18190276807,0⟩,⟨5,194,4,1786236,1891205,22271475259,22060942586,0⟩,⟨5,196,4,1891206,2003352,1767483538,1562272650,0⟩,⟨7,199,4,2003353,2162417,25579381566,25331324453,0⟩,⟨2,207,4,2162418,2328501,22859295401,22577300743,0⟩,⟨2,211,4,2328502,2483382,33855272798,33563213396,0⟩,⟨2,214,4,2483383,2637205,5763278411,5476235501,0⟩,⟨2,218,4,2637206,2780785,0,0,0⟩,⟨2,205,3,2780786,3096638,102975465154,102752910924,0⟩,⟨2,160,0,3096639,3970000,0,0,0⟩]
private def mask_Lo_5_1_11 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_5_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (222224, 26638133, 10039078, 3764935481)
  | 5 => (153729, 17457681, 5781237, 2368605189)
  | 7 => (191549, 22108425, 8143514, 3015411385)
  | 9 => (118875, 12464000, 4069400, 1563227750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_11 : checkProfileFor 2550 false 11 5 1 ivs_Lo_5_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_11) (mask := mask_Lo_5_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Lo_5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_1_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_1_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_1_11_7.symm | inr hi => subst hi; exact hst_Lo_5_1_11_9.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_12_2 : statsWU 205 70 33 = (220932, 26371981, 9979085, 3710108169) := by decide +kernel
private theorem hst_Lo_5_1_12_5 : statsWU 198 58 28 = (152830, 17278780, 5746640, 2333003890) := by decide +kernel
private theorem hst_Lo_5_1_12_7 : statsWU 198 66 30 = (190402, 21880172, 8093418, 2969989038) := by decide +kernel
private def ivs_Lo_5_1_12 : List AQInterval := [⟨2,206,5,1567747,1669072,17543073624,17173561110,0⟩,⟨5,191,4,1669073,1783072,18323487695,18118283953,0⟩,⟨5,194,4,1783073,1888399,22079475259,21868961642,0⟩,⟨5,196,4,1888400,2000240,1695483538,1490279796,0⟩,⟨7,198,4,2000241,2112083,23031386664,22785606346,0⟩,⟨7,201,4,2112084,2238723,29591371434,29338893726,0⟩,⟨2,209,4,2238724,2408236,27795284050,27508293147,0⟩,⟨2,213,4,2408237,2600428,2479284050,2194805760,0⟩,⟨2,217,4,2600429,2743966,0,0,0⟩,⟨2,221,4,2743967,2870656,0,0,0⟩,⟨2,207,3,2870657,3226753,78831469411,78613001502,0⟩,⟨2,160,0,3226754,3970000,0,0,0⟩]
private def mask_Lo_5_1_12 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_5_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (220932, 26371981, 9979085, 3710108169)
  | 5 => (152830, 17278780, 5746640, 2333003890)
  | 7 => (190402, 21880172, 8093418, 2969989038)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_12 : checkProfileFor 2550 false 12 5 1 ivs_Lo_5_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_12) (mask := mask_Lo_5_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Lo_5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_1_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_1_12_5.symm | inr hi => subst hi; exact hst_Lo_5_1_12_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_13_2 : statsWU 204 70 33 = (219640, 26107121, 9919092, 3655811869) := by decide +kernel
private theorem hst_Lo_5_1_13_5 : statsWU 197 58 28 = (151931, 17100778, 5712043, 2297759494) := by decide +kernel
private theorem hst_Lo_5_1_13_7 : statsWU 197 66 30 = (189255, 21653066, 8043322, 2925022050) := by decide +kernel
private def ivs_Lo_5_1_13 : List AQInterval := [⟨5,193,4,1698818,1853839,20631479392,20422750290,0⟩,⟨5,195,4,1853840,1962896,343487695,140068468,0⟩,⟨5,197,4,1962897,2028003,2843479392,2636515749,0⟩,⟨7,199,4,2028004,2154087,24763381566,24515405441,0⟩,⟨2,207,4,2154088,2321345,22043295401,21761381731,0⟩,⟨2,211,4,2321346,2477847,32347272798,32055363065,0⟩,⟨2,214,4,2477848,2632368,4627278411,4340348249,0⟩,⟨2,218,4,2632369,2773583,0,0,0⟩,⟨2,221,4,2773584,2865264,0,0,0⟩,⟨2,206,3,2865265,3067349,105883460915,105658935183,0⟩,⟨2,210,3,3067350,3414863,58159469411,57943053198,0⟩,⟨2,160,0,3414864,3970000,0,0,0⟩]
private def mask_Lo_5_1_13 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_5_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (219640, 26107121, 9919092, 3655811869)
  | 5 => (151931, 17100778, 5712043, 2297759494)
  | 7 => (189255, 21653066, 8043322, 2925022050)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_13 : checkProfileFor 2550 false 13 5 1 ivs_Lo_5_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_13) (mask := mask_Lo_5_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Lo_5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_1_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_1_13_5.symm | inr hi => subst hi; exact hst_Lo_5_1_13_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_14_2 : statsWU 203 70 33 = (218348, 25843553, 9859099, 3602043997) := by decide +kernel
private theorem hst_Lo_5_1_14_5 : statsWU 196 58 28 = (151032, 16923675, 5677446, 2262870203) := by decide +kernel
private theorem hst_Lo_5_1_14_7 : statsWU 196 66 30 = (188108, 21427107, 7993226, 2880508127) := by decide +kernel
private def ivs_Lo_5_1_14 : List AQInterval := [⟨5,195,4,1829889,1959763,239487695,36078790,0⟩,⟨5,197,4,1959764,2025076,2651479392,2444534805,0⟩,⟨7,199,4,2025077,2149683,24239381566,23991457448,0⟩,⟨2,207,4,2149684,2271395,56251272798,55956990593,0⟩,⟨2,210,4,2271396,2439688,28959278411,28669933298,0⟩,⟨2,213,4,2439689,2595307,1343284050,1058918508,0⟩,⟨2,217,4,2595308,2736831,0,0,0⟩,⟨2,221,4,2736832,2859475,0,0,0⟩,⟨7,201,3,2859476,3050939,75307530464,75113650353,0⟩,⟨2,209,3,3050940,3343360,54583473685,54369109168,0⟩,⟨2,215,3,3343361,3696356,44459460915,44241031515,0⟩,⟨2,160,0,3696357,3970000,0,0,0⟩]
private def mask_Lo_5_1_14 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_5_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (218348, 25843553, 9859099, 3602043997)
  | 5 => (151032, 16923675, 5677446, 2262870203)
  | 7 => (188108, 21427107, 7993226, 2880508127)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_14 : checkProfileFor 2550 false 14 5 1 ivs_Lo_5_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_14) (mask := mask_Lo_5_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Lo_5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_1_14_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_1_14_5.symm | inr hi => subst hi; exact hst_Lo_5_1_14_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_15_2 : statsWU 202 70 33 = (217056, 25581277, 9799106, 3548801969) := by decide +kernel
private theorem hst_Lo_5_1_15_7 : statsWU 195 66 30 = (186961, 21202295, 7943130, 2836444975) := by decide +kernel
private def ivs_Lo_5_1_15 : List AQInterval := [⟨7,199,4,1960960,2076797,53055361395,52796569402,0⟩,⟨7,200,4,2076798,2187713,25555376489,25305306189,0⟩,⟨2,208,4,2187714,2357803,23295289714,23010994044,0⟩,⟨2,212,4,2357804,2551048,0,0,0⟩,⟨2,216,4,2551049,2699407,0,0,0⟩,⟨2,220,4,2699408,2824782,0,0,0⟩,⟨7,201,3,2824783,3047223,74983530464,74789682510,0⟩,⟨2,209,3,3047224,3340240,54411473685,54197126239,0⟩,⟨2,214,3,3340241,3643852,40743465154,40527087450,0⟩,⟨2,159,0,3643853,3970000,0,0,0⟩]
private def mask_Lo_5_1_15 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_5_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (217056, 25581277, 9799106, 3548801969)
  | 7 => (186961, 21202295, 7943130, 2836444975)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_15 : checkProfileFor 2550 false 15 5 1 ivs_Lo_5_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_15) (mask := mask_Lo_5_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Lo_5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_1_15_2.symm | inr hi => subst hi; exact hst_Lo_5_1_15_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_16_2 : statsWU 201 70 33 = (215764, 25320293, 9739113, 3496083201) := by decide +kernel
private theorem hst_Lo_5_1_16_7 : statsWU 194 66 30 = (185814, 20978630, 7893034, 2792830300) := by decide +kernel
private def ivs_Lo_5_1_16 : List AQInterval := [⟨7,202,4,2092031,2257652,28347366402,28093014457,0⟩,⟨2,209,4,2257653,2395066,24763284050,24476594073,0⟩,⟨2,212,4,2395067,2546165,0,0,0⟩,⟨2,216,4,2546166,2694868,0,0,0⟩,⟨2,219,4,2694869,2789470,0,0,0⟩,⟨2,222,4,2789471,2869873,0,0,0⟩,⟨7,201,3,2869874,3106114,48171541911,47984899507,0⟩,⟨2,210,3,3106115,3391782,57503469411,57287118306,0⟩,⟨2,215,3,3391783,3685612,43867460915,43649090271,0⟩,⟨2,220,3,3685613,3970000,0,0,0⟩]
private def mask_Lo_5_1_16 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_5_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (215764, 25320293, 9739113, 3496083201)
  | 7 => (185814, 20978630, 7893034, 2792830300)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_16 : checkProfileFor 2550 false 16 5 1 ivs_Lo_5_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_16) (mask := mask_Lo_5_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Lo_5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_1_16_2.symm | inr hi => subst hi; exact hst_Lo_5_1_16_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_17_2 : statsWU 200 70 33 = (214472, 25060601, 9679120, 3443885109) := by decide +kernel
private theorem hst_Lo_5_1_17_7 : statsWU 193 66 30 = (184667, 20756112, 7842938, 2749661808) := by decide +kernel
private def ivs_Lo_5_1_17 : List AQInterval := [⟨2,210,4,2223102,2429142,25879278411,25590238988,0⟩,⟨2,213,4,2429143,2582727,0,0,0⟩,⟨2,217,4,2582728,2722383,0,0,0⟩,⟨2,220,4,2722384,2810961,0,0,0⟩,⟨7,200,3,2810962,2986555,71447534264,71255545858,0⟩,⟨2,208,3,2986556,3223571,80659465154,80439125787,0⟩,⟨2,212,3,3223572,3486137,63703460915,63483121548,0⟩,⟨2,217,3,3486138,3830651,19803465154,19589165745,0⟩,⟨2,223,3,3830652,3970000,0,0,0⟩]
private def mask_Lo_5_1_17 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_5_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (214472, 25060601, 9679120, 3443885109)
  | 7 => (184667, 20756112, 7842938, 2749661808)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_17 : checkProfileFor 2550 false 17 5 1 ivs_Lo_5_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_17) (mask := mask_Lo_5_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Lo_5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_1_17_2.symm | inr hi => subst hi; exact hst_Lo_5_1_17_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_18_2 : statsWU 199 70 33 = (213180, 24802201, 9619127, 3392205109) := by decide +kernel
private theorem hst_Lo_5_1_18_7 : statsWU 192 66 30 = (183520, 20534741, 7792842, 2706937205) := by decide +kernel
private def ivs_Lo_5_1_18 : List AQInterval := [⟨2,213,4,2354173,2576617,0,0,0⟩,⟨2,217,4,2576618,2716754,0,0,0⟩,⟨2,220,4,2716755,2802099,0,0,0⟩,⟨7,200,3,2802100,2981999,70995534264,70803590719,0⟩,⟨2,208,3,2982000,3220375,80135465154,79915177794,0⟩,⟨2,212,3,3220376,3483697,63179460915,62959173555,0⟩,⟨2,217,3,3483698,3828451,19479465154,19265197902,0⟩,⟨2,223,3,3828452,3970000,0,0,0⟩]
private def mask_Lo_5_1_18 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_5_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (213180, 24802201, 9619127, 3392205109)
  | 7 => (183520, 20534741, 7792842, 2706937205)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_18 : checkProfileFor 2550 false 18 5 1 ivs_Lo_5_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_18) (mask := mask_Lo_5_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Lo_5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_1_18_2.symm | inr hi => subst hi; exact hst_Lo_5_1_18_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_19_2 : statsWU 198 70 33 = (211888, 24545093, 9559134, 3341040617) := by decide +kernel
private theorem hst_Lo_5_1_19_7 : statsWU 191 66 30 = (182373, 20314517, 7742746, 2664654197) := by decide +kernel
private def ivs_Lo_5_1_19 : List AQInterval := [⟨2,215,4,2485244,2645979,751272798,462498968,0⟩,⟨2,218,4,2645980,2740041,0,0,0⟩,⟨2,220,4,2740042,2792495,0,0,0⟩,⟨7,200,3,2792496,2976670,70471534264,70279642726,0⟩,⟨2,208,3,2976671,3217141,79535465154,79315237344,0⟩,⟨2,212,3,3217142,3481275,62579460915,62359233105,0⟩,⟨2,217,3,3481276,3826265,19095465154,18881236014,0⟩,⟨2,223,3,3826266,3970000,0,0,0⟩]
private def mask_Lo_5_1_19 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_5_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (211888, 24545093, 9559134, 3341040617)
  | 7 => (182373, 20314517, 7742746, 2664654197)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_19 : checkProfileFor 2550 false 19 5 1 ivs_Lo_5_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_19) (mask := mask_Lo_5_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Lo_5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_1_19_2.symm | inr hi => subst hi; exact hst_Lo_5_1_19_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_20_2 : statsWU 197 70 33 = (210596, 24289277, 9499141, 3290389049) := by decide +kernel
private theorem hst_Lo_5_1_20_7 : statsWU 190 66 30 = (181226, 20095440, 7692650, 2622810490) := by decide +kernel
private def ivs_Lo_5_1_20 : List AQInterval := [⟨2,219,4,2616315,2757551,0,0,0⟩,⟨2,221,4,2757552,2798825,0,0,0⟩,⟨7,200,3,2798826,2971140,69871534264,69679702276,0⟩,⟨2,208,3,2971141,3213845,78851465154,78631305231,0⟩,⟨2,212,3,3213846,3478858,61895460915,61675300992,0⟩,⟨2,217,3,3478859,3824087,18643465154,18429280875,0⟩,⟨2,223,3,3824088,3970000,0,0,0⟩]
private def mask_Lo_5_1_20 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_5_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (210596, 24289277, 9499141, 3290389049)
  | 7 => (181226, 20095440, 7692650, 2622810490)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_20 : checkProfileFor 2550 false 20 5 1 ivs_Lo_5_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_20) (mask := mask_Lo_5_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Lo_5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_1_20_2.symm | inr hi => subst hi; exact hst_Lo_5_1_20_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_21_2 : statsWU 196 70 33 = (209304, 24034753, 9439148, 3240247821) := by decide +kernel
private theorem hst_Lo_5_1_21_7 : statsWU 189 66 30 = (180079, 19877510, 7642554, 2581403790) := by decide +kernel
private def ivs_Lo_5_1_21 : List AQInterval := [⟨2,223,4,2747386,2785027,0,0,0⟩,⟨7,200,3,2785028,2965337,69187534264,68995770163,0⟩,⟨7,203,3,2965338,3200427,51519534264,51329523712,0⟩,⟨2,212,3,3200428,3476419,61123460915,60903377613,0⟩,⟨2,217,3,3476420,3821895,18119465154,17905332882,0⟩,⟨2,223,3,3821896,3970000,0,0,0⟩]
private def mask_Lo_5_1_21 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_5_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (209304, 24034753, 9439148, 3240247821)
  | 7 => (180079, 19877510, 7642554, 2581403790)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_21 : checkProfileFor 2550 false 21 5 1 ivs_Lo_5_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_21) (mask := mask_Lo_5_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Lo_5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_1_21_2.symm | inr hi => subst hi; exact hst_Lo_5_1_21_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_22_2 : statsWU 195 70 33 = (208012, 23781521, 9379155, 3190614349) := by decide +kernel
private theorem hst_Lo_5_1_22_7 : statsWU 188 66 30 = (178932, 19660727, 7592458, 2540431803) := by decide +kernel
private def ivs_Lo_5_1_22 : List AQInterval := [⟨7,201,3,2878457,3080598,46003541911,45817114681,0⟩,⟨2,210,3,3080599,3374067,54535469411,54319412880,0⟩,⟨2,215,3,3374068,3672491,40451460915,40233429309,0⟩,⟨2,220,3,3672492,3970000,0,0,0⟩]
private def mask_Lo_5_1_22 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_5_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (208012, 23781521, 9379155, 3190614349)
  | 7 => (178932, 19660727, 7592458, 2540431803)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_22 : checkProfileFor 2550 false 22 5 1 ivs_Lo_5_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_22) (mask := mask_Lo_5_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Lo_5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_1_22_2.symm | inr hi => subst hi; exact hst_Lo_5_1_22_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_23_2 : statsWU 194 70 33 = (206720, 23529581, 9319162, 3141486049) := by decide +kernel
private def ivs_Lo_5_1_23 : List AQInterval := [⟨2,209,3,3009528,3255519,78899460915,78677613345,0⟩,⟨2,213,3,3255520,3576624,33863469411,33649464576,0⟩,⟨2,218,3,3576625,3861475,19779460915,19563481005,0⟩,⟨2,223,3,3861476,3970000,0,0,0⟩]
private def mask_Lo_5_1_23 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_5_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (206720, 23529581, 9319162, 3141486049)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_23 : checkProfileFor 2550 false 23 5 1 ivs_Lo_5_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_23) (mask := mask_Lo_5_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_159.symm)
    (by intro i hi; unfold mask_Lo_5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_5_1_23_2.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_24_2 : statsWU 193 70 33 = (205428, 23278933, 9259169, 3092860337) := by decide +kernel
private def ivs_Lo_5_1_24 : List AQInterval := [⟨2,211,3,3140599,3420167,55579465154,55361614977,0⟩,⟨2,216,3,3420168,3768430,13191469411,12979516272,0⟩,⟨2,222,3,3768431,3970000,0,0,0⟩]
private def mask_Lo_5_1_24 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_5_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (205428, 23278933, 9259169, 3092860337)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_24 : checkProfileFor 2550 false 24 5 1 ivs_Lo_5_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_24) (mask := mask_Lo_5_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_159.symm)
    (by intro i hi; unfold mask_Lo_5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_5_1_24_2.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_25_2 : statsWU 192 70 33 = (204136, 23029577, 9199176, 3044734629) := by decide +kernel
private def ivs_Lo_5_1_25 : List AQInterval := [⟨2,213,3,3271670,3571078,32227469411,32013626949,0⟩,⟨2,218,3,3571079,3856839,17951460915,17735662434,0⟩,⟨2,223,3,3856840,3970000,0,0,0⟩]
private def mask_Lo_5_1_25 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_5_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (204136, 23029577, 9199176, 3044734629)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_25 : checkProfileFor 2550 false 25 5 1 ivs_Lo_5_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_25) (mask := mask_Lo_5_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_159.symm)
    (by intro i hi; unfold mask_Lo_5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_5_1_25_2.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_26_2 : statsWU 191 70 33 = (202844, 22781513, 9139183, 2997106341) := by decide +kernel
private def ivs_Lo_5_1_26 : List AQInterval := [⟨2,215,3,3402741,3662857,36379460915,36161833455,0⟩,⟨2,220,3,3662858,3970000,0,0,0⟩]
private def mask_Lo_5_1_26 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_5_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (202844, 22781513, 9139183, 2997106341)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_26 : checkProfileFor 2550 false 26 5 1 ivs_Lo_5_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_26) (mask := mask_Lo_5_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_159.symm)
    (by intro i hi; unfold mask_Lo_5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_5_1_26_2.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_27_2 : statsWU 190 70 33 = (201552, 22534741, 9079190, 2949972889) := by decide +kernel
private def ivs_Lo_5_1_27 : List AQInterval := [⟨2,217,3,3533812,3806577,13167465154,12953824368,0⟩,⟨2,222,3,3806578,3970000,0,0,0⟩]
private def mask_Lo_5_1_27 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_5_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (201552, 22534741, 9079190, 2949972889)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_27 : checkProfileFor 2550 false 27 5 1 ivs_Lo_5_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_27) (mask := mask_Lo_5_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_159.symm)
    (by intro i hi; unfold mask_Lo_5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_5_1_27_2.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_28_2 : statsWU 189 70 33 = (200260, 22289261, 9019197, 2903331689) := by decide +kernel
private def ivs_Lo_5_1_28 : List AQInterval := [⟨2,220,3,3664883,3970000,0,0,0⟩]
private def mask_Lo_5_1_28 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_5_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (200260, 22289261, 9019197, 2903331689)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_28 : checkProfileFor 2550 false 28 5 1 ivs_Lo_5_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_28) (mask := mask_Lo_5_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_159.symm)
    (by intro i hi; unfold mask_Lo_5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_5_1_28_2.symm)
    (by decide +kernel)

private theorem hst_Lo_5_1_29_2 : statsWU 188 70 33 = (198968, 22045073, 8959204, 2857180157) := by decide +kernel
private def ivs_Lo_5_1_29 : List AQInterval := [⟨2,223,3,3795954,3970000,0,0,0⟩]
private def mask_Lo_5_1_29 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_5_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198968, 22045073, 8959204, 2857180157)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_1_29 : checkProfileFor 2550 false 29 5 1 ivs_Lo_5_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_1) (ySt := yStLit) (pSt := pSt_Lo_5_1_29) (mask := mask_Lo_5_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_159.symm)
    (by intro i hi; unfold mask_Lo_5_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_5_1_29_2.symm)
    (by decide +kernel)

theorem groupLo_5_1_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 29) :
    ∃ ivs : List AQInterval, checkProfileFor 2550 false d 5 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_Lo_5_1_4, hpr_Lo_5_1_4⟩
  | 5 => exact ⟨ivs_Lo_5_1_5, hpr_Lo_5_1_5⟩
  | 6 => exact ⟨ivs_Lo_5_1_6, hpr_Lo_5_1_6⟩
  | 7 => exact ⟨ivs_Lo_5_1_7, hpr_Lo_5_1_7⟩
  | 8 => exact ⟨ivs_Lo_5_1_8, hpr_Lo_5_1_8⟩
  | 9 => exact ⟨ivs_Lo_5_1_9, hpr_Lo_5_1_9⟩
  | 10 => exact ⟨ivs_Lo_5_1_10, hpr_Lo_5_1_10⟩
  | 11 => exact ⟨ivs_Lo_5_1_11, hpr_Lo_5_1_11⟩
  | 12 => exact ⟨ivs_Lo_5_1_12, hpr_Lo_5_1_12⟩
  | 13 => exact ⟨ivs_Lo_5_1_13, hpr_Lo_5_1_13⟩
  | 14 => exact ⟨ivs_Lo_5_1_14, hpr_Lo_5_1_14⟩
  | 15 => exact ⟨ivs_Lo_5_1_15, hpr_Lo_5_1_15⟩
  | 16 => exact ⟨ivs_Lo_5_1_16, hpr_Lo_5_1_16⟩
  | 17 => exact ⟨ivs_Lo_5_1_17, hpr_Lo_5_1_17⟩
  | 18 => exact ⟨ivs_Lo_5_1_18, hpr_Lo_5_1_18⟩
  | 19 => exact ⟨ivs_Lo_5_1_19, hpr_Lo_5_1_19⟩
  | 20 => exact ⟨ivs_Lo_5_1_20, hpr_Lo_5_1_20⟩
  | 21 => exact ⟨ivs_Lo_5_1_21, hpr_Lo_5_1_21⟩
  | 22 => exact ⟨ivs_Lo_5_1_22, hpr_Lo_5_1_22⟩
  | 23 => exact ⟨ivs_Lo_5_1_23, hpr_Lo_5_1_23⟩
  | 24 => exact ⟨ivs_Lo_5_1_24, hpr_Lo_5_1_24⟩
  | 25 => exact ⟨ivs_Lo_5_1_25, hpr_Lo_5_1_25⟩
  | 26 => exact ⟨ivs_Lo_5_1_26, hpr_Lo_5_1_26⟩
  | 27 => exact ⟨ivs_Lo_5_1_27, hpr_Lo_5_1_27⟩
  | 28 => exact ⟨ivs_Lo_5_1_28, hpr_Lo_5_1_28⟩
  | 29 => exact ⟨ivs_Lo_5_1_29, hpr_Lo_5_1_29⟩
  | _ + 30 => omega

private def pTbl_Hi_8_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB175, yT175)
  | 1 => (yB186, yT186)
  | 3 => (yB212, yT212)
  | 4 => (yB246, yT246)
  | 6 => (yB136, yT136)
  | 8 => (yB273, yT273)
  | 13 => (yB150, yT150)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_8_3_5_0 : statsWU 225 67 30 = (226765, 29191429, 9807408, 4480688509) := by decide +kernel
private theorem hst_Hi_8_3_5_3 : statsWU 211 61 30 = (180048, 21658832, 7128016, 3114533792) := by decide +kernel
private theorem hst_Hi_8_3_5_4 : statsWU 205 55 26 = (144585, 16753095, 5161104, 2334853755) := by decide +kernel
private def ivs_Hi_8_3_5 : List AQInterval := [⟨0,189,4,638847,967180,15003695188,14680213633,0⟩,⟨4,170,3,967181,1234250,9373114209,9217474329,0⟩,⟨4,175,3,1234251,1500510,4904607990,4747681830,0⟩,⟨4,179,3,1500511,1704776,0,0,0⟩,⟨3,187,3,1704777,1958461,4039030501,3851570277,0⟩,⟨0,201,3,1958462,2190715,19863919535,19628217459,0⟩,⟨0,205,3,2190716,2481729,4418428082,4190207074,0⟩,⟨0,169,0,2481730,4770000,0,0,0⟩]
private def mask_Hi_8_3_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226765, 29191429, 9807408, 4480688509)
  | 3 => (180048, 21658832, 7128016, 3114533792)
  | 4 => (144585, 16753095, 5161104, 2334853755)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_5 : checkProfileFor 0 true 5 8 3 ivs_Hi_8_3_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_5) (mask := mask_Hi_8_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_246.symm)
    (by intro i hi; unfold mask_Hi_8_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_5_3.symm | inr hi => subst hi; exact hst_Hi_8_3_5_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_6_0 : statsWU 224 67 30 = (225587, 28926379, 9755235, 4421052259) := by decide +kernel
private theorem hst_Hi_8_3_6_3 : statsWU 210 61 30 = (179056, 21449520, 7087840, 3070368960) := by decide +kernel
private theorem hst_Hi_8_3_6_4 : statsWU 204 55 26 = (143775, 16587045, 5131575, 2300813505) := by decide +kernel
private def ivs_Hi_8_3_6 : List AQInterval := [⟨0,192,4,769918,1111048,5928700742,5609825975,0⟩,⟨4,173,3,1111049,1408413,4513114209,4358760609,0⟩,⟨4,178,3,1408414,1660906,44607990,0,0⟩,⟨3,186,3,1660907,1905217,3631034197,3445149269,0⟩,⟨3,190,3,1905218,2110597,0,0,0⟩,⟨0,204,3,2110598,2379528,12795919535,12562088123,0⟩,⟨0,208,3,2379529,2639512,0,0,0⟩,⟨0,169,0,2639513,4770000,0,0,0⟩]
private def mask_Hi_8_3_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (225587, 28926379, 9755235, 4421052259)
  | 3 => (179056, 21449520, 7087840, 3070368960)
  | 4 => (143775, 16587045, 5131575, 2300813505)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_6 : checkProfileFor 0 true 6 8 3 ivs_Hi_8_3_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_6) (mask := mask_Hi_8_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_246.symm)
    (by intro i hi; unfold mask_Hi_8_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_6_3.symm | inr hi => subst hi; exact hst_Hi_8_3_6_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_7_0 : statsWU 223 67 30 = (224409, 28662507, 9703062, 4361944931) := by decide +kernel
private theorem hst_Hi_8_3_7_3 : statsWU 209 61 30 = (178064, 21241200, 7047664, 3026621760) := by decide +kernel
private theorem hst_Hi_8_3_7_4 : statsWU 203 55 26 = (142965, 16421805, 5102046, 2267104545) := by decide +kernel
private def ivs_Hi_8_3_7 : List AQInterval := [⟨0,195,4,900989,1208678,0,0,0⟩,⟨4,174,3,1208679,1448666,4700611095,4544971612,0⟩,⟨4,178,3,1448667,1655648,0,0,0⟩,⟨3,186,3,1655649,1898639,3629534197,3443649666,0⟩,⟨3,190,3,1898640,2104305,0,0,0⟩,⟨0,204,3,2104306,2372188,12786919535,12553090505,0⟩,⟨0,208,3,2372189,2632754,0,0,0⟩,⟨0,213,3,2632755,2848062,0,0,0⟩,⟨0,169,0,2848063,4770000,0,0,0⟩]
private def mask_Hi_8_3_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (224409, 28662507, 9703062, 4361944931)
  | 3 => (178064, 21241200, 7047664, 3026621760)
  | 4 => (142965, 16421805, 5102046, 2267104545)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_7 : checkProfileFor 0 true 7 8 3 ivs_Hi_8_3_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_7) (mask := mask_Hi_8_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_246.symm)
    (by intro i hi; unfold mask_Hi_8_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_7_3.symm | inr hi => subst hi; exact hst_Hi_8_3_7_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_8_0 : statsWU 222 67 30 = (223231, 28399813, 9650889, 4303364169) := by decide +kernel
private theorem hst_Hi_8_3_8_3 : statsWU 208 61 30 = (177072, 21033872, 7007488, 2983290208) := by decide +kernel
private theorem hst_Hi_8_3_8_4 : statsWU 202 55 26 = (142155, 16257375, 5072517, 2233725255) := by decide +kernel
private def ivs_Hi_8_3_8 : List AQInterval := [⟨4,174,3,1032060,1390326,10123101811,9962341425,0⟩,⟨4,177,3,1390327,1608841,0,0,0⟩,⟨3,185,3,1608842,1799269,10361526818,10170931088,0⟩,⟨3,188,3,1799270,2004619,0,0,0⟩,⟨0,202,3,2004620,2268660,11480428082,11250337998,0⟩,⟨0,206,3,2268661,2507585,5058923801,4828833717,0⟩,⟨0,211,3,2507586,2761895,0,0,0⟩,⟨0,199,2,2761896,3429501,59405617291,59237959030,0⟩,⟨0,171,0,3429502,4770000,0,0,0⟩]
private def mask_Hi_8_3_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (223231, 28399813, 9650889, 4303364169)
  | 3 => (177072, 21033872, 7007488, 2983290208)
  | 4 => (142155, 16257375, 5072517, 2233725255)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_8 : checkProfileFor 0 true 8 8 3 ivs_Hi_8_3_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_8) (mask := mask_Hi_8_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_246.symm)
    (by intro i hi; unfold mask_Hi_8_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_8_3.symm | inr hi => subst hi; exact hst_Hi_8_3_8_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_9_0 : statsWU 221 67 30 = (222053, 28138297, 9598716, 4245307617) := by decide +kernel
private theorem hst_Hi_8_3_9_3 : statsWU 207 61 30 = (176080, 20827536, 6967312, 2940372320) := by decide +kernel
private theorem hst_Hi_8_3_9_4 : statsWU 201 55 26 = (141345, 16093755, 5042988, 2200674015) := by decide +kernel
private def ivs_Hi_8_3_9 : List AQInterval := [⟨4,177,3,1163131,1555379,5263101811,5103627705,0⟩,⟨4,180,3,1555380,1717932,0,0,0⟩,⟨3,187,3,1717933,1932312,4007530501,3820078614,0⟩,⟨3,191,3,1932313,2132592,0,0,0⟩,⟨0,204,3,2132593,2357170,12744919535,12511101621,0⟩,⟨0,208,3,2357171,2619204,0,0,0⟩,⟨0,212,3,2619205,2796502,0,0,0⟩,⟨0,216,3,2796503,2924681,0,0,0⟩,⟨0,201,2,2924682,3595628,54104617291,53938362028,0⟩,⟨0,171,0,3595629,4770000,0,0,0⟩]
private def mask_Hi_8_3_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222053, 28138297, 9598716, 4245307617)
  | 3 => (176080, 20827536, 6967312, 2940372320)
  | 4 => (141345, 16093755, 5042988, 2200674015)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_9 : checkProfileFor 0 true 9 8 3 ivs_Hi_8_3_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_9) (mask := mask_Hi_8_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_246.symm)
    (by intro i hi; unfold mask_Hi_8_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_9_3.symm | inr hi => subst hi; exact hst_Hi_8_3_9_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_10_0 : statsWU 220 67 30 = (220875, 27877959, 9546543, 4187772919) := by decide +kernel
private theorem hst_Hi_8_3_10_3 : statsWU 206 61 30 = (175088, 20622192, 6927136, 2897866112) := by decide +kernel
private theorem hst_Hi_8_3_10_4 : statsWU 200 55 26 = (140535, 15930945, 5013459, 2167949205) := by decide +kernel
private theorem hst_Hi_8_3_10_8 : statsWU 185 50 22 = (107387, 11237616, 3464030, 1414034664) := by decide +kernel
private def ivs_Hi_8_3_10 : List AQInterval := [⟨4,179,3,1294202,1677699,205104895,48193821,0⟩,⟨3,186,3,1677700,1877782,3599534197,3413657606,0⟩,⟨3,190,3,1877783,2083149,0,0,0⟩,⟨0,203,3,2083150,2303379,12075923801,11843976551,0⟩,⟨0,207,3,2303380,2537648,5676919535,5444972285,0⟩,⟨0,211,3,2537649,2747607,0,0,0⟩,⟨0,215,3,2747608,2888929,0,0,0⟩,⟨8,175,2,2888930,3245187,2192799361,2112565264,0⟩,⟨0,168,0,3245188,4770000,0,0,0⟩]
private def mask_Hi_8_3_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220875, 27877959, 9546543, 4187772919)
  | 3 => (175088, 20622192, 6927136, 2897866112)
  | 4 => (140535, 15930945, 5013459, 2167949205)
  | 8 => (107387, 11237616, 3464030, 1414034664)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_10 : checkProfileFor 0 true 10 8 3 ivs_Hi_8_3_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_10) (mask := mask_Hi_8_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Hi_8_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_10_4.symm | inr hi => subst hi; exact hst_Hi_8_3_10_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_11_0 : statsWU 219 67 30 = (219697, 27618799, 9494370, 4130757719) := by decide +kernel
private theorem hst_Hi_8_3_11_3 : statsWU 205 61 30 = (174096, 20417840, 6886960, 2855769600) := by decide +kernel
private theorem hst_Hi_8_3_11_4 : statsWU 199 55 26 = (139725, 15768945, 4983930, 2135549205) := by decide +kernel
private theorem hst_Hi_8_3_11_8 : statsWU 184 50 22 = (106720, 11114221, 3442042, 1391206589) := by decide +kernel
private def ivs_Hi_8_3_11 : List AQInterval := [⟨4,181,3,1425273,1732839,541098739,381654805,0⟩,⟨3,187,3,1732840,1918185,3946030501,3758594891,0⟩,⟨3,191,3,1918186,2118428,0,0,0⟩,⟨0,204,3,2118429,2342633,12659419535,12425624250,0⟩,⟨0,208,3,2342634,2604445,0,0,0⟩,⟨0,212,3,2604446,2781267,0,0,0⟩,⟨0,215,3,2781268,2880194,0,0,0⟩,⟨8,174,2,2880195,3172262,1825301117,1745861417,0⟩,⟨3,193,2,3172263,3604560,25616688230,25486135574,0⟩,⟨0,169,0,3604561,4770000,0,0,0⟩]
private def mask_Hi_8_3_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (219697, 27618799, 9494370, 4130757719)
  | 3 => (174096, 20417840, 6886960, 2855769600)
  | 4 => (139725, 15768945, 4983930, 2135549205)
  | 8 => (106720, 11114221, 3442042, 1391206589)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_11 : checkProfileFor 0 true 11 8 3 ivs_Hi_8_3_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_11) (mask := mask_Hi_8_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Hi_8_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_11_4.symm | inr hi => subst hi; exact hst_Hi_8_3_11_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_12_0 : statsWU 218 67 30 = (218519, 27360817, 9442197, 4074259661) := by decide +kernel
private theorem hst_Hi_8_3_12_3 : statsWU 204 61 30 = (173104, 20214480, 6846784, 2814080800) := by decide +kernel
private theorem hst_Hi_8_3_12_4 : statsWU 198 55 26 = (138915, 15607755, 4954401, 2103472395) := by decide +kernel
private theorem hst_Hi_8_3_12_8 : statsWU 183 50 22 = (106053, 10991493, 3420054, 1368624637) := by decide +kernel
private def ivs_Hi_8_3_12 : List AQInterval := [⟨4,183,3,1556344,1774080,0,0,0⟩,⟨3,188,3,1774081,1955122,4259526818,4070546084,0⟩,⟨3,191,3,1955123,2111147,0,0,0⟩,⟨0,204,3,2111148,2334723,12594919535,12361141321,0⟩,⟨0,207,3,2334724,2547853,0,0,0⟩,⟨0,211,3,2547854,2732564,0,0,0⟩,⟨0,214,3,2732565,2842493,0,0,0⟩,⟨8,174,2,2842494,3107118,5567797609,5485974718,0⟩,⟨4,188,2,3107119,3477804,11249743845,11145072810,0⟩,⟨0,207,2,3477805,4101797,38201617291,38039571022,0⟩,⟨0,170,0,4101798,4770000,0,0,0⟩]
private def mask_Hi_8_3_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218519, 27360817, 9442197, 4074259661)
  | 3 => (173104, 20214480, 6846784, 2814080800)
  | 4 => (138915, 15607755, 4954401, 2103472395)
  | 8 => (106053, 10991493, 3420054, 1368624637)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_12 : checkProfileFor 0 true 12 8 3 ivs_Hi_8_3_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_12) (mask := mask_Hi_8_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Hi_8_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_12_4.symm | inr hi => subst hi; exact hst_Hi_8_3_12_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_13_0 : statsWU 217 67 30 = (217341, 27104013, 9390024, 4018276389) := by decide +kernel
private theorem hst_Hi_8_3_13_1 : statsWU 187 65 30 = (173538, 18940938, 7262060, 2433233400) := by decide +kernel
private theorem hst_Hi_8_3_13_3 : statsWU 203 61 30 = (172112, 20012112, 6806608, 2772797728) := by decide +kernel
private theorem hst_Hi_8_3_13_4 : statsWU 197 55 26 = (138105, 15447375, 4924872, 2071717155) := by decide +kernel
private theorem hst_Hi_8_3_13_8 : statsWU 182 50 22 = (105386, 10869432, 3398066, 1346287474) := by decide +kernel
private def ivs_Hi_8_3_13 : List AQInterval := [⟨3,190,3,1687415,2023837,4876019495,4683968363,0⟩,⟨0,202,3,2023838,2227322,11343928082,11113874125,0⟩,⟨0,206,3,2227323,2471504,4922423801,4692369844,0⟩,⟨0,210,3,2471505,2682057,0,0,0⟩,⟨0,213,3,2682058,2802669,0,0,0⟩,⟨8,174,2,2802670,3097683,5567797609,5485974718,0⟩,⟨4,188,2,3097684,3468317,11249743845,11145072810,0⟩,⟨1,185,2,3468318,3935205,15934194272,15808602925,0⟩,⟨0,169,0,3935206,4770000,0,0,0⟩]
private def mask_Hi_8_3_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Hi_8_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217341, 27104013, 9390024, 4018276389)
  | 1 => (173538, 18940938, 7262060, 2433233400)
  | 3 => (172112, 20012112, 6806608, 2772797728)
  | 4 => (138105, 15447375, 4924872, 2071717155)
  | 8 => (105386, 10869432, 3398066, 1346287474)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_13 : checkProfileFor 0 true 13 8 3 ivs_Hi_8_3_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_13) (mask := mask_Hi_8_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Hi_8_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_13_4.symm | inr hi => subst hi; exact hst_Hi_8_3_13_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_14_0 : statsWU 216 67 30 = (216163, 26848387, 9337851, 3962805547) := by decide +kernel
private theorem hst_Hi_8_3_14_1 : statsWU 186 65 30 = (172422, 18732246, 7214010, 2394207996) := by decide +kernel
private theorem hst_Hi_8_3_14_3 : statsWU 202 61 30 = (171120, 19810736, 6766432, 2731918400) := by decide +kernel
private theorem hst_Hi_8_3_14_4 : statsWU 196 55 26 = (137295, 15287805, 4895343, 2040281865) := by decide +kernel
private theorem hst_Hi_8_3_14_8 : statsWU 181 50 22 = (104719, 10748038, 3376078, 1324193766) := by decide +kernel
private def ivs_Hi_8_3_14 : List AQInterval := [⟨3,192,3,1818486,2132152,0,0,0⟩,⟨0,204,3,2132153,2318482,12413419535,12179689358,0⟩,⟨0,207,3,2318483,2509006,5445919535,5214033423,0⟩,⟨0,211,3,2509007,2717096,0,0,0⟩,⟨0,214,3,2717097,2825203,0,0,0⟩,⟨8,174,2,2825204,3088405,5567797609,5485974718,0⟩,⟨4,187,2,3088406,3387728,10730745929,10627039604,0⟩,⟨1,184,2,3387729,3765590,21889191631,21760975717,0⟩,⟨1,188,2,3765591,4271863,4888196927,4766583123,0⟩,⟨0,169,0,4271864,4770000,0,0,0⟩]
private def mask_Hi_8_3_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Hi_8_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216163, 26848387, 9337851, 3962805547)
  | 1 => (172422, 18732246, 7214010, 2394207996)
  | 3 => (171120, 19810736, 6766432, 2731918400)
  | 4 => (137295, 15287805, 4895343, 2040281865)
  | 8 => (104719, 10748038, 3376078, 1324193766)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_14 : checkProfileFor 0 true 14 8 3 ivs_Hi_8_3_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_14) (mask := mask_Hi_8_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Hi_8_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_14_4.symm | inr hi => subst hi; exact hst_Hi_8_3_14_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_15_0 : statsWU 215 67 30 = (214985, 26593939, 9285678, 3907844779) := by decide +kernel
private theorem hst_Hi_8_3_15_1 : statsWU 185 65 30 = (171306, 18524670, 7165960, 2355598860) := by decide +kernel
private theorem hst_Hi_8_3_15_3 : statsWU 201 61 30 = (170128, 19610352, 6726256, 2691440832) := by decide +kernel
private theorem hst_Hi_8_3_15_4 : statsWU 195 55 26 = (136485, 15129045, 4865814, 2009164905) := by decide +kernel
private theorem hst_Hi_8_3_15_8 : statsWU 180 50 22 = (104052, 10627311, 3354090, 1302342179) := by decide +kernel
private def ivs_Hi_8_3_15 : List AQInterval := [⟨3,195,3,1949557,2202085,0,0,0⟩,⟨0,205,3,2202086,2407420,4211428082,3983261860,0⟩,⟨0,209,3,2407421,2621178,0,0,0⟩,⟨0,213,3,2621179,2785168,0,0,0⟩,⟨8,173,2,2785169,3018065,5194299361,5113270867,0⟩,⟨8,176,2,3018066,3259437,2566297609,2485269115,0⟩,⟨4,189,2,3259438,3579531,7085745929,6983004314,0⟩,⟨1,186,2,3579532,3978814,16867191631,16740304873,0⟩,⟨1,191,2,3978815,4523130,890694272,769084438,0⟩,⟨0,170,0,4523131,4770000,0,0,0⟩]
private def mask_Hi_8_3_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Hi_8_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214985, 26593939, 9285678, 3907844779)
  | 1 => (171306, 18524670, 7165960, 2355598860)
  | 3 => (170128, 19610352, 6726256, 2691440832)
  | 4 => (136485, 15129045, 4865814, 2009164905)
  | 8 => (104052, 10627311, 3354090, 1302342179)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_15 : checkProfileFor 0 true 15 8 3 ivs_Hi_8_3_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_15) (mask := mask_Hi_8_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Hi_8_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_15_4.symm | inr hi => subst hi; exact hst_Hi_8_3_15_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_16_0 : statsWU 214 67 30 = (213807, 26340669, 9233505, 3853391729) := by decide +kernel
private theorem hst_Hi_8_3_16_1 : statsWU 184 65 30 = (170190, 18318210, 7117910, 2317403760) := by decide +kernel
private theorem hst_Hi_8_3_16_4 : statsWU 194 55 26 = (135675, 14971095, 4836285, 1978364655) := by decide +kernel
private theorem hst_Hi_8_3_16_8 : statsWU 179 50 22 = (103385, 10507251, 3332102, 1280731379) := by decide +kernel
private def ivs_Hi_8_3_16 : List AQInterval := [⟨0,207,3,2080628,2419908,13713906837,13474791355,0⟩,⟨0,209,3,2419909,2612564,0,0,0⟩,⟨0,213,3,2612565,2775444,0,0,0⟩,⟨8,173,2,2775445,3008869,5194299361,5113270867,0⟩,⟨8,176,2,3008870,3250316,2566297609,2485269115,0⟩,⟨4,189,2,3250317,3570107,7085745929,6983004314,0⟩,⟨1,186,2,3570108,3970018,16799691631,16672822738,0⟩,⟨1,191,2,3970019,4515716,868194272,746590393,0⟩,⟨0,169,0,4515717,4770000,0,0,0⟩]
private def mask_Hi_8_3_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213807, 26340669, 9233505, 3853391729)
  | 1 => (170190, 18318210, 7117910, 2317403760)
  | 4 => (135675, 14971095, 4836285, 1978364655)
  | 8 => (103385, 10507251, 3332102, 1280731379)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_16 : checkProfileFor 0 true 16 8 3 ivs_Hi_8_3_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_16) (mask := mask_Hi_8_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Hi_8_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_16_4.symm | inr hi => subst hi; exact hst_Hi_8_3_16_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_17_0 : statsWU 213 67 30 = (212629, 26088577, 9181332, 3799444041) := by decide +kernel
private theorem hst_Hi_8_3_17_1 : statsWU 183 65 30 = (169074, 18112866, 7069860, 2279620464) := by decide +kernel
private theorem hst_Hi_8_3_17_4 : statsWU 193 55 26 = (134865, 14813955, 4806756, 1947879495) := by decide +kernel
private theorem hst_Hi_8_3_17_8 : statsWU 178 50 22 = (102718, 10387858, 3310114, 1259360032) := by decide +kernel
private def ivs_Hi_8_3_17 : List AQInterval := [⟨0,209,3,2211699,2564022,6125411052,5889977348,0⟩,⟨0,212,3,2564023,2728904,0,0,0⟩,⟨0,214,3,2728905,2794478,0,0,0⟩,⟨8,174,2,2794479,3061512,5567797609,5485974718,0⟩,⟨8,177,2,3061513,3340419,0,0,0⟩,⟨4,190,2,3340420,3627708,7604743845,7501037520,0⟩,⟨1,187,2,3627709,4108985,10784694272,10660465826,0⟩,⟨1,192,2,4108986,4566199,1855191631,1732278049,0⟩,⟨0,168,0,4566200,4770000,0,0,0⟩]
private def mask_Hi_8_3_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212629, 26088577, 9181332, 3799444041)
  | 1 => (169074, 18112866, 7069860, 2279620464)
  | 4 => (134865, 14813955, 4806756, 1947879495)
  | 8 => (102718, 10387858, 3310114, 1259360032)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_17 : checkProfileFor 0 true 17 8 3 ivs_Hi_8_3_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_17) (mask := mask_Hi_8_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Hi_8_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_17_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_17_4.symm | inr hi => subst hi; exact hst_Hi_8_3_17_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_18_0 : statsWU 212 67 30 = (211451, 25837663, 9129159, 3745999359) := by decide +kernel
private theorem hst_Hi_8_3_18_1 : statsWU 182 65 30 = (167958, 17908638, 7021810, 2242246740) := by decide +kernel
private theorem hst_Hi_8_3_18_4 : statsWU 192 55 26 = (134055, 14657625, 4777227, 1917707805) := by decide +kernel
private theorem hst_Hi_8_3_18_8 : statsWU 177 50 22 = (102051, 10269132, 3288126, 1238226804) := by decide +kernel
private def ivs_Hi_8_3_18 : List AQInterval := [⟨0,211,3,2342770,2679684,0,0,0⟩,⟨0,214,3,2679685,2781870,0,0,0⟩,⟨8,173,2,2781871,2988760,5194299361,5113270867,0⟩,⟨8,176,2,2988761,3232545,2566297609,2485269115,0⟩,⟨4,189,2,3232546,3550050,7085745929,6983004314,0⟩,⟨1,186,2,3550051,3951666,16618191631,16491370775,0⟩,⟨1,190,2,3951667,4434976,0,0,0⟩,⟨0,217,2,4434977,4770000,11696617291,11541586012,0⟩]
private def mask_Hi_8_3_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211451, 25837663, 9129159, 3745999359)
  | 1 => (167958, 17908638, 7021810, 2242246740)
  | 4 => (134055, 14657625, 4777227, 1917707805)
  | 8 => (102051, 10269132, 3288126, 1238226804)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_18 : checkProfileFor 0 true 18 8 3 ivs_Hi_8_3_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_18) (mask := mask_Hi_8_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Hi_8_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_18_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_18_4.symm | inr hi => subst hi; exact hst_Hi_8_3_18_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_19_0 : statsWU 211 67 30 = (210273, 25587927, 9076986, 3693055327) := by decide +kernel
private theorem hst_Hi_8_3_19_1 : statsWU 181 65 30 = (166842, 17705526, 6973760, 2205280356) := by decide +kernel
private theorem hst_Hi_8_3_19_4 : statsWU 191 55 26 = (133245, 14502105, 4747698, 1887847965) := by decide +kernel
private theorem hst_Hi_8_3_19_8 : statsWU 176 50 22 = (101384, 10151073, 3266138, 1217330361) := by decide +kernel
private def ivs_Hi_8_3_19 : List AQInterval := [⟨0,214,3,2473841,2764771,0,0,0⟩,⟨8,173,2,2764772,2978224,5192799361,5111771264,0⟩,⟨8,176,2,2978225,3223911,2564797609,2483769512,0⟩,⟨4,189,2,3223912,3471589,11774741766,11669106418,0⟩,⟨1,185,2,3471590,3874605,15557694272,15432202572,0⟩,⟨1,190,2,3874606,4359371,6673191631,6549002885,0⟩,⟨0,216,2,4359372,4770000,10684120150,10530491869,0⟩]
private def mask_Hi_8_3_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210273, 25587927, 9076986, 3693055327)
  | 1 => (166842, 17705526, 6973760, 2205280356)
  | 4 => (133245, 14502105, 4747698, 1887847965)
  | 8 => (101384, 10151073, 3266138, 1217330361)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_19 : checkProfileFor 0 true 19 8 3 ivs_Hi_8_3_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_19) (mask := mask_Hi_8_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Hi_8_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_19_4.symm | inr hi => subst hi; exact hst_Hi_8_3_19_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_20_0 : statsWU 210 67 30 = (209095, 25339369, 9024813, 3640609589) := by decide +kernel
private theorem hst_Hi_8_3_20_1 : statsWU 180 65 30 = (165726, 17503530, 6925710, 2168719080) := by decide +kernel
private theorem hst_Hi_8_3_20_4 : statsWU 190 55 26 = (132435, 14347395, 4718169, 1858298355) := by decide +kernel
private theorem hst_Hi_8_3_20_8 : statsWU 175 50 22 = (100717, 10033681, 3244150, 1196669369) := by decide +kernel
private def ivs_Hi_8_3_20 : List AQInterval := [⟨0,216,3,2604912,2763272,0,0,0⟩,⟨8,173,2,2763273,2967909,5188299361,5107272455,0⟩,⟨8,176,2,2967910,3213885,2560297609,2479270703,0⟩,⟨4,189,2,3213886,3460935,11770241766,11664607609,0⟩,⟨1,185,2,3460936,3864971,15440694272,15315233538,0⟩,⟨1,189,2,3864972,4290037,5612694272,5489834682,0⟩,⟨1,195,2,4290038,4752000,0,0,0⟩,⟨0,221,2,4752001,4770000,1094617291,942392008,0⟩]
private def mask_Hi_8_3_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209095, 25339369, 9024813, 3640609589)
  | 1 => (165726, 17503530, 6925710, 2168719080)
  | 4 => (132435, 14347395, 4718169, 1858298355)
  | 8 => (100717, 10033681, 3244150, 1196669369)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_20 : checkProfileFor 0 true 20 8 3 ivs_Hi_8_3_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_20) (mask := mask_Hi_8_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Hi_8_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_20_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_20_4.symm | inr hi => subst hi; exact hst_Hi_8_3_20_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_21_0 : statsWU 209 67 30 = (207917, 25091989, 8972640, 3588659789) := by decide +kernel
private theorem hst_Hi_8_3_21_1 : statsWU 179 65 30 = (164610, 17302650, 6877660, 2132560680) := by decide +kernel
private theorem hst_Hi_8_3_21_4 : statsWU 189 55 26 = (131625, 14193495, 4688640, 1829057355) := by decide +kernel
private theorem hst_Hi_8_3_21_8 : statsWU 174 50 22 = (100050, 9916956, 3222162, 1176242494) := by decide +kernel
private def ivs_Hi_8_3_21 : List AQInterval := [⟨0,218,3,2735983,2778169,0,0,0⟩,⟨8,174,2,2778170,3021346,5537797609,5455982658,0⟩,⟨8,176,2,3021347,3203957,2551297609,2470273085,0⟩,⟨4,189,2,3203958,3450507,11761241766,11655609991,0⟩,⟨4,192,2,3450508,3779688,3959743845,3857002230,0⟩,⟨1,188,2,3779689,4214165,4573196927,4451666493,0⟩,⟨1,194,2,4214166,4681543,0,0,0⟩,⟨0,220,2,4681544,4770000,82120150,0,0⟩]
private def mask_Hi_8_3_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207917, 25091989, 8972640, 3588659789)
  | 1 => (164610, 17302650, 6877660, 2132560680)
  | 4 => (131625, 14193495, 4688640, 1829057355)
  | 8 => (100050, 9916956, 3222162, 1176242494)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_21 : checkProfileFor 0 true 21 8 3 ivs_Hi_8_3_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_21) (mask := mask_Hi_8_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Hi_8_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_21_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_21_4.symm | inr hi => subst hi; exact hst_Hi_8_3_21_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_22_1 : statsWU 178 65 30 = (163494, 17102886, 6829610, 2096802924) := by decide +kernel
private theorem hst_Hi_8_3_22_6 : statsWU 233 74 35 = (283680, 38123160, 13582590, 6074813400) := by decide +kernel
private theorem hst_Hi_8_3_22_13 : statsWU 208 72 31 = (232512, 28210448, 10718448, 4029516400) := by decide +kernel
private def ivs_Hi_8_3_22 : List AQInterval := [⟨6,237,3,2867054,3195881,11933211390,11616974688,0⟩,⟨6,240,3,3195882,3389878,0,0,0⟩,⟨6,244,3,3389879,3523543,0,0,0⟩,⟨1,185,2,3523544,3842976,15146694272,15021311350,0⟩,⟨1,189,2,3842977,4274157,5396694272,5273891850,0⟩,⟨13,215,2,4274158,4770000,26065078054,25890666823,0⟩]
private def mask_Hi_8_3_22 (i : Nat) : Bool := (i == 1) || ((i == 6) || ((i == 13)))
private def pSt_Hi_8_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163494, 17102886, 6829610, 2096802924)
  | 6 => (283680, 38123160, 13582590, 6074813400)
  | 13 => (232512, 28210448, 10718448, 4029516400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_22 : checkProfileFor 0 true 22 8 3 ivs_Hi_8_3_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_22) (mask := mask_Hi_8_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_136.symm | inr hi => subst hi; exact hyWU_150.symm)
    (by intro i hi; unfold mask_Hi_8_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_22_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_22_6.symm | inr hi => subst hi; exact hst_Hi_8_3_22_13.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_23_1 : statsWU 177 65 30 = (162378, 16904238, 6781560, 2061443580) := by decide +kernel
private theorem hst_Hi_8_3_23_4 : statsWU 187 55 26 = (130005, 13888125, 4629582, 1771494705) := by decide +kernel
private theorem hst_Hi_8_3_23_6 : statsWU 232 74 35 = (282240, 37787640, 13511880, 5996637240) := by decide +kernel
private theorem hst_Hi_8_3_23_13 : statsWU 207 72 31 = (231168, 27930896, 10654688, 3971369584) := by decide +kernel
private def ivs_Hi_8_3_23 : List AQInterval := [⟨6,239,3,2998125,3330698,2583716484,2271976601,0⟩,⟨6,242,3,3330699,3452936,0,0,0⟩,⟨4,192,2,3452937,3761416,3953743845,3851003818,0⟩,⟨1,188,2,3761417,4123716,11005191631,10879856349,0⟩,⟨1,192,2,4123717,4534520,0,0,0⟩,⟨13,218,2,4534521,4770000,12797581224,12627939948,0⟩]
private def mask_Hi_8_3_23 (i : Nat) : Bool := (i == 1) || ((i == 4) || ((i == 6) || ((i == 13))))
private def pSt_Hi_8_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162378, 16904238, 6781560, 2061443580)
  | 4 => (130005, 13888125, 4629582, 1771494705)
  | 6 => (282240, 37787640, 13511880, 5996637240)
  | 13 => (231168, 27930896, 10654688, 3971369584)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_23 : checkProfileFor 0 true 23 8 3 ivs_Hi_8_3_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_23) (mask := mask_Hi_8_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_136.symm | inr hi => subst hi; exact hyWU_150.symm)
    (by intro i hi; unfold mask_Hi_8_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_23_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_23_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_23_6.symm | inr hi => subst hi; exact hst_Hi_8_3_23_13.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_24_1 : statsWU 176 65 30 = (161262, 16706706, 6733510, 2026480416) := by decide +kernel
private theorem hst_Hi_8_3_24_4 : statsWU 186 55 26 = (129195, 13736655, 4600053, 1743169815) := by decide +kernel
private theorem hst_Hi_8_3_24_6 : statsWU 231 74 35 = (280800, 37453560, 13441170, 5919130680) := by decide +kernel
private theorem hst_Hi_8_3_24_13 : statsWU 206 72 31 = (229824, 27652688, 10590928, 3913780528) := by decide +kernel
private def ivs_Hi_8_3_24 : List AQInterval := [⟨6,242,3,3129196,3441831,0,0,0⟩,⟨4,192,2,3441832,3752548,3944743845,3842006200,0⟩,⟨1,188,2,3752549,4114720,10801191631,10675910341,0⟩,⟨1,192,2,4114721,4516330,1141191631,1018467021,0⟩,⟨13,218,2,4516331,4770000,12743581224,12573954240,0⟩]
private def mask_Hi_8_3_24 (i : Nat) : Bool := (i == 1) || ((i == 4) || ((i == 6) || ((i == 13))))
private def pSt_Hi_8_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161262, 16706706, 6733510, 2026480416)
  | 4 => (129195, 13736655, 4600053, 1743169815)
  | 6 => (280800, 37453560, 13441170, 5919130680)
  | 13 => (229824, 27652688, 10590928, 3913780528)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_24 : checkProfileFor 0 true 24 8 3 ivs_Hi_8_3_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_24) (mask := mask_Hi_8_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_136.symm | inr hi => subst hi; exact hyWU_150.symm)
    (by intro i hi; unfold mask_Hi_8_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_24_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_24_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_24_6.symm | inr hi => subst hi; exact hst_Hi_8_3_24_13.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_25_1 : statsWU 175 65 30 = (160146, 16510290, 6685460, 1991911200) := by decide +kernel
private theorem hst_Hi_8_3_25_4 : statsWU 185 55 26 = (128385, 13585995, 4570524, 1715147055) := by decide +kernel
private theorem hst_Hi_8_3_25_6 : statsWU 230 74 35 = (279360, 37120920, 13370460, 5842290840) := by decide +kernel
private theorem hst_Hi_8_3_25_13 : statsWU 205 72 31 = (228480, 27375824, 10527168, 3856746544) := by decide +kernel
private def ivs_Hi_8_3_25 : List AQInterval := [⟨6,245,3,3260267,3497344,0,0,0⟩,⟨4,192,2,3497345,3743476,3929743845,3827010170,0⟩,⟨1,188,2,3743477,4105584,10571691631,10446471082,0⟩,⟨1,192,2,4105585,4509152,961191631,838514661,0⟩,⟨13,218,2,4509153,4770000,12676081224,12506472105,0⟩]
private def mask_Hi_8_3_25 (i : Nat) : Bool := (i == 1) || ((i == 4) || ((i == 6) || ((i == 13))))
private def pSt_Hi_8_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (160146, 16510290, 6685460, 1991911200)
  | 4 => (128385, 13585995, 4570524, 1715147055)
  | 6 => (279360, 37120920, 13370460, 5842290840)
  | 13 => (228480, 27375824, 10527168, 3856746544)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_25 : checkProfileFor 0 true 25 8 3 ivs_Hi_8_3_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_25) (mask := mask_Hi_8_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_136.symm | inr hi => subst hi; exact hyWU_150.symm)
    (by intro i hi; unfold mask_Hi_8_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_25_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_25_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_25_6.symm | inr hi => subst hi; exact hst_Hi_8_3_25_13.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_26_1 : statsWU 174 65 30 = (159030, 16314990, 6637410, 1957733700) := by decide +kernel
private theorem hst_Hi_8_3_26_4 : statsWU 184 55 26 = (127575, 13436145, 4540995, 1687424805) := by decide +kernel
private theorem hst_Hi_8_3_26_6 : statsWU 229 74 35 = (277920, 36789720, 13299750, 5766114840) := by decide +kernel
private theorem hst_Hi_8_3_26_13 : statsWU 204 72 31 = (227136, 27100304, 10463408, 3800264944) := by decide +kernel
private def ivs_Hi_8_3_26 : List AQInterval := [⟨6,247,3,3391338,3488276,0,0,0⟩,⟨4,192,2,3488277,3733294,3907243845,3804516125,0⟩,⟨1,188,2,3733295,4096242,10315191631,10190038969,0⟩,⟨1,192,2,4096243,4501902,757191631,634568653,0⟩,⟨13,218,2,4501903,4770000,12593581224,12423993940,0⟩]
private def mask_Hi_8_3_26 (i : Nat) : Bool := (i == 1) || ((i == 4) || ((i == 6) || ((i == 13))))
private def pSt_Hi_8_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (159030, 16314990, 6637410, 1957733700)
  | 4 => (127575, 13436145, 4540995, 1687424805)
  | 6 => (277920, 36789720, 13299750, 5766114840)
  | 13 => (227136, 27100304, 10463408, 3800264944)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_26 : checkProfileFor 0 true 26 8 3 ivs_Hi_8_3_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_26) (mask := mask_Hi_8_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_136.symm | inr hi => subst hi; exact hyWU_150.symm)
    (by intro i hi; unfold mask_Hi_8_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_26_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_26_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_26_6.symm | inr hi => subst hi; exact hst_Hi_8_3_26_13.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_27_0 : statsWU 203 67 30 = (200849, 23632447, 8659602, 3287243751) := by decide +kernel
private theorem hst_Hi_8_3_27_1 : statsWU 173 65 30 = (157914, 16120806, 6589360, 1923945684) := by decide +kernel
private theorem hst_Hi_8_3_27_4 : statsWU 183 55 26 = (126765, 13287105, 4511466, 1660001445) := by decide +kernel
private def ivs_Hi_8_3_27 : List AQInterval := [⟨4,193,2,3522409,3782945,4360241766,4256568789,0⟩,⟨1,188,2,3782946,4158902,3679196927,3557903105,0⟩,⟨1,193,2,4158903,4562848,0,0,0⟩,⟨0,218,2,4562849,4770000,5299120150,5146917099,0⟩]
private def mask_Hi_8_3_27 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4)))
private def pSt_Hi_8_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200849, 23632447, 8659602, 3287243751)
  | 1 => (157914, 16120806, 6589360, 1923945684)
  | 4 => (126765, 13287105, 4511466, 1660001445)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_27 : checkProfileFor 0 true 27 8 3 ivs_Hi_8_3_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_27) (mask := mask_Hi_8_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => subst hi; exact hyWU_246.symm)
    (by intro i hi; unfold mask_Hi_8_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_27_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_3_27_1.symm | inr hi => subst hi; exact hst_Hi_8_3_27_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_28_0 : statsWU 202 67 30 = (199671, 23393313, 8607429, 3238699549) := by decide +kernel
private theorem hst_Hi_8_3_28_1 : statsWU 172 65 30 = (156798, 15927738, 6541310, 1890544920) := by decide +kernel
private def ivs_Hi_8_3_28 : List AQInterval := [⟨1,188,2,3653480,4075409,9715191631,9590197769,0⟩,⟨1,192,2,4075410,4485277,271191631,148697281,0⟩,⟨0,218,2,4485278,4770000,5257120150,5104928215,0⟩]
private def mask_Hi_8_3_28 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_8_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199671, 23393313, 8607429, 3238699549)
  | 1 => (156798, 15927738, 6541310, 1890544920)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_28 : checkProfileFor 0 true 28 8 3 ivs_Hi_8_3_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_28) (mask := mask_Hi_8_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Hi_8_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_28_0.symm | inr hi => subst hi; exact hst_Hi_8_3_28_1.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_29_0 : statsWU 201 67 30 = (198493, 23155357, 8555256, 3190632437) := by decide +kernel
private theorem hst_Hi_8_3_29_1 : statsWU 171 65 30 = (155682, 15735786, 6493260, 1857529176) := by decide +kernel
private def ivs_Hi_8_3_29 : List AQInterval := [⟨1,190,2,3784551,4276526,4693191631,4569526925,0⟩,⟨0,215,2,4276527,4669325,16568617291,16412296556,0⟩,⟨0,220,2,4669326,4770000,0,0,0⟩]
private def mask_Hi_8_3_29 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_8_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198493, 23155357, 8555256, 3190632437)
  | 1 => (155682, 15735786, 6493260, 1857529176)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_29 : checkProfileFor 0 true 29 8 3 ivs_Hi_8_3_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_29) (mask := mask_Hi_8_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Hi_8_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_29_0.symm | inr hi => subst hi; exact hst_Hi_8_3_29_1.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_30_0 : statsWU 200 67 30 = (197315, 22918579, 8503083, 3143040059) := by decide +kernel
private theorem hst_Hi_8_3_30_1 : statsWU 170 65 30 = (154566, 15544950, 6445210, 1824896220) := by decide +kernel
private def ivs_Hi_8_3_30 : List AQInterval := [⟨1,192,2,3915622,4381787,5738686392,5612665094,0⟩,⟨0,216,2,4381788,4770000,10354120150,10200579209,0⟩]
private def mask_Hi_8_3_30 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_8_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (197315, 22918579, 8503083, 3143040059)
  | 1 => (154566, 15544950, 6445210, 1824896220)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_30 : checkProfileFor 0 true 30 8 3 ivs_Hi_8_3_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_30) (mask := mask_Hi_8_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Hi_8_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_30_0.symm | inr hi => subst hi; exact hst_Hi_8_3_30_1.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_31_0 : statsWU 199 67 30 = (196137, 22682979, 8450910, 3095920059) := by decide +kernel
private theorem hst_Hi_8_3_31_1 : statsWU 169 65 30 = (153450, 15355230, 6397160, 1792643820) := by decide +kernel
private def ivs_Hi_8_3_31 : List AQInterval := [⟨1,193,2,4046693,4513308,26689004,0,0⟩,⟨0,218,2,4513309,4770000,5053120150,4900982207,0⟩]
private def mask_Hi_8_3_31 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_8_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (196137, 22682979, 8450910, 3095920059)
  | 1 => (153450, 15355230, 6397160, 1792643820)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_31 : checkProfileFor 0 true 31 8 3 ivs_Hi_8_3_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_31) (mask := mask_Hi_8_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Hi_8_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_31_0.symm | inr hi => subst hi; exact hst_Hi_8_3_31_1.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_32_0 : statsWU 198 67 30 = (194959, 22448557, 8398737, 3049270081) := by decide +kernel
private theorem hst_Hi_8_3_32_1 : statsWU 168 65 30 = (152334, 15166626, 6349110, 1760769744) := by decide +kernel
private def ivs_Hi_8_3_32 : List AQInterval := [⟨1,195,2,4177764,4613037,0,0,0⟩,⟨0,219,2,4613038,4770000,5849617291,5696133518,0⟩]
private def mask_Hi_8_3_32 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_8_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (194959, 22448557, 8398737, 3049270081)
  | 1 => (152334, 15166626, 6349110, 1760769744)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_32 : checkProfileFor 0 true 32 8 3 ivs_Hi_8_3_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_32) (mask := mask_Hi_8_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Hi_8_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_3_32_0.symm | inr hi => subst hi; exact hst_Hi_8_3_32_1.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_33_0 : statsWU 197 67 30 = (193781, 22215313, 8346564, 3003087769) := by decide +kernel
private def ivs_Hi_8_3_33 : List AQInterval := [⟨0,216,2,4308835,4770000,10001620150,9848172504,0⟩]
private def mask_Hi_8_3_33 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_8_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (193781, 22215313, 8346564, 3003087769)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_33 : checkProfileFor 0 true 33 8 3 ivs_Hi_8_3_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_33) (mask := mask_Hi_8_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Hi_8_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_8_3_33_0.symm)
    (by decide +kernel)

private theorem hst_Hi_8_3_34_0 : statsWU 196 67 30 = (192603, 21983247, 8294391, 2957370767) := by decide +kernel
private def ivs_Hi_8_3_34 : List AQInterval := [⟨0,217,2,4439906,4770000,10676617291,10521855972,0⟩]
private def mask_Hi_8_3_34 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_8_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (192603, 21983247, 8294391, 2957370767)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_3_34 : checkProfileFor 0 true 34 8 3 ivs_Hi_8_3_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_3) (ySt := yStLit) (pSt := pSt_Hi_8_3_34) (mask := mask_Hi_8_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Hi_8_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_8_3_34_0.symm)
    (by decide +kernel)

theorem groupHi_8_3_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 8 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_Hi_8_3_5, hpr_Hi_8_3_5⟩
  | 6 => exact ⟨ivs_Hi_8_3_6, hpr_Hi_8_3_6⟩
  | 7 => exact ⟨ivs_Hi_8_3_7, hpr_Hi_8_3_7⟩
  | 8 => exact ⟨ivs_Hi_8_3_8, hpr_Hi_8_3_8⟩
  | 9 => exact ⟨ivs_Hi_8_3_9, hpr_Hi_8_3_9⟩
  | 10 => exact ⟨ivs_Hi_8_3_10, hpr_Hi_8_3_10⟩
  | 11 => exact ⟨ivs_Hi_8_3_11, hpr_Hi_8_3_11⟩
  | 12 => exact ⟨ivs_Hi_8_3_12, hpr_Hi_8_3_12⟩
  | 13 => exact ⟨ivs_Hi_8_3_13, hpr_Hi_8_3_13⟩
  | 14 => exact ⟨ivs_Hi_8_3_14, hpr_Hi_8_3_14⟩
  | 15 => exact ⟨ivs_Hi_8_3_15, hpr_Hi_8_3_15⟩
  | 16 => exact ⟨ivs_Hi_8_3_16, hpr_Hi_8_3_16⟩
  | 17 => exact ⟨ivs_Hi_8_3_17, hpr_Hi_8_3_17⟩
  | 18 => exact ⟨ivs_Hi_8_3_18, hpr_Hi_8_3_18⟩
  | 19 => exact ⟨ivs_Hi_8_3_19, hpr_Hi_8_3_19⟩
  | 20 => exact ⟨ivs_Hi_8_3_20, hpr_Hi_8_3_20⟩
  | 21 => exact ⟨ivs_Hi_8_3_21, hpr_Hi_8_3_21⟩
  | 22 => exact ⟨ivs_Hi_8_3_22, hpr_Hi_8_3_22⟩
  | 23 => exact ⟨ivs_Hi_8_3_23, hpr_Hi_8_3_23⟩
  | 24 => exact ⟨ivs_Hi_8_3_24, hpr_Hi_8_3_24⟩
  | 25 => exact ⟨ivs_Hi_8_3_25, hpr_Hi_8_3_25⟩
  | 26 => exact ⟨ivs_Hi_8_3_26, hpr_Hi_8_3_26⟩
  | 27 => exact ⟨ivs_Hi_8_3_27, hpr_Hi_8_3_27⟩
  | 28 => exact ⟨ivs_Hi_8_3_28, hpr_Hi_8_3_28⟩
  | 29 => exact ⟨ivs_Hi_8_3_29, hpr_Hi_8_3_29⟩
  | 30 => exact ⟨ivs_Hi_8_3_30, hpr_Hi_8_3_30⟩
  | 31 => exact ⟨ivs_Hi_8_3_31, hpr_Hi_8_3_31⟩
  | 32 => exact ⟨ivs_Hi_8_3_32, hpr_Hi_8_3_32⟩
  | 33 => exact ⟨ivs_Hi_8_3_33, hpr_Hi_8_3_33⟩
  | 34 => exact ⟨ivs_Hi_8_3_34, hpr_Hi_8_3_34⟩
  | _ + 35 => omega

private def pTbl_Up_11_4 (idx : Nat) : BTree Nat × BTree Nat :=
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

private theorem hst_Up_11_4_7_0 : statsWU 223 64 29 = (207360, 26339670, 8581740, 4001668650) := by decide +kernel
private theorem hst_Up_11_4_7_3 : statsWU 209 58 29 = (162900, 19317675, 6137705, 2747700675) := by decide +kernel
private theorem hst_Up_11_4_7_4 : statsWU 203 52 25 = (129584, 14793142, 4379882, 2038757266) := by decide +kernel
private def ivs_Up_11_4_7 : List AQInterval := [⟨0,190,3,888686,1157650,0,0,0⟩,⟨4,167,2,1157651,1634156,12320741766,12214961910,0⟩,⟨4,172,2,1634157,2102209,2335243845,2232932181,0⟩,⟨3,182,2,2102210,2540385,10604685770,10477129670,0⟩,⟨3,187,2,2540386,2986370,0,0,0⟩,⟨0,202,2,2986371,3500095,9722614442,9566974562,0⟩,⟨0,169,0,3500096,4770000,0,0,0⟩]
private def mask_Up_11_4_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207360, 26339670, 8581740, 4001668650)
  | 3 => (162900, 19317675, 6137705, 2747700675)
  | 4 => (129584, 14793142, 4379882, 2038757266)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_7 : checkProfileFor 3301 true 7 11 4 ivs_Up_11_4_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_7) (mask := mask_Up_11_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_232.symm | inr hi => subst hi; exact hyWU_264.symm)
    (by intro i hi; unfold mask_Up_11_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_4_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_4_7_3.symm | inr hi => subst hi; exact hst_Up_11_4_7_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_8_0 : statsWU 222 64 29 = (206280, 26098830, 8536015, 3947961330) := by decide +kernel
private theorem hst_Up_11_4_8_3 : statsWU 208 58 29 = (162000, 19129575, 6103050, 2708387775) := by decide +kernel
private theorem hst_Up_11_4_8_4 : statsWU 202 52 25 = (128856, 14645358, 4354779, 2008757114) := by decide +kernel
private theorem hst_Up_11_4_8_8 : statsWU 187 47 21 = (97713, 10254321, 2970968, 1301379849) := by decide +kernel
private def ivs_Up_11_4_8 : List AQInterval := [⟨8,157,2,1019757,1573461,2654792386,2571666938,0⟩,⟨4,172,2,1573462,2045281,5935239693,5830326885,0⟩,⟨4,177,2,2045282,2411079,0,0,0⟩,⟨3,185,2,2411080,2832494,2144688230,2020347830,0⟩,⟨0,200,2,2832495,3300804,14582614442,14425688282,0⟩,⟨0,205,2,3300805,3786314,0,0,0⟩,⟨0,170,0,3786315,4770000,0,0,0⟩]
private def mask_Up_11_4_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_11_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (206280, 26098830, 8536015, 3947961330)
  | 3 => (162000, 19129575, 6103050, 2708387775)
  | 4 => (128856, 14645358, 4354779, 2008757114)
  | 8 => (97713, 10254321, 2970968, 1301379849)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_8 : checkProfileFor 3301 true 8 11 4 ivs_Up_11_4_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_8) (mask := mask_Up_11_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_232.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_264.symm | inr hi => subst hi; exact hyWU_287.symm)
    (by intro i hi; unfold mask_Up_11_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_4_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_4_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_4_8_4.symm | inr hi => subst hi; exact hst_Up_11_4_8_8.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_9_0 : statsWU 221 64 29 = (205200, 25859070, 8490290, 3894734610) := by decide +kernel
private theorem hst_Up_11_4_9_3 : statsWU 207 58 29 = (161100, 18942375, 6068395, 2669450175) := by decide +kernel
private theorem hst_Up_11_4_9_4 : statsWU 201 52 25 = (128128, 14498302, 4329676, 1979051802) := by decide +kernel
private def ivs_Up_11_4_9 : List AQInterval := [⟨4,170,2,1150828,1796880,12842735566,12734356154,0⟩,⟨4,174,2,1796881,2239115,0,0,0⟩,⟨3,183,2,2239116,2644677,6194688230,6069275930,0⟩,⟨3,188,2,2644678,3026930,0,0,0⟩,⟨0,202,2,3026931,3480862,9722614442,9566974562,0⟩,⟨0,207,2,3480863,3900230,0,0,0⟩,⟨0,169,0,3900231,4770000,0,0,0⟩]
private def mask_Up_11_4_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205200, 25859070, 8490290, 3894734610)
  | 3 => (161100, 18942375, 6068395, 2669450175)
  | 4 => (128128, 14498302, 4329676, 1979051802)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_9 : checkProfileFor 3301 true 9 11 4 ivs_Up_11_4_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_9) (mask := mask_Up_11_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_232.symm | inr hi => subst hi; exact hyWU_264.symm)
    (by intro i hi; unfold mask_Up_11_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_4_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_4_9_3.symm | inr hi => subst hi; exact hst_Up_11_4_9_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_10_0 : statsWU 220 64 29 = (204120, 25620390, 8444565, 3841986330) := by decide +kernel
private theorem hst_Up_11_4_10_3 : statsWU 206 58 29 = (160200, 18756075, 6033740, 2630886075) := by decide +kernel
private theorem hst_Up_11_4_10_4 : statsWU 200 52 25 = (127400, 14351974, 4304573, 1949639874) := by decide +kernel
private def ivs_Up_11_4_10 : List AQInterval := [⟨4,171,2,1281899,1914119,9385237626,9278591119,0⟩,⟨4,175,2,1914120,2290964,0,0,0⟩,⟨3,184,2,2290965,2696562,6554685770,6428201570,0⟩,⟨3,189,2,2696563,3073077,0,0,0⟩,⟨0,203,2,3073078,3595655,4276117291,4123049971,0⟩,⟨0,209,2,3595656,3998266,0,0,0⟩,⟨0,169,0,3998267,4770000,0,0,0⟩]
private def mask_Up_11_4_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204120, 25620390, 8444565, 3841986330)
  | 3 => (160200, 18756075, 6033740, 2630886075)
  | 4 => (127400, 14351974, 4304573, 1949639874)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_10 : checkProfileFor 3301 true 10 11 4 ivs_Up_11_4_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_10) (mask := mask_Up_11_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_232.symm | inr hi => subst hi; exact hyWU_264.symm)
    (by intro i hi; unfold mask_Up_11_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_4_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_4_10_3.symm | inr hi => subst hi; exact hst_Up_11_4_10_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_11_0 : statsWU 219 64 29 = (203040, 25382790, 8398840, 3789714330) := by decide +kernel
private theorem hst_Up_11_4_11_3 : statsWU 205 58 29 = (159300, 18570675, 5999085, 2592693675) := by decide +kernel
private theorem hst_Up_11_4_11_4 : statsWU 199 52 25 = (126672, 14206374, 4279470, 1920519874) := by decide +kernel
private def ivs_Up_11_4_11 : List AQInterval := [⟨4,173,2,1412970,2005767,9740733514,9632360454,0⟩,⟨4,176,2,2005768,2339103,0,0,0⟩,⟨3,185,2,2339104,2805352,2144688230,2020347830,0⟩,⟨0,200,2,2805353,3269953,14582614442,14425688282,0⟩,⟨0,205,2,3269954,3757823,0,0,0⟩,⟨0,211,2,3757824,4084513,0,0,0⟩,⟨0,169,0,4084514,4770000,0,0,0⟩]
private def mask_Up_11_4_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203040, 25382790, 8398840, 3789714330)
  | 3 => (159300, 18570675, 5999085, 2592693675)
  | 4 => (126672, 14206374, 4279470, 1920519874)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_11 : checkProfileFor 3301 true 11 11 4 ivs_Up_11_4_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_11) (mask := mask_Up_11_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_232.symm | inr hi => subst hi; exact hyWU_264.symm)
    (by intro i hi; unfold mask_Up_11_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_4_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_4_11_3.symm | inr hi => subst hi; exact hst_Up_11_4_11_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_12_0 : statsWU 218 64 29 = (201960, 25146270, 8353115, 3737916450) := by decide +kernel
private theorem hst_Up_11_4_12_3 : statsWU 204 58 29 = (158400, 18386175, 5964430, 2554871175) := by decide +kernel
private theorem hst_Up_11_4_12_4 : statsWU 198 52 25 = (125944, 14061502, 4254367, 1891690346) := by decide +kernel
private def ivs_Up_11_4_12 : List AQInterval := [⟨4,174,2,1544041,2121211,6281735566,6175092632,0⟩,⟨4,178,2,2121212,2429591,0,0,0⟩,⟨3,185,2,2429592,2796560,2144688230,2020347830,0⟩,⟨0,199,2,2796561,3195567,13996117291,13840477411,0⟩,⟨0,204,2,3195568,3636341,4862614442,4708260842,0⟩,⟨0,209,2,3636342,3979322,0,0,0⟩,⟨0,190,1,3979323,4770000,81778309359,81680980839,0⟩]
private def mask_Up_11_4_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201960, 25146270, 8353115, 3737916450)
  | 3 => (158400, 18386175, 5964430, 2554871175)
  | 4 => (125944, 14061502, 4254367, 1891690346)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_12 : checkProfileFor 3301 true 12 11 4 ivs_Up_11_4_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_12) (mask := mask_Up_11_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_232.symm | inr hi => subst hi; exact hyWU_264.symm)
    (by intro i hi; unfold mask_Up_11_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_4_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_4_12_3.symm | inr hi => subst hi; exact hst_Up_11_4_12_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_13_0 : statsWU 217 64 29 = (200880, 24910830, 8307390, 3686590530) := by decide +kernel
private theorem hst_Up_11_4_13_3 : statsWU 203 58 29 = (157500, 18202575, 5929775, 2517416775) := by decide +kernel
private theorem hst_Up_11_4_13_4 : statsWU 197 52 25 = (125216, 13917358, 4229264, 1863149834) := by decide +kernel
private def ivs_Up_11_4_13 : List AQInterval := [⟨4,175,2,1675112,2229675,2828737626,2723826406,0⟩,⟨3,183,2,2229676,2608501,6193188230,6067776327,0⟩,⟨3,188,2,2608502,2991148,0,0,0⟩,⟨0,202,2,2991149,3441541,9722614442,9566974562,0⟩,⟨0,207,2,3441542,3862342,0,0,0⟩,⟨0,212,2,3862343,4106365,0,0,0⟩,⟨0,191,1,4106366,4770000,82877807932,82779621892,0⟩]
private def mask_Up_11_4_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200880, 24910830, 8307390, 3686590530)
  | 3 => (157500, 18202575, 5929775, 2517416775)
  | 4 => (125216, 13917358, 4229264, 1863149834)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_13 : checkProfileFor 3301 true 13 11 4 ivs_Up_11_4_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_13) (mask := mask_Up_11_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_232.symm | inr hi => subst hi; exact hyWU_264.symm)
    (by intro i hi; unfold mask_Up_11_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_4_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_4_13_3.symm | inr hi => subst hi; exact hst_Up_11_4_13_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_14_0 : statsWU 216 64 29 = (199800, 24676470, 8261665, 3635734410) := by decide +kernel
private theorem hst_Up_11_4_14_3 : statsWU 202 58 29 = (156600, 18019875, 5895120, 2480328675) := by decide +kernel
private theorem hst_Up_11_4_14_4 : statsWU 196 52 25 = (124488, 13773942, 4204161, 1834896882) := by decide +kernel
private theorem hst_Up_11_4_14_14 : statsWU 166 47 21 = (85239, 8046423, 2584043, 910124523) := by decide +kernel
private def ivs_Up_11_4_14 : List AQInterval := [⟨4,177,2,1806183,2369211,0,0,0⟩,⟨3,185,2,2369212,2778940,2143188230,2018848227,0⟩,⟨0,199,2,2778941,3173258,13994617291,13838977808,0⟩,⟨0,204,2,3173259,3617079,4862614442,4708260842,0⟩,⟨0,209,2,3617080,3959818,0,0,0⟩,⟨0,213,2,3959819,4132070,0,0,0⟩,⟨14,154,1,4132071,4770000,14516909886,14477292462,0⟩]
private def mask_Up_11_4_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Up_11_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199800, 24676470, 8261665, 3635734410)
  | 3 => (156600, 18019875, 5895120, 2480328675)
  | 4 => (124488, 13773942, 4204161, 1834896882)
  | 14 => (85239, 8046423, 2584043, 910124523)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_14 : checkProfileFor 3301 true 14 11 4 ivs_Up_11_4_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_14) (mask := mask_Up_11_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_232.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_264.symm | inr hi => subst hi; exact hyWU_287.symm)
    (by intro i hi; unfold mask_Up_11_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_4_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_4_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_4_14_4.symm | inr hi => subst hi; exact hst_Up_11_4_14_14.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_15_0 : statsWU 215 64 29 = (198720, 24443190, 8215940, 3585345930) := by decide +kernel
private theorem hst_Up_11_4_15_3 : statsWU 201 58 29 = (155700, 17838075, 5860465, 2443605075) := by decide +kernel
private theorem hst_Up_11_4_15_4 : statsWU 195 52 25 = (123760, 13631254, 4179058, 1806930034) := by decide +kernel
private theorem hst_Up_11_4_15_14 : statsWU 165 47 21 = (84645, 7947819, 2565618, 893756259) := by decide +kernel
private def ivs_Up_11_4_15 : List AQInterval := [⟨4,179,2,1937254,2448994,0,0,0⟩,⟨3,186,2,2448995,2828477,2489685770,2364277440,0⟩,⟨0,200,2,2828478,3227909,14567614442,14410692252,0⟩,⟨0,204,2,3227910,3651838,0,0,0⟩,⟨0,209,2,3651839,3949825,0,0,0⟩,⟨0,213,2,3949826,4120802,0,0,0⟩,⟨0,215,2,4120803,4173914,0,0,0⟩,⟨14,155,1,4173915,4770000,14999909020,14959819960,0⟩]
private def mask_Up_11_4_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Up_11_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198720, 24443190, 8215940, 3585345930)
  | 3 => (155700, 17838075, 5860465, 2443605075)
  | 4 => (123760, 13631254, 4179058, 1806930034)
  | 14 => (84645, 7947819, 2565618, 893756259)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_15 : checkProfileFor 3301 true 15 11 4 ivs_Up_11_4_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_15) (mask := mask_Up_11_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_232.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_264.symm | inr hi => subst hi; exact hyWU_287.symm)
    (by intro i hi; unfold mask_Up_11_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_4_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_4_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_4_15_4.symm | inr hi => subst hi; exact hst_Up_11_4_15_14.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_16_0 : statsWU 214 64 29 = (197640, 24210990, 8170215, 3535422930) := by decide +kernel
private theorem hst_Up_11_4_16_3 : statsWU 200 58 29 = (154800, 17657175, 5825810, 2407244175) := by decide +kernel
private theorem hst_Up_11_4_16_4 : statsWU 194 52 25 = (123032, 13489294, 4153955, 1779247834) := by decide +kernel
private theorem hst_Up_11_4_16_14 : statsWU 164 47 21 = (84051, 7849809, 2547193, 877584609) := by decide +kernel
private def ivs_Up_11_4_16 : List AQInterval := [⟨4,180,2,2068325,2475329,0,0,0⟩,⟨3,186,2,2475330,2819492,2474685770,2349281410,0⟩,⟨0,200,2,2819493,3217397,14552614442,14395696222,0⟩,⟨0,204,2,3217398,3597457,4856614442,4702262430,0⟩,⟨0,209,2,3597458,3939950,0,0,0⟩,⟨0,213,2,3939951,4108524,0,0,0⟩,⟨0,215,2,4108525,4158858,0,0,0⟩,⟨0,216,2,4158859,4165832,0,0,0⟩,⟨14,154,1,4165833,4765202,14516909886,14477292462,0⟩,⟨0,194,1,4765203,4770000,68818309359,68724410919,0⟩]
private def mask_Up_11_4_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Up_11_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (197640, 24210990, 8170215, 3535422930)
  | 3 => (154800, 17657175, 5825810, 2407244175)
  | 4 => (123032, 13489294, 4153955, 1779247834)
  | 14 => (84051, 7849809, 2547193, 877584609)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_16 : checkProfileFor 3301 true 16 11 4 ivs_Up_11_4_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_16) (mask := mask_Up_11_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_232.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_264.symm | inr hi => subst hi; exact hyWU_287.symm)
    (by intro i hi; unfold mask_Up_11_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_4_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_4_16_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_4_16_4.symm | inr hi => subst hi; exact hst_Up_11_4_16_14.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_17_6 : statsWU 238 71 34 = (270655, 36864275, 12460805, 5985068495) := by decide +kernel
private theorem hst_Up_11_4_17_10 : statsWU 229 61 30 = (197904, 25596080, 7851184, 3983177600) := by decide +kernel
private theorem hst_Up_11_4_17_15 : statsWU 229 64 30 = (214830, 27936580, 8917460, 4354220010) := by decide +kernel
private def ivs_Up_11_4_17 : List AQInterval := [⟨10,206,2,2199396,2778428,22538602851,22374969376,0⟩,⟨10,211,2,2778429,3270922,8747605560,8588697576,0⟩,⟨15,216,2,3270923,3750198,3761582613,3594884298,0⟩,⟨6,228,2,3750199,4260897,16319486195,16111186250,0⟩,⟨6,234,2,4260898,4770000,0,0,0⟩]
private def mask_Up_11_4_17 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_11_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (270655, 36864275, 12460805, 5985068495)
  | 10 => (197904, 25596080, 7851184, 3983177600)
  | 15 => (214830, 27936580, 8917460, 4354220010)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_17 : checkProfileFor 3301 true 17 11 4 ivs_Up_11_4_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_17) (mask := mask_Up_11_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_192.symm)
    (by intro i hi; unfold mask_Up_11_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_4_17_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_4_17_10.symm | inr hi => subst hi; exact hst_Up_11_4_17_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_18_6 : statsWU 237 71 34 = (269325, 36547735, 12398120, 5909731975) := by decide +kernel
private theorem hst_Up_11_4_18_10 : statsWU 228 61 30 = (196912, 25368912, 7811008, 3931156128) := by decide +kernel
private theorem hst_Up_11_4_18_17 : statsWU 228 65 30 = (219294, 28458186, 9232110, 4419226824) := by decide +kernel
private def ivs_Up_11_4_18 : List AQInterval := [⟨10,208,2,2330467,2960268,18074602851,17912150848,0⟩,⟨10,213,2,2960269,3435526,4283605560,4125879048,0⟩,⟨17,218,2,3435527,3923032,1621074211,1451606821,0⟩,⟨6,230,2,3923033,4438725,10334486195,10127770280,0⟩,⟨6,236,2,4438726,4770000,0,0,0⟩]
private def mask_Up_11_4_18 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Up_11_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (269325, 36547735, 12398120, 5909731975)
  | 10 => (196912, 25368912, 7811008, 3931156128)
  | 17 => (219294, 28458186, 9232110, 4419226824)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_18 : checkProfileFor 3301 true 18 11 4 ivs_Up_11_4_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_18) (mask := mask_Up_11_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Up_11_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_4_18_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_4_18_10.symm | inr hi => subst hi; exact hst_Up_11_4_18_17.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_19_6 : statsWU 236 71 34 = (267995, 36232525, 12335435, 5835027205) := by decide +kernel
private theorem hst_Up_11_4_19_10 : statsWU 227 61 30 = (195920, 25142736, 7770832, 3879588000) := by decide +kernel
private theorem hst_Up_11_4_19_15 : statsWU 227 64 30 = (212660, 27440735, 8825390, 4240918885) := by decide +kernel
private def ivs_Up_11_4_19 : List AQInterval := [⟨10,209,2,2461538,3008580,18470600148,18306970246,0⟩,⟨10,213,2,3008581,3427764,4283605560,4125879048,0⟩,⟨15,218,2,3427765,3893737,0,0,0⟩,⟨6,230,2,3893738,4429324,10332986195,10126270677,0⟩,⟨6,236,2,4429325,4770000,0,0,0⟩]
private def mask_Up_11_4_19 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_11_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (267995, 36232525, 12335435, 5835027205)
  | 10 => (195920, 25142736, 7770832, 3879588000)
  | 15 => (212660, 27440735, 8825390, 4240918885)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_19 : checkProfileFor 3301 true 19 11 4 ivs_Up_11_4_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_19) (mask := mask_Up_11_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_192.symm)
    (by intro i hi; unfold mask_Up_11_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_4_19_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_4_19_10.symm | inr hi => subst hi; exact hst_Up_11_4_19_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_20_6 : statsWU 235 71 34 = (266665, 35918645, 12272750, 5760951525) := by decide +kernel
private theorem hst_Up_11_4_20_10 : statsWU 226 61 30 = (194928, 24917552, 7730656, 3828471232) := by decide +kernel
private theorem hst_Up_11_4_20_16 : statsWU 226 62 30 = (200508, 25677982, 8076616, 3947389402) := by decide +kernel
private def ivs_Up_11_4_20 : List AQInterval := [⟨10,211,2,2592609,3181744,14006600148,13844151718,0⟩,⟨16,215,2,3181745,3597458,2960596866,2799768990,0⟩,⟨6,226,2,3597459,4104289,14667993075,14462861587,0⟩,⟨6,232,2,4104290,4602405,4347986195,4142854707,0⟩,⟨6,238,2,4602406,4770000,0,0,0⟩]
private def mask_Up_11_4_20 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Up_11_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (266665, 35918645, 12272750, 5760951525)
  | 10 => (194928, 24917552, 7730656, 3828471232)
  | 16 => (200508, 25677982, 8076616, 3947389402)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_20 : checkProfileFor 3301 true 20 11 4 ivs_Up_11_4_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_20) (mask := mask_Up_11_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_205.symm)
    (by intro i hi; unfold mask_Up_11_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_4_20_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_4_20_10.symm | inr hi => subst hi; exact hst_Up_11_4_20_16.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_21_6 : statsWU 234 71 34 = (265335, 35606095, 12210065, 5687502275) := by decide +kernel
private theorem hst_Up_11_4_21_10 : statsWU 225 61 30 = (193936, 24693360, 7690480, 3777803840) := by decide +kernel
private theorem hst_Up_11_4_21_15 : statsWU 225 64 30 = (210490, 26949230, 8733320, 4129592460) := by decide +kernel
private def ivs_Up_11_4_21 : List AQInterval := [⟨10,212,2,2723680,3296624,9142102851,8982014983,0⟩,⟨15,217,2,3296625,3775582,4282079706,4114089553,0⟩,⟨6,228,2,3775583,4287667,8682993075,8479445617,0⟩,⟨6,234,2,4287668,4752131,0,0,0⟩,⟨6,240,2,4752132,4770000,0,0,0⟩]
private def mask_Up_11_4_21 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_11_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (265335, 35606095, 12210065, 5687502275)
  | 10 => (193936, 24693360, 7690480, 3777803840)
  | 15 => (210490, 26949230, 8733320, 4129592460)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_21 : checkProfileFor 3301 true 21 11 4 ivs_Up_11_4_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_21) (mask := mask_Up_11_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_192.symm)
    (by intro i hi; unfold mask_Up_11_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_4_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_4_21_10.symm | inr hi => subst hi; exact hst_Up_11_4_21_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_22_6 : statsWU 233 71 34 = (264005, 35294875, 12147380, 5614676795) := by decide +kernel
private theorem hst_Up_11_4_22_10 : statsWU 224 61 30 = (192944, 24470160, 7650304, 3727583840) := by decide +kernel
private theorem hst_Up_11_4_22_15 : statsWU 224 64 30 = (209405, 26705105, 8687285, 4074664335) := by decide +kernel
private def ivs_Up_11_4_22 : List AQInterval := [⟨10,214,2,2854751,3388432,9923597451,9761158946,0⟩,⟨15,218,2,3388433,3822234,4801076806,4631797991,0⟩,⟨6,229,2,3822235,4342264,9486989630,9281861715,0⟩,⟨6,235,2,4342265,4770000,0,0,0⟩]
private def mask_Up_11_4_22 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_11_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (264005, 35294875, 12147380, 5614676795)
  | 10 => (192944, 24470160, 7650304, 3727583840)
  | 15 => (209405, 26705105, 8687285, 4074664335)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_22 : checkProfileFor 3301 true 22 11 4 ivs_Up_11_4_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_22) (mask := mask_Up_11_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_192.symm)
    (by intro i hi; unfold mask_Up_11_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_4_22_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_4_22_10.symm | inr hi => subst hi; exact hst_Up_11_4_22_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_23_6 : statsWU 232 71 34 = (262675, 34984985, 12084695, 5542472425) := by decide +kernel
private theorem hst_Up_11_4_23_10 : statsWU 223 61 30 = (191952, 24247952, 7610128, 3677809248) := by decide +kernel
private theorem hst_Up_11_4_23_17 : statsWU 223 65 30 = (213714, 27197106, 8991860, 4134211584) := by decide +kernel
private def ivs_Up_11_4_23 : List AQInterval := [⟨10,215,2,2985822,3501435,5063600148,4903518632,0⟩,⟨17,219,2,3501436,3937874,2173071241,2002278665,0⟩,⟨6,230,2,3937875,4392511,10281986195,10075284175,0⟩,⟨6,236,2,4392512,4770000,0,0,0⟩]
private def mask_Up_11_4_23 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Up_11_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (262675, 34984985, 12084695, 5542472425)
  | 10 => (191952, 24247952, 7610128, 3677809248)
  | 17 => (213714, 27197106, 8991860, 4134211584)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_23 : checkProfileFor 3301 true 23 11 4 ivs_Up_11_4_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_23) (mask := mask_Up_11_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Up_11_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_4_23_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_4_23_10.symm | inr hi => subst hi; exact hst_Up_11_4_23_17.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_24_6 : statsWU 231 71 34 = (261345, 34676425, 12022010, 5470886505) := by decide +kernel
private theorem hst_Up_11_4_24_16 : statsWU 222 62 30 = (196416, 24759328, 7908224, 3741146464) := by decide +kernel
private def ivs_Up_11_4_24 : List AQInterval := [⟨16,217,2,3116893,3668817,3805091326,3641840559,0⟩,⟨6,227,2,3668818,4132076,15402989630,15196295947,0⟩,⟨6,232,2,4132077,4597515,0,0,0⟩,⟨6,238,2,4597516,4770000,0,0,0⟩]
private def mask_Up_11_4_24 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Up_11_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (261345, 34676425, 12022010, 5470886505)
  | 16 => (196416, 24759328, 7908224, 3741146464)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_24 : checkProfileFor 3301 true 24 11 4 ivs_Up_11_4_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_24) (mask := mask_Up_11_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => subst hi; exact hyWU_205.symm)
    (by intro i hi; unfold mask_Up_11_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_4_24_6.symm | inr hi => subst hi; exact hst_Up_11_4_24_16.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_25_6 : statsWU 230 71 34 = (260015, 34369195, 11959325, 5399916375) := by decide +kernel
private theorem hst_Up_11_4_25_16 : statsWU 221 62 30 = (195393, 24532222, 7866126, 3690728932) := by decide +kernel
private def ivs_Up_11_4_25 : List AQInterval := [⟨16,218,2,3247964,3756848,0,0,0⟩,⟨6,228,2,3756849,4184848,16139486195,15931233890,0⟩,⟨6,233,2,4184849,4653054,0,0,0⟩,⟨6,239,2,4653055,4770000,0,0,0⟩]
private def mask_Up_11_4_25 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Up_11_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (260015, 34369195, 11959325, 5399916375)
  | 16 => (195393, 24532222, 7866126, 3690728932)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_25 : checkProfileFor 3301 true 25 11 4 ivs_Up_11_4_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_25) (mask := mask_Up_11_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => subst hi; exact hyWU_205.symm)
    (by intro i hi; unfold mask_Up_11_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_4_25_6.symm | inr hi => subst hi; exact hst_Up_11_4_25_16.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_26_6 : statsWU 229 71 34 = (258685, 34063295, 11896640, 5329559375) := by decide +kernel
private theorem hst_Up_11_4_26_15 : statsWU 220 64 30 = (205065, 25739455, 8503145, 3859801785) := by decide +kernel
private def ivs_Up_11_4_26 : List AQInterval := [⟨15,220,2,3379035,3885326,5669571030,5497769280,0⟩,⟨6,230,2,3885327,4364480,10154486195,9947817920,0⟩,⟨6,235,2,4364481,4765614,0,0,0⟩,⟨6,240,2,4765615,4770000,0,0,0⟩]
private def mask_Up_11_4_26 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Up_11_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (258685, 34063295, 11896640, 5329559375)
  | 15 => (205065, 25739455, 8503145, 3859801785)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_26 : checkProfileFor 3301 true 26 11 4 ivs_Up_11_4_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_26) (mask := mask_Up_11_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => subst hi; exact hyWU_192.symm)
    (by intro i hi; unfold mask_Up_11_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_4_26_6.symm | inr hi => subst hi; exact hst_Up_11_4_26_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_27_6 : statsWU 228 71 34 = (257355, 33758725, 11833955, 5259812845) := by decide +kernel
private theorem hst_Up_11_4_27_15 : statsWU 219 64 30 = (203980, 25500755, 8457110, 3807287785) := by decide +kernel
private def ivs_Up_11_4_27 : List AQInterval := [⟨15,221,2,3510106,3997957,298073914,128838769,0⟩,⟨6,231,2,3997958,4479743,3390989630,3187475123,0⟩,⟨6,237,2,4479744,4770000,0,0,0⟩]
private def mask_Up_11_4_27 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Up_11_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (257355, 33758725, 11833955, 5259812845)
  | 15 => (203980, 25500755, 8457110, 3807287785)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_27 : checkProfileFor 3301 true 27 11 4 ivs_Up_11_4_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_27) (mask := mask_Up_11_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_155.symm | inr hi => subst hi; exact hyWU_192.symm)
    (by intro i hi; unfold mask_Up_11_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_4_27_6.symm | inr hi => subst hi; exact hst_Up_11_4_27_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_28_6 : statsWU 227 71 34 = (256025, 33455485, 11771270, 5190674125) := by decide +kernel
private def ivs_Up_11_4_28 : List AQInterval := [⟨6,229,2,3641177,4213962,16620982770,16411243303,0⟩,⟨6,233,2,4213963,4624611,0,0,0⟩,⟨6,238,2,4624612,4770000,0,0,0⟩]
private def mask_Up_11_4_28 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (256025, 33455485, 11771270, 5190674125)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_28 : checkProfileFor 3301 true 28 11 4 ivs_Up_11_4_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_28) (mask := mask_Up_11_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_155.symm)
    (by intro i hi; unfold mask_Up_11_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_4_28_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_29_6 : statsWU 226 71 34 = (254695, 33153575, 11708585, 5122140555) := by decide +kernel
private def ivs_Up_11_4_29 : List AQInterval := [⟨6,231,2,3772248,4393160,10635982770,10427827333,0⟩,⟨6,236,2,4393161,4770000,0,0,0⟩]
private def mask_Up_11_4_29 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (254695, 33153575, 11708585, 5122140555)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_29 : checkProfileFor 3301 true 29 11 4 ivs_Up_11_4_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_29) (mask := mask_Up_11_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_155.symm)
    (by intro i hi; unfold mask_Up_11_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_4_29_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_30_6 : statsWU 225 71 34 = (253365, 32852995, 11645900, 5054209475) := by decide +kernel
private def ivs_Up_11_4_30 : List AQInterval := [⟨6,232,2,3903319,4435963,11205979356,10996317701,0⟩,⟨6,236,2,4435964,4770000,0,0,0⟩]
private def mask_Up_11_4_30 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (253365, 32852995, 11645900, 5054209475)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_30 : checkProfileFor 3301 true 30 11 4 ivs_Up_11_4_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_30) (mask := mask_Up_11_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_155.symm)
    (by intro i hi; unfold mask_Up_11_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_4_30_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_31_6 : statsWU 224 71 34 = (252035, 32553745, 11583215, 4986878225) := by decide +kernel
private def ivs_Up_11_4_31 : List AQInterval := [⟨6,234,2,4034390,4606971,5220979356,5012901731,0⟩,⟨6,238,2,4606972,4770000,0,0,0⟩]
private def mask_Up_11_4_31 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (252035, 32553745, 11583215, 4986878225)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_31 : checkProfileFor 3301 true 31 11 4 ivs_Up_11_4_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_31) (mask := mask_Up_11_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_155.symm)
    (by intro i hi; unfold mask_Up_11_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_4_31_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_32_6 : statsWU 223 71 34 = (250705, 32255825, 11520530, 4920144145) := by decide +kernel
private def ivs_Up_11_4_32 : List AQInterval := [⟨6,236,2,4165461,4759584,0,0,0⟩,⟨6,240,2,4759585,4770000,0,0,0⟩]
private def mask_Up_11_4_32 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (250705, 32255825, 11520530, 4920144145)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_32 : checkProfileFor 3301 true 32 11 4 ivs_Up_11_4_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_32) (mask := mask_Up_11_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_155.symm)
    (by intro i hi; unfold mask_Up_11_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_4_32_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_33_6 : statsWU 222 71 34 = (249375, 31959235, 11457845, 4854004575) := by decide +kernel
private def ivs_Up_11_4_33 : List AQInterval := [⟨6,237,2,4296532,4770000,0,0,0⟩]
private def mask_Up_11_4_33 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (249375, 31959235, 11457845, 4854004575)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_33 : checkProfileFor 3301 true 33 11 4 ivs_Up_11_4_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_33) (mask := mask_Up_11_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_155.symm)
    (by intro i hi; unfold mask_Up_11_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_4_33_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_4_34_6 : statsWU 221 71 34 = (248045, 31663975, 11395160, 4788456855) := by decide +kernel
private def ivs_Up_11_4_34 : List AQInterval := [⟨6,239,2,4427603,4770000,0,0,0⟩]
private def mask_Up_11_4_34 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (248045, 31663975, 11395160, 4788456855)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_4_34 : checkProfileFor 3301 true 34 11 4 ivs_Up_11_4_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_4) (ySt := yStLit) (pSt := pSt_Up_11_4_34) (mask := mask_Up_11_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_155.symm)
    (by intro i hi; unfold mask_Up_11_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_4_34_6.symm)
    (by decide +kernel)

theorem groupUp_11_4_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 11 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_Up_11_4_7, hpr_Up_11_4_7⟩
  | 8 => exact ⟨ivs_Up_11_4_8, hpr_Up_11_4_8⟩
  | 9 => exact ⟨ivs_Up_11_4_9, hpr_Up_11_4_9⟩
  | 10 => exact ⟨ivs_Up_11_4_10, hpr_Up_11_4_10⟩
  | 11 => exact ⟨ivs_Up_11_4_11, hpr_Up_11_4_11⟩
  | 12 => exact ⟨ivs_Up_11_4_12, hpr_Up_11_4_12⟩
  | 13 => exact ⟨ivs_Up_11_4_13, hpr_Up_11_4_13⟩
  | 14 => exact ⟨ivs_Up_11_4_14, hpr_Up_11_4_14⟩
  | 15 => exact ⟨ivs_Up_11_4_15, hpr_Up_11_4_15⟩
  | 16 => exact ⟨ivs_Up_11_4_16, hpr_Up_11_4_16⟩
  | 17 => exact ⟨ivs_Up_11_4_17, hpr_Up_11_4_17⟩
  | 18 => exact ⟨ivs_Up_11_4_18, hpr_Up_11_4_18⟩
  | 19 => exact ⟨ivs_Up_11_4_19, hpr_Up_11_4_19⟩
  | 20 => exact ⟨ivs_Up_11_4_20, hpr_Up_11_4_20⟩
  | 21 => exact ⟨ivs_Up_11_4_21, hpr_Up_11_4_21⟩
  | 22 => exact ⟨ivs_Up_11_4_22, hpr_Up_11_4_22⟩
  | 23 => exact ⟨ivs_Up_11_4_23, hpr_Up_11_4_23⟩
  | 24 => exact ⟨ivs_Up_11_4_24, hpr_Up_11_4_24⟩
  | 25 => exact ⟨ivs_Up_11_4_25, hpr_Up_11_4_25⟩
  | 26 => exact ⟨ivs_Up_11_4_26, hpr_Up_11_4_26⟩
  | 27 => exact ⟨ivs_Up_11_4_27, hpr_Up_11_4_27⟩
  | 28 => exact ⟨ivs_Up_11_4_28, hpr_Up_11_4_28⟩
  | 29 => exact ⟨ivs_Up_11_4_29, hpr_Up_11_4_29⟩
  | 30 => exact ⟨ivs_Up_11_4_30, hpr_Up_11_4_30⟩
  | 31 => exact ⟨ivs_Up_11_4_31, hpr_Up_11_4_31⟩
  | 32 => exact ⟨ivs_Up_11_4_32, hpr_Up_11_4_32⟩
  | 33 => exact ⟨ivs_Up_11_4_33, hpr_Up_11_4_33⟩
  | 34 => exact ⟨ivs_Up_11_4_34, hpr_Up_11_4_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
