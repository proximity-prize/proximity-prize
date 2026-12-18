import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Hi_7_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB169, yT169)
  | 1 => (yB178, yT178)
  | 3 => (yB203, yT203)
  | 4 => (yB239, yT239)
  | 8 => (yB268, yT268)
  | 14 => (yB268, yT268)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_7_1_6_0 : statsWU 224 68 32 = (233211, 29959270, 10267708, 4581454108) := by decide +kernel
private theorem hst_Hi_7_1_6_3 : statsWU 210 62 32 = (184320, 22123264, 7414208, 3168696064) := by decide +kernel
private theorem hst_Hi_7_1_6_4 : statsWU 204 56 28 = (148857, 17208542, 5415634, 2388397950) := by decide +kernel
private theorem hst_Hi_7_1_6_8 : statsWU 189 51 24 = (115150, 12308800, 3808350, 1582124250) := by decide +kernel
private def ivs_Hi_7_1_6 : List AQInterval := [⟨4,175,4,773219,1016396,0,0,0⟩,⟨3,181,4,1016397,1151497,1811371549,1561396926,0⟩,⟨3,184,4,1151498,1255493,0,0,0⟩,⟨8,164,3,1255494,1483399,8338200359,8217035959,0⟩,⟨0,202,4,1483400,1665850,5673734592,5368365765,0⟩,⟨0,206,4,1665851,1832252,0,0,0⟩,⟨4,184,3,1832253,2069787,3763117331,3610201665,0⟩,⟨3,193,3,2069788,2335341,11527030501,11337588453,0⟩,⟨0,168,0,2335342,4770000,0,0,0⟩]
private def mask_Hi_7_1_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_7_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (233211, 29959270, 10267708, 4581454108)
  | 3 => (184320, 22123264, 7414208, 3168696064)
  | 4 => (148857, 17208542, 5415634, 2388397950)
  | 8 => (115150, 12308800, 3808350, 1582124250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_6 : checkProfileFor 0 true 6 7 1 ivs_Hi_7_1_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_6) (mask := mask_Hi_7_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_239.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Hi_7_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_6_4.symm | inr hi => subst hi; exact hst_Hi_7_1_6_8.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_7_0 : statsWU 223 68 32 = (231990, 29685766, 10212642, 4520189212) := by decide +kernel
private theorem hst_Hi_7_1_7_3 : statsWU 209 62 32 = (183296, 21908224, 7372048, 3123537664) := by decide +kernel
private theorem hst_Hi_7_1_7_4 : statsWU 203 56 28 = (148016, 17036978, 5384372, 2353398894) := by decide +kernel
private theorem hst_Hi_7_1_7_8 : statsWU 188 51 24 = (114450, 12176500, 3784700, 1557119550) := by decide +kernel
private def ivs_Hi_7_1_7 : List AQInterval := [⟨3,183,4,904290,1209559,2219361766,1965395308,0⟩,⟨3,185,4,1209560,1276223,0,0,0⟩,⟨8,164,3,1276224,1475847,8338200359,8217035959,0⟩,⟨0,201,4,1475848,1617716,5091740309,4788795167,0⟩,⟨0,205,4,1617717,1787684,0,0,0⟩,⟨0,209,4,1787685,1927668,0,0,0⟩,⟨4,186,3,1927669,2153763,4501111095,4345524413,0⟩,⟨3,194,3,2153764,2422020,4201037905,4016474193,0⟩,⟨0,209,3,2422021,2747516,25808423801,25572842016,0⟩,⟨0,169,0,2747517,4770000,0,0,0⟩]
private def mask_Hi_7_1_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_7_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (231990, 29685766, 10212642, 4520189212)
  | 3 => (183296, 21908224, 7372048, 3123537664)
  | 4 => (148016, 17036978, 5384372, 2353398894)
  | 8 => (114450, 12176500, 3784700, 1557119550)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_7 : checkProfileFor 0 true 7 7 1 ivs_Hi_7_1_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_7) (mask := mask_Hi_7_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_239.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Hi_7_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_7_4.symm | inr hi => subst hi; exact hst_Hi_7_1_7_8.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_8_0 : statsWU 222 68 32 = (230769, 29413483, 10157576, 4459470103) := by decide +kernel
private theorem hst_Hi_7_1_8_3 : statsWU 208 62 32 = (182272, 21694208, 7329888, 3078808320) := by decide +kernel
private theorem hst_Hi_7_1_8_4 : statsWU 202 56 28 = (147175, 16866255, 5353110, 2318742125) := by decide +kernel
private theorem hst_Hi_7_1_8_8 : statsWU 187 51 24 = (113750, 12044900, 3761050, 1532378750) := by decide +kernel
private def ivs_Hi_7_1_8 : List AQInterval := [⟨3,186,4,1035361,1273668,2753347250,2493476608,0⟩,⟨8,164,3,1273669,1468432,8338200359,8217035959,0⟩,⟨0,201,4,1468433,1610205,5052740309,4749805489,0⟩,⟨0,204,4,1610206,1724217,6669723217,6359574907,0⟩,⟨0,207,4,1724218,1853673,0,0,0⟩,⟨4,185,3,1853674,2104002,4126114209,3971863035,0⟩,⟨3,193,3,2104003,2319995,11521030501,11331590041,0⟩,⟨3,197,3,2319996,2552148,5996526818,5807086358,0⟩,⟨0,211,3,2552149,2874031,17579428082,17347723796,0⟩,⟨0,169,0,2874032,4770000,0,0,0⟩]
private def mask_Hi_7_1_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_7_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (230769, 29413483, 10157576, 4459470103)
  | 3 => (182272, 21694208, 7329888, 3078808320)
  | 4 => (147175, 16866255, 5353110, 2318742125)
  | 8 => (113750, 12044900, 3761050, 1532378750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_8 : checkProfileFor 0 true 8 7 1 ivs_Hi_7_1_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_8) (mask := mask_Hi_7_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_239.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Hi_7_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_8_4.symm | inr hi => subst hi; exact hst_Hi_7_1_8_8.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_9_0 : statsWU 221 68 32 = (229548, 29142421, 10102510, 4399294339) := by decide +kernel
private theorem hst_Hi_7_1_9_3 : statsWU 207 62 32 = (181248, 21481216, 7287728, 3034505984) := by decide +kernel
private theorem hst_Hi_7_1_9_4 : statsWU 201 56 28 = (146334, 16696373, 5321848, 2284425961) := by decide +kernel
private theorem hst_Hi_7_1_9_8 : statsWU 186 51 24 = (113050, 11914000, 3737400, 1507900450) := by decide +kernel
private def ivs_Hi_7_1_9 : List AQInterval := [⟨3,189,4,1166432,1308984,0,0,0⟩,⟨8,165,3,1308985,1514577,8590197728,8467922125,0⟩,⟨0,202,4,1514578,1643735,5508734592,5203409435,0⟩,⟨0,205,4,1643736,1773003,0,0,0⟩,⟨4,183,3,1773004,1959552,9545611095,9388689302,0⟩,⟨4,186,3,1959553,2140556,4501111095,4345524413,0⟩,⟨3,194,3,2140557,2357121,12115026818,11923966995,0⟩,⟨3,197,3,2357122,2578537,0,0,0⟩,⟨0,211,3,2578538,2854596,17577928082,17346224193,0⟩,⟨0,216,3,2854597,3145019,12078919535,11845277889,0⟩,⟨0,169,0,3145020,4770000,0,0,0⟩]
private def mask_Hi_7_1_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_7_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (229548, 29142421, 10102510, 4399294339)
  | 3 => (181248, 21481216, 7287728, 3034505984)
  | 4 => (146334, 16696373, 5321848, 2284425961)
  | 8 => (113050, 11914000, 3737400, 1507900450)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_9 : checkProfileFor 0 true 9 7 1 ivs_Hi_7_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_9) (mask := mask_Hi_7_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_239.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Hi_7_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_9_4.symm | inr hi => subst hi; exact hst_Hi_7_1_9_8.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_10_0 : statsWU 220 68 32 = (228327, 28872580, 10047444, 4339659478) := by decide +kernel
private theorem hst_Hi_7_1_10_3 : statsWU 206 62 32 = (180224, 21269248, 7245568, 2990628608) := by decide +kernel
private theorem hst_Hi_7_1_10_4 : statsWU 200 56 28 = (145493, 16527332, 5290586, 2250448720) := by decide +kernel
private def ivs_Hi_7_1_10 : List AQInterval := [⟨0,202,4,1297503,1580089,16365711930,16048516473,0⟩,⟨0,204,4,1580090,1709497,6416223217,6106142000,0⟩,⟨4,182,3,1709498,1906897,9170614209,9015027924,0⟩,⟨4,185,3,1906898,2090485,4126114209,3971863035,0⟩,⟨4,189,3,2090486,2297901,0,0,0⟩,⟨3,196,3,2297902,2495215,5368030501,5180218535,0⟩,⟨3,200,3,2495216,2713604,0,0,0⟩,⟨0,213,3,2713605,2996614,9369932377,9142105987,0⟩,⟨0,218,3,2996615,3278726,3830423801,3600658860,0⟩,⟨0,169,0,3278727,4770000,0,0,0⟩]
private def mask_Hi_7_1_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_7_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (228327, 28872580, 10047444, 4339659478)
  | 3 => (180224, 21269248, 7245568, 2990628608)
  | 4 => (145493, 16527332, 5290586, 2250448720)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_10 : checkProfileFor 0 true 10 7 1 ivs_Hi_7_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_10) (mask := mask_Hi_7_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => subst hi; exact hyWU_239.symm)
    (by intro i hi; unfold mask_Hi_7_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_10_3.symm | inr hi => subst hi; exact hst_Hi_7_1_10_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_11_0 : statsWU 219 68 32 = (227106, 28603960, 9992378, 4280563078) := by decide +kernel
private theorem hst_Hi_7_1_11_3 : statsWU 205 62 32 = (179200, 21058304, 7203408, 2947174144) := by decide +kernel
private theorem hst_Hi_7_1_11_4 : statsWU 199 56 28 = (144652, 16359132, 5259324, 2216808720) := by decide +kernel
private def ivs_Hi_7_1_11 : List AQInterval := [⟨0,205,4,1428574,1620308,17433695188,17109570493,0⟩,⟨0,205,4,1620309,1755951,0,0,0⟩,⟨4,183,3,1755952,1946427,9532111095,9375192875,0⟩,⟨4,186,3,1946428,2127450,4495111095,4339526001,0⟩,⟨3,194,3,2127451,2341875,12053526818,11862483272,0⟩,⟨3,197,3,2341876,2563777,0,0,0⟩,⟨0,211,3,2563778,2837961,17564428082,17332727766,0⟩,⟨0,215,3,2837962,3085424,11142923801,10911223485,0⟩,⟨0,220,3,3085425,3381910,0,0,0⟩,⟨0,169,0,3381911,4770000,0,0,0⟩]
private def mask_Hi_7_1_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_7_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (227106, 28603960, 9992378, 4280563078)
  | 3 => (179200, 21058304, 7203408, 2947174144)
  | 4 => (144652, 16359132, 5259324, 2216808720)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_11 : checkProfileFor 0 true 11 7 1 ivs_Hi_7_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_11) (mask := mask_Hi_7_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => subst hi; exact hyWU_239.symm)
    (by intro i hi; unfold mask_Hi_7_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_11_3.symm | inr hi => subst hi; exact hst_Hi_7_1_11_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_12_0 : statsWU 218 68 32 = (225885, 28336561, 9937312, 4222002697) := by decide +kernel
private theorem hst_Hi_7_1_12_3 : statsWU 204 62 32 = (178176, 20848384, 7161248, 2904140544) := by decide +kernel
private theorem hst_Hi_7_1_12_4 : statsWU 198 56 28 = (143811, 16191773, 5228062, 2183504279) := by decide +kernel
private def ivs_Hi_7_1_12 : List AQInterval := [⟨0,208,4,1559645,1795039,7833700742,7514321785,0⟩,⟨4,184,3,1795040,2029960,3761617331,3608702062,0⟩,⟨4,188,3,2029961,2241356,0,0,0⟩,⟨3,196,3,2241357,2480666,5326030501,5138229651,0⟩,⟨3,200,3,2480667,2698761,0,0,0⟩,⟨0,213,3,2698762,2981880,9363932377,9136107575,0⟩,⟨0,218,3,2981881,3265574,3816923801,3587162433,0⟩,⟨0,223,3,3265575,3507883,0,0,0⟩,⟨0,168,0,3507884,4770000,0,0,0⟩]
private def mask_Hi_7_1_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_7_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (225885, 28336561, 9937312, 4222002697)
  | 3 => (178176, 20848384, 7161248, 2904140544)
  | 4 => (143811, 16191773, 5228062, 2183504279)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_12 : checkProfileFor 0 true 12 7 1 ivs_Hi_7_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_12) (mask := mask_Hi_7_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => subst hi; exact hyWU_239.symm)
    (by intro i hi; unfold mask_Hi_7_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_12_3.symm | inr hi => subst hi; exact hst_Hi_7_1_12_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_13_0 : statsWU 217 68 32 = (224664, 28070383, 9882246, 4163975893) := by decide +kernel
private theorem hst_Hi_7_1_13_1 : statsWU 187 66 32 = (179025, 19581485, 7622175, 2517378325) := by decide +kernel
private theorem hst_Hi_7_1_13_3 : statsWU 203 62 32 = (177152, 20639488, 7119088, 2861525760) := by decide +kernel
private theorem hst_Hi_7_1_13_4 : statsWU 197 56 28 = (142970, 16025255, 5196800, 2150533715) := by decide +kernel
private def ivs_Hi_7_1_13 : List AQInterval := [⟨0,211,4,1690716,1906402,0,0,0⟩,⟨4,186,3,1906403,2114858,4469611095,4314032750,0⟩,⟨4,189,3,2114859,2277979,0,0,0⟩,⟨3,196,3,2277980,2473569,5290030501,5102239179,0⟩,⟨3,200,3,2473570,2691365,0,0,0⟩,⟨0,213,3,2691366,2974266,9354932377,9127109957,0⟩,⟨0,218,3,2974267,3258553,3800423801,3570666800,0⟩,⟨0,223,3,3258554,3501054,0,0,0⟩,⟨1,185,2,3501055,4072971,29888694272,29759409634,0⟩,⟨0,170,0,4072972,4770000,0,0,0⟩]
private def mask_Hi_7_1_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_7_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (224664, 28070383, 9882246, 4163975893)
  | 1 => (179025, 19581485, 7622175, 2517378325)
  | 3 => (177152, 20639488, 7119088, 2861525760)
  | 4 => (142970, 16025255, 5196800, 2150533715)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_13 : checkProfileFor 0 true 13 7 1 ivs_Hi_7_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_13) (mask := mask_Hi_7_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => subst hi; exact hyWU_239.symm)
    (by intro i hi; unfold mask_Hi_7_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_13_3.symm | inr hi => subst hi; exact hst_Hi_7_1_13_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_14_0 : statsWU 216 68 32 = (223443, 27805426, 9827180, 4106480224) := by decide +kernel
private theorem hst_Hi_7_1_14_1 : statsWU 186 66 32 = (177870, 19365500, 7571564, 2476989130) := by decide +kernel
private theorem hst_Hi_7_1_14_3 : statsWU 202 62 32 = (176128, 20431616, 7076928, 2819327744) := by decide +kernel
private theorem hst_Hi_7_1_14_4 : statsWU 196 56 28 = (142129, 15859578, 5165538, 2117895346) := by decide +kernel
private def ivs_Hi_7_1_14 : List AQInterval := [⟨4,186,3,1821787,2107754,4444111095,4288539499,0⟩,⟨4,189,3,2107755,2270576,0,0,0⟩,⟨3,196,3,2270577,2466055,5240530501,5052752280,0⟩,⟨3,199,3,2466056,2638894,0,0,0⟩,⟨0,212,3,2638895,2864412,18341423801,18107818282,0⟩,⟨0,216,3,2864413,3107537,11942419535,11708814016,0⟩,⟨0,220,3,3107538,3361726,0,0,0⟩,⟨0,225,3,3361727,3575067,0,0,0⟩,⟨1,186,2,3575068,4093628,31028691631,30898056796,0⟩,⟨0,169,0,4093629,4770000,0,0,0⟩]
private def mask_Hi_7_1_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_7_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (223443, 27805426, 9827180, 4106480224)
  | 1 => (177870, 19365500, 7571564, 2476989130)
  | 3 => (176128, 20431616, 7076928, 2819327744)
  | 4 => (142129, 15859578, 5165538, 2117895346)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_14 : checkProfileFor 0 true 14 7 1 ivs_Hi_7_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_14) (mask := mask_Hi_7_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => subst hi; exact hyWU_239.symm)
    (by intro i hi; unfold mask_Hi_7_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_14_3.symm | inr hi => subst hi; exact hst_Hi_7_1_14_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_15_0 : statsWU 215 68 32 = (222222, 27541690, 9772114, 4049513248) := by decide +kernel
private theorem hst_Hi_7_1_15_1 : statsWU 185 66 32 = (176715, 19150670, 7520953, 2437030750) := by decide +kernel
private theorem hst_Hi_7_1_15_3 : statsWU 201 62 32 = (175104, 20224768, 7034768, 2777544448) := by decide +kernel
private theorem hst_Hi_7_1_15_4 : statsWU 195 56 28 = (141288, 15694742, 5134276, 2085587490) := by decide +kernel
private def ivs_Hi_7_1_15 : List AQInterval := [⟨4,188,3,1952858,2175773,5086104895,4927901983,0⟩,⟨3,194,3,2175774,2358596,4108037905,3923498807,0⟩,⟨3,198,3,2358597,2583094,0,0,0⟩,⟨0,211,3,2583095,2803533,17436928082,17205261511,0⟩,⟨0,215,3,2803534,3056802,11015423801,10783757230,0⟩,⟨0,219,3,3056803,3307690,0,0,0⟩,⟨0,224,3,3307691,3527803,0,0,0⟩,⟨1,185,2,3527804,3983199,29792694272,29663435042,0⟩,⟨0,168,0,3983200,4770000,0,0,0⟩]
private def mask_Hi_7_1_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_7_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222222, 27541690, 9772114, 4049513248)
  | 1 => (176715, 19150670, 7520953, 2437030750)
  | 3 => (175104, 20224768, 7034768, 2777544448)
  | 4 => (141288, 15694742, 5134276, 2085587490)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_15 : checkProfileFor 0 true 15 7 1 ivs_Hi_7_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_15) (mask := mask_Hi_7_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => subst hi; exact hyWU_239.symm)
    (by intro i hi; unfold mask_Hi_7_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_15_3.symm | inr hi => subst hi; exact hst_Hi_7_1_15_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_16_0 : statsWU 214 68 32 = (221001, 27279175, 9717048, 3993072523) := by decide +kernel
private theorem hst_Hi_7_1_16_1 : statsWU 184 66 32 = (175560, 18936995, 7470342, 2397500875) := by decide +kernel
private theorem hst_Hi_7_1_16_3 : statsWU 200 62 32 = (174080, 20018944, 6992608, 2736173824) := by decide +kernel
private theorem hst_Hi_7_1_16_4 : statsWU 194 56 28 = (140447, 15530747, 5103014, 2053608465) := by decide +kernel
private def ivs_Hi_7_1_16 : List AQInterval := [⟨4,191,3,2083929,2331736,40104895,0,0⟩,⟨3,197,3,2331737,2524545,0,0,0⟩,⟨3,201,3,2524546,2708717,0,0,0⟩,⟨0,213,3,2708718,2950018,9276932377,9049130601,0⟩,⟨0,217,3,2950019,3193169,2834428082,2606626306,0⟩,⟨0,222,3,3193170,3436941,0,0,0⟩,⟨0,226,3,3436942,3593193,0,0,0⟩,⟨1,186,2,3593194,4122127,23434196927,23307674615,0⟩,⟨1,146,0,4122128,4770000,0,0,0⟩]
private def mask_Hi_7_1_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_7_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (221001, 27279175, 9717048, 3993072523)
  | 1 => (175560, 18936995, 7470342, 2397500875)
  | 3 => (174080, 20018944, 6992608, 2736173824)
  | 4 => (140447, 15530747, 5103014, 2053608465)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_16 : checkProfileFor 0 true 16 7 1 ivs_Hi_7_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_16) (mask := mask_Hi_7_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => subst hi; exact hyWU_239.symm)
    (by intro i hi; unfold mask_Hi_7_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_16_3.symm | inr hi => subst hi; exact hst_Hi_7_1_16_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_17_0 : statsWU 213 68 32 = (219780, 27017881, 9661982, 3937155607) := by decide +kernel
private theorem hst_Hi_7_1_17_1 : statsWU 183 66 32 = (174405, 18724475, 7419731, 2358397195) := by decide +kernel
private theorem hst_Hi_7_1_17_3 : statsWU 199 62 32 = (173056, 19814144, 6950448, 2695213824) := by decide +kernel
private def ivs_Hi_7_1_17 : List AQInterval := [⟨3,197,3,2215000,2485198,5492526818,5303219750,0⟩,⟨3,200,3,2485199,2657655,0,0,0⟩,⟨0,212,3,2657656,2838053,18095423801,17861883390,0⟩,⟨0,215,3,2838054,3041796,10869923801,10638295739,0⟩,⟨0,219,3,3041797,3273168,4470919535,4239291473,0⟩,⟨0,223,3,3273169,3471440,0,0,0⟩,⟨0,227,3,3471441,3613439,0,0,0⟩,⟨1,186,2,3613440,4111331,23380196927,23253688907,0⟩,⟨1,192,2,4111332,4666217,15436191631,15309683611,0⟩,⟨0,169,0,4666218,4770000,0,0,0⟩]
private def mask_Hi_7_1_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Hi_7_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (219780, 27017881, 9661982, 3937155607)
  | 1 => (174405, 18724475, 7419731, 2358397195)
  | 3 => (173056, 19814144, 6950448, 2695213824)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_17 : checkProfileFor 0 true 17 7 1 ivs_Hi_7_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_17) (mask := mask_Hi_7_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_203.symm)
    (by intro i hi; unfold mask_Hi_7_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_17_1.symm | inr hi => subst hi; exact hst_Hi_7_1_17_3.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_18_0 : statsWU 212 68 32 = (218559, 26757808, 9606916, 3881760058) := by decide +kernel
private theorem hst_Hi_7_1_18_1 : statsWU 182 66 32 = (173250, 18513110, 7369120, 2319717400) := by decide +kernel
private theorem hst_Hi_7_1_18_3 : statsWU 198 62 32 = (172032, 19610368, 6908288, 2654662400) := by decide +kernel
private def ivs_Hi_7_1_18 : List AQInterval := [⟨3,200,3,2346071,2648427,0,0,0⟩,⟨0,212,3,2648428,2829423,17973923801,17740415547,0⟩,⟨0,215,3,2829424,3034432,10769423801,10537822338,0⟩,⟨0,219,3,3034433,3265915,4370419535,4138818072,0⟩,⟨0,223,3,3265916,3463572,0,0,0⟩,⟨0,226,3,3463573,3575813,0,0,0⟩,⟨1,185,2,3575814,3935583,29543694272,29414500944,0⟩,⟨1,190,2,3935584,4452547,20483691631,20355847706,0⟩,⟨1,196,2,4452548,4770000,5095191631,4971420529,0⟩]
private def mask_Hi_7_1_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Hi_7_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218559, 26757808, 9606916, 3881760058)
  | 1 => (173250, 18513110, 7369120, 2319717400)
  | 3 => (172032, 19610368, 6908288, 2654662400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_18 : checkProfileFor 0 true 18 7 1 ivs_Hi_7_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_18) (mask := mask_Hi_7_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_203.symm)
    (by intro i hi; unfold mask_Hi_7_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_18_1.symm | inr hi => subst hi; exact hst_Hi_7_1_18_3.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_19_0 : statsWU 211 68 32 = (217338, 26498956, 9551850, 3826883434) := by decide +kernel
private theorem hst_Hi_7_1_19_1 : statsWU 181 66 32 = (172095, 18302900, 7318509, 2281459180) := by decide +kernel
private theorem hst_Hi_7_1_19_3 : statsWU 197 62 32 = (171008, 19407616, 6866128, 2614517504) := by decide +kernel
private def ivs_Hi_7_1_19 : List AQInterval := [⟨3,202,3,2477142,2713923,142019495,0,0⟩,⟨0,213,3,2713924,2923870,9081932377,8854182211,0⟩,⟨0,217,3,2923871,3170975,2639428082,2411677916,0⟩,⟨0,221,3,3170976,3370355,0,0,0⟩,⟨0,225,3,3370356,3532318,0,0,0⟩,⟨1,185,2,3532319,3925100,29426694272,29297531910,0⟩,⟨1,189,2,3925101,4383838,19247694272,19121225952,0⟩,⟨1,195,2,4383839,4770000,3859194272,3736798775,0⟩]
private def mask_Hi_7_1_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Hi_7_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217338, 26498956, 9551850, 3826883434)
  | 1 => (172095, 18302900, 7318509, 2281459180)
  | 3 => (171008, 19407616, 6866128, 2614517504)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_19 : checkProfileFor 0 true 19 7 1 ivs_Hi_7_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_19) (mask := mask_Hi_7_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_203.symm)
    (by intro i hi; unfold mask_Hi_7_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_19_1.symm | inr hi => subst hi; exact hst_Hi_7_1_19_3.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_20_0 : statsWU 210 68 32 = (216117, 26241325, 9496784, 3772523293) := by decide +kernel
private theorem hst_Hi_7_1_20_1 : statsWU 180 66 32 = (170940, 18093845, 7267898, 2243620225) := by decide +kernel
private def ivs_Hi_7_1_20 : List AQInterval := [⟨0,213,3,2608213,2858781,18390919535,18155607313,0⟩,⟨0,216,3,2858782,3062727,11261419535,11027994254,0⟩,⟨0,219,3,3062728,3270204,0,0,0⟩,⟨0,223,3,3270205,3446346,0,0,0⟩,⟨0,226,3,3446347,3557150,0,0,0⟩,⟨1,185,2,3557151,3914693,29290194272,29161068037,0⟩,⟨1,189,2,3914694,4376642,19148694272,19022252154,0⟩,⟨1,195,2,4376643,4770000,3805194272,3682813067,0⟩]
private def mask_Hi_7_1_20 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_7_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216117, 26241325, 9496784, 3772523293)
  | 1 => (170940, 18093845, 7267898, 2243620225)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_20 : checkProfileFor 0 true 20 7 1 ivs_Hi_7_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_20) (mask := mask_Hi_7_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Hi_7_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_20_0.symm | inr hi => subst hi; exact hst_Hi_7_1_20_1.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_21_0 : statsWU 209 68 32 = (214896, 25984915, 9441718, 3718677193) := by decide +kernel
private theorem hst_Hi_7_1_21_1 : statsWU 179 66 32 = (169785, 17885945, 7217287, 2206198225) := by decide +kernel
private theorem hst_Hi_7_1_21_14 : statsWU 159 51 24 = (94150, 8644300, 3098850, 941095750) := by decide +kernel
private def ivs_Hi_7_1_21 : List AQInterval := [⟨0,215,3,2739284,3009622,10334423801,10102937468,0⟩,⟨0,218,3,3009623,3201862,3177923801,2948331555,0⟩,⟨0,222,3,3201863,3396079,0,0,0⟩,⟨0,225,3,3396080,3511812,0,0,0⟩,⟨14,171,2,3511813,3798688,1339317178,1266382323,0⟩,⟨1,188,2,3798689,4301025,17933696927,17808630414,0⟩,⟨1,194,2,4301026,4770000,9989691631,9864625118,0⟩]
private def mask_Hi_7_1_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Hi_7_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214896, 25984915, 9441718, 3718677193)
  | 1 => (169785, 17885945, 7217287, 2206198225)
  | 14 => (94150, 8644300, 3098850, 941095750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_21 : checkProfileFor 0 true 21 7 1 ivs_Hi_7_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_21) (mask := mask_Hi_7_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Hi_7_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_21_1.symm | inr hi => subst hi; exact hst_Hi_7_1_21_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_22_0 : statsWU 208 68 32 = (213675, 25729726, 9386652, 3665342692) := by decide +kernel
private theorem hst_Hi_7_1_22_1 : statsWU 178 66 32 = (168630, 17679200, 7166676, 2169190870) := by decide +kernel
private theorem hst_Hi_7_1_22_14 : statsWU 158 51 24 = (93450, 8533000, 3075200, 923399050) := by decide +kernel
private def ivs_Hi_7_1_22 : List AQInterval := [⟨0,218,3,2870355,3194331,3008423801,2778876416,0⟩,⟨0,222,3,3194332,3386567,0,0,0⟩,⟨0,225,3,3386568,3499404,0,0,0⟩,⟨14,170,2,3499405,3730552,781318906,709217751,0⟩,⟨1,187,2,3730553,4137472,23935194272,23807485327,0⟩,⟨1,192,2,4137473,4712235,7637696927,7515355422,0⟩,⟨1,199,2,4712236,4770000,0,0,0⟩]
private def mask_Hi_7_1_22 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Hi_7_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213675, 25729726, 9386652, 3665342692)
  | 1 => (168630, 17679200, 7166676, 2169190870)
  | 14 => (93450, 8533000, 3075200, 923399050)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_22 : checkProfileFor 0 true 22 7 1 ivs_Hi_7_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_22) (mask := mask_Hi_7_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Hi_7_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_22_1.symm | inr hi => subst hi; exact hst_Hi_7_1_22_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_23_0 : statsWU 207 68 32 = (212454, 25475758, 9331586, 3612517348) := by decide +kernel
private theorem hst_Hi_7_1_23_1 : statsWU 177 66 32 = (167475, 17473610, 7116065, 2132595850) := by decide +kernel
private theorem hst_Hi_7_1_23_14 : statsWU 157 51 24 = (92750, 8422400, 3051550, 905924250) := by decide +kernel
private def ivs_Hi_7_1_23 : List AQInterval := [⟨0,220,3,3001426,3267012,4208415285,3975169448,0⟩,⟨0,223,3,3267013,3416232,0,0,0⟩,⟨0,226,3,3416233,3516298,0,0,0⟩,⟨14,171,2,3516299,3779547,1265817178,1192901776,0⟩,⟨1,188,2,3779548,4284690,17680196927,17555197507,0⟩,⟨1,194,2,4284691,4770000,9736191631,9611192211,0⟩]
private def mask_Hi_7_1_23 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Hi_7_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212454, 25475758, 9331586, 3612517348)
  | 1 => (167475, 17473610, 7116065, 2132595850)
  | 14 => (92750, 8422400, 3051550, 905924250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_23 : checkProfileFor 0 true 23 7 1 ivs_Hi_7_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_23) (mask := mask_Hi_7_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Hi_7_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_23_1.symm | inr hi => subst hi; exact hst_Hi_7_1_23_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_24_0 : statsWU 206 68 32 = (211233, 25223011, 9276520, 3560198719) := by decide +kernel
private theorem hst_Hi_7_1_24_1 : statsWU 176 66 32 = (166320, 17269175, 7065454, 2096410855) := by decide +kernel
private theorem hst_Hi_7_1_24_14 : statsWU 156 51 24 = (92050, 8312500, 3027900, 888669950) := by decide +kernel
private def ivs_Hi_7_1_24 : List AQInterval := [⟨0,223,3,3132497,3403627,0,0,0⟩,⟨0,225,3,3403628,3471517,0,0,0⟩,⟨14,170,2,3471518,3710715,707818906,635737204,0⟩,⟨1,187,2,3710716,4119990,23551194272,23423586959,0⟩,⟨1,192,2,4119991,4620513,14596191631,14469905931,0⟩,⟨1,198,2,4620514,4770000,0,0,0⟩]
private def mask_Hi_7_1_24 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Hi_7_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211233, 25223011, 9276520, 3560198719)
  | 1 => (166320, 17269175, 7065454, 2096410855)
  | 14 => (92050, 8312500, 3027900, 888669950)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_24 : checkProfileFor 0 true 24 7 1 ivs_Hi_7_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_24) (mask := mask_Hi_7_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Hi_7_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_24_1.symm | inr hi => subst hi; exact hst_Hi_7_1_24_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_25_0 : statsWU 205 68 32 = (210012, 24971485, 9221454, 3508384363) := by decide +kernel
private theorem hst_Hi_7_1_25_1 : statsWU 175 66 32 = (165165, 17065895, 7014843, 2060633575) := by decide +kernel
private theorem hst_Hi_7_1_25_14 : statsWU 155 51 24 = (91350, 8203300, 3004250, 871634750) := by decide +kernel
private def ivs_Hi_7_1_25 : List AQInterval := [⟨0,226,3,3263568,3476254,0,0,0⟩,⟨14,170,2,3476255,3700877,653818906,581751496,0⟩,⟨1,187,2,3700878,4110394,23321694272,23194147700,0⟩,⟨1,192,2,4110395,4614053,14392191631,14265959923,0⟩,⟨1,198,2,4614054,4770000,0,0,0⟩]
private def mask_Hi_7_1_25 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Hi_7_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210012, 24971485, 9221454, 3508384363)
  | 1 => (165165, 17065895, 7014843, 2060633575)
  | 14 => (91350, 8203300, 3004250, 871634750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_25 : checkProfileFor 0 true 25 7 1 ivs_Hi_7_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_25) (mask := mask_Hi_7_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Hi_7_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_25_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_25_1.symm | inr hi => subst hi; exact hst_Hi_7_1_25_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_26_0 : statsWU 204 68 32 = (208791, 24721180, 9166388, 3457071838) := by decide +kernel
private theorem hst_Hi_7_1_26_1 : statsWU 174 66 32 = (164010, 16863770, 6964232, 2025261700) := by decide +kernel
private theorem hst_Hi_7_1_26_14 : statsWU 154 51 24 = (90650, 8094800, 2980600, 854817250) := by decide +kernel
private def ivs_Hi_7_1_26 : List AQInterval := [⟨0,229,3,3394639,3469785,0,0,0⟩,⟨14,170,2,3469786,3690389,586318906,514269361,0⟩,⟨1,187,2,3690390,4100097,23065194272,22937715587,0⟩,⟨1,192,2,4100098,4607541,14162691631,14036520664,0⟩,⟨1,198,2,4607542,4770000,0,0,0⟩]
private def mask_Hi_7_1_26 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Hi_7_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208791, 24721180, 9166388, 3457071838)
  | 1 => (164010, 16863770, 6964232, 2025261700)
  | 14 => (90650, 8094800, 2980600, 854817250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_26 : checkProfileFor 0 true 26 7 1 ivs_Hi_7_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_26) (mask := mask_Hi_7_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Hi_7_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_26_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_1_26_1.symm | inr hi => subst hi; exact hst_Hi_7_1_26_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_27_1 : statsWU 173 66 32 = (162855, 16662800, 6913621, 1990292920) := by decide +kernel
private theorem hst_Hi_7_1_27_14 : statsWU 153 51 24 = (89950, 7987000, 2956950, 838216050) := by decide +kernel
private def ivs_Hi_7_1_27 : List AQInterval := [⟨14,171,2,3525710,3738998,962817178,889981970,0⟩,⟨1,187,2,3738999,4089574,22780194272,22652791017,0⟩,⟨1,191,2,4089575,4538213,12926694272,12801898910,0⟩,⟨1,197,2,4538214,4770000,0,0,0⟩]
private def mask_Hi_7_1_27 (i : Nat) : Bool := (i == 1) || ((i == 14))
private def pSt_Hi_7_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162855, 16662800, 6913621, 1990292920)
  | 14 => (89950, 7987000, 2956950, 838216050)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_27 : checkProfileFor 0 true 27 7 1 ivs_Hi_7_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_27) (mask := mask_Hi_7_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Hi_7_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_1_27_1.symm | inr hi => subst hi; exact hst_Hi_7_1_27_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_28_1 : statsWU 172 66 32 = (161700, 16462985, 6863010, 1955724925) := by decide +kernel
private def ivs_Hi_7_1_28 : List AQInterval := [⟨1,186,2,3656781,3996150,21565196927,21439169277,0⟩,⟨1,190,2,3996151,4462466,11711696927,11588277170,0⟩,⟨1,196,2,4462467,4770000,3767691631,3644271874,0⟩]
private def mask_Hi_7_1_28 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_7_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161700, 16462985, 6863010, 1955724925)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_28 : checkProfileFor 0 true 28 7 1 ivs_Hi_7_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_28) (mask := mask_Hi_7_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Hi_7_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_7_1_28_1.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_29_1 : statsWU 171 66 32 = (160545, 16264325, 6812399, 1921555405) := by decide +kernel
private def ivs_Hi_7_1_29 : List AQInterval := [⟨1,188,2,3787852,4231115,16367696927,16243044882,0⟩,⟨1,193,2,4231116,4728756,7472694272,7349342402,0⟩,⟨1,199,2,4728757,4770000,0,0,0⟩]
private def mask_Hi_7_1_29 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_7_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (160545, 16264325, 6812399, 1921555405)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_29 : checkProfileFor 0 true 29 7 1 ivs_Hi_7_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_29) (mask := mask_Hi_7_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Hi_7_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_7_1_29_1.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_30_1 : statsWU 170 66 32 = (159390, 16066820, 6761788, 1887782050) := by decide +kernel
private def ivs_Hi_7_1_30 : List AQInterval := [⟨1,189,2,3918923,4295646,16921194272,16795341699,0⟩,⟨1,194,2,4295647,4770000,8108691631,7984122956,0⟩]
private def mask_Hi_7_1_30 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_7_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (159390, 16066820, 6761788, 1887782050)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_30 : checkProfileFor 0 true 30 7 1 ivs_Hi_7_1_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_30) (mask := mask_Hi_7_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Hi_7_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_7_1_30_1.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_31_1 : statsWU 169 66 32 = (158235, 15870470, 6711177, 1854402550) := by decide +kernel
private def ivs_Hi_7_1_31 : List AQInterval := [⟨1,191,2,4049994,4506743,11723694272,11599217304,0⟩,⟨1,196,2,4506744,4770000,0,0,0⟩]
private def mask_Hi_7_1_31 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_7_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (158235, 15870470, 6711177, 1854402550)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_31 : checkProfileFor 0 true 31 7 1 ivs_Hi_7_1_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_31) (mask := mask_Hi_7_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Hi_7_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_7_1_31_1.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_32_1 : statsWU 168 66 32 = (157080, 15675275, 6660566, 1821414595) := by decide +kernel
private def ivs_Hi_7_1_32 : List AQInterval := [⟨1,192,2,4181065,4639570,5657696927,5535879462,0⟩,⟨1,198,2,4639571,4770000,0,0,0⟩]
private def mask_Hi_7_1_32 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_7_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (157080, 15675275, 6660566, 1821414595)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_32 : checkProfileFor 0 true 32 7 1 ivs_Hi_7_1_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_32) (mask := mask_Hi_7_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Hi_7_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_7_1_32_1.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_33_1 : statsWU 167 66 32 = (155925, 15481235, 6609955, 1788815875) := by decide +kernel
private def ivs_Hi_7_1_33 : List AQInterval := [⟨1,194,2,4312136,4770000,460196927,339755067,0⟩]
private def mask_Hi_7_1_33 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_7_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (155925, 15481235, 6609955, 1788815875)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_33 : checkProfileFor 0 true 33 7 1 ivs_Hi_7_1_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_33) (mask := mask_Hi_7_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Hi_7_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_7_1_33_1.symm)
    (by decide +kernel)

private theorem hst_Hi_7_1_34_1 : statsWU 166 66 32 = (154770, 15288350, 6559344, 1756604080) := by decide +kernel
private def ivs_Hi_7_1_34 : List AQInterval := [⟨1,195,2,4443207,4770000,949194272,827568955,0⟩]
private def mask_Hi_7_1_34 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_7_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (154770, 15288350, 6559344, 1756604080)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_1_34 : checkProfileFor 0 true 34 7 1 ivs_Hi_7_1_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_1) (ySt := yStLit) (pSt := pSt_Hi_7_1_34) (mask := mask_Hi_7_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Hi_7_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_7_1_34_1.symm)
    (by decide +kernel)

theorem groupHi_7_1_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 7 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_Hi_7_1_6, hpr_Hi_7_1_6⟩
  | 7 => exact ⟨ivs_Hi_7_1_7, hpr_Hi_7_1_7⟩
  | 8 => exact ⟨ivs_Hi_7_1_8, hpr_Hi_7_1_8⟩
  | 9 => exact ⟨ivs_Hi_7_1_9, hpr_Hi_7_1_9⟩
  | 10 => exact ⟨ivs_Hi_7_1_10, hpr_Hi_7_1_10⟩
  | 11 => exact ⟨ivs_Hi_7_1_11, hpr_Hi_7_1_11⟩
  | 12 => exact ⟨ivs_Hi_7_1_12, hpr_Hi_7_1_12⟩
  | 13 => exact ⟨ivs_Hi_7_1_13, hpr_Hi_7_1_13⟩
  | 14 => exact ⟨ivs_Hi_7_1_14, hpr_Hi_7_1_14⟩
  | 15 => exact ⟨ivs_Hi_7_1_15, hpr_Hi_7_1_15⟩
  | 16 => exact ⟨ivs_Hi_7_1_16, hpr_Hi_7_1_16⟩
  | 17 => exact ⟨ivs_Hi_7_1_17, hpr_Hi_7_1_17⟩
  | 18 => exact ⟨ivs_Hi_7_1_18, hpr_Hi_7_1_18⟩
  | 19 => exact ⟨ivs_Hi_7_1_19, hpr_Hi_7_1_19⟩
  | 20 => exact ⟨ivs_Hi_7_1_20, hpr_Hi_7_1_20⟩
  | 21 => exact ⟨ivs_Hi_7_1_21, hpr_Hi_7_1_21⟩
  | 22 => exact ⟨ivs_Hi_7_1_22, hpr_Hi_7_1_22⟩
  | 23 => exact ⟨ivs_Hi_7_1_23, hpr_Hi_7_1_23⟩
  | 24 => exact ⟨ivs_Hi_7_1_24, hpr_Hi_7_1_24⟩
  | 25 => exact ⟨ivs_Hi_7_1_25, hpr_Hi_7_1_25⟩
  | 26 => exact ⟨ivs_Hi_7_1_26, hpr_Hi_7_1_26⟩
  | 27 => exact ⟨ivs_Hi_7_1_27, hpr_Hi_7_1_27⟩
  | 28 => exact ⟨ivs_Hi_7_1_28, hpr_Hi_7_1_28⟩
  | 29 => exact ⟨ivs_Hi_7_1_29, hpr_Hi_7_1_29⟩
  | 30 => exact ⟨ivs_Hi_7_1_30, hpr_Hi_7_1_30⟩
  | 31 => exact ⟨ivs_Hi_7_1_31, hpr_Hi_7_1_31⟩
  | 32 => exact ⟨ivs_Hi_7_1_32, hpr_Hi_7_1_32⟩
  | 33 => exact ⟨ivs_Hi_7_1_33, hpr_Hi_7_1_33⟩
  | 34 => exact ⟨ivs_Hi_7_1_34, hpr_Hi_7_1_34⟩
  | _ + 35 => omega

private def pTbl_Up_6_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB166, yT166)
  | 1 => (yB174, yT174)
  | 3 => (yB197, yT197)
  | 4 => (yB237, yT237)
  | 6 => (yB125, yT125)
  | 8 => (yB266, yT266)
  | 12 => (yB187, yT187)
  | 13 => (yB139, yT139)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_6_2_4_0 : statsWU 226 69 31 = (240240, 31159024, 10697248, 4808540672) := by decide +kernel
private theorem hst_Up_6_2_4_3 : statsWU 212 63 31 = (191664, 23242208, 7832176, 3361426288) := by decide +kernel
private theorem hst_Up_6_2_4_4 : statsWU 206 57 27 = (154938, 18103442, 5729080, 2537866212) := by decide +kernel
private theorem hst_Up_6_2_4_8 : statsWU 191 52 23 = (119520, 12923700, 4011760, 1679211900) := by decide +kernel
private def ivs_Up_6_2_4 : List AQInterval := [⟨4,173,5,513478,659632,0,0,0⟩,⟨8,158,4,659633,822629,8579591730,8415237700,0⟩,⟨8,161,4,822630,967902,3032595223,2871096020,0⟩,⟨4,175,4,967903,1131290,9486987695,9281091585,0⟩,⟨4,179,4,1131291,1316336,2976987695,2772814565,0⟩,⟨4,183,4,1316337,1468356,0,0,0⟩,⟨3,191,4,1468357,1665878,2703881404,2457583001,0⟩,⟨0,205,4,1665879,1864930,16416740309,16110797817,0⟩,⟨0,168,0,1864931,4770000,0,0,0⟩]
private def mask_Up_6_2_4 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_6_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (240240, 31159024, 10697248, 4808540672)
  | 3 => (191664, 23242208, 7832176, 3361426288)
  | 4 => (154938, 18103442, 5729080, 2537866212)
  | 8 => (119520, 12923700, 4011760, 1679211900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_4 : checkProfileFor 3301 true 4 6 2 ivs_Up_6_2_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_4) (mask := mask_Up_6_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Up_6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_4_4.symm | inr hi => subst hi; exact hst_Up_6_2_4_8.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_5_0 : statsWU 225 69 31 = (238992, 30876976, 10640304, 4744797824) := by decide +kernel
private theorem hst_Up_6_2_5_3 : statsWU 211 63 31 = (190608, 23018336, 7788000, 3313965424) := by decide +kernel
private theorem hst_Up_6_2_5_4 : statsWU 205 57 27 = (154070, 17924634, 5696278, 2501031764) := by decide +kernel
private theorem hst_Up_6_2_5_8 : statsWU 190 52 23 = (118800, 12786180, 3987060, 1652945580) := by decide +kernel
private def ivs_Up_6_2_5 : List AQInterval := [⟨3,182,5,644549,850118,5567181076,5240594584,0⟩,⟨8,162,4,850119,996053,3179591730,3016666900,0⟩,⟨4,176,4,996054,1162856,9755483538,9547866036,0⟩,⟨4,179,4,1162857,1309043,2976987695,2772814565,0⟩,⟨4,183,4,1309044,1461011,0,0,0⟩,⟨3,190,4,1461012,1617615,2210386355,1966184112,0⟩,⟨3,194,4,1617616,1777303,0,0,0⟩,⟨0,207,4,1777304,1928761,17961728894,17650845737,0⟩,⟨0,211,4,1928762,2123805,8628728894,8320315871,0⟩,⟨0,169,0,2123806,4770000,0,0,0⟩]
private def mask_Up_6_2_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_6_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (238992, 30876976, 10640304, 4744797824)
  | 3 => (190608, 23018336, 7788000, 3313965424)
  | 4 => (154070, 17924634, 5696278, 2501031764)
  | 8 => (118800, 12786180, 3987060, 1652945580)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_5 : checkProfileFor 3301 true 5 6 2 ivs_Up_6_2_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_5) (mask := mask_Up_6_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Up_6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_5_4.symm | inr hi => subst hi; exact hst_Up_6_2_5_8.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_6_0 : statsWU 224 69 31 = (237744, 30596176, 10583360, 4681617824) := by decide +kernel
private theorem hst_Up_6_2_6_3 : statsWU 210 63 31 = (189552, 22795520, 7743824, 3266951248) := by decide +kernel
private theorem hst_Up_6_2_6_4 : statsWU 204 57 27 = (153202, 17746694, 5663476, 2464554064) := by decide +kernel
private theorem hst_Up_6_2_6_8 : statsWU 189 52 23 = (118080, 12649380, 3962360, 1626953580) := by decide +kernel
private def ivs_Up_6_2_6 : List AQInterval := [⟨8,163,4,775620,1020438,3313088248,3148745731,0⟩,⟨4,176,4,1020439,1155061,9746483538,9538868418,0⟩,⟨4,179,4,1155062,1301867,2975487695,2771314962,0⟩,⟨4,183,4,1301868,1453251,0,0,0⟩,⟨3,190,4,1453252,1608133,2205886355,1961685303,0⟩,⟨3,194,4,1608134,1754997,4233866648,3981305173,0⟩,⟨0,207,4,1754998,1919824,17922728894,17611856059,0⟩,⟨0,211,4,1919825,2116003,8601728894,8293323017,0⟩,⟨0,215,4,2116004,2296262,0,0,0⟩,⟨0,168,0,2296263,4770000,0,0,0⟩]
private def mask_Up_6_2_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_6_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (237744, 30596176, 10583360, 4681617824)
  | 3 => (189552, 22795520, 7743824, 3266951248)
  | 4 => (153202, 17746694, 5663476, 2464554064)
  | 8 => (118080, 12649380, 3962360, 1626953580)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_6 : checkProfileFor 3301 true 6 6 2 ivs_Up_6_2_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_6) (mask := mask_Up_6_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Up_6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_6_4.symm | inr hi => subst hi; exact hst_Up_6_2_6_8.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_7_0 : statsWU 223 69 31 = (236496, 30316624, 10526416, 4618998176) := by decide +kernel
private theorem hst_Up_6_2_7_3 : statsWU 209 63 31 = (188496, 22573760, 7699648, 3220381648) := by decide +kernel
private theorem hst_Up_6_2_7_4 : statsWU 203 57 27 = (152334, 17569622, 5630674, 2428431376) := by decide +kernel
private theorem hst_Up_6_2_7_8 : statsWU 188 52 23 = (117360, 12513300, 3937660, 1601234460) := by decide +kernel
private def ivs_Up_6_2_7 : List AQInterval := [⟨8,166,4,906691,1123033,0,0,0⟩,⟨4,179,4,1123034,1294811,2970987695,2766816153,0⟩,⟨4,182,4,1294812,1411698,0,0,0⟩,⟨3,189,4,1411699,1523646,11531371549,11278824366,0⟩,⟨3,192,4,1523647,1678026,3162876468,2914496991,0⟩,⟨3,195,4,1678027,1796041,0,0,0⟩,⟨0,208,4,1796042,1989998,6290246044,5989260494,0⟩,⟨0,212,4,1989999,2170902,0,0,0⟩,⟨0,216,4,2170903,2325268,0,0,0⟩,⟨0,207,3,2325269,2701463,50294419535,50050663520,0⟩,⟨0,169,0,2701464,4770000,0,0,0⟩]
private def mask_Up_6_2_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_6_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (236496, 30316624, 10526416, 4618998176)
  | 3 => (188496, 22573760, 7699648, 3220381648)
  | 4 => (152334, 17569622, 5630674, 2428431376)
  | 8 => (117360, 12513300, 3937660, 1601234460)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_7 : checkProfileFor 3301 true 7 6 2 ivs_Up_6_2_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_7) (mask := mask_Up_6_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Up_6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_7_4.symm | inr hi => subst hi; exact hst_Up_6_2_7_8.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_8_0 : statsWU 222 69 31 = (235248, 30038320, 10469472, 4556936384) := by decide +kernel
private theorem hst_Up_6_2_8_3 : statsWU 208 63 31 = (187440, 22353056, 7655472, 3174254512) := by decide +kernel
private theorem hst_Up_6_2_8_4 : statsWU 202 57 27 = (151466, 17393418, 5597872, 2392661964) := by decide +kernel
private def ivs_Up_6_2_8 : List AQInterval := [⟨4,180,4,1037762,1267672,10733467036,10519039396,0⟩,⟨4,182,4,1267673,1404179,0,0,0⟩,⟨3,189,4,1404180,1512599,11459371549,11206843422,0⟩,⟨3,192,4,1512600,1668832,3123876468,2875507313,0⟩,⟨3,195,4,1668833,1786358,0,0,0⟩,⟨0,208,4,1786359,1936594,18549723217,18236430667,0⟩,⟨0,211,4,1936595,2098880,8508728894,8200347631,0⟩,⟨0,215,4,2098881,2280438,0,0,0⟩,⟨0,219,4,2280439,2410736,0,0,0⟩,⟨0,208,3,2410737,2764930,40676428082,40438610790,0⟩,⟨0,169,0,2764931,4770000,0,0,0⟩]
private def mask_Up_6_2_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_6_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (235248, 30038320, 10469472, 4556936384)
  | 3 => (187440, 22353056, 7655472, 3174254512)
  | 4 => (151466, 17393418, 5597872, 2392661964)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_8 : checkProfileFor 3301 true 8 6 2 ivs_Up_6_2_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_8) (mask := mask_Up_6_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_237.symm)
    (by intro i hi; unfold mask_Up_6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_8_3.symm | inr hi => subst hi; exact hst_Up_6_2_8_4.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_9_0 : statsWU 221 69 31 = (234000, 29761264, 10412528, 4495429952) := by decide +kernel
private theorem hst_Up_6_2_9_3 : statsWU 207 63 31 = (186384, 22133408, 7611296, 3128567728) := by decide +kernel
private theorem hst_Up_6_2_9_4 : statsWU 201 57 27 = (150598, 17218082, 5565070, 2357244092) := by decide +kernel
private def ivs_Up_6_2_9 : List AQInterval := [⟨4,183,4,1168833,1408634,3960971140,3749965243,0⟩,⟨4,185,4,1408635,1488946,0,0,0⟩,⟨3,191,4,1488947,1620826,2607881404,2361608409,0⟩,⟨3,194,4,1620827,1740740,0,0,0⟩,⟨0,207,4,1740741,1889537,17705228894,17394413624,0⟩,⟨0,210,4,1889538,2053178,7695734592,7389830609,0⟩,⟨0,214,4,2053179,2233341,0,0,0⟩,⟨0,218,4,2233342,2372538,0,0,0⟩,⟨3,197,3,2372539,2635585,16489037905,16301221969,0⟩,⟨0,212,3,2635586,2995925,34245923801,34008108891,0⟩,⟨0,169,0,2995926,4770000,0,0,0⟩]
private def mask_Up_6_2_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_6_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (234000, 29761264, 10412528, 4495429952)
  | 3 => (186384, 22133408, 7611296, 3128567728)
  | 4 => (150598, 17218082, 5565070, 2357244092)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_9 : checkProfileFor 3301 true 9 6 2 ivs_Up_6_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_9) (mask := mask_Up_6_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_237.symm)
    (by intro i hi; unfold mask_Up_6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_9_3.symm | inr hi => subst hi; exact hst_Up_6_2_9_4.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_10_0 : statsWU 220 69 31 = (232752, 29485456, 10355584, 4434476384) := by decide +kernel
private theorem hst_Up_6_2_10_1 : statsWU 190 67 31 = (186480, 20721184, 8042288, 2706462384) := by decide +kernel
private theorem hst_Up_6_2_10_3 : statsWU 206 63 31 = (185328, 21914816, 7567120, 3083319184) := by decide +kernel
private theorem hst_Up_6_2_10_4 : statsWU 200 57 27 = (149730, 17043614, 5532268, 2322176024) := by decide +kernel
private def ivs_Up_6_2_10 : List AQInterval := [⟨4,186,4,1299904,1502727,0,0,0⟩,⟨3,191,4,1502728,1609400,2553881404,2307622701,0⟩,⟨3,194,4,1609401,1717394,3902366648,3649892910,0⟩,⟨0,206,4,1717395,1835998,16892234592,16583896602,0⟩,⟨0,209,4,1835999,2003281,6911240309,6607813606,0⟩,⟨0,213,4,2003282,2185149,0,0,0⟩,⟨0,217,4,2185150,2333243,0,0,0⟩,⟨0,220,4,2333244,2418481,0,0,0⟩,⟨3,198,3,2418482,2677665,17257034197,17067542921,0⟩,⟨1,191,3,2677666,2958446,13106535478,12918651258,0⟩,⟨0,168,0,2958447,4770000,0,0,0⟩]
private def mask_Up_6_2_10 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_6_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (232752, 29485456, 10355584, 4434476384)
  | 1 => (186480, 20721184, 8042288, 2706462384)
  | 3 => (185328, 21914816, 7567120, 3083319184)
  | 4 => (149730, 17043614, 5532268, 2322176024)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_10 : checkProfileFor 3301 true 10 6 2 ivs_Up_6_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_10) (mask := mask_Up_6_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_237.symm)
    (by intro i hi; unfold mask_Up_6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_10_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_10_3.symm | inr hi => subst hi; exact hst_Up_6_2_10_4.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_11_0 : statsWU 219 69 31 = (231504, 29210896, 10298640, 4374073184) := by decide +kernel
private theorem hst_Up_6_2_11_1 : statsWU 189 67 31 = (185296, 20496224, 7989728, 2663719984) := by decide +kernel
private theorem hst_Up_6_2_11_3 : statsWU 205 63 31 = (184272, 21697280, 7522944, 3038506768) := by decide +kernel
private theorem hst_Up_6_2_11_4 : statsWU 199 57 27 = (148862, 16870014, 5499466, 2287456024) := by decide +kernel
private def ivs_Up_6_2_11 : List AQInterval := [⟨3,193,4,1430975,1585841,12713352066,12452757296,0⟩,⟨3,193,4,1585842,1674025,3333871549,3083493971,0⟩,⟨3,195,4,1674026,1753935,0,0,0⟩,⟨0,207,4,1753936,1864927,17451728894,17140980717,0⟩,⟨0,209,4,1864928,1992670,6839240309,6535832662,0⟩,⟨0,212,4,1992671,2133905,0,0,0⟩,⟨0,216,4,2133906,2290001,0,0,0⟩,⟨0,219,4,2290002,2381609,0,0,0⟩,⟨4,193,3,2381610,2604811,4084117331,3931116707,0⟩,⟨1,189,3,2604812,2853966,10904543401,10720387408,0⟩,⟨1,194,3,2853967,3148637,6002535478,5816531450,0⟩,⟨0,168,0,3148638,4770000,0,0,0⟩]
private def mask_Up_6_2_11 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_6_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (231504, 29210896, 10298640, 4374073184)
  | 1 => (185296, 20496224, 7989728, 2663719984)
  | 3 => (184272, 21697280, 7522944, 3038506768)
  | 4 => (148862, 16870014, 5499466, 2287456024)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_11 : checkProfileFor 3301 true 11 6 2 ivs_Up_6_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_11) (mask := mask_Up_6_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_237.symm)
    (by intro i hi; unfold mask_Up_6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_11_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_11_3.symm | inr hi => subst hi; exact hst_Up_6_2_11_4.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_12_0 : statsWU 218 69 31 = (230256, 28937584, 10241696, 4314217856) := by decide +kernel
private theorem hst_Up_6_2_12_1 : statsWU 188 67 31 = (184112, 20272448, 7937168, 2621426320) := by decide +kernel
private theorem hst_Up_6_2_12_3 : statsWU 204 63 31 = (183216, 21480800, 7478768, 2994128368) := by decide +kernel
private theorem hst_Up_6_2_12_4 : statsWU 198 57 27 = (147994, 16697282, 5466664, 2253082356) := by decide +kernel
private def ivs_Up_6_2_12 : List AQInterval := [⟨3,196,4,1562046,1745529,4395856905,4139384583,0⟩,⟨0,207,4,1745530,1850240,17285228894,16974524784,0⟩,⟨0,209,4,1850241,1981775,6747740309,6444356879,0⟩,⟨0,212,4,1981776,2123614,0,0,0⟩,⟨0,216,4,2123615,2279301,0,0,0⟩,⟨0,219,4,2279302,2371035,0,0,0⟩,⟨4,193,3,2371036,2594275,4084117331,3931116707,0⟩,⟨1,189,3,2594276,2843829,10783043401,10598919565,0⟩,⟨1,194,3,2843830,3140218,5858535478,5672569562,0⟩,⟨0,220,3,3140219,3481597,10724428082,10494538086,0⟩,⟨0,169,0,3481598,4770000,0,0,0⟩]
private def mask_Up_6_2_12 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_6_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (230256, 28937584, 10241696, 4314217856)
  | 1 => (184112, 20272448, 7937168, 2621426320)
  | 3 => (183216, 21480800, 7478768, 2994128368)
  | 4 => (147994, 16697282, 5466664, 2253082356)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_12 : checkProfileFor 3301 true 12 6 2 ivs_Up_6_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_12) (mask := mask_Up_6_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_237.symm)
    (by intro i hi; unfold mask_Up_6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_12_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_12_3.symm | inr hi => subst hi; exact hst_Up_6_2_12_4.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_13_0 : statsWU 217 69 31 = (229008, 28665520, 10184752, 4254907904) := by decide +kernel
private theorem hst_Up_6_2_13_1 : statsWU 187 67 31 = (182928, 20049856, 7884608, 2579579024) := by decide +kernel
private theorem hst_Up_6_2_13_3 : statsWU 203 63 31 = (182160, 21265376, 7434592, 2950181872) := by decide +kernel
private theorem hst_Up_6_2_13_4 : statsWU 197 57 27 = (147126, 16525418, 5433862, 2219053284) := by decide +kernel
private def ivs_Up_6_2_13 : List AQInterval := [⟨3,200,4,1693117,1804296,0,0,0⟩,⟨0,208,4,1804297,1921461,5990246044,5689339894,0⟩,⟨0,211,4,1921462,2050078,7925228894,7617002064,0⟩,⟨0,214,4,2050079,2194112,0,0,0⟩,⟨0,217,4,2194113,2302750,0,0,0⟩,⟨4,192,3,2302751,2481238,10339111095,10181979289,0⟩,⟨3,199,3,2481239,2692575,17962030501,17770885323,0⟩,⟨1,191,3,2692576,2989244,2684547393,2504151784,0⟩,⟨1,196,3,2989245,3263804,0,0,0⟩,⟨0,222,3,3263805,3616744,2195432377,1969504838,0⟩,⟨0,168,0,3616745,4770000,0,0,0⟩]
private def mask_Up_6_2_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_6_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (229008, 28665520, 10184752, 4254907904)
  | 1 => (182928, 20049856, 7884608, 2579579024)
  | 3 => (182160, 21265376, 7434592, 2950181872)
  | 4 => (147126, 16525418, 5433862, 2219053284)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_13 : checkProfileFor 3301 true 13 6 2 ivs_Up_6_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_13) (mask := mask_Up_6_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_237.symm)
    (by intro i hi; unfold mask_Up_6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_13_3.symm | inr hi => subst hi; exact hst_Up_6_2_13_4.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_14_0 : statsWU 216 69 31 = (227760, 28394704, 10127808, 4196140832) := by decide +kernel
private theorem hst_Up_6_2_14_1 : statsWU 186 67 31 = (181744, 19828448, 7832048, 2538175728) := by decide +kernel
private theorem hst_Up_6_2_14_4 : statsWU 196 57 27 = (146258, 16354422, 5401060, 2185367072) := by decide +kernel
private def ivs_Up_6_2_14 : List AQInterval := [⟨0,212,4,1824188,2072939,8343723217,8033131855,0⟩,⟨0,214,4,2072940,2182197,0,0,0⟩,⟨0,217,4,2182198,2289987,0,0,0⟩,⟨4,191,3,2289988,2424266,9802114209,9646360787,0⟩,⟨4,194,3,2424267,2620320,4603114209,4448736789,0⟩,⟨1,190,3,2620321,2873644,11419039429,11233170381,0⟩,⟨1,194,3,2873645,3151676,0,0,0⟩,⟨0,220,3,3151677,3464734,10698928082,10469044835,0⟩,⟨0,225,3,3464735,3763166,0,0,0⟩,⟨0,168,0,3763167,4770000,0,0,0⟩]
private def mask_Up_6_2_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4)))
private def pSt_Up_6_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (227760, 28394704, 10127808, 4196140832)
  | 1 => (181744, 19828448, 7832048, 2538175728)
  | 4 => (146258, 16354422, 5401060, 2185367072)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_14 : checkProfileFor 3301 true 14 6 2 ivs_Up_6_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_14) (mask := mask_Up_6_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => subst hi; exact hyWU_237.symm)
    (by intro i hi; unfold mask_Up_6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_14_1.symm | inr hi => subst hi; exact hst_Up_6_2_14_4.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_15_0 : statsWU 215 69 31 = (226512, 28125136, 10070864, 4137914144) := by decide +kernel
private theorem hst_Up_6_2_15_1 : statsWU 185 67 31 = (180560, 19608224, 7779488, 2497214064) := by decide +kernel
private theorem hst_Up_6_2_15_3 : statsWU 201 63 31 = (180048, 20837696, 7346240, 2863576144) := by decide +kernel
private theorem hst_Up_6_2_15_4 : statsWU 195 57 27 = (145390, 16184294, 5368258, 2152021984) := by decide +kernel
private def ivs_Up_6_2_15 : List AQInterval := [⟨0,215,4,1955259,2139671,9791206323,9473524938,0⟩,⟨0,216,4,2139672,2241928,0,0,0⟩,⟨0,218,4,2241929,2306364,0,0,0⟩,⟨4,192,3,2306365,2457240,10297111095,10139990405,0⟩,⟨3,198,3,2457241,2618126,17120534197,16931079048,0⟩,⟨1,190,3,2618127,2862225,11194039429,11008229931,0⟩,⟨1,194,3,2862226,3114141,5267535478,5081725980,0⟩,⟨0,219,3,3114142,3407855,9653432377,9425530954,0⟩,⟨0,224,3,3407856,3706602,0,0,0⟩,⟨1,187,2,3706603,4395648,34067694272,33937303592,0⟩,⟨0,170,0,4395649,4770000,0,0,0⟩]
private def mask_Up_6_2_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_6_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226512, 28125136, 10070864, 4137914144)
  | 1 => (180560, 19608224, 7779488, 2497214064)
  | 3 => (180048, 20837696, 7346240, 2863576144)
  | 4 => (145390, 16184294, 5368258, 2152021984)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_15 : checkProfileFor 3301 true 15 6 2 ivs_Up_6_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_15) (mask := mask_Up_6_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_237.symm)
    (by intro i hi; unfold mask_Up_6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_15_3.symm | inr hi => subst hi; exact hst_Up_6_2_15_4.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_16_0 : statsWU 214 69 31 = (225264, 27856816, 10013920, 4080225344) := by decide +kernel
private theorem hst_Up_6_2_16_1 : statsWU 184 67 31 = (179376, 19389184, 7726928, 2456691664) := by decide +kernel
private theorem hst_Up_6_2_16_3 : statsWU 200 63 31 = (178992, 20625440, 7302064, 2820912688) := by decide +kernel
private theorem hst_Up_6_2_16_4 : statsWU 194 57 27 = (144522, 16015034, 5335456, 2119016284) := by decide +kernel
private def ivs_Up_6_2_16 : List AQInterval := [⟨0,218,4,2086330,2286257,0,0,0⟩,⟨4,191,3,2286258,2396355,9760114209,9604371903,0⟩,⟨4,193,3,2396356,2549269,4069117331,3916120677,0⟩,⟨3,200,3,2549270,2768317,10060037905,9873923511,0⟩,⟨1,192,3,2768318,3010336,3169043401,2986934737,0⟩,⟨1,197,3,3010337,3282680,0,0,0⟩,⟨0,222,3,3282681,3592365,2165432377,1939512778,0⟩,⟨0,228,3,3592366,3884702,0,0,0⟩,⟨1,189,2,3884703,4576805,28739694272,28610713736,0⟩,⟨0,170,0,4576806,4770000,0,0,0⟩]
private def mask_Up_6_2_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_6_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (225264, 27856816, 10013920, 4080225344)
  | 1 => (179376, 19389184, 7726928, 2456691664)
  | 3 => (178992, 20625440, 7302064, 2820912688)
  | 4 => (144522, 16015034, 5335456, 2119016284)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_16 : checkProfileFor 3301 true 16 6 2 ivs_Up_6_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_16) (mask := mask_Up_6_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_237.symm)
    (by intro i hi; unfold mask_Up_6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_16_3.symm | inr hi => subst hi; exact hst_Up_6_2_16_4.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_17_0 : statsWU 213 69 31 = (224016, 27589744, 9956976, 4023071936) := by decide +kernel
private theorem hst_Up_6_2_17_1 : statsWU 183 67 31 = (178192, 19171328, 7674368, 2416606160) := by decide +kernel
private theorem hst_Up_6_2_17_3 : statsWU 199 63 31 = (177936, 20414240, 7257888, 2778672688) := by decide +kernel
private theorem hst_Up_6_2_17_4 : statsWU 193 57 27 = (143654, 15846642, 5302654, 2086348236) := by decide +kernel
private def ivs_Up_6_2_17 : List AQInterval := [⟨0,221,4,2217401,2290317,0,0,0⟩,⟨4,191,3,2290318,2381646,9724114209,9568381431,0⟩,⟨4,193,3,2381647,2537226,4052617331,3899625044,0⟩,⟨3,200,3,2537227,2756531,10010537905,9824436612,0⟩,⟨1,192,3,2756532,3000019,2944043401,2761994287,0⟩,⟨1,196,3,3000020,3222026,0,0,0⟩,⟨0,221,3,3222027,3483836,11589923801,11358105179,0⟩,⟨0,226,3,3483837,3785589,0,0,0⟩,⟨1,187,2,3785590,4401031,26122199595,25996025055,0⟩,⟨0,168,0,4401032,4770000,0,0,0⟩]
private def mask_Up_6_2_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_6_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (224016, 27589744, 9956976, 4023071936)
  | 1 => (178192, 19171328, 7674368, 2416606160)
  | 3 => (177936, 20414240, 7257888, 2778672688)
  | 4 => (143654, 15846642, 5302654, 2086348236)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_17 : checkProfileFor 3301 true 17 6 2 ivs_Up_6_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_17) (mask := mask_Up_6_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_237.symm)
    (by intro i hi; unfold mask_Up_6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_17_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_17_3.symm | inr hi => subst hi; exact hst_Up_6_2_17_4.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_18_1 : statsWU 182 67 31 = (177008, 18954656, 7621808, 2376955184) := by decide +kernel
private theorem hst_Up_6_2_18_6 : statsWU 237 76 36 = (303400, 41524841, 14917882, 6733014875) := by decide +kernel
private theorem hst_Up_6_2_18_13 : statsWU 212 74 32 = (249744, 30919537, 11836066, 4503073993) := by decide +kernel
private def ivs_Up_6_2_18 : List AQInterval := [⟨6,240,4,2348472,2589509,3934979270,3528707732,0⟩,⟨6,244,4,2589510,2745389,0,0,0⟩,⟨6,247,4,2745390,2842493,0,0,0⟩,⟨1,193,3,2842494,3038657,3544039429,3360254631,0⟩,⟨13,218,3,3038658,3298648,29193864715,28933929759,0⟩,⟨13,223,3,3298649,3669233,11360369460,11107038202,0⟩,⟨13,229,3,3669234,4020173,0,0,0⟩,⟨6,253,3,4020174,4419593,0,0,0⟩,⟨6,186,0,4419594,4770000,0,0,0⟩]
private def mask_Up_6_2_18 (i : Nat) : Bool := (i == 1) || ((i == 6) || ((i == 13)))
private def pSt_Up_6_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (177008, 18954656, 7621808, 2376955184)
  | 6 => (303400, 41524841, 14917882, 6733014875)
  | 13 => (249744, 30919537, 11836066, 4503073993)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_18 : checkProfileFor 3301 true 18 6 2 ivs_Up_6_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_18) (mask := mask_Up_6_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_125.symm | inr hi => subst hi; exact hyWU_139.symm)
    (by intro i hi; unfold mask_Up_6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_18_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_18_6.symm | inr hi => subst hi; exact hst_Up_6_2_18_13.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_19_1 : statsWU 181 67 31 = (175824, 18739168, 7569248, 2337736368) := by decide +kernel
private theorem hst_Up_6_2_19_6 : statsWU 236 76 36 = (301883, 41165312, 14841366, 6647806502) := by decide +kernel
private theorem hst_Up_6_2_19_13 : statsWU 211 74 32 = (248325, 30618709, 11766843, 4439298457) := by decide +kernel
private def ivs_Up_6_2_19 : List AQInterval := [⟨6,244,4,2479543,2710052,6898951920,6481037960,0⟩,⟨6,247,4,2710053,2830097,0,0,0⟩,⟨1,193,3,2830098,3026431,3220039429,3036340383,0⟩,⟨13,218,3,3026432,3288497,28937364715,28677497646,0⟩,⟨13,222,3,3288498,3611717,9992374224,9741296338,0⟩,⟨13,228,3,3611718,3963987,0,0,0⟩,⟨6,252,3,3963988,4363039,0,0,0⟩,⟨13,216,2,4363040,4770000,48614581224,48435460382,0⟩]
private def mask_Up_6_2_19 (i : Nat) : Bool := (i == 1) || ((i == 6) || ((i == 13)))
private def pSt_Up_6_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (175824, 18739168, 7569248, 2337736368)
  | 6 => (301883, 41165312, 14841366, 6647806502)
  | 13 => (248325, 30618709, 11766843, 4439298457)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_19 : checkProfileFor 3301 true 19 6 2 ivs_Up_6_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_19) (mask := mask_Up_6_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_125.symm | inr hi => subst hi; exact hyWU_139.symm)
    (by intro i hi; unfold mask_Up_6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_19_6.symm | inr hi => subst hi; exact hst_Up_6_2_19_13.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_20_0 : statsWU 210 69 31 = (220272, 26796016, 9786144, 3854799104) := by decide +kernel
private theorem hst_Up_6_2_20_1 : statsWU 180 67 31 = (174640, 18524864, 7516688, 2298947344) := by decide +kernel
private theorem hst_Up_6_2_20_3 : statsWU 196 63 31 = (174768, 19786976, 7125360, 2654472304) := by decide +kernel
private def ivs_Up_6_2_20 : List AQInterval := [⟨3,202,3,2610614,2820540,11065030501,10875710729,0⟩,⟨1,193,3,2820541,3013817,2858539429,2674936060,0⟩,⟨0,218,3,3013818,3253431,18630923801,18397241661,0⟩,⟨0,222,3,3253432,3558277,1989932377,1764059227,0⟩,⟨0,227,3,3558278,3805595,0,0,0⟩,⟨1,187,2,3805596,4348969,25918199595,25792079047,0⟩,⟨1,194,2,4348970,4770000,11410196927,11286856967,0⟩]
private def mask_Up_6_2_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Up_6_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220272, 26796016, 9786144, 3854799104)
  | 1 => (174640, 18524864, 7516688, 2298947344)
  | 3 => (174768, 19786976, 7125360, 2654472304)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_20 : checkProfileFor 3301 true 20 6 2 ivs_Up_6_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_20) (mask := mask_Up_6_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => subst hi; exact hyWU_197.symm)
    (by intro i hi; unfold mask_Up_6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_20_1.symm | inr hi => subst hi; exact hst_Up_6_2_20_3.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_21_0 : statsWU 209 69 31 = (219024, 26533936, 9729200, 3799762304) := by decide +kernel
private theorem hst_Up_6_2_21_1 : statsWU 179 67 31 = (173456, 18311744, 7464128, 2260585744) := by decide +kernel
private theorem hst_Up_6_2_21_3 : statsWU 195 63 31 = (173712, 19580000, 7081184, 2613905008) := by decide +kernel
private theorem hst_Up_6_2_21_12 : statsWU 189 65 29 = (174825, 19257020, 7299115, 2498998130) := by decide +kernel
private def ivs_Up_6_2_21 : List AQInterval := [⟨3,204,3,2741685,2964632,4081034197,3895030169,0⟩,⟨12,203,3,2964633,3187724,0,0,0⟩,⟨0,221,3,3187725,3448561,11142923801,10911223485,0⟩,⟨0,225,3,3448562,3703694,0,0,0⟩,⟨0,230,3,3703695,3925156,0,0,0⟩,⟨1,189,2,3925157,4475544,28237194272,28108346731,0⟩,⟨1,195,2,4475545,4770000,12605694272,12480983868,0⟩]
private def mask_Up_6_2_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 12))))
private def pSt_Up_6_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (219024, 26533936, 9729200, 3799762304)
  | 1 => (173456, 18311744, 7464128, 2260585744)
  | 3 => (173712, 19580000, 7081184, 2613905008)
  | 12 => (174825, 19257020, 7299115, 2498998130)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_21 : checkProfileFor 3301 true 21 6 2 ivs_Up_6_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_21) (mask := mask_Up_6_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Up_6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_21_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_21_3.symm | inr hi => subst hi; exact hst_Up_6_2_21_12.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_22_0 : statsWU 208 69 31 = (217776, 26273104, 9672256, 3745248416) := by decide +kernel
private theorem hst_Up_6_2_22_1 : statsWU 178 67 31 = (172272, 18099808, 7411568, 2222649200) := by decide +kernel
private def ivs_Up_6_2_22 : List AQInterval := [⟨1,196,3,2872756,3147390,0,0,0⟩,⟨0,220,3,3147391,3392612,10076428082,9846709590,0⟩,⟨0,224,3,3392613,3630649,3654923801,3425205309,0⟩,⟨0,229,3,3630650,3873775,0,0,0⟩,⟨1,188,2,3873776,4399803,26891696927,26764259530,0⟩,⟨1,194,2,4399804,4770000,11260196927,11136896667,0⟩]
private def mask_Up_6_2_22 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_6_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217776, 26273104, 9672256, 3745248416)
  | 1 => (172272, 18099808, 7411568, 2222649200)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_22 : checkProfileFor 3301 true 22 6 2 ivs_Up_6_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_22) (mask := mask_Up_6_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Up_6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_22_0.symm | inr hi => subst hi; exact hst_Up_6_2_22_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_23_0 : statsWU 207 69 31 = (216528, 26013520, 9615312, 3691254944) := by decide +kernel
private theorem hst_Up_6_2_23_1 : statsWU 177 67 31 = (171088, 17889056, 7359008, 2185135344) := by decide +kernel
private theorem hst_Up_6_2_23_12 : statsWU 187 65 29 = (172605, 18838550, 7203765, 2420115980) := by decide +kernel
private def ivs_Up_6_2_23 : List AQInterval := [⟨12,205,3,3003827,3253182,526026681,337979691,0⟩,⟨0,222,3,3253183,3530386,1686932377,1461139421,0⟩,⟨0,227,3,3530387,3777151,0,0,0⟩,⟨1,187,2,3777152,4317989,25565699595,25439672342,0⟩,⟨1,193,2,4317990,4770000,9934199595,9812309479,0⟩]
private def mask_Up_6_2_23 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Up_6_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216528, 26013520, 9615312, 3691254944)
  | 1 => (171088, 17889056, 7359008, 2185135344)
  | 12 => (172605, 18838550, 7203765, 2420115980)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_23 : checkProfileFor 3301 true 23 6 2 ivs_Up_6_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_23) (mask := mask_Up_6_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Up_6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_2_23_1.symm | inr hi => subst hi; exact hst_Up_6_2_23_12.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_24_0 : statsWU 206 69 31 = (215280, 25755184, 9558368, 3637779392) := by decide +kernel
private theorem hst_Up_6_2_24_1 : statsWU 176 67 31 = (169904, 17679488, 7306448, 2148041808) := by decide +kernel
private def ivs_Up_6_2_24 : List AQInterval := [⟨0,220,3,3134898,3371742,9710428082,9480806458,0⟩,⟨0,224,3,3371743,3613141,3288923801,3059302177,0⟩,⟨0,228,3,3613142,3809616,0,0,0⟩,⟨1,187,2,3809617,4306653,25408199595,25282214027,0⟩,⟨1,193,2,4306654,4770000,9835199595,9713335681,0⟩]
private def mask_Up_6_2_24 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_6_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215280, 25755184, 9558368, 3637779392)
  | 1 => (169904, 17679488, 7306448, 2148041808)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_24 : checkProfileFor 3301 true 24 6 2 ivs_Up_6_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_24) (mask := mask_Up_6_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Up_6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_24_0.symm | inr hi => subst hi; exact hst_Up_6_2_24_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_25_0 : statsWU 205 69 31 = (214032, 25498096, 9501424, 3584819264) := by decide +kernel
private theorem hst_Up_6_2_25_1 : statsWU 175 67 31 = (168720, 17471104, 7253888, 2111366224) := by decide +kernel
private def ivs_Up_6_2_25 : List AQInterval := [⟨0,222,3,3265969,3510293,1373432377,1147722394,0⟩,⟨0,226,3,3510294,3710450,0,0,0⟩,⟨0,230,3,3710451,3878915,0,0,0⟩,⟨1,188,2,3878916,4370404,26350196927,26222902847,0⟩,⟨1,194,2,4370405,4770000,10907696927,10784489962,0⟩]
private def mask_Up_6_2_25 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_6_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214032, 25498096, 9501424, 3584819264)
  | 1 => (168720, 17471104, 7253888, 2111366224)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_25 : checkProfileFor 3301 true 25 6 2 ivs_Up_6_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_25) (mask := mask_Up_6_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Up_6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_25_0.symm | inr hi => subst hi; exact hst_Up_6_2_25_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_26_0 : statsWU 204 69 31 = (212784, 25242256, 9444480, 3532372064) := by decide +kernel
private theorem hst_Up_6_2_26_1 : statsWU 174 67 31 = (167536, 17263904, 7201328, 2075106224) := by decide +kernel
private def ivs_Up_6_2_26 : List AQInterval := [⟨0,225,3,3397040,3634508,3606919535,3375520145,0⟩,⟨0,229,3,3634509,3826058,0,0,0⟩,⟨1,188,2,3826059,4359765,26120696927,25993463588,0⟩,⟨1,194,2,4359766,4770000,10750196927,10627031647,0⟩]
private def mask_Up_6_2_26 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_6_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212784, 25242256, 9444480, 3532372064)
  | 1 => (167536, 17263904, 7201328, 2075106224)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_26 : checkProfileFor 3301 true 26 6 2 ivs_Up_6_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_26) (mask := mask_Up_6_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Up_6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_26_0.symm | inr hi => subst hi; exact hst_Up_6_2_26_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_27_0 : statsWU 203 69 31 = (211536, 24987664, 9387536, 3480435296) := by decide +kernel
private theorem hst_Up_6_2_27_1 : statsWU 173 67 31 = (166352, 17057888, 7148768, 2039259440) := by decide +kernel
private def ivs_Up_6_2_27 : List AQInterval := [⟨0,228,3,3528111,3771862,0,0,0⟩,⟨1,187,2,3771863,4272665,24794699595,24668876400,0⟩,⟨1,193,2,4272666,4770000,16810194272,16684371077,0⟩]
private def mask_Up_6_2_27 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_6_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211536, 24987664, 9387536, 3480435296)
  | 1 => (166352, 17057888, 7148768, 2039259440)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_27 : checkProfileFor 3301 true 27 6 2 ivs_Up_6_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_27) (mask := mask_Up_6_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Up_6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_27_0.symm | inr hi => subst hi; exact hst_Up_6_2_27_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_28_0 : statsWU 202 69 31 = (210288, 24734320, 9330592, 3429006464) := by decide +kernel
private theorem hst_Up_6_2_28_1 : statsWU 172 67 31 = (165168, 16853056, 7096208, 2003823504) := by decide +kernel
private def ivs_Up_6_2_28 : List AQInterval := [⟨0,231,3,3659182,3862606,0,0,0⟩,⟨1,188,2,3862607,4338334,25579196927,25452106905,0⟩,⟨1,193,2,4338335,4770000,9244199595,9122492099,0⟩]
private def mask_Up_6_2_28 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_6_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210288, 24734320, 9330592, 3429006464)
  | 1 => (165168, 16853056, 7096208, 2003823504)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_28 : checkProfileFor 3301 true 28 6 2 ivs_Up_6_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_28) (mask := mask_Up_6_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Up_6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_2_28_0.symm | inr hi => subst hi; exact hst_Up_6_2_28_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_29_1 : statsWU 171 67 31 = (163984, 16649408, 7043648, 1968796048) := by decide +kernel
private def ivs_Up_6_2_29 : List AQInterval := [⟨1,187,2,3790253,4246827,24253199595,24127519717,0⟩,⟨1,192,2,4246828,4770000,15208196927,15083851763,0⟩]
private def mask_Up_6_2_29 (i : Nat) : Bool := (i == 1)
private def pSt_Up_6_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163984, 16649408, 7043648, 1968796048)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_29 : checkProfileFor 3301 true 29 6 2 ivs_Up_6_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_29) (mask := mask_Up_6_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Up_6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_6_2_29_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_30_1 : statsWU 170 67 31 = (162800, 16446944, 6991088, 1934174704) := by decide +kernel
private def ivs_Up_6_2_30 : List AQInterval := [⟨1,189,2,3921324,4389044,25883694272,25755469624,0⟩,⟨1,194,2,4389045,4770000,9880196927,9757261907,0⟩]
private def mask_Up_6_2_30 (i : Nat) : Bool := (i == 1)
private def pSt_Up_6_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162800, 16446944, 6991088, 1934174704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_30 : checkProfileFor 3301 true 30 6 2 ivs_Up_6_2_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_30) (mask := mask_Up_6_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Up_6_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_6_2_30_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_31_1 : statsWU 169 67 31 = (161616, 16245664, 6938528, 1899957104) := by decide +kernel
private def ivs_Up_6_2_31 : List AQInterval := [⟨1,190,2,4052395,4539259,19589696927,19464192126,0⟩,⟨1,196,2,4539260,4770000,4552196927,4430672051,0⟩]
private def mask_Up_6_2_31 (i : Nat) : Bool := (i == 1)
private def pSt_Up_6_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161616, 16245664, 6938528, 1899957104)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_31 : checkProfileFor 3301 true 31 6 2 ivs_Up_6_2_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_31) (mask := mask_Up_6_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Up_6_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_6_2_31_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_32_1 : statsWU 168 67 31 = (160432, 16045568, 6885968, 1866140880) := by decide +kernel
private def ivs_Up_6_2_32 : List AQInterval := [⟨1,192,2,4183466,4749810,14261696927,14137602270,0⟩,⟨1,198,2,4749811,4770000,0,0,0⟩]
private def mask_Up_6_2_32 (i : Nat) : Bool := (i == 1)
private def pSt_Up_6_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (160432, 16045568, 6885968, 1866140880)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_32 : checkProfileFor 3301 true 32 6 2 ivs_Up_6_2_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_32) (mask := mask_Up_6_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Up_6_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_6_2_32_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_33_1 : statsWU 167 67 31 = (159248, 15846656, 6833408, 1832723664) := by decide +kernel
private def ivs_Up_6_2_33 : List AQInterval := [⟨1,193,2,4314537,4770000,7954199595,7832833519,0⟩]
private def mask_Up_6_2_33 (i : Nat) : Bool := (i == 1)
private def pSt_Up_6_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (159248, 15846656, 6833408, 1832723664)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_33 : checkProfileFor 3301 true 33 6 2 ivs_Up_6_2_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_33) (mask := mask_Up_6_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Up_6_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_6_2_33_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_2_34_1 : statsWU 166 67 31 = (158064, 15648928, 6780848, 1799703088) := by decide +kernel
private def ivs_Up_6_2_34 : List AQInterval := [⟨1,195,2,4445608,4770000,9485694272,9361809628,0⟩]
private def mask_Up_6_2_34 (i : Nat) : Bool := (i == 1)
private def pSt_Up_6_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (158064, 15648928, 6780848, 1799703088)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_2_34 : checkProfileFor 3301 true 34 6 2 ivs_Up_6_2_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_2) (ySt := yStLit) (pSt := pSt_Up_6_2_34) (mask := mask_Up_6_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Up_6_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_6_2_34_1.symm)
    (by decide +kernel)

theorem groupUp_6_2_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 6 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_Up_6_2_4, hpr_Up_6_2_4⟩
  | 5 => exact ⟨ivs_Up_6_2_5, hpr_Up_6_2_5⟩
  | 6 => exact ⟨ivs_Up_6_2_6, hpr_Up_6_2_6⟩
  | 7 => exact ⟨ivs_Up_6_2_7, hpr_Up_6_2_7⟩
  | 8 => exact ⟨ivs_Up_6_2_8, hpr_Up_6_2_8⟩
  | 9 => exact ⟨ivs_Up_6_2_9, hpr_Up_6_2_9⟩
  | 10 => exact ⟨ivs_Up_6_2_10, hpr_Up_6_2_10⟩
  | 11 => exact ⟨ivs_Up_6_2_11, hpr_Up_6_2_11⟩
  | 12 => exact ⟨ivs_Up_6_2_12, hpr_Up_6_2_12⟩
  | 13 => exact ⟨ivs_Up_6_2_13, hpr_Up_6_2_13⟩
  | 14 => exact ⟨ivs_Up_6_2_14, hpr_Up_6_2_14⟩
  | 15 => exact ⟨ivs_Up_6_2_15, hpr_Up_6_2_15⟩
  | 16 => exact ⟨ivs_Up_6_2_16, hpr_Up_6_2_16⟩
  | 17 => exact ⟨ivs_Up_6_2_17, hpr_Up_6_2_17⟩
  | 18 => exact ⟨ivs_Up_6_2_18, hpr_Up_6_2_18⟩
  | 19 => exact ⟨ivs_Up_6_2_19, hpr_Up_6_2_19⟩
  | 20 => exact ⟨ivs_Up_6_2_20, hpr_Up_6_2_20⟩
  | 21 => exact ⟨ivs_Up_6_2_21, hpr_Up_6_2_21⟩
  | 22 => exact ⟨ivs_Up_6_2_22, hpr_Up_6_2_22⟩
  | 23 => exact ⟨ivs_Up_6_2_23, hpr_Up_6_2_23⟩
  | 24 => exact ⟨ivs_Up_6_2_24, hpr_Up_6_2_24⟩
  | 25 => exact ⟨ivs_Up_6_2_25, hpr_Up_6_2_25⟩
  | 26 => exact ⟨ivs_Up_6_2_26, hpr_Up_6_2_26⟩
  | 27 => exact ⟨ivs_Up_6_2_27, hpr_Up_6_2_27⟩
  | 28 => exact ⟨ivs_Up_6_2_28, hpr_Up_6_2_28⟩
  | 29 => exact ⟨ivs_Up_6_2_29, hpr_Up_6_2_29⟩
  | 30 => exact ⟨ivs_Up_6_2_30, hpr_Up_6_2_30⟩
  | 31 => exact ⟨ivs_Up_6_2_31, hpr_Up_6_2_31⟩
  | 32 => exact ⟨ivs_Up_6_2_32, hpr_Up_6_2_32⟩
  | 33 => exact ⟨ivs_Up_6_2_33, hpr_Up_6_2_33⟩
  | 34 => exact ⟨ivs_Up_6_2_34, hpr_Up_6_2_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
