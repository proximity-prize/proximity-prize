import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Lo_6_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (yB164, yT164)
  | 5 => (yB236, yT236)
  | 7 => (yB186, yT186)
  | 9 => (yB265, yT265)
  | 11 => (yB265, yT265)
  | 80 => (yB236, yT236)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo_6_1_5_2 : statsWU 212 69 33 = (224553, 27543910, 10019426, 3998305174) := by decide +kernel
private theorem hst_Lo_6_1_5_5 : statsWU 205 57 28 = (154425, 17966080, 5716335, 2506802630) := by decide +kernel
private theorem hst_Lo_6_1_5_9 : statsWU 190 52 24 = (119625, 12875275, 4028300, 1664439775) := by decide +kernel
private def ivs_Lo_6_1_5 : List AQInterval := [⟨5,176,5,647699,749907,0,0,0⟩,⟨9,160,4,749908,913026,18899598726,18738417123,0⟩,⟨9,164,4,913027,1090660,4403598726,4243855851,0⟩,⟨5,178,4,1090661,1246444,11947491862,11744575237,0⟩,⟨5,182,4,1246445,1390373,15095475259,14885654804,0⟩,⟨5,185,4,1390374,1517057,0,0,0⟩,⟨5,188,4,1517058,1605866,0,0,0⟩,⟨5,190,4,1605867,1647371,0,0,0⟩,⟨2,196,4,1647372,1751745,39271289714,38985408426,0⟩,⟨2,198,4,1751746,1842688,43943278411,43652446136,0⟩,⟨2,200,4,1842689,1965939,14255289714,13971891264,0⟩,⟨2,203,4,1965940,2079261,21491272798,21200440523,0⟩,⟨2,160,0,2079262,3970000,0,0,0⟩]
private def mask_Lo_6_1_5 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_6_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (224553, 27543910, 10019426, 3998305174)
  | 5 => (154425, 17966080, 5716335, 2506802630)
  | 9 => (119625, 12875275, 4028300, 1664439775)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_5 : checkProfileFor 2550 false 5 6 1 ivs_Lo_6_1_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_5) (mask := mask_Lo_6_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_236.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Lo_6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_5_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_1_5_5.symm | inr hi => subst hi; exact hst_Lo_6_1_5_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_6_2 : statsWU 211 69 33 = (223295, 27277214, 9961813, 3941765622) := by decide +kernel
private theorem hst_Lo_6_1_6_5 : statsWU 204 57 28 = (153555, 17787730, 5683420, 2470240880) := by decide +kernel
private theorem hst_Lo_6_1_6_7 : statsWU 204 65 30 = (192510, 22659450, 8078910, 3162517080) := by decide +kernel
private theorem hst_Lo_6_1_6_9 : statsWU 189 52 24 = (118900, 12737525, 4003350, 1638267275) := by decide +kernel
private def ivs_Lo_6_1_6 : List AQInterval := [⟨9,163,4,778770,1020421,20335588248,20170104356,0⟩,⟨5,177,4,1020422,1177096,31583479392,31373663304,0⟩,⟨5,180,4,1177097,1321181,13435483538,13229114601,0⟩,⟨5,184,4,1321182,1481544,0,0,0⟩,⟨5,187,4,1481545,1576236,0,0,0⟩,⟨5,189,4,1576237,1627364,0,0,0⟩,⟨7,190,4,1627365,1717008,12859386664,12614615917,0⟩,⟨7,193,4,1717009,1844800,18459371434,18207998577,0⟩,⟨2,201,4,1844801,2003604,16423284050,16137421818,0⟩,⟨2,204,4,2003605,2138300,0,0,0⟩,⟨2,195,3,2138301,2418933,140947456695,140717775521,0⟩,⟨2,161,0,2418934,3970000,0,0,0⟩]
private def mask_Lo_6_1_6 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_6_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (223295, 27277214, 9961813, 3941765622)
  | 5 => (153555, 17787730, 5683420, 2470240880)
  | 7 => (192510, 22659450, 8078910, 3162517080)
  | 9 => (118900, 12737525, 4003350, 1638267275)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_6 : checkProfileFor 2550 false 6 6 1 ivs_Lo_6_1_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_6) (mask := mask_Lo_6_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_236.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Lo_6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_1_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_1_6_7.symm | inr hi => subst hi; exact hst_Lo_6_1_6_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_7_2 : statsWU 210 69 33 = (222037, 27011776, 9904200, 3885758204) := by decide +kernel
private theorem hst_Lo_6_1_7_5 : statsWU 203 57 28 = (152685, 17610250, 5650505, 2434034960) := by decide +kernel
private theorem hst_Lo_6_1_7_7 : statsWU 203 65 30 = (191394, 22431786, 8030860, 3116073624) := by decide +kernel
private theorem hst_Lo_6_1_7_9 : statsWU 188 52 24 = (118175, 12600500, 3978400, 1612369550) := by decide +kernel
private def ivs_Lo_6_1_7 : List AQInterval := [⟨9,166,4,909841,1156656,5335591730,5172978942,0⟩,⟨5,180,4,1156657,1319047,13411483538,13205116983,0⟩,⟨5,184,4,1319048,1479415,0,0,0⟩,⟨5,187,4,1479416,1573523,0,0,0⟩,⟨5,189,4,1573524,1624838,0,0,0⟩,⟨7,190,4,1624839,1711671,12755386664,12510626239,0⟩,⟨7,192,4,1711672,1802419,16359376489,16110218892,0⟩,⟨7,194,4,1802420,1897809,0,0,0⟩,⟨2,202,4,1897810,2037788,18479278411,18190973438,0⟩,⟨2,205,4,2037789,2174067,0,0,0⟩,⟨2,208,4,2174068,2283821,0,0,0⟩,⟨2,197,3,2283822,2537898,117743460915,117517758078,0⟩,⟨2,160,0,2537899,3970000,0,0,0⟩]
private def mask_Lo_6_1_7 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_6_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (222037, 27011776, 9904200, 3885758204)
  | 5 => (152685, 17610250, 5650505, 2434034960)
  | 7 => (191394, 22431786, 8030860, 3116073624)
  | 9 => (118175, 12600500, 3978400, 1612369550)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_7 : checkProfileFor 2550 false 7 6 1 ivs_Lo_6_1_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_7) (mask := mask_Lo_6_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_236.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Lo_6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_7_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_1_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_1_7_7.symm | inr hi => subst hi; exact hst_Lo_6_1_7_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_8_2 : statsWU 209 69 33 = (220779, 26747596, 9846587, 3830280404) := by decide +kernel
private theorem hst_Lo_6_1_8_5 : statsWU 202 57 28 = (151815, 17433640, 5617590, 2398183130) := by decide +kernel
private theorem hst_Lo_6_1_8_7 : statsWU 202 65 30 = (190278, 22205238, 7982810, 3070084380) := by decide +kernel
private def ivs_Lo_6_1_8 : List AQInterval := [⟨5,180,4,1040912,1270192,33603467036,33388545131,0⟩,⟨5,182,4,1270193,1405567,0,0,0⟩,⟨5,186,4,1405568,1542107,0,0,0⟩,⟨5,189,4,1542108,1621627,0,0,0⟩,⟨7,190,4,1621628,1704905,12611386664,12366640531,0⟩,⟨7,192,4,1704906,1798053,16115376489,15866243109,0⟩,⟨7,194,4,1798054,1893502,0,0,0⟩,⟨2,202,4,1893503,2033917,18107278411,17819010359,0⟩,⟨2,205,4,2033918,2169739,0,0,0⟩,⟨2,208,4,2169740,2279139,0,0,0⟩,⟨5,192,3,2279140,2458116,31259611095,31102113255,0⟩,⟨2,200,3,2458117,2721065,97615460915,97391755782,0⟩,⟨2,160,0,2721066,3970000,0,0,0⟩]
private def mask_Lo_6_1_8 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_6_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (220779, 26747596, 9846587, 3830280404)
  | 5 => (151815, 17433640, 5617590, 2398183130)
  | 7 => (190278, 22205238, 7982810, 3070084380)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_8 : checkProfileFor 2550 false 8 6 1 ivs_Lo_6_1_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_8) (mask := mask_Lo_6_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_236.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Lo_6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_8_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_1_8_5.symm | inr hi => subst hi; exact hst_Lo_6_1_8_7.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_9_2 : statsWU 208 69 33 = (219521, 26484674, 9788974, 3775329706) := by decide +kernel
private theorem hst_Lo_6_1_9_5 : statsWU 201 57 28 = (150945, 17257900, 5584675, 2362683650) := by decide +kernel
private theorem hst_Lo_6_1_9_7 : statsWU 201 65 30 = (189162, 21979806, 7934760, 3024547116) := by decide +kernel
private def ivs_Lo_6_1_9 : List AQInterval := [⟨5,183,4,1171983,1412689,15463471140,15251978918,0⟩,⟨5,186,4,1412690,1539369,0,0,0⟩,⟨5,189,4,1539370,1617520,0,0,0⟩,⟨7,190,4,1617521,1698035,12419386664,12174659587,0⟩,⟨7,192,4,1698036,1793623,15811376489,15562273281,0⟩,⟨7,194,4,1793624,1889095,0,0,0⟩,⟨2,201,4,1889096,1991489,15503284050,15217513128,0⟩,⟨2,204,4,1991490,2125816,0,0,0⟩,⟨2,207,4,2125817,2239190,0,0,0⟩,⟨2,209,4,2239191,2306747,0,0,0⟩,⟨5,192,3,2306748,2454185,31259611095,31102113255,0⟩,⟨5,195,3,2454186,2641305,17339611095,17183494815,0⟩,⟨2,203,3,2641306,2903738,77487460915,77265753486,0⟩,⟨2,160,0,2903739,3970000,0,0,0⟩]
private def mask_Lo_6_1_9 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_6_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (219521, 26484674, 9788974, 3775329706)
  | 5 => (150945, 17257900, 5584675, 2362683650)
  | 7 => (189162, 21979806, 7934760, 3024547116)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_9 : checkProfileFor 2550 false 9 6 1 ivs_Lo_6_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_9) (mask := mask_Lo_6_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_236.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Lo_6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_1_9_5.symm | inr hi => subst hi; exact hst_Lo_6_1_9_7.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_10_2 : statsWU 207 69 33 = (218263, 26223010, 9731361, 3720903594) := by decide +kernel
private theorem hst_Lo_6_1_10_5 : statsWU 200 57 28 = (150075, 17083030, 5551760, 2327534780) := by decide +kernel
private theorem hst_Lo_6_1_10_7 : statsWU 200 65 30 = (188046, 21755490, 7886710, 2979459600) := by decide +kernel
private def ivs_Lo_6_1_10 : List AQInterval := [⟨5,186,4,1303054,1536525,0,0,0⟩,⟨5,189,4,1536526,1613123,0,0,0⟩,⟨5,190,4,1613124,1630840,0,0,0⟩,⟨7,191,4,1630841,1744528,13799381566,13552493618,0⟩,⟨7,193,4,1744529,1827831,17095371434,16844133954,0⟩,⟨2,200,4,1827832,1944902,12999289714,12716015922,0⟩,⟨2,203,4,1944903,2061129,19235272798,18944664431,0⟩,⟨2,205,4,2061130,2160547,0,0,0⟩,⟨2,208,4,2160548,2268025,0,0,0⟩,⟨5,192,3,2268026,2450317,31259611095,31102113255,0⟩,⟨5,195,3,2450318,2638079,17339611095,17183494815,0⟩,⟨2,203,3,2638080,2866421,77315460915,77093770557,0⟩,⟨2,207,3,2866422,3134388,60435456695,60213766337,0⟩,⟨2,160,0,3134389,3970000,0,0,0⟩]
private def mask_Lo_6_1_10 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_6_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (218263, 26223010, 9731361, 3720903594)
  | 5 => (150075, 17083030, 5551760, 2327534780)
  | 7 => (188046, 21755490, 7886710, 2979459600)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_10 : checkProfileFor 2550 false 10 6 1 ivs_Lo_6_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_10) (mask := mask_Lo_6_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_236.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Lo_6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_1_10_5.symm | inr hi => subst hi; exact hst_Lo_6_1_10_7.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_11_2 : statsWU 206 69 33 = (217005, 25962604, 9673748, 3666999552) := by decide +kernel
private theorem hst_Lo_6_1_11_5 : statsWU 199 57 28 = (149205, 16909030, 5518845, 2292734780) := by decide +kernel
private theorem hst_Lo_6_1_11_7 : statsWU 199 65 30 = (186930, 21532290, 7838660, 2934819600) := by decide +kernel
private def ivs_Lo_6_1_11 : List AQInterval := [⟨5,189,4,1434125,1608371,0,0,0⟩,⟨5,190,4,1608372,1624316,0,0,0⟩,⟨7,190,4,1624317,1681001,11871386664,11626713976,0⟩,⟨7,192,4,1681002,1784256,14995376489,14746354269,0⟩,⟨7,194,4,1784257,1858125,18151366402,17898026410,0⟩,⟨2,201,4,1858126,1982997,14535284050,14249609202,0⟩,⟨2,204,4,1982998,2116722,0,0,0⟩,⟨2,207,4,2116723,2228175,0,0,0⟩,⟨2,210,4,2228176,2323184,0,0,0⟩,⟨5,192,3,2323185,2446519,31255611095,31098113652,0⟩,⟨5,195,3,2446520,2634904,17339611095,17183494815,0⟩,⟨7,198,3,2634905,2847834,49923530464,49732169715,0⟩,⟨2,207,3,2847835,3112430,60219456695,59997787775,0⟩,⟨2,159,0,3112431,3970000,0,0,0⟩]
private def mask_Lo_6_1_11 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_6_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (217005, 25962604, 9673748, 3666999552)
  | 5 => (149205, 16909030, 5518845, 2292734780)
  | 7 => (186930, 21532290, 7838660, 2934819600)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_11 : checkProfileFor 2550 false 11 6 1 ivs_Lo_6_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_11) (mask := mask_Lo_6_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_236.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Lo_6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_1_11_5.symm | inr hi => subst hi; exact hst_Lo_6_1_11_7.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_12_2 : statsWU 205 69 33 = (215747, 25703456, 9616135, 3613615064) := by decide +kernel
private theorem hst_Lo_6_1_12_5 : statsWU 198 57 28 = (148335, 16735900, 5485930, 2258281910) := by decide +kernel
private theorem hst_Lo_6_1_12_7 : statsWU 198 65 30 = (185814, 21310206, 7790610, 2890624884) := by decide +kernel
private def ivs_Lo_6_1_12 : List AQInterval := [⟨5,192,4,1565196,1625733,0,0,0⟩,⟨7,192,4,1625734,1777194,14471376489,14222406276,0⟩,⟨7,194,4,1777195,1852393,17447366402,17194096282,0⟩,⟨2,201,4,1852394,1978493,13923284050,13637669943,0⟩,⟨2,204,4,1978494,2111829,0,0,0⟩,⟨2,207,4,2111830,2222105,0,0,0⟩,⟨2,209,4,2222106,2285722,0,0,0⟩,⟨5,192,3,2285723,2442799,31243611095,31086114843,0⟩,⟨5,195,3,2442800,2631786,17335611095,17179495212,0⟩,⟨7,198,3,2631787,2844276,49751530464,49560186786,0⟩,⟨2,206,3,2844277,3063461,56971460915,56751789699,0⟩,⟨2,210,3,3063462,3362008,11059469411,10847727873,0⟩,⟨2,160,0,3362009,3970000,0,0,0⟩]
private def mask_Lo_6_1_12 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_6_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (215747, 25703456, 9616135, 3613615064)
  | 5 => (148335, 16735900, 5485930, 2258281910)
  | 7 => (185814, 21310206, 7790610, 2890624884)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_12 : checkProfileFor 2550 false 12 6 1 ivs_Lo_6_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_12) (mask := mask_Lo_6_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_236.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Lo_6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_1_12_5.symm | inr hi => subst hi; exact hst_Lo_6_1_12_7.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_13_2 : statsWU 204 69 33 = (214489, 25445566, 9558522, 3560747614) := by decide +kernel
private theorem hst_Lo_6_1_13_5 : statsWU 197 57 28 = (147465, 16563640, 5453015, 2224174430) := by decide +kernel
private theorem hst_Lo_6_1_13_7 : statsWU 197 65 30 = (184698, 21089238, 7742560, 2846873220) := by decide +kernel
private def ivs_Lo_6_1_13 : List AQInterval := [⟨7,195,4,1696267,1874897,18023361395,17768046328,0⟩,⟨2,201,4,1874898,1972550,13219284050,12933739815,0⟩,⟨2,203,4,1972551,2064022,0,0,0⟩,⟨2,205,4,2064023,2144154,0,0,0⟩,⟨2,207,4,2144155,2214679,0,0,0⟩,⟨2,209,4,2214680,2275723,0,0,0⟩,⟨5,192,3,2275724,2439162,31219611095,31062117225,0⟩,⟨5,194,3,2439163,2584750,15871614209,15716879886,0⟩,⟨5,197,3,2584751,2761326,1955614209,1802261049,0⟩,⟨2,205,3,2761327,3009958,53799465154,53581791642,0⟩,⟨2,209,3,3009959,3260669,36843460915,36625787403,0⟩,⟨2,214,3,3260670,3578665,0,0,0⟩,⟨2,160,0,3578666,3970000,0,0,0⟩]
private def mask_Lo_6_1_13 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_6_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (214489, 25445566, 9558522, 3560747614)
  | 5 => (147465, 16563640, 5453015, 2224174430)
  | 7 => (184698, 21089238, 7742560, 2846873220)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_13 : checkProfileFor 2550 false 13 6 1 ivs_Lo_6_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_13) (mask := mask_Lo_6_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_236.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Lo_6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_1_13_5.symm | inr hi => subst hi; exact hst_Lo_6_1_13_7.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_14_2 : statsWU 203 69 33 = (213231, 25188934, 9500909, 3508394686) := by decide +kernel
private theorem hst_Lo_6_1_14_5 : statsWU 196 57 28 = (146595, 16392250, 5420100, 2190410600) := by decide +kernel
private theorem hst_Lo_6_1_14_7 : statsWU 196 65 30 = (183582, 20869386, 7694510, 2803562376) := by decide +kernel
private def ivs_Lo_6_1_14 : List AQInterval := [⟨7,199,4,1827338,2030035,0,0,0⟩,⟨2,205,4,2030036,2136413,0,0,0⟩,⟨2,207,4,2136414,2205553,0,0,0⟩,⟨5,190,3,2205554,2334919,28347617331,28192884199,0⟩,⟨5,193,3,2334920,2532238,14439617331,14286264568,0⟩,⟨5,196,3,2532239,2713790,523617331,371645731,0⟩,⟨7,199,3,2713791,2943879,26819538080,26633493955,0⟩,⟨2,208,3,2943880,3211738,33671465154,33455789346,0⟩,⟨2,213,3,3211739,3490162,19695456695,19477809782,0⟩,⟨2,217,3,3490163,3715889,0,0,0⟩,⟨2,159,0,3715890,3970000,0,0,0⟩]
private def mask_Lo_6_1_14 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_6_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (213231, 25188934, 9500909, 3508394686)
  | 5 => (146595, 16392250, 5420100, 2190410600)
  | 7 => (183582, 20869386, 7694510, 2803562376)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_14 : checkProfileFor 2550 false 14 6 1 ivs_Lo_6_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_14) (mask := mask_Lo_6_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_236.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Lo_6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_14_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_1_14_5.symm | inr hi => subst hi; exact hst_Lo_6_1_14_7.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_15_2 : statsWU 202 69 33 = (211973, 24933560, 9443296, 3456553764) := by decide +kernel
private theorem hst_Lo_6_1_15_5 : statsWU 195 57 28 = (145725, 16221730, 5387185, 2156988680) := by decide +kernel
private theorem hst_Lo_6_1_15_9 : statsWU 180 52 24 = (112375, 11530400, 3778800, 1414905650) := by decide +kernel
private def ivs_Lo_6_1_15 : List AQInterval := [⟨2,206,4,1958409,2111619,19227256128,18930030565,0⟩,⟨2,207,4,2111620,2195685,0,0,0⟩,⟨9,179,3,2195686,2306586,2019700359,1900542397,0⟩,⟨5,192,3,2306587,2432168,31107611095,30950128341,0⟩,⟨5,194,3,2432169,2577966,15835614209,15680883459,0⟩,⟨5,197,3,2577967,2755119,1939614209,1786262637,0⟩,⟨2,205,3,2755120,3002807,53207465154,52989850398,0⟩,⟨2,209,3,3002808,3255191,36251460915,36033846159,0⟩,⟨2,214,3,3255192,3572525,0,0,0⟩,⟨2,219,3,3572526,3793467,0,0,0⟩,⟨2,159,0,3793468,3970000,0,0,0⟩]
private def mask_Lo_6_1_15 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_6_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (211973, 24933560, 9443296, 3456553764)
  | 5 => (145725, 16221730, 5387185, 2156988680)
  | 9 => (112375, 11530400, 3778800, 1414905650)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_15 : checkProfileFor 2550 false 15 6 1 ivs_Lo_6_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_15) (mask := mask_Lo_6_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_236.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Lo_6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_15_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_1_15_5.symm | inr hi => subst hi; exact hst_Lo_6_1_15_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_16_2 : statsWU 201 69 33 = (210715, 24679444, 9385683, 3405222332) := by decide +kernel
private theorem hst_Lo_6_1_16_5 : statsWU 194 57 28 = (144855, 16052080, 5354270, 2123906930) := by decide +kernel
private def ivs_Lo_6_1_16 : List AQInterval := [⟨2,210,4,2089480,2229554,0,0,0⟩,⟨5,191,3,2229555,2381168,29643614209,29487513015,0⟩,⟨5,194,3,2381169,2574372,15791614209,15636887826,0⟩,⟨5,197,3,2574373,2752106,1915614209,1762265019,0⟩,⟨2,205,3,2752107,2999225,52823465154,52605888510,0⟩,⟨2,209,3,2999226,3252386,35867460915,35649884271,0⟩,⟨2,213,3,3252387,3519109,0,0,0⟩,⟨2,218,3,3519110,3750527,0,0,0⟩,⟨2,200,2,3750528,3970000,145271642019,145115105316,0⟩]
private def mask_Lo_6_1_16 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_6_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (210715, 24679444, 9385683, 3405222332)
  | 5 => (144855, 16052080, 5354270, 2123906930)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_16 : checkProfileFor 2550 false 16 6 1 ivs_Lo_6_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_16) (mask := mask_Lo_6_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => subst hi; exact hyWU_236.symm)
    (by intro i hi; unfold mask_Lo_6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_16_2.symm | inr hi => subst hi; exact hst_Lo_6_1_16_5.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_17_2 : statsWU 200 69 33 = (209457, 24426586, 9328070, 3354397874) := by decide +kernel
private theorem hst_Lo_6_1_17_5 : statsWU 193 57 28 = (143985, 15883300, 5321355, 2091163610) := by decide +kernel
private theorem hst_Lo_6_1_17_7 : statsWU 193 65 30 = (180234, 20216526, 7550360, 2676252444) := by decide +kernel
private def ivs_Lo_6_1_17 : List AQInterval := [⟨5,191,3,2220551,2376761,29547614209,29391522543,0⟩,⟨5,193,3,2376762,2521049,14359617331,14206272508,0⟩,⟨5,196,3,2521050,2704511,483617331,331649701,0⟩,⟨7,199,3,2704512,2933197,26163538080,25977559063,0⟩,⟨2,208,3,2933198,3202753,32695465154,32479886214,0⟩,⟨2,213,3,3202754,3482929,18535456695,18317924912,0⟩,⟨2,217,3,3482930,3706660,0,0,0⟩,⟨2,222,3,3706661,3897038,0,0,0⟩,⟨2,202,2,3897039,3970000,130175642019,130020603594,0⟩]
private def mask_Lo_6_1_17 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_6_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (209457, 24426586, 9328070, 3354397874)
  | 5 => (143985, 15883300, 5321355, 2091163610)
  | 7 => (180234, 20216526, 7550360, 2676252444)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_17 : checkProfileFor 2550 false 17 6 1 ivs_Lo_6_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_17) (mask := mask_Lo_6_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_236.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Lo_6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_17_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_1_17_5.symm | inr hi => subst hi; exact hst_Lo_6_1_17_7.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_18_2 : statsWU 199 69 33 = (208199, 24174986, 9270457, 3304077874) := by decide +kernel
private theorem hst_Lo_6_1_18_5 : statsWU 192 57 28 = (143115, 15715390, 5288440, 2058756980) := by decide +kernel
private theorem hst_Lo_6_1_18_7 : statsWU 192 65 30 = (179118, 20001138, 7502310, 2634682560) := by decide +kernel
private def ivs_Lo_6_1_18 : List AQInterval := [⟨5,193,3,2351622,2517428,14291617331,14138279257,0⟩,⟨5,196,3,2517429,2701061,439617331,287654068,0⟩,⟨7,199,3,2701062,2929327,25839538080,25653591220,0⟩,⟨2,208,3,2929328,3199753,32243465154,32027931075,0⟩,⟨2,212,3,3199754,3438309,15287460915,15071926836,0⟩,⟨2,217,3,3438310,3703389,0,0,0⟩,⟨2,222,3,3703390,3891950,0,0,0⟩,⟨2,202,2,3891951,3970000,130031642019,129876617886,0⟩]
private def mask_Lo_6_1_18 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_6_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (208199, 24174986, 9270457, 3304077874)
  | 5 => (143115, 15715390, 5288440, 2058756980)
  | 7 => (179118, 20001138, 7502310, 2634682560)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_18 : checkProfileFor 2550 false 18 6 1 ivs_Lo_6_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_18) (mask := mask_Lo_6_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_236.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Lo_6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_18_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_1_18_5.symm | inr hi => subst hi; exact hst_Lo_6_1_18_7.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_19_2 : statsWU 198 69 33 = (206941, 23924644, 9212844, 3254259816) := by decide +kernel
private theorem hst_Lo_6_1_19_7 : statsWU 191 65 30 = (178002, 19786866, 7454260, 2593542336) := by decide +kernel
private theorem hst_Lo_6_1_19_11 : statsWU 161 52 24 = (98600, 9174875, 3304750, 1011697625) := by decide +kernel
private theorem hst_Lo_6_1_19_80 : statsWU 198 57 28 = (148335, 16735900, 5485930, 2258281910) := by decide +kernel
private def ivs_Lo_6_1_19 : List AQInterval := [⟨80,200,3,2482693,2593049,23435595281,23272595815,0⟩,⟨80,202,3,2593050,2728549,8275598410,8115345787,0⟩,⟨7,199,3,2728550,2925377,25455538080,25269629332,0⟩,⟨2,208,3,2925378,3196712,31719465154,31503983082,0⟩,⟨2,212,3,3196713,3435732,14763460915,14547978843,0⟩,⟨2,217,3,3435733,3699976,0,0,0⟩,⟨2,222,3,3699977,3886506,0,0,0⟩,⟨11,175,2,3886507,3970000,8195817178,8122423391,0⟩]
private def mask_Lo_6_1_19 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11) || ((i == 80))))
private def pSt_Lo_6_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (206941, 23924644, 9212844, 3254259816)
  | 7 => (178002, 19786866, 7454260, 2593542336)
  | 11 => (98600, 9174875, 3304750, 1011697625)
  | 80 => (148335, 16735900, 5485930, 2258281910)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_19 : checkProfileFor 2550 false 19 6 1 ivs_Lo_6_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_19) (mask := mask_Lo_6_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_265.symm | inr hi => subst hi; exact hyWU_236.symm)
    (by intro i hi; unfold mask_Lo_6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_19_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_1_19_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_1_19_11.symm | inr hi => subst hi; exact hst_Lo_6_1_19_80.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_20_2 : statsWU 197 69 33 = (205683, 23675560, 9155231, 3204941184) := by decide +kernel
private theorem hst_Lo_6_1_20_7 : statsWU 190 65 30 = (176886, 19573710, 7406210, 2552829540) := by decide +kernel
private theorem hst_Lo_6_1_20_11 : statsWU 160 52 24 = (97875, 9058150, 3279800, 992904900) := by decide +kernel
private def ivs_Lo_6_1_20 : List AQInterval := [⟨7,198,3,2613764,2812589,46299530464,46108529397,0⟩,⟨2,206,3,2812590,3036835,52963460915,52744187493,0⟩,⟨2,210,3,3036836,3285091,36083456695,35864183273,0⟩,⟨2,214,3,3285092,3555148,0,0,0⟩,⟨2,219,3,3555149,3775056,0,0,0⟩,⟨2,223,3,3775057,3912120,0,0,0⟩,⟨11,175,2,3912121,3970000,8171817178,8098425773,0⟩]
private def mask_Lo_6_1_20 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_6_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (205683, 23675560, 9155231, 3204941184)
  | 7 => (176886, 19573710, 7406210, 2552829540)
  | 11 => (97875, 9058150, 3279800, 992904900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_20 : checkProfileFor 2550 false 20 6 1 ivs_Lo_6_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_20) (mask := mask_Lo_6_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Lo_6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_20_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_1_20_7.symm | inr hi => subst hi; exact hst_Lo_6_1_20_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_21_2 : statsWU 196 69 33 = (204425, 23427734, 9097618, 3156119462) := by decide +kernel
private theorem hst_Lo_6_1_21_7 : statsWU 189 65 30 = (175770, 19361670, 7358160, 2512541940) := by decide +kernel
private theorem hst_Lo_6_1_21_11 : statsWU 159 52 24 = (97150, 8942150, 3254850, 974344900) := by decide +kernel
private def ivs_Lo_6_1_21 : List AQInterval := [⟨7,200,3,2744835,2969954,26471534264,26284009726,0⟩,⟨2,208,3,2969955,3190377,30435465154,30220110519,0⟩,⟨2,212,3,3190378,3430376,13479460915,13264106280,0⟩,⟨2,217,3,3430377,3690816,0,0,0⟩,⟨2,221,3,3690817,3841213,0,0,0⟩,⟨2,224,3,3841214,3931913,0,0,0⟩,⟨11,175,2,3931914,3970000,8131817178,8058429743,0⟩]
private def mask_Lo_6_1_21 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_6_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (204425, 23427734, 9097618, 3156119462)
  | 7 => (175770, 19361670, 7358160, 2512541940)
  | 11 => (97150, 8942150, 3254850, 974344900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_21 : checkProfileFor 2550 false 21 6 1 ivs_Lo_6_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_21) (mask := mask_Lo_6_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Lo_6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_21_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_1_21_7.symm | inr hi => subst hi; exact hst_Lo_6_1_21_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_22_2 : statsWU 195 69 33 = (203167, 23181166, 9040005, 3107792134) := by decide +kernel
private theorem hst_Lo_6_1_22_11 : statsWU 158 52 24 = (96425, 8826875, 3229900, 956016175) := by decide +kernel
private def ivs_Lo_6_1_22 : List AQInterval := [⟨2,207,3,2875906,3135584,27335469411,27122112480,0⟩,⟨2,211,3,3135585,3381923,10307465154,10094108223,0⟩,⟨2,216,3,3381924,3640489,0,0,0⟩,⟨2,220,3,3640490,3800872,0,0,0⟩,⟨2,223,3,3800873,3895474,0,0,0⟩,⟨11,175,2,3895475,3970000,8071817178,7998435698,0⟩]
private def mask_Lo_6_1_22 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_6_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (203167, 23181166, 9040005, 3107792134)
  | 11 => (96425, 8826875, 3229900, 956016175)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_22 : checkProfileFor 2550 false 22 6 1 ivs_Lo_6_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_22) (mask := mask_Lo_6_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Lo_6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_22_2.symm | inr hi => subst hi; exact hst_Lo_6_1_22_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_23_2 : statsWU 194 69 33 = (201909, 22935856, 8982392, 3059956684) := by decide +kernel
private theorem hst_Lo_6_1_23_11 : statsWU 157 52 24 = (95700, 8712325, 3204950, 937917275) := by decide +kernel
private def ivs_Lo_6_1_23 : List AQInterval := [⟨2,209,3,3006977,3231538,31007460915,30790366626,0⟩,⟨2,213,3,3231539,3492371,0,0,0⟩,⟨2,218,3,3492372,3721894,0,0,0⟩,⟨2,222,3,3721895,3858130,0,0,0⟩,⟨11,174,2,3858131,3970000,6283818906,6211300901,0⟩]
private def mask_Lo_6_1_23 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_6_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (201909, 22935856, 8982392, 3059956684)
  | 11 => (95700, 8712325, 3204950, 937917275)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_23 : checkProfileFor 2550 false 23 6 1 ivs_Lo_6_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_23) (mask := mask_Lo_6_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Lo_6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_23_2.symm | inr hi => subst hi; exact hst_Lo_6_1_23_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_24_2 : statsWU 193 69 33 = (200651, 22691804, 8924779, 3012610596) := by decide +kernel
private theorem hst_Lo_6_1_24_11 : statsWU 156 52 24 = (94975, 8598500, 3180000, 920046750) := by decide +kernel
private def ivs_Lo_6_1_24 : List AQInterval := [⟨2,211,3,3138048,3374932,8671465154,8458270596,0⟩,⟨2,216,3,3374933,3628147,0,0,0⟩,⟨2,220,3,3628148,3787930,0,0,0⟩,⟨2,223,3,3787931,3874327,0,0,0⟩,⟨11,175,2,3874328,3970000,7875817178,7802455151,0⟩]
private def mask_Lo_6_1_24 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_6_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (200651, 22691804, 8924779, 3012610596)
  | 11 => (94975, 8598500, 3180000, 920046750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_24 : checkProfileFor 2550 false 24 6 1 ivs_Lo_6_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_24) (mask := mask_Lo_6_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Lo_6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_24_2.symm | inr hi => subst hi; exact hst_Lo_6_1_24_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_25_2 : statsWU 192 69 33 = (199393, 22449010, 8867166, 2965751354) := by decide +kernel
private theorem hst_Lo_6_1_25_11 : statsWU 155 52 24 = (94250, 8485400, 3155050, 902403150) := by decide +kernel
private def ivs_Lo_6_1_25 : List AQInterval := [⟨2,214,3,3269119,3529640,0,0,0⟩,⟨2,218,3,3529641,3705271,0,0,0⟩,⟨2,221,3,3705272,3810529,0,0,0⟩,⟨11,174,2,3810530,3970000,6087818906,6015320354,0⟩]
private def mask_Lo_6_1_25 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_6_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (199393, 22449010, 8867166, 2965751354)
  | 11 => (94250, 8485400, 3155050, 902403150)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_25 : checkProfileFor 2550 false 25 6 1 ivs_Lo_6_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_25) (mask := mask_Lo_6_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Lo_6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_25_2.symm | inr hi => subst hi; exact hst_Lo_6_1_25_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_26_2 : statsWU 191 69 33 = (198135, 22207474, 8809553, 2919376442) := by decide +kernel
private theorem hst_Lo_6_1_26_11 : statsWU 154 52 24 = (93525, 8373025, 3130100, 884985025) := by decide +kernel
private def ivs_Lo_6_1_26 : List AQInterval := [⟨2,218,3,3400190,3695883,0,0,0⟩,⟨2,221,3,3695884,3800456,0,0,0⟩,⟨11,174,2,3800457,3970000,5943818906,5871334646,0⟩]
private def mask_Lo_6_1_26 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_6_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198135, 22207474, 8809553, 2919376442)
  | 11 => (93525, 8373025, 3130100, 884985025)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_26 : checkProfileFor 2550 false 26 6 1 ivs_Lo_6_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_26) (mask := mask_Lo_6_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Lo_6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_26_2.symm | inr hi => subst hi; exact hst_Lo_6_1_26_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_27_2 : statsWU 190 69 33 = (196877, 21967196, 8751940, 2873483344) := by decide +kernel
private theorem hst_Lo_6_1_27_11 : statsWU 153 52 24 = (92800, 8261375, 3105150, 867790925) := by decide +kernel
private def ivs_Lo_6_1_27 : List AQInterval := [⟨2,221,3,3531261,3787080,0,0,0⟩,⟨11,174,2,3787081,3970000,5763818906,5691352511,0⟩]
private def mask_Lo_6_1_27 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_6_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (196877, 21967196, 8751940, 2873483344)
  | 11 => (92800, 8261375, 3105150, 867790925)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_27 : checkProfileFor 2550 false 27 6 1 ivs_Lo_6_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_27) (mask := mask_Lo_6_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Lo_6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_27_2.symm | inr hi => subst hi; exact hst_Lo_6_1_27_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_28_2 : statsWU 189 69 33 = (195619, 21728176, 8694327, 2828069544) := by decide +kernel
private theorem hst_Lo_6_1_28_11 : statsWU 152 52 24 = (92075, 8150450, 3080200, 850819400) := by decide +kernel
private def ivs_Lo_6_1_28 : List AQInterval := [⟨2,223,3,3662332,3799681,0,0,0⟩,⟨11,174,2,3799682,3970000,5543818906,5471374346,0⟩]
private def mask_Lo_6_1_28 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_6_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (195619, 21728176, 8694327, 2828069544)
  | 11 => (92075, 8150450, 3080200, 850819400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_28 : checkProfileFor 2550 false 28 6 1 ivs_Lo_6_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_28) (mask := mask_Lo_6_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Lo_6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_1_28_2.symm | inr hi => subst hi; exact hst_Lo_6_1_28_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_1_29_11 : statsWU 151 52 24 = (91350, 8040250, 3055250, 834069000) := by decide +kernel
private def ivs_Lo_6_1_29 : List AQInterval := [⟨11,174,2,3793403,3970000,5279818906,5207400548,0⟩]
private def mask_Lo_6_1_29 (i : Nat) : Bool := (i == 11)
private def pSt_Lo_6_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (91350, 8040250, 3055250, 834069000)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_1_29 : checkProfileFor 2550 false 29 6 1 ivs_Lo_6_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_1) (ySt := yStLit) (pSt := pSt_Lo_6_1_29) (mask := mask_Lo_6_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Lo_6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_6_1_29_11.symm)
    (by decide +kernel)

theorem groupLo_6_1_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 29) :
    ∃ ivs : List AQInterval, checkProfileFor 2550 false d 6 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_Lo_6_1_5, hpr_Lo_6_1_5⟩
  | 6 => exact ⟨ivs_Lo_6_1_6, hpr_Lo_6_1_6⟩
  | 7 => exact ⟨ivs_Lo_6_1_7, hpr_Lo_6_1_7⟩
  | 8 => exact ⟨ivs_Lo_6_1_8, hpr_Lo_6_1_8⟩
  | 9 => exact ⟨ivs_Lo_6_1_9, hpr_Lo_6_1_9⟩
  | 10 => exact ⟨ivs_Lo_6_1_10, hpr_Lo_6_1_10⟩
  | 11 => exact ⟨ivs_Lo_6_1_11, hpr_Lo_6_1_11⟩
  | 12 => exact ⟨ivs_Lo_6_1_12, hpr_Lo_6_1_12⟩
  | 13 => exact ⟨ivs_Lo_6_1_13, hpr_Lo_6_1_13⟩
  | 14 => exact ⟨ivs_Lo_6_1_14, hpr_Lo_6_1_14⟩
  | 15 => exact ⟨ivs_Lo_6_1_15, hpr_Lo_6_1_15⟩
  | 16 => exact ⟨ivs_Lo_6_1_16, hpr_Lo_6_1_16⟩
  | 17 => exact ⟨ivs_Lo_6_1_17, hpr_Lo_6_1_17⟩
  | 18 => exact ⟨ivs_Lo_6_1_18, hpr_Lo_6_1_18⟩
  | 19 => exact ⟨ivs_Lo_6_1_19, hpr_Lo_6_1_19⟩
  | 20 => exact ⟨ivs_Lo_6_1_20, hpr_Lo_6_1_20⟩
  | 21 => exact ⟨ivs_Lo_6_1_21, hpr_Lo_6_1_21⟩
  | 22 => exact ⟨ivs_Lo_6_1_22, hpr_Lo_6_1_22⟩
  | 23 => exact ⟨ivs_Lo_6_1_23, hpr_Lo_6_1_23⟩
  | 24 => exact ⟨ivs_Lo_6_1_24, hpr_Lo_6_1_24⟩
  | 25 => exact ⟨ivs_Lo_6_1_25, hpr_Lo_6_1_25⟩
  | 26 => exact ⟨ivs_Lo_6_1_26, hpr_Lo_6_1_26⟩
  | 27 => exact ⟨ivs_Lo_6_1_27, hpr_Lo_6_1_27⟩
  | 28 => exact ⟨ivs_Lo_6_1_28, hpr_Lo_6_1_28⟩
  | 29 => exact ⟨ivs_Lo_6_1_29, hpr_Lo_6_1_29⟩
  | _ + 30 => omega

private def pTbl_Hi_9_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB180, yT180)
  | 3 => (yB218, yT218)
  | 4 => (yB251, yT251)
  | 8 => (yB277, yT277)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_9_3_6_0 : statsWU 224 66 30 = (220224, 28187525, 9395914, 4305671685) := by decide +kernel
private theorem hst_Hi_9_3_6_3 : statsWU 210 60 30 = (173941, 20796040, 6775825, 2975073410) := by decide +kernel
private theorem hst_Hi_9_3_6_4 : statsWU 204 54 26 = (139374, 16046541, 4889520, 2224554939) := by decide +kernel
private theorem hst_Hi_9_3_6_8 : statsWU 189 49 22 = (106582, 11342450, 3378332, 1456140028) := by decide +kernel
private def ivs_Hi_9_3_6 : List AQInterval := [⟨4,171,3,766617,1169144,0,0,0⟩,⟨3,178,3,1169145,1402869,2071030501,1884091141,0⟩,⟨3,182,3,1402870,1581810,0,0,0⟩,⟨0,195,3,1581811,1807054,13607419535,13373373346,0⟩,⟨0,199,3,1807055,2073701,0,0,0⟩,⟨0,204,3,2073702,2289475,0,0,0⟩,⟨8,168,2,2289476,2616577,5050297609,4968611683,0⟩,⟨0,197,2,2616578,3192359,50477617291,50312321974,0⟩,⟨0,171,0,3192360,4770000,0,0,0⟩]
private def mask_Hi_9_3_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220224, 28187525, 9395914, 4305671685)
  | 3 => (173941, 20796040, 6775825, 2975073410)
  | 4 => (139374, 16046541, 4889520, 2224554939)
  | 8 => (106582, 11342450, 3378332, 1456140028)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_6 : checkProfileFor 0 true 6 9 3 ivs_Hi_9_3_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_6) (mask := mask_Hi_9_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Hi_9_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_6_4.symm | inr hi => subst hi; exact hst_Hi_9_3_6_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_7_0 : statsWU 223 66 30 = (219077, 27930597, 9345818, 4248119813) := by decide +kernel
private theorem hst_Hi_9_3_7_3 : statsWU 209 60 30 = (172980, 20594230, 6737540, 2932693310) := by decide +kernel
private theorem hst_Hi_9_3_7_4 : statsWU 203 54 26 = (138591, 15886809, 4861476, 2191969611) := by decide +kernel
private theorem hst_Hi_9_3_7_8 : statsWU 188 49 22 = (105938, 11220734, 3357494, 1433135704) := by decide +kernel
private def ivs_Hi_9_3_7 : List AQInterval := [⟨4,173,3,897688,1213002,0,0,0⟩,⟨3,179,3,1213003,1441128,2270526818,2082072506,0⟩,⟨3,183,3,1441129,1611162,0,0,0⟩,⟨0,196,3,1611163,1844633,14052915285,13817063937,0⟩,⟨0,200,3,1844634,2115645,0,0,0⟩,⟨0,204,3,2115646,2282630,0,0,0⟩,⟨8,168,2,2282631,2609110,5050297609,4968611683,0⟩,⟨4,183,2,2609111,3033622,10804241766,10698863277,0⟩,⟨0,169,0,3033623,4770000,0,0,0⟩]
private def mask_Hi_9_3_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (219077, 27930597, 9345818, 4248119813)
  | 3 => (172980, 20594230, 6737540, 2932693310)
  | 4 => (138591, 15886809, 4861476, 2191969611)
  | 8 => (105938, 11220734, 3357494, 1433135704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_7 : checkProfileFor 0 true 7 9 3 ivs_Hi_9_3_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_7) (mask := mask_Hi_9_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Hi_9_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_7_4.symm | inr hi => subst hi; exact hst_Hi_9_3_7_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_8_0 : statsWU 222 66 30 = (217930, 27674816, 9295722, 4191080650) := by decide +kernel
private theorem hst_Hi_9_3_8_3 : statsWU 208 60 30 = (172019, 20393381, 6699255, 2890715869) := by decide +kernel
private theorem hst_Hi_9_3_8_4 : statsWU 202 54 26 = (137808, 15727860, 4833432, 2159702964) := by decide +kernel
private theorem hst_Hi_9_3_8_8 : statsWU 187 49 22 = (105294, 11099662, 3336656, 1410374168) := by decide +kernel
private def ivs_Hi_9_3_8 : List AQInterval := [⟨3,180,3,1028759,1412312,8774512236,8578547478,0⟩,⟨3,182,3,1412313,1569171,0,0,0⟩,⟨0,195,3,1569172,1792077,13545919535,13311889623,0⟩,⟨0,199,3,1792078,2023018,7170915285,6936885373,0⟩,⟨0,203,3,2023019,2238625,0,0,0⟩,⟨8,168,2,2238626,2601765,5050297609,4968611683,0⟩,⟨4,182,2,2601766,2956069,10399243845,10294797909,0⟩,⟨0,201,2,2956070,3525370,40154617291,39992054128,0⟩,⟨0,170,0,3525371,4770000,0,0,0⟩]
private def mask_Hi_9_3_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217930, 27674816, 9295722, 4191080650)
  | 3 => (172019, 20393381, 6699255, 2890715869)
  | 4 => (137808, 15727860, 4833432, 2159702964)
  | 8 => (105294, 11099662, 3336656, 1410374168)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_8 : checkProfileFor 0 true 8 9 3 ivs_Hi_9_3_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_8) (mask := mask_Hi_9_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Hi_9_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_8_4.symm | inr hi => subst hi; exact hst_Hi_9_3_8_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_9_0 : statsWU 221 66 30 = (216783, 27420182, 9245626, 4134551902) := by decide +kernel
private theorem hst_Hi_9_3_9_3 : statsWU 207 60 30 = (171058, 20193493, 6660970, 2849139165) := by decide +kernel
private theorem hst_Hi_9_3_9_4 : statsWU 201 54 26 = (137025, 15569694, 4805388, 2127753432) := by decide +kernel
private theorem hst_Hi_9_3_9_8 : statsWU 186 49 22 = (104650, 10979234, 3315818, 1387854132) := by decide +kernel
private def ivs_Hi_9_3_9 : List AQInterval := [⟨3,182,3,1159830,1541510,2795515857,2602571078,0⟩,⟨0,195,3,1541511,1784722,13496419535,13262402724,0⟩,⟨0,199,3,1784723,2016599,7121415285,6887398474,0⟩,⟨0,202,3,2016600,2192513,0,0,0⟩,⟨0,206,3,2192514,2332412,0,0,0⟩,⟨8,169,2,2332413,2708551,1882299361,1802147443,0⟩,⟨4,184,2,2708552,3136299,6875743845,6772230462,0⟩,⟨0,203,2,3136300,3693565,34993117291,34831920205,0⟩,⟨0,170,0,3693566,4770000,0,0,0⟩]
private def mask_Hi_9_3_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216783, 27420182, 9245626, 4134551902)
  | 3 => (171058, 20193493, 6660970, 2849139165)
  | 4 => (137025, 15569694, 4805388, 2127753432)
  | 8 => (104650, 10979234, 3315818, 1387854132)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_9 : checkProfileFor 0 true 9 9 3 ivs_Hi_9_3_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_9) (mask := mask_Hi_9_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Hi_9_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_9_4.symm | inr hi => subst hi; exact hst_Hi_9_3_9_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_10_0 : statsWU 220 66 30 = (215636, 27166695, 9195530, 4078531275) := by decide +kernel
private theorem hst_Hi_9_3_10_3 : statsWU 206 60 30 = (170097, 19994566, 6622685, 2807961276) := by decide +kernel
private theorem hst_Hi_9_3_10_4 : statsWU 200 54 26 = (136242, 15412311, 4777344, 2096119449) := by decide +kernel
private theorem hst_Hi_9_3_10_8 : statsWU 185 49 22 = (104006, 10859450, 3294980, 1365574308) := by decide +kernel
private def ivs_Hi_9_3_10 : List AQInterval := [⟨3,185,3,1290901,1647497,0,0,0⟩,⟨0,196,3,1647498,1869906,5756428082,5527852950,0⟩,⟨0,200,3,1869907,2095444,0,0,0⟩,⟨0,204,3,2095445,2260544,0,0,0⟩,⟨8,168,2,2260545,2587433,5050297609,4968611683,0⟩,⟨4,182,2,2587434,2940339,10399243845,10294797909,0⟩,⟨4,186,2,2940340,3309173,3352243845,3249663015,0⟩,⟨0,205,2,3309174,3863017,29831617291,29671786282,0⟩,⟨0,170,0,3863018,4770000,0,0,0⟩]
private def mask_Hi_9_3_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215636, 27166695, 9195530, 4078531275)
  | 3 => (170097, 19994566, 6622685, 2807961276)
  | 4 => (136242, 15412311, 4777344, 2096119449)
  | 8 => (104006, 10859450, 3294980, 1365574308)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_10 : checkProfileFor 0 true 10 9 3 ivs_Hi_9_3_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_10) (mask := mask_Hi_9_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Hi_9_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_10_4.symm | inr hi => subst hi; exact hst_Hi_9_3_10_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_11_0 : statsWU 219 66 30 = (214489, 26914355, 9145434, 4023016475) := by decide +kernel
private theorem hst_Hi_9_3_11_3 : statsWU 205 60 30 = (169136, 19796600, 6584400, 2767180280) := by decide +kernel
private theorem hst_Hi_9_3_11_4 : statsWU 199 54 26 = (135459, 15255711, 4749300, 2064799449) := by decide +kernel
private theorem hst_Hi_9_3_11_8 : statsWU 184 49 22 = (103362, 10740310, 3274142, 1343533408) := by decide +kernel
private def ivs_Hi_9_3_11 : List AQInterval := [⟨3,187,3,1421972,1657471,0,0,0⟩,⟨0,197,3,1657472,1912816,6131423801,5901049862,0⟩,⟨0,201,3,1912817,2134434,0,0,0⟩,⟨0,205,3,2134435,2286018,0,0,0⟩,⟨8,168,2,2286019,2580448,5050297609,4968611683,0⟩,⟨4,182,2,2580449,2932036,10399243845,10294797909,0⟩,⟨4,186,2,2932037,3301265,3352243845,3249663015,0⟩,⟨3,195,2,3301266,3755552,8039688230,7913787620,0⟩,⟨0,169,0,3755553,4770000,0,0,0⟩]
private def mask_Hi_9_3_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214489, 26914355, 9145434, 4023016475)
  | 3 => (169136, 19796600, 6584400, 2767180280)
  | 4 => (135459, 15255711, 4749300, 2064799449)
  | 8 => (103362, 10740310, 3274142, 1343533408)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_11 : checkProfileFor 0 true 11 9 3 ivs_Hi_9_3_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_11) (mask := mask_Hi_9_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Hi_9_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_11_4.symm | inr hi => subst hi; exact hst_Hi_9_3_11_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_12_0 : statsWU 218 66 30 = (213342, 26663162, 9095338, 3968005208) := by decide +kernel
private theorem hst_Hi_9_3_12_3 : statsWU 204 60 30 = (168175, 19599595, 6546115, 2726794255) := by decide +kernel
private theorem hst_Hi_9_3_12_4 : statsWU 198 54 26 = (134676, 15099894, 4721256, 2033791866) := by decide +kernel
private theorem hst_Hi_9_3_12_8 : statsWU 183 49 22 = (102718, 10621814, 3253304, 1321730144) := by decide +kernel
private def ivs_Hi_9_3_12 : List AQInterval := [⟨0,199,3,1553043,1921550,14805902641,14564832331,0⟩,⟨0,201,3,1921551,2126606,0,0,0⟩,⟨0,204,3,2126607,2245179,0,0,0⟩,⟨8,168,2,2245180,2573582,5050297609,4968611683,0⟩,⟨4,182,2,2573583,2923410,10399243845,10294797909,0⟩,⟨4,186,2,2923411,3293472,3352243845,3249663015,0⟩,⟨3,195,2,3293473,3747387,8039688230,7913787620,0⟩,⟨0,210,2,3747388,4269312,20396614442,20238149510,0⟩,⟨0,170,0,4269313,4770000,0,0,0⟩]
private def mask_Hi_9_3_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213342, 26663162, 9095338, 3968005208)
  | 3 => (168175, 19599595, 6546115, 2726794255)
  | 4 => (134676, 15099894, 4721256, 2033791866)
  | 8 => (102718, 10621814, 3253304, 1321730144)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_12 : checkProfileFor 0 true 12 9 3 ivs_Hi_9_3_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_12) (mask := mask_Hi_9_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Hi_9_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_12_4.symm | inr hi => subst hi; exact hst_Hi_9_3_12_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_13_0 : statsWU 217 66 30 = (212195, 26413116, 9045242, 3913495180) := by decide +kernel
private theorem hst_Hi_9_3_13_3 : statsWU 203 60 30 = (167214, 19403551, 6507830, 2686801279) := by decide +kernel
private theorem hst_Hi_9_3_13_4 : statsWU 197 54 26 = (133893, 14944860, 4693212, 2003095134) := by decide +kernel
private theorem hst_Hi_9_3_13_8 : statsWU 182 49 22 = (102074, 10503962, 3232466, 1300163228) := by decide +kernel
private def ivs_Hi_9_3_13 : List AQInterval := [⟨0,201,3,1684114,2063004,7532406837,7294927392,0⟩,⟨0,203,3,2063005,2201941,0,0,0⟩,⟨8,167,2,2201942,2503790,4780299361,4699380439,0⟩,⟨8,171,2,2503791,2791600,2429795862,2348109936,0⟩,⟨4,185,2,2791601,3166326,7280741766,7176295830,0⟩,⟨3,193,2,3166327,3546739,12364188230,12237143069,0⟩,⟨3,197,2,3546740,3924614,3715188230,3590432171,0⟩,⟨0,212,2,3924615,4439703,15235114442,15078015587,0⟩,⟨0,170,0,4439704,4770000,0,0,0⟩]
private def mask_Hi_9_3_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212195, 26413116, 9045242, 3913495180)
  | 3 => (167214, 19403551, 6507830, 2686801279)
  | 4 => (133893, 14944860, 4693212, 2003095134)
  | 8 => (102074, 10503962, 3232466, 1300163228)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_13 : checkProfileFor 0 true 13 9 3 ivs_Hi_9_3_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_13) (mask := mask_Hi_9_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Hi_9_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_13_4.symm | inr hi => subst hi; exact hst_Hi_9_3_13_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_14_0 : statsWU 216 66 30 = (211048, 26164217, 8995146, 3859484097) := by decide +kernel
private theorem hst_Hi_9_3_14_3 : statsWU 202 60 30 = (166253, 19208468, 6469545, 2647199430) := by decide +kernel
private theorem hst_Hi_9_3_14_4 : statsWU 196 54 26 = (133110, 14790609, 4665168, 1972707687) := by decide +kernel
private theorem hst_Hi_9_3_14_8 : statsWU 181 49 22 = (101430, 10386754, 3211628, 1278831372) := by decide +kernel
private def ivs_Hi_9_3_14 : List AQInterval := [⟨0,203,3,1815185,2194182,260411052,26529618,0⟩,⟨8,167,2,2194183,2496081,4780299361,4699380439,0⟩,⟨8,171,2,2496082,2784004,2429795862,2348109936,0⟩,⟨4,185,2,2784005,3158990,7280741766,7176295830,0⟩,⟨3,193,2,3158991,3537890,12364188230,12237143069,0⟩,⟨3,197,2,3537891,3916554,3715188230,3590432171,0⟩,⟨0,212,2,3916555,4417759,15235114442,15078015587,0⟩,⟨0,169,0,4417760,4770000,0,0,0⟩]
private def mask_Hi_9_3_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211048, 26164217, 8995146, 3859484097)
  | 3 => (166253, 19208468, 6469545, 2647199430)
  | 4 => (133110, 14790609, 4665168, 1972707687)
  | 8 => (101430, 10386754, 3211628, 1278831372)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_14 : checkProfileFor 0 true 14 9 3 ivs_Hi_9_3_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_14) (mask := mask_Hi_9_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Hi_9_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_14_4.symm | inr hi => subst hi; exact hst_Hi_9_3_14_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_15_0 : statsWU 215 66 30 = (209901, 25916465, 8945050, 3805969665) := by decide +kernel
private theorem hst_Hi_9_3_15_3 : statsWU 201 60 30 = (165292, 19014346, 6431260, 2607986786) := by decide +kernel
private theorem hst_Hi_9_3_15_4 : statsWU 195 54 26 = (132327, 14637141, 4637124, 1942627959) := by decide +kernel
private theorem hst_Hi_9_3_15_8 : statsWU 180 49 22 = (100786, 10270190, 3190790, 1257733288) := by decide +kernel
private def ivs_Hi_9_3_15 : List AQInterval := [⟨0,206,3,1946256,2260956,1178398465,939277028,0⟩,⟨8,168,2,2260957,2551066,5050297609,4968611683,0⟩,⟨4,182,2,2551067,2898328,10399243845,10294797909,0⟩,⟨4,186,2,2898329,3270779,3352243845,3249663015,0⟩,⟨3,194,2,3270780,3660270,7417190698,7292434639,0⟩,⟨3,199,2,3660271,4077645,0,0,0⟩,⟨0,213,2,4077646,4541537,9185617291,9031250590,0⟩,⟨0,169,0,4541538,4770000,0,0,0⟩]
private def mask_Hi_9_3_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209901, 25916465, 8945050, 3805969665)
  | 3 => (165292, 19014346, 6431260, 2607986786)
  | 4 => (132327, 14637141, 4637124, 1942627959)
  | 8 => (100786, 10270190, 3190790, 1257733288)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_15 : checkProfileFor 0 true 15 9 3 ivs_Hi_9_3_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_15) (mask := mask_Hi_9_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Hi_9_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_15_4.symm | inr hi => subst hi; exact hst_Hi_9_3_15_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_16_0 : statsWU 214 66 30 = (208754, 25669860, 8894954, 3752949590) := by decide +kernel
private theorem hst_Hi_9_3_16_3 : statsWU 200 60 30 = (164331, 18821185, 6392975, 2569161425) := by decide +kernel
private theorem hst_Hi_9_3_16_4 : statsWU 194 54 26 = (131544, 14484456, 4609080, 1912854384) := by decide +kernel
private theorem hst_Hi_9_3_16_8 : statsWU 179 49 22 = (100142, 10154270, 3169952, 1236867688) := by decide +kernel
private def ivs_Hi_9_3_16 : List AQInterval := [⟨0,208,3,2077327,2269219,0,0,0⟩,⟨8,168,2,2269220,2543789,5048797609,4967112080,0⟩,⟨4,182,2,2543790,2890232,10399243845,10294797909,0⟩,⟨4,186,2,2890233,3263443,3352243845,3249663015,0⟩,⟨3,194,2,3263444,3651384,7417190698,7292434639,0⟩,⟨3,199,2,3651385,4069851,0,0,0⟩,⟨0,213,2,4069852,4533498,9185617291,9031250590,0⟩,⟨0,168,0,4533499,4770000,0,0,0⟩]
private def mask_Hi_9_3_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208754, 25669860, 8894954, 3752949590)
  | 3 => (164331, 18821185, 6392975, 2569161425)
  | 4 => (131544, 14484456, 4609080, 1912854384)
  | 8 => (100142, 10154270, 3169952, 1236867688)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_16 : checkProfileFor 0 true 16 9 3 ivs_Hi_9_3_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_16) (mask := mask_Hi_9_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Hi_9_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_16_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_16_4.symm | inr hi => subst hi; exact hst_Hi_9_3_16_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_17_0 : statsWU 213 66 30 = (207607, 25424402, 8844858, 3700421578) := by decide +kernel
private theorem hst_Hi_9_3_17_3 : statsWU 199 60 30 = (163370, 18628985, 6354690, 2530721425) := by decide +kernel
private theorem hst_Hi_9_3_17_4 : statsWU 193 54 26 = (130761, 14332554, 4581036, 1883385396) := by decide +kernel
private theorem hst_Hi_9_3_17_8 : statsWU 178 49 22 = (99498, 10038994, 3149114, 1216233284) := by decide +kernel
private def ivs_Hi_9_3_17 : List AQInterval := [⟨8,169,2,2208398,2592399,5312795862,5230346902,0⟩,⟨4,182,2,2592400,2881410,10399243845,10294797909,0⟩,⟨4,186,2,2881411,3255713,3352243845,3249663015,0⟩,⟨3,194,2,3255714,3642614,7417190698,7292434639,0⟩,⟨3,199,2,3642615,4062160,0,0,0⟩,⟨0,213,2,4062161,4525552,9185617291,9031250590,0⟩,⟨0,219,2,4525553,4770000,0,0,0⟩]
private def mask_Hi_9_3_17 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207607, 25424402, 8844858, 3700421578)
  | 3 => (163370, 18628985, 6354690, 2530721425)
  | 4 => (130761, 14332554, 4581036, 1883385396)
  | 8 => (99498, 10038994, 3149114, 1216233284)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_17 : checkProfileFor 0 true 17 9 3 ivs_Hi_9_3_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_17) (mask := mask_Hi_9_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Hi_9_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_17_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_17_4.symm | inr hi => subst hi; exact hst_Hi_9_3_17_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_18_0 : statsWU 212 66 30 = (206460, 25180091, 8794762, 3648383335) := by decide +kernel
private theorem hst_Hi_9_3_18_3 : statsWU 198 60 30 = (162409, 18437746, 6316405, 2492664864) := by decide +kernel
private theorem hst_Hi_9_3_18_4 : statsWU 192 54 26 = (129978, 14181435, 4552992, 1854219429) := by decide +kernel
private theorem hst_Hi_9_3_18_8 : statsWU 177 49 22 = (98854, 9924362, 3128276, 1195828788) := by decide +kernel
private def ivs_Hi_9_3_18 : List AQInterval := [⟨8,171,2,2339469,2755207,2414795862,2333113906,0⟩,⟨4,184,2,2755208,3065303,6875743845,6772230462,0⟩,⟨4,188,2,3065304,3417430,0,0,0⟩,⟨3,196,2,3417431,3823816,3092690698,2969079190,0⟩,⟨0,210,2,3823817,4259778,13474120150,13319753449,0⟩,⟨0,215,2,4259779,4705023,4024117291,3871116667,0⟩,⟨0,221,2,4705024,4770000,0,0,0⟩]
private def mask_Hi_9_3_18 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (206460, 25180091, 8794762, 3648383335)
  | 3 => (162409, 18437746, 6316405, 2492664864)
  | 4 => (129978, 14181435, 4552992, 1854219429)
  | 8 => (98854, 9924362, 3128276, 1195828788)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_18 : checkProfileFor 0 true 18 9 3 ivs_Hi_9_3_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_18) (mask := mask_Hi_9_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Hi_9_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_18_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_18_4.symm | inr hi => subst hi; exact hst_Hi_9_3_18_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_19_0 : statsWU 211 66 30 = (205313, 24936927, 8744666, 3596832567) := by decide +kernel
private theorem hst_Hi_9_3_19_3 : statsWU 197 60 30 = (161448, 18247468, 6278120, 2454989820) := by decide +kernel
private theorem hst_Hi_9_3_19_4 : statsWU 191 54 26 = (129195, 14031099, 4524948, 1825354917) := by decide +kernel
private theorem hst_Hi_9_3_19_8 : statsWU 176 49 22 = (98210, 9810374, 3107438, 1175652912) := by decide +kernel
private def ivs_Hi_9_3_19 : List AQInterval := [⟨8,172,2,2470540,2792686,2663794121,2581355086,0⟩,⟨4,185,2,2792687,3119554,7274741766,7170297418,0⟩,⟨4,188,2,3119555,3409448,0,0,0⟩,⟨3,196,2,3409449,3815482,3091190698,2967579587,0⟩,⟨0,210,2,3815483,4251111,13472620150,13318253846,0⟩,⟨0,215,2,4251112,4697169,4024117291,3871116667,0⟩,⟨0,221,2,4697170,4770000,0,0,0⟩]
private def mask_Hi_9_3_19 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205313, 24936927, 8744666, 3596832567)
  | 3 => (161448, 18247468, 6278120, 2454989820)
  | 4 => (129195, 14031099, 4524948, 1825354917)
  | 8 => (98210, 9810374, 3107438, 1175652912)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_19 : checkProfileFor 0 true 19 9 3 ivs_Hi_9_3_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_19) (mask := mask_Hi_9_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Hi_9_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_19_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_19_4.symm | inr hi => subst hi; exact hst_Hi_9_3_19_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_20_0 : statsWU 210 66 30 = (204166, 24694910, 8694570, 3545766980) := by decide +kernel
private theorem hst_Hi_9_3_20_3 : statsWU 196 60 30 = (160487, 18058151, 6239835, 2417694371) := by decide +kernel
private theorem hst_Hi_9_3_20_4 : statsWU 190 54 26 = (128412, 13881546, 4496904, 1796790294) := by decide +kernel
private def ivs_Hi_9_3_20 : List AQInterval := [⟨4,184,2,2601611,2980076,11165739693,11059442546,0⟩,⟨4,187,2,2980077,3291203,3751241766,3647729971,0⟩,⟨3,195,2,3291204,3681906,8009688230,7883795560,0⟩,⟨3,199,2,3681907,4039098,0,0,0⟩,⟨0,213,2,4039099,4502314,9179617291,9025252178,0⟩,⟨0,218,2,4502315,4770000,0,0,0⟩]
private def mask_Hi_9_3_20 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204166, 24694910, 8694570, 3545766980)
  | 3 => (160487, 18058151, 6239835, 2417694371)
  | 4 => (128412, 13881546, 4496904, 1796790294)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_20 : checkProfileFor 0 true 20 9 3 ivs_Hi_9_3_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_20) (mask := mask_Hi_9_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => subst hi; exact hyWU_251.symm)
    (by intro i hi; unfold mask_Hi_9_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_20_3.symm | inr hi => subst hi; exact hst_Hi_9_3_20_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_21_0 : statsWU 209 66 30 = (203019, 24454040, 8644474, 3495184280) := by decide +kernel
private theorem hst_Hi_9_3_21_3 : statsWU 195 60 30 = (159526, 17869795, 6201550, 2380776595) := by decide +kernel
private theorem hst_Hi_9_3_21_4 : statsWU 189 54 26 = (127629, 13732776, 4468860, 1768523994) := by decide +kernel
private def ivs_Hi_9_3_21 : List AQInterval := [⟨4,185,2,2732682,3104376,7250741766,7146303770,0⟩,⟨4,188,2,3104377,3393857,0,0,0⟩,⟨3,196,2,3393858,3732951,8590185770,8463162841,0⟩,⟨0,210,2,3732952,4157425,20312614442,20154171742,0⟩,⟨0,214,2,4157426,4621203,3149620150,2997986000,0⟩,⟨0,220,2,4621204,4770000,0,0,0⟩]
private def mask_Hi_9_3_21 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203019, 24454040, 8644474, 3495184280)
  | 3 => (159526, 17869795, 6201550, 2380776595)
  | 4 => (127629, 13732776, 4468860, 1768523994)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_21 : checkProfileFor 0 true 21 9 3 ivs_Hi_9_3_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_21) (mask := mask_Hi_9_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => subst hi; exact hyWU_251.symm)
    (by intro i hi; unfold mask_Hi_9_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_21_3.symm | inr hi => subst hi; exact hst_Hi_9_3_21_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_22_0 : statsWU 208 66 30 = (201872, 24214317, 8594378, 3445082173) := by decide +kernel
private theorem hst_Hi_9_3_22_3 : statsWU 194 60 30 = (158565, 17682400, 6163265, 2344234570) := by decide +kernel
private theorem hst_Hi_9_3_22_4 : statsWU 188 54 26 = (126846, 13584789, 4440816, 1740554451) := by decide +kernel
private def ivs_Hi_9_3_22 : List AQInterval := [⟨4,187,2,2863753,3200282,7991737626,7885459932,0⟩,⟨3,194,2,3200283,3529296,12818685770,12690543698,0⟩,⟨3,197,2,3529297,3853132,3662688230,3537946066,0⟩,⟨0,211,2,3853133,4291618,14294617291,14138898408,0⟩,⟨0,216,2,4291619,4730473,4882114442,4727755681,0⟩,⟨0,221,2,4730474,4770000,0,0,0⟩]
private def mask_Hi_9_3_22 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201872, 24214317, 8594378, 3445082173)
  | 3 => (158565, 17682400, 6163265, 2344234570)
  | 4 => (126846, 13584789, 4440816, 1740554451)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_22 : checkProfileFor 0 true 22 9 3 ivs_Hi_9_3_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_22) (mask := mask_Hi_9_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => subst hi; exact hyWU_251.symm)
    (by intro i hi; unfold mask_Hi_9_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_22_3.symm | inr hi => subst hi; exact hst_Hi_9_3_22_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_23_0 : statsWU 207 66 30 = (200725, 23975741, 8544282, 3395458365) := by decide +kernel
private theorem hst_Hi_9_3_23_3 : statsWU 193 60 30 = (157604, 17495966, 6124980, 2308066374) := by decide +kernel
private theorem hst_Hi_9_3_23_4 : statsWU 187 54 26 = (126063, 13437585, 4412772, 1712880099) := by decide +kernel
private def ivs_Hi_9_3_23 : List AQInterval := [⟨4,188,2,2994824,3321746,4087239693,3982815989,0⟩,⟨3,195,2,3321747,3656844,7913688230,7787820968,0⟩,⟨3,199,2,3656845,4014528,0,0,0⟩,⟨0,213,2,4014529,4478539,9133117291,8978764485,0⟩,⟨0,218,2,4478540,4770000,0,0,0⟩]
private def mask_Hi_9_3_23 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200725, 23975741, 8544282, 3395458365)
  | 3 => (157604, 17495966, 6124980, 2308066374)
  | 4 => (126063, 13437585, 4412772, 1712880099)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_23 : checkProfileFor 0 true 23 9 3 ivs_Hi_9_3_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_23) (mask := mask_Hi_9_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => subst hi; exact hyWU_251.symm)
    (by intro i hi; unfold mask_Hi_9_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_23_3.symm | inr hi => subst hi; exact hst_Hi_9_3_23_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_24_0 : statsWU 206 66 30 = (199578, 23738312, 8494186, 3346310562) := by decide +kernel
private theorem hst_Hi_9_3_24_3 : statsWU 192 60 30 = (156643, 17310493, 6086695, 2272270085) := by decide +kernel
private theorem hst_Hi_9_3_24_4 : statsWU 186 54 26 = (125280, 13291164, 4384728, 1685499372) := by decide +kernel
private def ivs_Hi_9_3_24 : List AQInterval := [⟨4,190,2,3125895,3480286,563739693,460248542,0⟩,⟨3,197,2,3480287,3837616,3589188230,3464465519,0⟩,⟨0,211,2,3837617,4274819,14221117291,14065417861,0⟩,⟨0,216,2,4274820,4716207,4828114442,4673769973,0⟩,⟨0,221,2,4716208,4770000,0,0,0⟩]
private def mask_Hi_9_3_24 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199578, 23738312, 8494186, 3346310562)
  | 3 => (156643, 17310493, 6086695, 2272270085)
  | 4 => (125280, 13291164, 4384728, 1685499372)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_24 : checkProfileFor 0 true 24 9 3 ivs_Hi_9_3_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_24) (mask := mask_Hi_9_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => subst hi; exact hyWU_251.symm)
    (by intro i hi; unfold mask_Hi_9_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_3_24_3.symm | inr hi => subst hi; exact hst_Hi_9_3_24_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_25_0 : statsWU 205 66 30 = (198431, 23502030, 8444090, 3297636470) := by decide +kernel
private theorem hst_Hi_9_3_25_3 : statsWU 191 60 30 = (155682, 17125981, 6048410, 2236843781) := by decide +kernel
private def ivs_Hi_9_3_25 : List AQInterval := [⟨3,196,2,3256966,3699961,8344185770,8217227949,0⟩,⟨3,199,2,3699962,3998200,0,0,0⟩,⟨0,212,2,3998201,4399314,8228620150,8075641758,0⟩,⟨0,217,2,4399315,4770000,0,0,0⟩]
private def mask_Hi_9_3_25 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_9_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198431, 23502030, 8444090, 3297636470)
  | 3 => (155682, 17125981, 6048410, 2236843781)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_25 : checkProfileFor 0 true 25 9 3 ivs_Hi_9_3_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_25) (mask := mask_Hi_9_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_218.symm)
    (by intro i hi; unfold mask_Hi_9_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_25_0.symm | inr hi => subst hi; exact hst_Hi_9_3_25_3.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_26_0 : statsWU 204 66 30 = (197284, 23266895, 8393994, 3249433795) := by decide +kernel
private theorem hst_Hi_9_3_26_3 : statsWU 190 60 30 = (154721, 16942430, 6010125, 2201785540) := by decide +kernel
private def ivs_Hi_9_3_26 : List AQInterval := [⟨3,197,2,3388037,3746009,8776183319,8648138115,0⟩,⟨3,200,2,3746010,4051905,0,0,0⟩,⟨0,213,2,4051906,4455334,9005617291,8851298230,0⟩,⟨0,218,2,4455335,4770000,0,0,0⟩]
private def mask_Hi_9_3_26 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_9_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (197284, 23266895, 8393994, 3249433795)
  | 3 => (154721, 16942430, 6010125, 2201785540)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_26 : checkProfileFor 0 true 26 9 3 ivs_Hi_9_3_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_26) (mask := mask_Hi_9_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_218.symm)
    (by intro i hi; unfold mask_Hi_9_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_26_0.symm | inr hi => subst hi; exact hst_Hi_9_3_26_3.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_27_0 : statsWU 203 66 30 = (196137, 23032907, 8343898, 3201700243) := by decide +kernel
private theorem hst_Hi_9_3_27_3 : statsWU 189 60 30 = (153760, 16759840, 5971840, 2167093440) := by decide +kernel
private def ivs_Hi_9_3_27 : List AQInterval := [⟨3,199,2,3519108,3921974,4451683319,4324782666,0⟩,⟨0,212,2,3921975,4311142,14806114442,14649129129,0⟩,⟨0,216,2,4311143,4736587,0,0,0⟩,⟨0,221,2,4736588,4770000,0,0,0⟩]
private def mask_Hi_9_3_27 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_9_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (196137, 23032907, 8343898, 3201700243)
  | 3 => (153760, 16759840, 5971840, 2167093440)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_27 : checkProfileFor 0 true 27 9 3 ivs_Hi_9_3_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_27) (mask := mask_Hi_9_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_218.symm)
    (by intro i hi; unfold mask_Hi_9_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_27_0.symm | inr hi => subst hi; exact hst_Hi_9_3_27_3.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_28_0 : statsWU 202 66 30 = (194990, 22800066, 8293802, 3154433520) := by decide +kernel
private theorem hst_Hi_9_3_28_3 : statsWU 188 60 30 = (152799, 16578211, 5933555, 2132765559) := by decide +kernel
private def ivs_Hi_9_3_28 : List AQInterval := [⟨3,201,2,3650179,4089616,127183319,1427217,0⟩,⟨0,213,2,4089617,4439867,8855617291,8701337930,0⟩,⟨0,218,2,4439868,4770000,0,0,0⟩]
private def mask_Hi_9_3_28 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_9_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (194990, 22800066, 8293802, 3154433520)
  | 3 => (152799, 16578211, 5933555, 2132765559)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_28 : checkProfileFor 0 true 28 9 3 ivs_Hi_9_3_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_28) (mask := mask_Hi_9_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_218.symm)
    (by intro i hi; unfold mask_Hi_9_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_28_0.symm | inr hi => subst hi; exact hst_Hi_9_3_28_3.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_29_0 : statsWU 201 66 30 = (193843, 22568372, 8243706, 3107631332) := by decide +kernel
private theorem hst_Hi_9_3_29_3 : statsWU 187 60 30 = (151838, 16397543, 5895270, 2098799975) := by decide +kernel
private def ivs_Hi_9_3_29 : List AQInterval := [⟨3,202,2,3781250,4128114,0,0,0⟩,⟨0,214,2,4128115,4559164,2903620150,2752051108,0⟩,⟨0,219,2,4559165,4770000,0,0,0⟩]
private def mask_Hi_9_3_29 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_9_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (193843, 22568372, 8243706, 3107631332)
  | 3 => (151838, 16397543, 5895270, 2098799975)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_29 : checkProfileFor 0 true 29 9 3 ivs_Hi_9_3_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_29) (mask := mask_Hi_9_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_218.symm)
    (by intro i hi; unfold mask_Hi_9_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_3_29_0.symm | inr hi => subst hi; exact hst_Hi_9_3_29_3.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_30_0 : statsWU 200 66 30 = (192696, 22337825, 8193610, 3061291385) := by decide +kernel
private def ivs_Hi_9_3_30 : List AQInterval := [⟨0,212,2,3912321,4286823,14395114442,14238237907,0⟩,⟨0,216,2,4286824,4672074,4366114442,4211892249,0⟩,⟨0,220,2,4672075,4770000,0,0,0⟩]
private def mask_Hi_9_3_30 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_9_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (192696, 22337825, 8193610, 3061291385)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_30 : checkProfileFor 0 true 30 9 3 ivs_Hi_9_3_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_30) (mask := mask_Hi_9_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Hi_9_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_9_3_30_0.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_31_0 : statsWU 199 66 30 = (191549, 22108425, 8143514, 3015411385) := by decide +kernel
private def ivs_Hi_9_3_31 : List AQInterval := [⟨0,214,2,4043392,4475717,9233614442,9078103984,0⟩,⟨0,218,2,4475718,4770000,0,0,0⟩]
private def mask_Hi_9_3_31 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_9_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (191549, 22108425, 8143514, 3015411385)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_31 : checkProfileFor 0 true 31 9 3 ivs_Hi_9_3_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_31) (mask := mask_Hi_9_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Hi_9_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_9_3_31_0.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_32_0 : statsWU 198 66 30 = (190402, 21880172, 8093418, 2969989038) := by decide +kernel
private def ivs_Hi_9_3_32 : List AQInterval := [⟨0,216,2,4174463,4656830,4072114442,3917970061,0⟩,⟨0,220,2,4656831,4770000,0,0,0⟩]
private def mask_Hi_9_3_32 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_9_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (190402, 21880172, 8093418, 2969989038)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_32 : checkProfileFor 0 true 32 9 3 ivs_Hi_9_3_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_32) (mask := mask_Hi_9_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Hi_9_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_9_3_32_0.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_33_0 : statsWU 197 66 30 = (189255, 21653066, 8043322, 2925022050) := by decide +kernel
private def ivs_Hi_9_3_33 : List AQInterval := [⟨0,217,2,4305534,4750901,0,0,0⟩,⟨0,221,2,4750902,4770000,0,0,0⟩]
private def mask_Hi_9_3_33 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_9_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (189255, 21653066, 8043322, 2925022050)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_33 : checkProfileFor 0 true 33 9 3 ivs_Hi_9_3_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_33) (mask := mask_Hi_9_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Hi_9_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_9_3_33_0.symm)
    (by decide +kernel)

private theorem hst_Hi_9_3_34_0 : statsWU 196 66 30 = (188108, 21427107, 7993226, 2880508127) := by decide +kernel
private def ivs_Hi_9_3_34 : List AQInterval := [⟨0,220,2,4436605,4770000,119608775,0,0⟩]
private def mask_Hi_9_3_34 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_9_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (188108, 21427107, 7993226, 2880508127)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_3_34 : checkProfileFor 0 true 34 9 3 ivs_Hi_9_3_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_3) (ySt := yStLit) (pSt := pSt_Hi_9_3_34) (mask := mask_Hi_9_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Hi_9_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_9_3_34_0.symm)
    (by decide +kernel)

theorem groupHi_9_3_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 9 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_Hi_9_3_6, hpr_Hi_9_3_6⟩
  | 7 => exact ⟨ivs_Hi_9_3_7, hpr_Hi_9_3_7⟩
  | 8 => exact ⟨ivs_Hi_9_3_8, hpr_Hi_9_3_8⟩
  | 9 => exact ⟨ivs_Hi_9_3_9, hpr_Hi_9_3_9⟩
  | 10 => exact ⟨ivs_Hi_9_3_10, hpr_Hi_9_3_10⟩
  | 11 => exact ⟨ivs_Hi_9_3_11, hpr_Hi_9_3_11⟩
  | 12 => exact ⟨ivs_Hi_9_3_12, hpr_Hi_9_3_12⟩
  | 13 => exact ⟨ivs_Hi_9_3_13, hpr_Hi_9_3_13⟩
  | 14 => exact ⟨ivs_Hi_9_3_14, hpr_Hi_9_3_14⟩
  | 15 => exact ⟨ivs_Hi_9_3_15, hpr_Hi_9_3_15⟩
  | 16 => exact ⟨ivs_Hi_9_3_16, hpr_Hi_9_3_16⟩
  | 17 => exact ⟨ivs_Hi_9_3_17, hpr_Hi_9_3_17⟩
  | 18 => exact ⟨ivs_Hi_9_3_18, hpr_Hi_9_3_18⟩
  | 19 => exact ⟨ivs_Hi_9_3_19, hpr_Hi_9_3_19⟩
  | 20 => exact ⟨ivs_Hi_9_3_20, hpr_Hi_9_3_20⟩
  | 21 => exact ⟨ivs_Hi_9_3_21, hpr_Hi_9_3_21⟩
  | 22 => exact ⟨ivs_Hi_9_3_22, hpr_Hi_9_3_22⟩
  | 23 => exact ⟨ivs_Hi_9_3_23, hpr_Hi_9_3_23⟩
  | 24 => exact ⟨ivs_Hi_9_3_24, hpr_Hi_9_3_24⟩
  | 25 => exact ⟨ivs_Hi_9_3_25, hpr_Hi_9_3_25⟩
  | 26 => exact ⟨ivs_Hi_9_3_26, hpr_Hi_9_3_26⟩
  | 27 => exact ⟨ivs_Hi_9_3_27, hpr_Hi_9_3_27⟩
  | 28 => exact ⟨ivs_Hi_9_3_28, hpr_Hi_9_3_28⟩
  | 29 => exact ⟨ivs_Hi_9_3_29, hpr_Hi_9_3_29⟩
  | 30 => exact ⟨ivs_Hi_9_3_30, hpr_Hi_9_3_30⟩
  | 31 => exact ⟨ivs_Hi_9_3_31, hpr_Hi_9_3_31⟩
  | 32 => exact ⟨ivs_Hi_9_3_32, hpr_Hi_9_3_32⟩
  | 33 => exact ⟨ivs_Hi_9_3_33, hpr_Hi_9_3_33⟩
  | 34 => exact ⟨ivs_Hi_9_3_34, hpr_Hi_9_3_34⟩
  | _ + 35 => omega

private def pTbl_Up_10_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB188, yT188)
  | 1 => (yB200, yT200)
  | 3 => (yB226, yT226)
  | 4 => (yB259, yT259)
  | 6 => (yB148, yT148)
  | 8 => (yB283, yT283)
  | 10 => (yB206, yT206)
  | 14 => (yB283, yT283)
  | 15 => (yB187, yT187)
  | 16 => (yB199, yT199)
  | 17 => (yB181, yT181)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_10_5_5_0 : statsWU 225 65 28 = (213237, 27349436, 8920255, 4193349134) := by decide +kernel
private theorem hst_Up_10_5_5_3 : statsWU 211 59 28 = (169360, 20293504, 6482138, 2914826192) := by decide +kernel
private theorem hst_Up_10_5_5_4 : statsWU 205 53 24 = (134625, 15535250, 4621175, 2162699000) := by decide +kernel
private theorem hst_Up_10_5_5_8 : statsWU 190 48 20 = (101703, 10849741, 3135762, 1399228859) := by decide +kernel
private def ivs_Up_10_5_5 : List AQInterval := [⟨3,174,3,630145,1017808,0,0,0⟩,⟨0,186,3,1017809,1271296,2028919535,1797937789,0⟩,⟨8,157,2,1271297,1705779,3236799361,3156288952,0⟩,⟨4,173,2,1705780,2167047,12586241766,12480391641,0⟩,⟨4,178,2,2167048,2645584,2204743845,2102466720,0⟩,⟨0,198,2,2645585,3225611,29140114442,28979335397,0⟩,⟨0,171,0,3225612,4770000,0,0,0⟩]
private def mask_Up_10_5_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_5_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213237, 27349436, 8920255, 4193349134)
  | 3 => (169360, 20293504, 6482138, 2914826192)
  | 4 => (134625, 15535250, 4621175, 2162699000)
  | 8 => (101703, 10849741, 3135762, 1399228859)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_5 : checkProfileFor 3301 true 5 10 5 ivs_Up_10_5_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_5) (mask := mask_Up_10_5_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Up_10_5_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_5_4.symm | inr hi => subst hi; exact hst_Up_10_5_5_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_6_0 : statsWU 224 65 28 = (212135, 27101486, 8873072, 4137560384) := by decide +kernel
private theorem hst_Up_10_5_6_4 : statsWU 204 53 24 = (133875, 15381500, 4594900, 2131180250) := by decide +kernel
private theorem hst_Up_10_5_6_8 : statsWU 189 48 20 = (101094, 10734031, 3116596, 1377243959) := by decide +kernel
private def ivs_Up_10_5_6 : List AQInterval := [⟨0,187,3,761216,1247239,9294902641,9055290909,0⟩,⟨0,190,3,1247240,1435386,0,0,0⟩,⟨8,159,2,1435387,1866516,496299361,416514271,0⟩,⟨4,175,2,1866517,2345227,9211241766,9106284891,0⟩,⟨4,180,2,2345228,2787271,0,0,0⟩,⟨0,199,2,2787272,3322391,23495617291,23337463210,0⟩,⟨0,170,0,3322392,4770000,0,0,0⟩]
private def mask_Up_10_5_6 (i : Nat) : Bool := (i == 0) || ((i == 4) || ((i == 8)))
private def pSt_Up_10_5_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212135, 27101486, 8873072, 4137560384)
  | 4 => (133875, 15381500, 4594900, 2131180250)
  | 8 => (101094, 10734031, 3116596, 1377243959)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_6 : checkProfileFor 3301 true 6 10 5 ivs_Up_10_5_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_6) (mask := mask_Up_10_5_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Up_10_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_6_4.symm | inr hi => subst hi; exact hst_Up_10_5_6_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_7_0 : statsWU 223 65 28 = (211033, 26854638, 8825889, 4082266432) := by decide +kernel
private theorem hst_Up_10_5_7_3 : statsWU 209 59 28 = (167504, 19902816, 6409522, 2832585904) := by decide +kernel
private theorem hst_Up_10_5_7_4 : statsWU 203 53 24 = (133125, 15228500, 4568625, 2099968250) := by decide +kernel
private theorem hst_Up_10_5_7_8 : statsWU 188 48 20 = (100485, 10618930, 3097430, 1355489870) := by decide +kernel
private def ivs_Up_10_5_7 : List AQInterval := [⟨0,189,3,892287,1297673,9512394310,9269417606,0⟩,⟨8,158,2,1297674,1753761,3349297609,3268061881,0⟩,⟨4,173,2,1753762,2150613,12586241766,12480391641,0⟩,⟨4,178,2,2150614,2629870,2204743845,2102466720,0⟩,⟨3,187,2,2629871,3049764,10496688230,10370137334,0⟩,⟨0,168,0,3049765,4770000,0,0,0⟩]
private def mask_Up_10_5_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_5_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211033, 26854638, 8825889, 4082266432)
  | 3 => (167504, 19902816, 6409522, 2832585904)
  | 4 => (133125, 15228500, 4568625, 2099968250)
  | 8 => (100485, 10618930, 3097430, 1355489870)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_7 : checkProfileFor 3301 true 7 10 5 ivs_Up_10_5_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_7) (mask := mask_Up_10_5_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Up_10_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_7_4.symm | inr hi => subst hi; exact hst_Up_10_5_7_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_8_0 : statsWU 222 65 28 = (209931, 26608892, 8778706, 4027465074) := by decide +kernel
private theorem hst_Up_10_5_8_3 : statsWU 208 59 28 = (166576, 19708864, 6373214, 2792049936) := by decide +kernel
private theorem hst_Up_10_5_8_4 : statsWU 202 53 24 = (132375, 15076250, 4542350, 2069061500) := by decide +kernel
private theorem hst_Up_10_5_8_8 : statsWU 187 48 20 = (99876, 10504438, 3078264, 1333965374) := by decide +kernel
private def ivs_Up_10_5_8 : List AQInterval := [⟨0,192,3,1023358,1449345,2900394310,2659167582,0⟩,⟨8,159,2,1449346,1852449,496299361,416514271,0⟩,⟨4,174,2,1852450,2264746,8954743845,8850680220,0⟩,⟨4,179,2,2264747,2680591,2461241766,2358071391,0⟩,⟨3,188,2,2680592,3100519,10982685770,10855029626,0⟩,⟨0,203,2,3100520,3661906,13577617291,13422088174,0⟩,⟨0,170,0,3661907,4770000,0,0,0⟩]
private def mask_Up_10_5_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209931, 26608892, 8778706, 4027465074)
  | 3 => (166576, 19708864, 6373214, 2792049936)
  | 4 => (132375, 15076250, 4542350, 2069061500)
  | 8 => (99876, 10504438, 3078264, 1333965374)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_8 : checkProfileFor 3301 true 8 10 5 ivs_Up_10_5_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_8) (mask := mask_Up_10_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Up_10_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_8_4.symm | inr hi => subst hi; exact hst_Up_10_5_8_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_9_0 : statsWU 221 65 28 = (208829, 26364248, 8731523, 3973154106) := by decide +kernel
private theorem hst_Up_10_5_9_3 : statsWU 207 59 28 = (165648, 19515840, 6336906, 2751900944) := by decide +kernel
private theorem hst_Up_10_5_9_4 : statsWU 201 53 24 = (131625, 14924750, 4516075, 2038458500) := by decide +kernel
private theorem hst_Up_10_5_9_8 : statsWU 186 48 20 = (99267, 10390555, 3059098, 1312669253) := by decide +kernel
private def ivs_Up_10_5_9 : List AQInterval := [⟨0,194,3,1154429,1499624,0,0,0⟩,⟨8,160,2,1499625,1904984,608797609,528287200,0⟩,⟨4,175,2,1904985,2320828,9211241766,9106284891,0⟩,⟨4,180,2,2320829,2726499,2726739693,2622676068,0⟩,⟨3,188,2,2726500,3154108,5846690698,5722350298,0⟩,⟨0,203,2,3154109,3639029,13577617291,13422088174,0⟩,⟨0,169,0,3639030,4770000,0,0,0⟩]
private def mask_Up_10_5_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208829, 26364248, 8731523, 3973154106)
  | 3 => (165648, 19515840, 6336906, 2751900944)
  | 4 => (131625, 14924750, 4516075, 2038458500)
  | 8 => (99267, 10390555, 3059098, 1312669253)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_9 : checkProfileFor 3301 true 9 10 5 ivs_Up_10_5_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_9) (mask := mask_Up_10_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Up_10_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_9_4.symm | inr hi => subst hi; exact hst_Up_10_5_9_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_10_0 : statsWU 220 65 28 = (207727, 26120706, 8684340, 3919331324) := by decide +kernel
private theorem hst_Up_10_5_10_3 : statsWU 206 59 28 = (164720, 19323744, 6300598, 2712137072) := by decide +kernel
private theorem hst_Up_10_5_10_4 : statsWU 200 53 24 = (130875, 14774000, 4489800, 2008157750) := by decide +kernel
private theorem hst_Up_10_5_10_8 : statsWU 185 48 20 = (98658, 10277281, 3039932, 1291600289) := by decide +kernel
private def ivs_Up_10_5_10 : List AQInterval := [⟨0,196,3,1285500,1493875,0,0,0⟩,⟨8,160,2,1493876,1898294,608797609,528287200,0⟩,⟨4,175,2,1898295,2312946,9211241766,9106284891,0⟩,⟨4,180,2,2312947,2718451,2726739693,2622676068,0⟩,⟨3,188,2,2718452,3144446,5846690698,5722350298,0⟩,⟨0,203,2,3144447,3627368,13577617291,13422088174,0⟩,⟨0,168,0,3627369,4770000,0,0,0⟩]
private def mask_Up_10_5_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207727, 26120706, 8684340, 3919331324)
  | 3 => (164720, 19323744, 6300598, 2712137072)
  | 4 => (130875, 14774000, 4489800, 2008157750)
  | 8 => (98658, 10277281, 3039932, 1291600289)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_10 : checkProfileFor 3301 true 10 10 5 ivs_Up_10_5_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_10) (mask := mask_Up_10_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Up_10_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_10_4.symm | inr hi => subst hi; exact hst_Up_10_5_10_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_11_0 : statsWU 219 65 28 = (206625, 25878266, 8637157, 3865994524) := by decide +kernel
private theorem hst_Up_10_5_11_3 : statsWU 205 59 28 = (163792, 19132576, 6264290, 2672756464) := by decide +kernel
private theorem hst_Up_10_5_11_4 : statsWU 199 53 24 = (130125, 14624000, 4463525, 1978157750) := by decide +kernel
private theorem hst_Up_10_5_11_8 : statsWU 184 48 20 = (98049, 10164616, 3020766, 1270757264) := by decide +kernel
private def ivs_Up_10_5_11 : List AQInterval := [⟨8,161,2,1416571,1881941,3721292386,3637884671,0⟩,⟨4,175,2,1881942,2304461,9211241766,9106284891,0⟩,⟨4,179,2,2304462,2656231,2461241766,2358071391,0⟩,⟨3,188,2,2656232,3070341,10982685770,10855029626,0⟩,⟨0,202,2,3070342,3550759,12907120150,12752903515,0⟩,⟨0,208,2,3550760,4053138,4345114442,4190897807,0⟩,⟨0,169,0,4053139,4770000,0,0,0⟩]
private def mask_Up_10_5_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (206625, 25878266, 8637157, 3865994524)
  | 3 => (163792, 19132576, 6264290, 2672756464)
  | 4 => (130125, 14624000, 4463525, 1978157750)
  | 8 => (98049, 10164616, 3020766, 1270757264)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_11 : checkProfileFor 3301 true 11 10 5 ivs_Up_10_5_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_11) (mask := mask_Up_10_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Up_10_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_11_4.symm | inr hi => subst hi; exact hst_Up_10_5_11_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_12_0 : statsWU 218 65 28 = (205523, 25636928, 8589974, 3813141502) := by decide +kernel
private theorem hst_Up_10_5_12_3 : statsWU 204 59 28 = (162864, 18942336, 6227982, 2633757264) := by decide +kernel
private theorem hst_Up_10_5_12_4 : statsWU 198 53 24 = (129375, 14474750, 4437250, 1948457000) := by decide +kernel
private theorem hst_Up_10_5_12_8 : statsWU 183 48 20 = (97440, 10052560, 3001600, 1250138960) := by decide +kernel
private def ivs_Up_10_5_12 : List AQInterval := [⟨8,163,2,1547642,2030576,980792386,898109990,0⟩,⟨4,176,2,2030577,2414579,5579743845,5476573470,0⟩,⟨4,181,2,2414580,2797146,0,0,0⟩,⟨3,189,2,2797147,3188197,6320688230,6195242582,0⟩,⟨0,204,2,3188198,3668401,14263114442,14106272843,0⟩,⟨0,209,2,3668402,4150061,0,0,0⟩,⟨0,169,0,4150062,4770000,0,0,0⟩]
private def mask_Up_10_5_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205523, 25636928, 8589974, 3813141502)
  | 3 => (162864, 18942336, 6227982, 2633757264)
  | 4 => (129375, 14474750, 4437250, 1948457000)
  | 8 => (97440, 10052560, 3001600, 1250138960)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_12 : checkProfileFor 3301 true 12 10 5 ivs_Up_10_5_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_12) (mask := mask_Up_10_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Up_10_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_12_4.symm | inr hi => subst hi; exact hst_Up_10_5_12_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_13_0 : statsWU 217 65 28 = (204421, 25396692, 8542791, 3760770054) := by decide +kernel
private theorem hst_Up_10_5_13_3 : statsWU 203 59 28 = (161936, 18753024, 6191674, 2595137616) := by decide +kernel
private theorem hst_Up_10_5_13_4 : statsWU 197 53 24 = (128625, 14326250, 4410975, 1919054000) := by decide +kernel
private theorem hst_Up_10_5_13_8 : statsWU 182 48 20 = (96831, 9941113, 2982434, 1229744159) := by decide +kernel
private def ivs_Up_10_5_13 : List AQInterval := [⟨8,164,2,1678713,2083470,0,0,0⟩,⟨4,177,2,2083471,2468178,5836241766,5732178141,0⟩,⟨4,181,2,2468179,2788732,0,0,0⟩,⟨3,189,2,2788733,3178276,6320688230,6195242582,0⟩,⟨0,203,2,3178277,3596058,13577617291,13422088174,0⟩,⟨0,208,2,3596059,4074451,0,0,0⟩,⟨0,191,1,4074452,4770000,88781807932,88682059300,0⟩]
private def mask_Up_10_5_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204421, 25396692, 8542791, 3760770054)
  | 3 => (161936, 18753024, 6191674, 2595137616)
  | 4 => (128625, 14326250, 4410975, 1919054000)
  | 8 => (96831, 9941113, 2982434, 1229744159)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_13 : checkProfileFor 3301 true 13 10 5 ivs_Up_10_5_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_13) (mask := mask_Up_10_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Up_10_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_13_4.symm | inr hi => subst hi; exact hst_Up_10_5_13_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_14_0 : statsWU 216 65 28 = (203319, 25157558, 8495608, 3708877976) := by decide +kernel
private theorem hst_Up_10_5_14_3 : statsWU 202 59 28 = (161008, 18564640, 6155366, 2556895664) := by decide +kernel
private theorem hst_Up_10_5_14_4 : statsWU 196 53 24 = (127875, 14178500, 4384700, 1889947250) := by decide +kernel
private def ivs_Up_10_5_14 : List AQInterval := [⟨4,176,2,1809784,2338952,9470739693,9364891156,0⟩,⟨4,180,2,2338953,2721922,0,0,0⟩,⟨3,188,2,2721923,3103906,5846690698,5722350298,0⟩,⟨0,203,2,3103907,3585451,13577617291,13422088174,0⟩,⟨0,208,2,3585452,4064821,0,0,0⟩,⟨0,214,2,4064822,4409942,0,0,0⟩,⟨0,168,0,4409943,4770000,0,0,0⟩]
private def mask_Up_10_5_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203319, 25157558, 8495608, 3708877976)
  | 3 => (161008, 18564640, 6155366, 2556895664)
  | 4 => (127875, 14178500, 4384700, 1889947250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_14 : checkProfileFor 3301 true 14 10 5 ivs_Up_10_5_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_14) (mask := mask_Up_10_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Up_10_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_14_3.symm | inr hi => subst hi; exact hst_Up_10_5_14_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_15_0 : statsWU 215 65 28 = (202217, 24919526, 8448425, 3657463064) := by decide +kernel
private theorem hst_Up_10_5_15_3 : statsWU 201 59 28 = (160080, 18377184, 6119058, 2519029552) := by decide +kernel
private theorem hst_Up_10_5_15_4 : statsWU 195 53 24 = (127125, 14031500, 4358425, 1861135250) := by decide +kernel
private def ivs_Up_10_5_15 : List AQInterval := [⟨4,178,2,1940855,2432970,9983735566,9876112836,0⟩,⟨4,181,2,2432971,2772313,0,0,0⟩,⟨3,189,2,2772314,3158860,6319188230,6193742979,0⟩,⟨0,203,2,3158861,3574988,13576117291,13420588571,0⟩,⟨0,208,2,3574989,4014693,4345114442,4190897807,0⟩,⟨0,213,2,4014694,4351316,0,0,0⟩,⟨0,192,1,4351317,4770000,81004309359,80907185691,0⟩]
private def mask_Up_10_5_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202217, 24919526, 8448425, 3657463064)
  | 3 => (160080, 18377184, 6119058, 2519029552)
  | 4 => (127125, 14031500, 4358425, 1861135250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_15 : checkProfileFor 3301 true 15 10 5 ivs_Up_10_5_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_15) (mask := mask_Up_10_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Up_10_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_15_3.symm | inr hi => subst hi; exact hst_Up_10_5_15_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_16_0 : statsWU 214 65 28 = (201115, 24682596, 8401242, 3606523114) := by decide +kernel
private theorem hst_Up_10_5_16_3 : statsWU 200 59 28 = (159152, 18190656, 6082750, 2481537424) := by decide +kernel
private theorem hst_Up_10_5_16_4 : statsWU 194 53 24 = (126375, 13885250, 4332150, 1832616500) := by decide +kernel
private def ivs_Up_10_5_16 : List AQInterval := [⟨4,179,2,2071926,2551944,6346237626,6240395441,0⟩,⟨4,182,2,2551945,2818711,0,0,0⟩,⟨3,190,2,2818712,3207966,6791685770,6665138844,0⟩,⟨0,204,2,3207967,3627134,14248114442,14091276813,0⟩,⟨0,209,2,3627135,4111770,0,0,0⟩,⟨0,214,2,4111771,4389797,0,0,0⟩,⟨0,218,2,4389798,4548063,0,0,0⟩,⟨0,193,1,4548064,4770000,77698309359,77602060679,0⟩]
private def mask_Up_10_5_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201115, 24682596, 8401242, 3606523114)
  | 3 => (159152, 18190656, 6082750, 2481537424)
  | 4 => (126375, 13885250, 4332150, 1832616500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_16 : checkProfileFor 3301 true 16 10 5 ivs_Up_10_5_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_16) (mask := mask_Up_10_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Up_10_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_16_3.symm | inr hi => subst hi; exact hst_Up_10_5_16_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_17_0 : statsWU 213 65 28 = (200013, 24446768, 8354059, 3556055922) := by decide +kernel
private theorem hst_Up_10_5_17_1 : statsWU 183 63 28 = (159210, 16982400, 6439160, 2134103910) := by decide +kernel
private theorem hst_Up_10_5_17_3 : statsWU 199 59 28 = (158224, 18005056, 6046442, 2444417424) := by decide +kernel
private theorem hst_Up_10_5_17_4 : statsWU 193 53 24 = (125625, 13739750, 4305875, 1804389500) := by decide +kernel
private def ivs_Up_10_5_17 : List AQInterval := [⟨4,181,2,2202997,2711233,2971237626,2866288691,0⟩,⟨3,188,2,2711234,3072232,5840690698,5716351886,0⟩,⟨0,202,2,3072233,3484034,12901120150,12746905103,0⟩,⟨0,207,2,3484035,3937681,3658117291,3505213535,0⟩,⟨0,212,2,3937682,4280977,0,0,0⟩,⟨0,217,2,4280978,4502793,0,0,0⟩,⟨1,171,1,4502794,4770000,50444847798,50371072494,0⟩]
private def mask_Up_10_5_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_10_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200013, 24446768, 8354059, 3556055922)
  | 1 => (159210, 16982400, 6439160, 2134103910)
  | 3 => (158224, 18005056, 6046442, 2444417424)
  | 4 => (125625, 13739750, 4305875, 1804389500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_17 : checkProfileFor 3301 true 17 10 5 ivs_Up_10_5_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_17) (mask := mask_Up_10_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_200.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Up_10_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_17_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_17_3.symm | inr hi => subst hi; exact hst_Up_10_5_17_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_18_0 : statsWU 212 65 28 = (198911, 24212042, 8306876, 3506059284) := by decide +kernel
private theorem hst_Up_10_5_18_3 : statsWU 198 59 28 = (157296, 17820384, 6010134, 2407667696) := by decide +kernel
private theorem hst_Up_10_5_18_4 : statsWU 192 53 24 = (124875, 13595000, 4279600, 1776452750) := by decide +kernel
private theorem hst_Up_10_5_18_14 : statsWU 162 48 20 = (84651, 7840063, 2599114, 866908049) := by decide +kernel
private def ivs_Up_10_5_18 : List AQInterval := [⟨4,182,2,2334068,2801863,0,0,0⟩,⟨3,189,2,2801864,3127849,6290688230,6165250522,0⟩,⟨0,203,2,3127850,3542045,13547617291,13392096114,0⟩,⟨0,208,2,3542046,3985754,4330114442,4175901777,0⟩,⟨0,213,2,3985755,4321547,0,0,0⟩,⟨0,217,2,4321548,4491239,0,0,0⟩,⟨14,156,1,4491240,4770000,13729409886,13690000887,0⟩]
private def mask_Up_10_5_18 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Up_10_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198911, 24212042, 8306876, 3506059284)
  | 3 => (157296, 17820384, 6010134, 2407667696)
  | 4 => (124875, 13595000, 4279600, 1776452750)
  | 14 => (84651, 7840063, 2599114, 866908049)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_18 : checkProfileFor 3301 true 18 10 5 ivs_Up_10_5_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_18) (mask := mask_Up_10_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Up_10_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_18_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_18_4.symm | inr hi => subst hi; exact hst_Up_10_5_18_14.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_19_0 : statsWU 211 65 28 = (197809, 23978418, 8259693, 3456530996) := by decide +kernel
private theorem hst_Up_10_5_19_3 : statsWU 197 59 28 = (156368, 17636640, 5973826, 2371286384) := by decide +kernel
private theorem hst_Up_10_5_19_4 : statsWU 191 53 24 = (124125, 13451000, 4253325, 1748804750) := by decide +kernel
private theorem hst_Up_10_5_19_14 : statsWU 161 48 20 = (84042, 7741405, 2579948, 850925453) := by decide +kernel
private def ivs_Up_10_5_19 : List AQInterval := [⟨4,184,2,2465139,2885884,0,0,0⟩,⟨3,190,2,2885885,3237818,1655690698,1532459516,0⟩,⟨0,204,2,3237819,3662528,7933120150,7780219967,0⟩,⟨0,209,2,3662529,4082439,0,0,0⟩,⟨0,214,2,4082440,4359301,0,0,0⟩,⟨0,218,2,4359302,4508247,0,0,0⟩,⟨14,156,1,4508248,4770000,13729409886,13690000887,0⟩]
private def mask_Up_10_5_19 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Up_10_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (197809, 23978418, 8259693, 3456530996)
  | 3 => (156368, 17636640, 5973826, 2371286384)
  | 4 => (124125, 13451000, 4253325, 1748804750)
  | 14 => (84042, 7741405, 2579948, 850925453)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_19 : checkProfileFor 3301 true 19 10 5 ivs_Up_10_5_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_19) (mask := mask_Up_10_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Up_10_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_19_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_19_4.symm | inr hi => subst hi; exact hst_Up_10_5_19_14.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_20_0 : statsWU 210 65 28 = (196707, 23745896, 8212510, 3407468854) := by decide +kernel
private theorem hst_Up_10_5_20_3 : statsWU 196 59 28 = (155440, 17453824, 5937518, 2335271632) := by decide +kernel
private theorem hst_Up_10_5_20_4 : statsWU 190 53 24 = (123375, 13307750, 4227050, 1721444000) := by decide +kernel
private theorem hst_Up_10_5_20_14 : statsWU 160 48 20 = (83433, 7643356, 2560782, 835139564) := by decide +kernel
private def ivs_Up_10_5_20 : List AQInterval := [⟨4,185,2,2596210,2911444,0,0,0⟩,⟨3,191,2,2911445,3291200,2092188230,1967861725,0⟩,⟨0,205,2,3291201,3718383,8566117291,8411914551,0⟩,⟨0,210,2,3718384,4136082,0,0,0⟩,⟨0,215,2,4136083,4391816,0,0,0⟩,⟨0,218,2,4391817,4493719,0,0,0⟩,⟨0,219,2,4493720,4513191,0,0,0⟩,⟨14,156,1,4513192,4770000,13729409886,13690000887,0⟩]
private def mask_Up_10_5_20 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Up_10_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (196707, 23745896, 8212510, 3407468854)
  | 3 => (155440, 17453824, 5937518, 2335271632)
  | 4 => (123375, 13307750, 4227050, 1721444000)
  | 14 => (83433, 7643356, 2560782, 835139564)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_20 : checkProfileFor 3301 true 20 10 5 ivs_Up_10_5_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_20) (mask := mask_Up_10_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Up_10_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_20_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_20_4.symm | inr hi => subst hi; exact hst_Up_10_5_20_14.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_21_3 : statsWU 195 59 28 = (154512, 17271936, 5901210, 2299621584) := by decide +kernel
private theorem hst_Up_10_5_21_6 : statsWU 234 72 33 = (270640, 36380340, 12594025, 5814445740) := by decide +kernel
private theorem hst_Up_10_5_21_10 : statsWU 225 62 29 = (198900, 25371905, 7998835, 3883700405) := by decide +kernel
private theorem hst_Up_10_5_21_17 : statsWU 225 66 29 = (220020, 28271335, 9360925, 4337063975) := by decide +kernel
private def ivs_Up_10_5_21 : List AQInterval := [⟨3,191,2,2727281,3211928,7058683319,6931092680,0⟩,⟨10,215,2,3211929,3583913,14219605560,14059249320,0⟩,⟨17,219,2,3583914,3977957,13495071241,13321282109,0⟩,⟨6,230,2,3977958,4508401,16850493075,16644783952,0⟩,⟨6,236,2,4508402,4770000,0,0,0⟩]
private def mask_Up_10_5_21 (i : Nat) : Bool := (i == 3) || ((i == 6) || ((i == 10) || ((i == 17))))
private def pSt_Up_10_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (154512, 17271936, 5901210, 2299621584)
  | 6 => (270640, 36380340, 12594025, 5814445740)
  | 10 => (198900, 25371905, 7998835, 3883700405)
  | 17 => (220020, 28271335, 9360925, 4337063975)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_21 : checkProfileFor 3301 true 21 10 5 ivs_Up_10_5_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_21) (mask := mask_Up_10_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_206.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Up_10_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_21_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_21_10.symm | inr hi => subst hi; exact hst_Up_10_5_21_17.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_22_6 : statsWU 233 72 33 = (269280, 36062100, 12529170, 5739977580) := by decide +kernel
private theorem hst_Up_10_5_22_10 : statsWU 224 62 29 = (197880, 25142405, 7956920, 3832062905) := by decide +kernel
private theorem hst_Up_10_5_22_17 : statsWU 224 66 29 = (218880, 28014835, 9311270, 4279351475) := by decide +kernel
private def ivs_Up_10_5_22 : List AQInterval := [⟨10,212,2,2858352,3240218,23896102851,23732110091,0⟩,⟨10,216,2,3240219,3698330,9110608274,8952681674,0⟩,⟨17,221,2,3698331,4154929,8365071241,8192639849,0⟩,⟨6,232,2,4154930,4693708,10730493075,10526403712,0⟩,⟨6,238,2,4693709,4770000,0,0,0⟩]
private def mask_Up_10_5_22 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Up_10_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (269280, 36062100, 12529170, 5739977580)
  | 10 => (197880, 25142405, 7956920, 3832062905)
  | 17 => (218880, 28014835, 9311270, 4279351475)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_22 : checkProfileFor 3301 true 22 10 5 ivs_Up_10_5_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_22) (mask := mask_Up_10_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_206.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Up_10_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_22_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_22_10.symm | inr hi => subst hi; exact hst_Up_10_5_22_17.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_23_6 : statsWU 232 72 33 = (267920, 35745220, 12464315, 5666144540) := by decide +kernel
private theorem hst_Up_10_5_23_10 : statsWU 223 62 29 = (196860, 24913925, 7915005, 3780883385) := by decide +kernel
private theorem hst_Up_10_5_23_16 : statsWU 223 63 29 = (202125, 25627525, 8246700, 3891312425) := by decide +kernel
private def ivs_Up_10_5_23 : List AQInterval := [⟨10,214,2,2989423,3431356,19306102851,19143324911,0⟩,⟨16,218,2,3431357,3879618,6629599645,6468903970,0⟩,⟨6,229,2,3879619,4351795,23871989630,23663054485,0⟩,⟨6,234,2,4351796,4770000,4610493075,4408023472,0⟩]
private def mask_Up_10_5_23 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Up_10_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (267920, 35745220, 12464315, 5666144540)
  | 10 => (196860, 24913925, 7915005, 3780883385)
  | 16 => (202125, 25627525, 8246700, 3891312425)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_23 : checkProfileFor 3301 true 23 10 5 ivs_Up_10_5_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_23) (mask := mask_Up_10_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_206.symm | inr hi => subst hi; exact hyWU_199.symm)
    (by intro i hi; unfold mask_Up_10_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_23_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_23_10.symm | inr hi => subst hi; exact hst_Up_10_5_23_16.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_24_6 : statsWU 231 72 33 = (266560, 35429700, 12399460, 5592943900) := by decide +kernel
private theorem hst_Up_10_5_24_10 : statsWU 222 62 29 = (195840, 24686465, 7873090, 3730159805) := by decide +kernel
private theorem hst_Up_10_5_24_17 : statsWU 222 66 29 = (216600, 27505255, 9211960, 4165459775) := by decide +kernel
private def ivs_Up_10_5_24 : List AQInterval := [⟨10,216,2,3120494,3612717,14716102851,14554539731,0⟩,⟨17,220,2,3612718,4075049,7681074211,7510002941,0⟩,⟨6,231,2,4075050,4543330,17751989630,17544674245,0⟩,⟨6,237,2,4543331,4770000,0,0,0⟩]
private def mask_Up_10_5_24 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Up_10_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (266560, 35429700, 12399460, 5592943900)
  | 10 => (195840, 24686465, 7873090, 3730159805)
  | 17 => (216600, 27505255, 9211960, 4165459775)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_24 : checkProfileFor 3301 true 24 10 5 ivs_Up_10_5_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_24) (mask := mask_Up_10_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_206.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Up_10_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_24_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_24_10.symm | inr hi => subst hi; exact hst_Up_10_5_24_17.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_25_6 : statsWU 230 72 33 = (265200, 35115540, 12334605, 5520372940) := by decide +kernel
private theorem hst_Up_10_5_25_10 : statsWU 221 62 29 = (194820, 24460025, 7831175, 3679890125) := by decide +kernel
private theorem hst_Up_10_5_25_17 : statsWU 221 66 29 = (215460, 27252175, 9162305, 4109276015) := by decide +kernel
private def ivs_Up_10_5_25 : List AQInterval := [⟨10,217,2,3251565,3731342,9614605560,9455468110,0⟩,⟨17,221,2,3731343,4126169,8318571241,8146152156,0⟩,⟨6,232,2,4126170,4664104,10701993075,10497911255,0⟩,⟨6,238,2,4664105,4770000,0,0,0⟩]
private def mask_Up_10_5_25 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Up_10_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (265200, 35115540, 12334605, 5520372940)
  | 10 => (194820, 24460025, 7831175, 3679890125)
  | 17 => (215460, 27252175, 9162305, 4109276015)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_25 : checkProfileFor 3301 true 25 10 5 ivs_Up_10_5_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_25) (mask := mask_Up_10_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_206.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Up_10_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_25_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_25_10.symm | inr hi => subst hi; exact hst_Up_10_5_25_17.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_26_6 : statsWU 229 72 33 = (263840, 34802740, 12269750, 5448428940) := by decide +kernel
private theorem hst_Up_10_5_26_10 : statsWU 220 62 29 = (193800, 24234605, 7789260, 3630072305) := by decide +kernel
private theorem hst_Up_10_5_26_17 : statsWU 220 66 29 = (214320, 27000235, 9112650, 4053597275) := by decide +kernel
private def ivs_Up_10_5_26 : List AQInterval := [⟨10,219,2,3382636,3827196,10607600148,10446051320,0⟩,⟨17,222,2,3827197,4238396,2536074211,2366364651,0⟩,⟨6,233,2,4238397,4718064,11600489630,11394802342,0⟩,⟨6,239,2,4718065,4770000,0,0,0⟩]
private def mask_Up_10_5_26 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Up_10_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (263840, 34802740, 12269750, 5448428940)
  | 10 => (193800, 24234605, 7789260, 3630072305)
  | 17 => (214320, 27000235, 9112650, 4053597275)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_26 : checkProfileFor 3301 true 26 10 5 ivs_Up_10_5_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_26) (mask := mask_Up_10_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_206.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Up_10_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_26_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_5_26_10.symm | inr hi => subst hi; exact hst_Up_10_5_26_17.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_27_6 : statsWU 228 72 33 = (262480, 34491300, 12204895, 5377109180) := by decide +kernel
private theorem hst_Up_10_5_27_15 : statsWU 219 65 29 = (208125, 26066870, 8729365, 3894107180) := by decide +kernel
private def ivs_Up_10_5_27 : List AQInterval := [⟨15,220,2,3513707,3972952,11881076806,11709924151,0⟩,⟨6,230,2,3972953,4446420,16725993075,16520316903,0⟩,⟨6,236,2,4446421,4770000,6405986195,6200310023,0⟩]
private def mask_Up_10_5_27 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Up_10_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (262480, 34491300, 12204895, 5377109180)
  | 15 => (208125, 26066870, 8729365, 3894107180)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_27 : checkProfileFor 3301 true 27 10 5 ivs_Up_10_5_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_27) (mask := mask_Up_10_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Up_10_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_27_6.symm | inr hi => subst hi; exact hst_Up_10_5_27_15.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_28_6 : statsWU 227 72 33 = (261120, 34181220, 12140040, 5306410940) := by decide +kernel
private theorem hst_Up_10_5_28_17 : statsWU 218 66 29 = (212040, 26499775, 9013340, 3943745735) := by decide +kernel
private def ivs_Up_10_5_28 : List AQInterval := [⟨17,222,2,3644778,4153839,8810568279,8636843064,0⟩,⟨6,232,2,4153840,4634395,10605993075,10401936663,0⟩,⟨6,238,2,4634396,4770000,285986195,81929783,0⟩]
private def mask_Up_10_5_28 (i : Nat) : Bool := (i == 6) || ((i == 17))
private def pSt_Up_10_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (261120, 34181220, 12140040, 5306410940)
  | 17 => (212040, 26499775, 9013340, 3943745735)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_28 : checkProfileFor 3301 true 28 10 5 ivs_Up_10_5_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_28) (mask := mask_Up_10_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Up_10_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_28_6.symm | inr hi => subst hi; exact hst_Up_10_5_28_17.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_29_6 : statsWU 226 72 33 = (259760, 33872500, 12075185, 5236331500) := by decide +kernel
private theorem hst_Up_10_5_29_17 : statsWU 217 66 29 = (210900, 26251255, 8963685, 3889568375) := by decide +kernel
private def ivs_Up_10_5_29 : List AQInterval := [⟨17,223,2,3775849,4269630,3061071241,2890043641,0⟩,⟨6,234,2,4269631,4749065,12321986195,12114744255,0⟩,⟨6,239,2,4749066,4770000,0,0,0⟩]
private def mask_Up_10_5_29 (i : Nat) : Bool := (i == 6) || ((i == 17))
private def pSt_Up_10_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (259760, 33872500, 12075185, 5236331500)
  | 17 => (210900, 26251255, 8963685, 3889568375)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_29 : checkProfileFor 3301 true 29 10 5 ivs_Up_10_5_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_29) (mask := mask_Up_10_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Up_10_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_29_6.symm | inr hi => subst hi; exact hst_Up_10_5_29_17.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_30_6 : statsWU 225 72 33 = (258400, 33565140, 12010330, 5166868140) := by decide +kernel
private theorem hst_Up_10_5_30_17 : statsWU 216 66 29 = (209760, 26003875, 8914030, 3835886915) := by decide +kernel
private def ivs_Up_10_5_30 : List AQInterval := [⟨17,225,2,3906920,4363253,4198065325,4024388147,0⟩,⟨6,235,2,4363254,4770000,5316989630,5112965375,0⟩]
private def mask_Up_10_5_30 (i : Nat) : Bool := (i == 6) || ((i == 17))
private def pSt_Up_10_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (258400, 33565140, 12010330, 5166868140)
  | 17 => (209760, 26003875, 8914030, 3835886915)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_30 : checkProfileFor 3301 true 30 10 5 ivs_Up_10_5_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_30) (mask := mask_Up_10_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Up_10_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_5_30_6.symm | inr hi => subst hi; exact hst_Up_10_5_30_17.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_31_6 : statsWU 224 72 33 = (257040, 33259140, 11945475, 5098018140) := by decide +kernel
private def ivs_Up_10_5_31 : List AQInterval := [⟨6,232,2,4037991,4534937,18089486195,17880717790,0⟩,⟨6,237,2,4534938,4770000,0,0,0⟩]
private def mask_Up_10_5_31 (i : Nat) : Bool := (i == 6)
private def pSt_Up_10_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (257040, 33259140, 11945475, 5098018140)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_31 : checkProfileFor 3301 true 31 10 5 ivs_Up_10_5_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_31) (mask := mask_Up_10_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Up_10_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_5_31_6.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_32_6 : statsWU 223 72 33 = (255680, 32954500, 11880620, 5029778780) := by decide +kernel
private def ivs_Up_10_5_32 : List AQInterval := [⟨6,234,2,4169062,4721205,11969486195,11762337550,0⟩,⟨6,239,2,4721206,4770000,0,0,0⟩]
private def mask_Up_10_5_32 (i : Nat) : Bool := (i == 6)
private def pSt_Up_10_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (255680, 32954500, 11880620, 5029778780)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_32 : checkProfileFor 3301 true 32 10 5 ivs_Up_10_5_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_32) (mask := mask_Up_10_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Up_10_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_5_32_6.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_33_6 : statsWU 222 72 33 = (254320, 32651220, 11815765, 4962147340) := by decide +kernel
private def ivs_Up_10_5_33 : List AQInterval := [⟨6,236,2,4300133,4770000,13409479356,13199234508,0⟩]
private def mask_Up_10_5_33 (i : Nat) : Bool := (i == 6)
private def pSt_Up_10_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (254320, 32651220, 11815765, 4962147340)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_33 : checkProfileFor 3301 true 33 10 5 ivs_Up_10_5_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_33) (mask := mask_Up_10_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Up_10_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_5_33_6.symm)
    (by decide +kernel)

private theorem hst_Up_10_5_34_6 : statsWU 221 72 33 = (252960, 32349300, 11750910, 4895121100) := by decide +kernel
private def ivs_Up_10_5_34 : List AQInterval := [⟨6,237,2,4431204,4770000,6494482770,6287423450,0⟩]
private def mask_Up_10_5_34 (i : Nat) : Bool := (i == 6)
private def pSt_Up_10_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (252960, 32349300, 11750910, 4895121100)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_5_34 : checkProfileFor 3301 true 34 10 5 ivs_Up_10_5_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_5) (ySt := yStLit) (pSt := pSt_Up_10_5_34) (mask := mask_Up_10_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Up_10_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_5_34_6.symm)
    (by decide +kernel)

theorem groupUp_10_5_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 10 5 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_Up_10_5_5, hpr_Up_10_5_5⟩
  | 6 => exact ⟨ivs_Up_10_5_6, hpr_Up_10_5_6⟩
  | 7 => exact ⟨ivs_Up_10_5_7, hpr_Up_10_5_7⟩
  | 8 => exact ⟨ivs_Up_10_5_8, hpr_Up_10_5_8⟩
  | 9 => exact ⟨ivs_Up_10_5_9, hpr_Up_10_5_9⟩
  | 10 => exact ⟨ivs_Up_10_5_10, hpr_Up_10_5_10⟩
  | 11 => exact ⟨ivs_Up_10_5_11, hpr_Up_10_5_11⟩
  | 12 => exact ⟨ivs_Up_10_5_12, hpr_Up_10_5_12⟩
  | 13 => exact ⟨ivs_Up_10_5_13, hpr_Up_10_5_13⟩
  | 14 => exact ⟨ivs_Up_10_5_14, hpr_Up_10_5_14⟩
  | 15 => exact ⟨ivs_Up_10_5_15, hpr_Up_10_5_15⟩
  | 16 => exact ⟨ivs_Up_10_5_16, hpr_Up_10_5_16⟩
  | 17 => exact ⟨ivs_Up_10_5_17, hpr_Up_10_5_17⟩
  | 18 => exact ⟨ivs_Up_10_5_18, hpr_Up_10_5_18⟩
  | 19 => exact ⟨ivs_Up_10_5_19, hpr_Up_10_5_19⟩
  | 20 => exact ⟨ivs_Up_10_5_20, hpr_Up_10_5_20⟩
  | 21 => exact ⟨ivs_Up_10_5_21, hpr_Up_10_5_21⟩
  | 22 => exact ⟨ivs_Up_10_5_22, hpr_Up_10_5_22⟩
  | 23 => exact ⟨ivs_Up_10_5_23, hpr_Up_10_5_23⟩
  | 24 => exact ⟨ivs_Up_10_5_24, hpr_Up_10_5_24⟩
  | 25 => exact ⟨ivs_Up_10_5_25, hpr_Up_10_5_25⟩
  | 26 => exact ⟨ivs_Up_10_5_26, hpr_Up_10_5_26⟩
  | 27 => exact ⟨ivs_Up_10_5_27, hpr_Up_10_5_27⟩
  | 28 => exact ⟨ivs_Up_10_5_28, hpr_Up_10_5_28⟩
  | 29 => exact ⟨ivs_Up_10_5_29, hpr_Up_10_5_29⟩
  | 30 => exact ⟨ivs_Up_10_5_30, hpr_Up_10_5_30⟩
  | 31 => exact ⟨ivs_Up_10_5_31, hpr_Up_10_5_31⟩
  | 32 => exact ⟨ivs_Up_10_5_32, hpr_Up_10_5_32⟩
  | 33 => exact ⟨ivs_Up_10_5_33, hpr_Up_10_5_33⟩
  | 34 => exact ⟨ivs_Up_10_5_34, hpr_Up_10_5_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
