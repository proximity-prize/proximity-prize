import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Lo_4_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (yB156, yT156)
  | 5 => (yB226, yT226)
  | 7 => (yB175, yT175)
  | 9 => (yB253, yT253)
  | 58 => (yB165, yT165)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo_4_1_3_2 : statsWU 214 71 33 = (238017, 29544827, 10906469, 4332869645) := by decide +kernel
private theorem hst_Lo_4_1_3_5 : statsWU 207 59 28 = (165648, 19515840, 6336906, 2751900944) := by decide +kernel
private theorem hst_Lo_4_1_3_9 : statsWU 192 54 24 = (128650, 14036025, 4483450, 1835247275) := by decide +kernel
private def ivs_Lo_4_1_3 : List AQInterval := [⟨5,173,7,390659,553763,23063085349,22697679800,0⟩,⟨5,176,7,553764,631052,0,0,0⟩,⟨5,179,7,631053,696017,0,0,0⟩,⟨5,181,7,696018,734065,0,0,0⟩,⟨9,168,6,734066,824907,459403366,222494013,0⟩,⟨5,181,6,824908,886108,32271225321,31960474762,0⟩,⟨5,184,6,886109,959669,35519206729,35200752782,0⟩,⟨5,186,6,959670,1041804,5307231555,5001632071,0⟩,⟨5,189,6,1041805,1113376,8523212906,8209890581,0⟩,⟨5,191,6,1113377,1161452,0,0,0⟩,⟨5,186,5,1161453,1243752,56187357024,55926518893,0⟩,⟨5,189,5,1243753,1345972,60843341504,60575879825,0⟩,⟨2,160,0,1345973,3970000,0,0,0⟩]
private def mask_Lo_4_1_3 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_4_1_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (238017, 29544827, 10906469, 4332869645)
  | 5 => (165648, 19515840, 6336906, 2751900944)
  | 9 => (128650, 14036025, 4483450, 1835247275)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_3 : checkProfileFor 2550 false 3 4 1 ivs_Lo_4_1_3 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_3) (mask := mask_Lo_4_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_253.symm)
    (by intro i hi; unfold mask_Lo_4_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_1_3_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_1_3_5.symm | inr hi => subst hi; exact hst_Lo_4_1_3_9.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_4_2 : statsWU 213 71 33 = (236691, 29261063, 10844062, 4272144149) := by decide +kernel
private theorem hst_Lo_4_1_4_5 : statsWU 206 59 28 = (164720, 19323744, 6300598, 2712137072) := by decide +kernel
private theorem hst_Lo_4_1_4_9 : statsWU 191 54 24 = (127875, 13887225, 4455825, 1806677675) := by decide +kernel
private def ivs_Lo_4_1_4 : List AQInterval := [⟨5,178,7,521730,643993,25187049540,24807217011,0⟩,⟨5,179,7,643994,693947,0,0,0⟩,⟨5,181,7,693948,731034,0,0,0⟩,⟨9,167,6,731035,792474,0,0,0⟩,⟨5,180,6,792475,855705,31223231555,30915059908,0⟩,⟨5,183,6,855706,934712,34243212906,33927337871,0⟩,⟨5,185,6,934713,1012032,4319237804,4016217232,0⟩,⟨5,188,6,1012033,1088973,7331219104,7020475691,0⟩,⟨5,190,6,1088974,1137235,0,0,0⟩,⟨5,192,6,1137236,1179083,0,0,0⟩,⟨9,176,5,1179084,1255364,22679491849,22475504912,0⟩,⟨9,178,5,1255365,1342155,895504999,698900674,0⟩,⟨2,204,6,1342156,1414278,27610926106,27181849697,0⟩,⟨2,206,6,1414279,1467649,32990909231,32554599482,0⟩,⟨2,159,0,1467650,3970000,0,0,0⟩]
private def mask_Lo_4_1_4 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_4_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (236691, 29261063, 10844062, 4272144149)
  | 5 => (164720, 19323744, 6300598, 2712137072)
  | 9 => (127875, 13887225, 4455825, 1806677675)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_4 : checkProfileFor 2550 false 4 4 1 ivs_Lo_4_1_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_4) (mask := mask_Lo_4_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_253.symm)
    (by intro i hi; unfold mask_Lo_4_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_1_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_1_4_5.symm | inr hi => subst hi; exact hst_Lo_4_1_4_9.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_5_2 : statsWU 212 71 33 = (235365, 28978625, 10781655, 4211984855) := by decide +kernel
private theorem hst_Lo_4_1_5_5 : statsWU 205 59 28 = (163792, 19132576, 6264290, 2672756464) := by decide +kernel
private theorem hst_Lo_4_1_5_9 : statsWU 190 54 24 = (127100, 13739200, 4428200, 1778404900) := by decide +kernel
private def ivs_Lo_4_1_5 : List AQInterval := [⟨5,183,7,652801,756184,0,0,0⟩,⟨9,168,6,756185,820167,423403366,186497586,0⟩,⟨5,181,6,820168,881557,32091225321,31780492627,0⟩,⟨5,183,6,881558,932582,34031212906,33715358912,0⟩,⟨5,185,6,932583,1009687,4295237804,3992219614,0⟩,⟨5,188,6,1009688,1086730,7223219104,6912486410,0⟩,⟨5,190,6,1086731,1134799,0,0,0⟩,⟨5,192,6,1134800,1175691,0,0,0⟩,⟨9,176,5,1175692,1252158,22655491849,22451507294,0⟩,⟨9,178,5,1252159,1305530,24927483146,24719818004,0⟩,⟨2,203,6,1305531,1378918,24458934600,24033543145,0⟩,⟨2,205,6,1378919,1438265,29534917649,29102292854,0⟩,⟨2,207,6,1438266,1505409,0,0,0⟩,⟨2,210,6,1505410,1593613,0,0,0⟩,⟨2,213,6,1593614,1674074,0,0,0⟩,⟨2,159,0,1674075,3970000,0,0,0⟩]
private def mask_Lo_4_1_5 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_4_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (235365, 28978625, 10781655, 4211984855)
  | 5 => (163792, 19132576, 6264290, 2672756464)
  | 9 => (127100, 13739200, 4428200, 1778404900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_5 : checkProfileFor 2550 false 5 4 1 ivs_Lo_4_1_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_5) (mask := mask_Lo_4_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_253.symm)
    (by intro i hi; unfold mask_Lo_4_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_1_5_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_1_5_5.symm | inr hi => subst hi; exact hst_Lo_4_1_5_9.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_6_2 : statsWU 211 71 33 = (234039, 28697513, 10719248, 4152389111) := by decide +kernel
private theorem hst_Lo_4_1_6_5 : statsWU 204 59 28 = (162864, 18942336, 6227982, 2633757264) := by decide +kernel
private theorem hst_Lo_4_1_6_7 : statsWU 204 67 30 = (202027, 23872759, 8711775, 3336267399) := by decide +kernel
private theorem hst_Lo_4_1_6_9 : statsWU 189 54 24 = (126325, 13591950, 4400575, 1750427400) := by decide +kernel
private def ivs_Lo_4_1_6 : List AQInterval := [⟨9,171,6,783872,894163,2115387609,1872058369,0⟩,⟨5,184,6,894164,952526,34679206729,34360836152,0⟩,⟨5,186,6,952527,1034831,5167231555,4861645966,0⟩,⟨5,189,6,1034832,1106826,8047212906,7733937824,0⟩,⟨5,191,6,1106827,1153843,0,0,0⟩,⟨5,193,6,1153844,1188994,0,0,0⟩,⟨9,176,5,1188995,1249008,22611491849,22407511661,0⟩,⟨9,178,5,1249009,1301272,24819483146,24611828723,0⟩,⟨7,198,6,1301273,1377253,0,0,0⟩,⟨2,205,6,1377254,1433919,28670917649,28238378606,0⟩,⟨2,207,6,1433920,1500957,0,0,0⟩,⟨2,209,6,1500958,1561565,0,0,0⟩,⟨2,212,6,1561566,1643323,0,0,0⟩,⟨2,214,6,1643324,1694166,0,0,0⟩,⟨2,206,5,1694167,1807188,60751108610,60391197144,0⟩,⟨2,159,0,1807189,3970000,0,0,0⟩]
private def mask_Lo_4_1_6 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_4_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (234039, 28697513, 10719248, 4152389111)
  | 5 => (162864, 18942336, 6227982, 2633757264)
  | 7 => (202027, 23872759, 8711775, 3336267399)
  | 9 => (126325, 13591950, 4400575, 1750427400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_6 : checkProfileFor 2550 false 6 4 1 ivs_Lo_4_1_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_6) (mask := mask_Lo_4_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_253.symm)
    (by intro i hi; unfold mask_Lo_4_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_1_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_1_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_1_6_7.symm | inr hi => subst hi; exact hst_Lo_4_1_6_9.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_7_2 : statsWU 210 71 33 = (232713, 28417727, 10656841, 4093354265) := by decide +kernel
private theorem hst_Lo_4_1_7_5 : statsWU 203 59 28 = (161936, 18753024, 6191674, 2595137616) := by decide +kernel
private theorem hst_Lo_4_1_7_7 : statsWU 203 67 30 = (200849, 23632447, 8659602, 3287243751) := by decide +kernel
private theorem hst_Lo_4_1_7_9 : statsWU 188 54 24 = (125550, 13445475, 4372950, 1722743625) := by decide +kernel
private def ivs_Lo_4_1_7 : List AQInterval := [⟨5,186,6,914943,1032555,5059231555,4753656685,0⟩,⟨5,188,6,1032556,1082344,6855219104,6544522934,0⟩,⟨5,190,6,1082345,1129974,0,0,0⟩,⟨5,192,6,1129975,1168818,0,0,0⟩,⟨9,175,5,1168819,1210933,21499496221,21297362083,0⟩,⟨9,177,5,1210934,1274200,23595487490,23389679117,0⟩,⟨9,178,5,1274201,1331944,891504999,694901071,0⟩,⟨7,199,6,1331945,1403203,0,0,0⟩,⟨2,206,6,1403204,1455537,29994909231,29558896835,0⟩,⟨2,208,6,1455538,1526855,0,0,0⟩,⟨2,210,6,1526856,1584713,0,0,0⟩,⟨2,212,6,1584714,1638385,0,0,0⟩,⟨2,214,6,1638386,1687992,0,0,0⟩,⟨7,201,5,1687993,1796597,32139223791,31827878923,0⟩,⟨2,209,5,1796598,1931813,22883122826,22532613511,0⟩,⟨2,213,5,1931814,2062598,35115094514,34752131309,0⟩,⟨2,159,0,2062599,3970000,0,0,0⟩]
private def mask_Lo_4_1_7 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_4_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (232713, 28417727, 10656841, 4093354265)
  | 5 => (161936, 18753024, 6191674, 2595137616)
  | 7 => (200849, 23632447, 8659602, 3287243751)
  | 9 => (125550, 13445475, 4372950, 1722743625)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_7 : checkProfileFor 2550 false 7 4 1 ivs_Lo_4_1_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_7) (mask := mask_Lo_4_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_253.symm)
    (by intro i hi; unfold mask_Lo_4_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_1_7_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_1_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_1_7_7.symm | inr hi => subst hi; exact hst_Lo_4_1_7_9.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_8_2 : statsWU 209 71 33 = (231387, 28139267, 10594434, 4034877665) := by decide +kernel
private theorem hst_Lo_4_1_8_5 : statsWU 202 59 28 = (161008, 18564640, 6155366, 2556895664) := by decide +kernel
private theorem hst_Lo_4_1_8_7 : statsWU 202 67 30 = (199671, 23393313, 8607429, 3238699549) := by decide +kernel
private theorem hst_Lo_4_1_8_9 : statsWU 187 54 24 = (124775, 13299775, 4345325, 1695352025) := by decide +kernel
private def ivs_Lo_4_1_8 : List AQInterval := [⟨5,191,6,1046014,1138830,9099200575,8780925675,0⟩,⟨5,192,6,1138831,1165275,0,0,0⟩,⟨9,175,5,1165276,1206204,21427496221,21225369229,0⟩,⟨9,176,5,1206205,1240456,22431491849,22227529526,0⟩,⟨9,177,5,1240457,1269874,23443487490,23237694203,0⟩,⟨9,178,5,1269875,1328293,879504999,682902262,0⟩,⟨7,199,6,1328294,1397438,0,0,0⟩,⟨2,206,6,1397439,1450875,28710909231,28275024272,0⟩,⟨2,208,6,1450876,1521655,0,0,0⟩,⟨2,210,6,1521656,1578722,0,0,0⟩,⟨2,212,6,1578723,1631388,0,0,0⟩,⟨2,214,6,1631389,1679757,0,0,0⟩,⟨7,201,5,1679758,1792969,31731223791,31419919417,0⟩,⟨2,209,5,1792970,1928288,22551122826,22200646462,0⟩,⟨2,213,5,1928289,2060129,34431094514,34068199196,0⟩,⟨2,217,5,2060130,2220883,179101546,0,0⟩,⟨2,159,0,2220884,3970000,0,0,0⟩]
private def mask_Lo_4_1_8 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_4_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (231387, 28139267, 10594434, 4034877665)
  | 5 => (161008, 18564640, 6155366, 2556895664)
  | 7 => (199671, 23393313, 8607429, 3238699549)
  | 9 => (124775, 13299775, 4345325, 1695352025)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_8 : checkProfileFor 2550 false 8 4 1 ivs_Lo_4_1_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_8) (mask := mask_Lo_4_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_253.symm)
    (by intro i hi; unfold mask_Lo_4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_1_8_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_1_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_1_8_7.symm | inr hi => subst hi; exact hst_Lo_4_1_8_9.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_9_2 : statsWU 208 71 33 = (230061, 27862133, 10532027, 3976956659) := by decide +kernel
private theorem hst_Lo_4_1_9_7 : statsWU 201 67 30 = (198493, 23155357, 8555256, 3190632437) := by decide +kernel
private theorem hst_Lo_4_1_9_9 : statsWU 186 54 24 = (124000, 13154850, 4317700, 1668251050) := by decide +kernel
private def ivs_Lo_4_1_9 : List AQInterval := [⟨9,177,5,1177085,1265561,23239487490,23033714450,0⟩,⟨9,178,5,1265562,1323302,855504999,658904644,0⟩,⟨9,180,5,1323303,1390962,2827496221,2627215279,0⟩,⟨2,206,6,1390963,1445375,27266909231,26831167589,0⟩,⟨2,207,6,1445376,1483876,0,0,0⟩,⟨2,209,6,1483877,1544802,0,0,0⟩,⟨2,211,6,1544803,1598653,0,0,0⟩,⟨2,213,6,1598654,1647918,0,0,0⟩,⟨7,200,5,1647919,1752744,28895230150,28586731772,0⟩,⟨7,203,5,1752745,1853731,35971211155,35654469469,0⟩,⟨2,211,5,1853732,1995726,27851108610,27494462469,0⟩,⟨2,215,5,1995727,2149404,0,0,0⟩,⟨2,219,5,2149405,2272520,5643087515,5280270803,0⟩,⟨2,209,4,2272521,2463442,91663284050,91369954248,0⟩,⟨2,159,0,2463443,3970000,0,0,0⟩]
private def mask_Lo_4_1_9 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 9)))
private def pSt_Lo_4_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (230061, 27862133, 10532027, 3976956659)
  | 7 => (198493, 23155357, 8555256, 3190632437)
  | 9 => (124000, 13154850, 4317700, 1668251050)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_9 : checkProfileFor 2550 false 9 4 1 ivs_Lo_4_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_9) (mask := mask_Lo_4_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_253.symm)
    (by intro i hi; unfold mask_Lo_4_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_1_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_1_9_7.symm | inr hi => subst hi; exact hst_Lo_4_1_9_9.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_10_2 : statsWU 207 71 33 = (228735, 27586325, 10469620, 3919588595) := by decide +kernel
private theorem hst_Lo_4_1_10_5 : statsWU 200 59 28 = (159152, 18190656, 6082750, 2481537424) := by decide +kernel
private theorem hst_Lo_4_1_10_7 : statsWU 200 67 30 = (197315, 22918579, 8503083, 3143040059) := by decide +kernel
private def ivs_Lo_4_1_10 : List AQInterval := [⟨7,201,6,1308156,1435565,307049634,0,0⟩,⟨2,207,6,1435566,1475786,0,0,0⟩,⟨5,195,5,1475787,1555557,10027362226,9773170669,0⟩,⟨5,197,5,1555558,1616953,12747351835,12488765091,0⟩,⟨5,199,5,1616954,1681012,0,0,0⟩,⟨7,201,5,1681013,1785437,30655223791,30344026210,0⟩,⟨7,204,5,1785438,1878782,37447204881,37127825924,0⟩,⟨2,211,5,1878783,1992935,27167108610,26810530356,0⟩,⟨2,214,5,1992936,2110641,0,0,0⟩,⟨2,218,5,2110642,2244491,1815094514,1455436334,0⟩,⟨2,222,5,2244492,2352847,0,0,0⟩,⟨2,211,4,2352848,2566370,58183295401,57897794836,0⟩,⟨2,159,0,2566371,3970000,0,0,0⟩]
private def mask_Lo_4_1_10 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_4_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (228735, 27586325, 10469620, 3919588595)
  | 5 => (159152, 18190656, 6082750, 2481537424)
  | 7 => (197315, 22918579, 8503083, 3143040059)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_10 : checkProfileFor 2550 false 10 4 1 ivs_Lo_4_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_10) (mask := mask_Lo_4_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Lo_4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_1_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_1_10_5.symm | inr hi => subst hi; exact hst_Lo_4_1_10_7.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_11_2 : statsWU 206 71 33 = (227409, 27311843, 10407213, 3862770821) := by decide +kernel
private theorem hst_Lo_4_1_11_5 : statsWU 199 59 28 = (158224, 18005056, 6046442, 2444417424) := by decide +kernel
private theorem hst_Lo_4_1_11_7 : statsWU 199 67 30 = (196137, 22682979, 8450910, 3095920059) := by decide +kernel
private def ivs_Lo_4_1_11 : List AQInterval := [⟨2,210,6,1439227,1553190,0,0,0⟩,⟨5,197,5,1553191,1613951,12543351835,12284785338,0⟩,⟨5,199,5,1613952,1677268,0,0,0⟩,⟨7,200,5,1677269,1742981,27819230150,27510838565,0⟩,⟨7,202,5,1742982,1815355,32123217459,31809360375,0⟩,⟨2,209,5,1815356,1917231,21067122826,20716793749,0⟩,⟨2,212,5,1917232,2022107,29035101546,28675533485,0⟩,⟨2,215,5,2022108,2142337,0,0,0⟩,⟨2,219,5,2142338,2267716,3703087515,3340463348,0⟩,⟨2,222,5,2267717,2348970,0,0,0⟩,⟨2,211,4,2348971,2553707,57879295401,57593825008,0⟩,⟨2,216,4,2553708,2798623,35131289714,34845819321,0⟩,⟨2,159,0,2798624,3970000,0,0,0⟩]
private def mask_Lo_4_1_11 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_4_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (227409, 27311843, 10407213, 3862770821)
  | 5 => (158224, 18005056, 6046442, 2444417424)
  | 7 => (196137, 22682979, 8450910, 3095920059)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_11 : checkProfileFor 2550 false 11 4 1 ivs_Lo_4_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_11) (mask := mask_Lo_4_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Lo_4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_1_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_1_11_5.symm | inr hi => subst hi; exact hst_Lo_4_1_11_7.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_12_2 : statsWU 205 71 33 = (226083, 27038687, 10344806, 3806500685) := by decide +kernel
private theorem hst_Lo_4_1_12_5 : statsWU 198 59 28 = (157296, 17820384, 6010134, 2407667696) := by decide +kernel
private theorem hst_Lo_4_1_12_7 : statsWU 198 67 30 = (194959, 22448557, 8398737, 3049270081) := by decide +kernel
private def ivs_Lo_4_1_12 : List AQInterval := [⟨5,198,5,1570298,1635385,13523346661,13262628821,0⟩,⟨5,199,5,1635386,1673468,0,0,0⟩,⟨7,200,5,1673469,1736827,27135230150,26826906452,0⟩,⟨7,202,5,1736828,1811303,31215217459,30901450494,0⟩,⟨2,209,5,1811304,1913268,20383122826,20032861636,0⟩,⟨2,212,5,1913269,2018836,28003101546,27643635911,0⟩,⟨2,215,5,2018837,2138494,0,0,0⟩,⟨2,219,5,2138495,2265188,2539087515,2176578875,0⟩,⟨2,222,5,2265189,2344846,0,0,0⟩,⟨2,211,4,2344847,2550825,57507295401,57221861929,0⟩,⟨2,215,4,2550826,2756260,31359295401,31076457118,0⟩,⟨2,220,4,2756261,2986628,8611289714,8328451431,0⟩,⟨2,159,0,2986629,3970000,0,0,0⟩]
private def mask_Lo_4_1_12 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_4_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (226083, 27038687, 10344806, 3806500685)
  | 5 => (157296, 17820384, 6010134, 2407667696)
  | 7 => (194959, 22448557, 8398737, 3049270081)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_12 : checkProfileFor 2550 false 12 4 1 ivs_Lo_4_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_12) (mask := mask_Lo_4_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Lo_4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_1_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_4_1_12_5.symm | inr hi => subst hi; exact hst_Lo_4_1_12_7.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_13_2 : statsWU 204 71 33 = (224757, 26766857, 10282399, 3750775535) := by decide +kernel
private theorem hst_Lo_4_1_13_7 : statsWU 197 67 30 = (193781, 22215313, 8346564, 3003087769) := by decide +kernel
private def ivs_Lo_4_1_13 : List AQInterval := [⟨7,202,5,1701369,1806568,30183217459,29869552920,0⟩,⟨7,204,5,1806569,1900405,0,0,0⟩,⟨2,212,5,1900406,2015053,26839101546,26479751438,0⟩,⟨2,215,5,2015054,2134403,0,0,0⟩,⟨2,219,5,2134404,2262534,1235087515,872708297,0⟩,⟨2,222,5,2262535,2340254,0,0,0⟩,⟨2,211,4,2340255,2547923,57063295401,56777905996,0⟩,⟨2,215,4,2547924,2753776,30987295401,30704494039,0⟩,⟨2,220,4,2753777,2984541,8239289714,7956488352,0⟩,⟨2,226,4,2984542,3216795,0,0,0⟩,⟨2,159,0,3216796,3970000,0,0,0⟩]
private def mask_Lo_4_1_13 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_4_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (224757, 26766857, 10282399, 3750775535)
  | 7 => (193781, 22215313, 8346564, 3003087769)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_13 : checkProfileFor 2550 false 13 4 1 ivs_Lo_4_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_13) (mask := mask_Lo_4_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Lo_4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_1_13_2.symm | inr hi => subst hi; exact hst_Lo_4_1_13_7.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_14_2 : statsWU 203 71 33 = (223431, 26496353, 10219992, 3695592719) := by decide +kernel
private def ivs_Lo_4_1_14 : List AQInterval := [⟨2,210,5,1832440,1942606,20987115704,20633967133,0⟩,⟨2,213,5,1942607,2041763,27779094514,27416859407,0⟩,⟨2,216,5,2041764,2163415,0,0,0⟩,⟨2,219,5,2163416,2258435,0,0,0⟩,⟨2,222,5,2258436,2334453,0,0,0⟩,⟨2,210,4,2334454,2496994,53379301110,53096543815,0⟩,⟨2,214,4,2496995,2665621,66019278411,65726255093,0⟩,⟨2,218,4,2665622,2865238,40303278411,40012807406,0⟩,⟨2,222,4,2865239,3051743,14487278411,14199369644,0⟩,⟨2,227,4,3051744,3249410,0,0,0⟩,⟨2,159,0,3249411,3970000,0,0,0⟩]
private def mask_Lo_4_1_14 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (223431, 26496353, 10219992, 3695592719)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_14 : checkProfileFor 2550 false 14 4 1 ivs_Lo_4_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_14) (mask := mask_Lo_4_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Lo_4_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_1_14_2.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_15_2 : statsWU 202 71 33 = (222105, 26227175, 10157585, 3640949585) := by decide +kernel
private def ivs_Lo_4_1_15 : List AQInterval := [⟨2,214,5,1963511,2066318,28227087515,27862029341,0⟩,⟨2,217,5,2066319,2190157,0,0,0⟩,⟨2,220,5,2190158,2281276,0,0,0⟩,⟨2,223,5,2281277,2350067,0,0,0⟩,⟨2,211,4,2350068,2540937,55927295401,55642018744,0⟩,⟨2,215,4,2540938,2748718,30019295401,29736590113,0⟩,⟨2,220,4,2748719,2980349,7271289714,6988584426,0⟩,⟨2,225,4,2980350,3174097,0,0,0⟩,⟨2,230,4,3174098,3347548,0,0,0⟩,⟨2,214,3,3347549,3713622,87259465154,87038470737,0⟩,⟨2,160,0,3713623,3970000,0,0,0⟩]
private def mask_Lo_4_1_15 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (222105, 26227175, 10157585, 3640949585)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_15 : checkProfileFor 2550 false 15 4 1 ivs_Lo_4_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_15) (mask := mask_Lo_4_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Lo_4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_1_15_2.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_16_2 : statsWU 201 71 33 = (220779, 25959323, 10095178, 3586843481) := by decide +kernel
private theorem hst_Lo_4_1_16_58 : statsWU 184 69 32 = (188727, 20486180, 8365632, 2599780678) := by decide +kernel
private def ivs_Lo_4_1_16 : List AQInterval := [⟨2,220,5,2094582,2271854,0,0,0⟩,⟨58,197,4,2271855,2443935,43283383276,43034247911,0⟩,⟨58,201,4,2443936,2644381,19607383276,19360597754,0⟩,⟨58,206,4,2644382,2866597,0,0,0⟩,⟨2,223,4,2866598,3080015,16135272798,15844972106,0⟩,⟨58,197,3,3080016,3425829,53327547393,53142569610,0⟩,⟨58,203,3,3425830,3821636,14035547393,13854469341,0⟩,⟨2,160,0,3821637,3970000,0,0,0⟩]
private def mask_Lo_4_1_16 (i : Nat) : Bool := (i == 2) || ((i == 58))
private def pSt_Lo_4_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (220779, 25959323, 10095178, 3586843481)
  | 58 => (188727, 20486180, 8365632, 2599780678)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_16 : checkProfileFor 2550 false 16 4 1 ivs_Lo_4_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_16) (mask := mask_Lo_4_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Lo_4_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_1_16_2.symm | inr hi => subst hi; exact hst_Lo_4_1_16_58.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_17_2 : statsWU 200 71 33 = (219453, 25692797, 10032771, 3533271755) := by decide +kernel
private theorem hst_Lo_4_1_17_7 : statsWU 193 67 30 = (189069, 21294117, 8137872, 2822988061) := by decide +kernel
private def ivs_Lo_4_1_17 : List AQInterval := [⟨2,223,5,2225653,2330629,0,0,0⟩,⟨7,205,4,2330630,2479667,26659391781,26415282833,0⟩,⟨2,214,4,2479668,2657923,62939278411,62646560783,0⟩,⟨2,218,4,2657924,2858812,37563278411,37273079351,0⟩,⟨2,222,4,2858813,3045830,12067278411,11779609829,0⟩,⟨2,227,4,3045831,3237869,0,0,0⟩,⟨2,231,4,3237870,3369066,0,0,0⟩,⟨2,214,3,3369067,3674335,86551465154,86330541006,0⟩,⟨2,220,3,3674336,3970000,44827465154,44610682113,0⟩]
private def mask_Lo_4_1_17 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_4_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (219453, 25692797, 10032771, 3533271755)
  | 7 => (189069, 21294117, 8137872, 2822988061)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_17 : checkProfileFor 2550 false 17 4 1 ivs_Lo_4_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_17) (mask := mask_Lo_4_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Lo_4_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_1_17_2.symm | inr hi => subst hi; exact hst_Lo_4_1_17_7.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_18_2 : statsWU 199 71 33 = (218127, 25427597, 9970364, 3480231755) := by decide +kernel
private theorem hst_Lo_4_1_18_7 : statsWU 192 67 30 = (187891, 21066763, 8085699, 2779108739) := by decide +kernel
private def ivs_Lo_4_1_18 : List AQInterval := [⟨7,206,4,2356724,2523103,28435386664,28189069999,0⟩,⟨2,215,4,2523104,2740260,27899295401,27616800523,0⟩,⟨2,220,4,2740261,2973682,5151289714,4868794836,0⟩,⟨2,225,4,2973683,3163436,0,0,0⟩,⟨2,230,4,3163437,3333446,0,0,0⟩,⟨2,214,3,3333447,3671932,86099465154,85878585867,0⟩,⟨2,219,3,3671933,3970000,40639469411,40424792058,0⟩]
private def mask_Lo_4_1_18 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_4_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (218127, 25427597, 9970364, 3480231755)
  | 7 => (187891, 21066763, 8085699, 2779108739)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_18 : checkProfileFor 2550 false 18 4 1 ivs_Lo_4_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_18) (mask := mask_Lo_4_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Lo_4_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_4_1_18_2.symm | inr hi => subst hi; exact hst_Lo_4_1_18_7.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_19_2 : statsWU 198 71 33 = (216801, 25163723, 9907957, 3427720829) := by decide +kernel
private def ivs_Lo_4_1_19 : List AQInterval := [⟨2,214,4,2487795,2651859,60263278411,59970826376,0⟩,⟨2,218,4,2651860,2853742,35147278411,34857319139,0⟩,⟨2,222,4,2853743,3041080,9899278411,9611825003,0⟩,⟨2,227,4,3041081,3228722,0,0,0⟩,⟨2,231,4,3228723,3357383,0,0,0⟩,⟨2,214,3,3357384,3669568,85575465154,85354637874,0⟩,⟨2,219,3,3669569,3970000,40315469411,40100824215,0⟩]
private def mask_Lo_4_1_19 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (216801, 25163723, 9907957, 3427720829)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_19 : checkProfileFor 2550 false 19 4 1 ivs_Lo_4_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_19) (mask := mask_Lo_4_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Lo_4_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_1_19_2.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_20_2 : statsWU 197 71 33 = (215475, 24901175, 9845550, 3375736325) := by decide +kernel
private def ivs_Lo_4_1_20 : List AQInterval := [⟨2,217,4,2618866,2814112,31183284050,30895956888,0⟩,⟨2,221,4,2814113,3004311,5935284050,5650462752,0⟩,⟨2,226,4,3004312,3189697,0,0,0⟩,⟨2,230,4,3189698,3319062,0,0,0⟩,⟨2,213,3,3319063,3617447,81387469411,81168747819,0⟩,⟨2,218,3,3617448,3970000,36195473685,35982934177,0⟩]
private def mask_Lo_4_1_20 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (215475, 24901175, 9845550, 3375736325)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_20 : checkProfileFor 2550 false 20 4 1 ivs_Lo_4_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_20) (mask := mask_Lo_4_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Lo_4_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_1_20_2.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_21_2 : statsWU 196 71 33 = (214149, 24639953, 9783143, 3324275591) := by decide +kernel
private def ivs_Lo_4_1_21 : List AQInterval := [⟨2,220,4,2749937,2965281,2071289714,1789100526,0⟩,⟨2,225,4,2965282,3149930,0,0,0⟩,⟨2,229,4,3149931,3280556,0,0,0⟩,⟨2,213,3,3280557,3614877,80787469411,80568807369,0⟩,⟨2,218,3,3614878,3970000,35811473685,35598972289,0⟩]
private def mask_Lo_4_1_21 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (214149, 24639953, 9783143, 3324275591)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_21 : checkProfileFor 2550 false 21 4 1 ivs_Lo_4_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_21) (mask := mask_Lo_4_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Lo_4_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_1_21_2.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_22_2 : statsWU 195 71 33 = (212823, 24380057, 9720736, 3273335975) := by decide +kernel
private def ivs_Lo_4_1_22 : List AQInterval := [⟨2,223,4,2881008,3074261,0,0,0⟩,⟨2,228,4,3074262,3241818,0,0,0⟩,⟨2,212,3,3241819,3558853,76667473685,76450917331,0⟩,⟨2,217,3,3558854,3870215,63075465154,62856870999,0⟩,⟨2,223,3,3870216,3970000,21927465154,21712954938,0⟩]
private def mask_Lo_4_1_22 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (212823, 24380057, 9720736, 3273335975)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_22 : checkProfileFor 2550 false 22 4 1 ivs_Lo_4_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_22) (mask := mask_Lo_4_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Lo_4_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_1_22_2.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_23_2 : statsWU 194 71 33 = (211497, 24121487, 9658329, 3222914825) := by decide +kernel
private def ivs_Lo_4_1_23 : List AQInterval := [⟨2,226,4,3012079,3170836,0,0,0⟩,⟨2,230,4,3170837,3290320,0,0,0⟩,⟨2,213,3,3290321,3609649,79331469411,79112951877,0⟩,⟨2,218,3,3609650,3970000,34835473685,34623069157,0⟩]
private def mask_Lo_4_1_23 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (211497, 24121487, 9658329, 3222914825)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_23 : checkProfileFor 2550 false 23 4 1 ivs_Lo_4_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_23) (mask := mask_Lo_4_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Lo_4_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_1_23_2.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_24_2 : statsWU 193 71 33 = (210171, 23864243, 9595922, 3173009489) := by decide +kernel
private def ivs_Lo_4_1_24 : List AQInterval := [⟨2,230,4,3143150,3278085,0,0,0⟩,⟨2,213,3,3278086,3606936,78467469411,78249037629,0⟩,⟨2,218,3,3606937,3968252,34235473685,34023128707,0⟩,⟨2,225,3,3968253,3970000,0,0,0⟩]
private def mask_Lo_4_1_24 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (210171, 23864243, 9595922, 3173009489)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_24 : checkProfileFor 2550 false 24 4 1 ivs_Lo_4_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_24) (mask := mask_Lo_4_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Lo_4_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_1_24_2.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_25_2 : statsWU 192 71 33 = (208845, 23608325, 9533515, 3123617315) := by decide +kernel
private def ivs_Lo_4_1_25 : List AQInterval := [⟨2,213,3,3274221,3604123,77503469411,77285133306,0⟩,⟨2,218,3,3604124,3966054,33551473685,33339196594,0⟩,⟨2,225,3,3966055,3970000,0,0,0⟩]
private def mask_Lo_4_1_25 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (208845, 23608325, 9533515, 3123617315)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_25 : checkProfileFor 2550 false 25 4 1 ivs_Lo_4_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_25) (mask := mask_Lo_4_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Lo_4_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_1_25_2.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_26_2 : statsWU 191 71 33 = (207519, 23353733, 9471108, 3074735651) := by decide +kernel
private def ivs_Lo_4_1_26 : List AQInterval := [⟨2,215,3,3405292,3761042,53131473685,52917253279,0⟩,⟨2,221,3,3761043,3970000,42451460915,42233230809,0⟩]
private def mask_Lo_4_1_26 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (207519, 23353733, 9471108, 3074735651)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_26 : checkProfileFor 2550 false 26 4 1 ivs_Lo_4_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_26) (mask := mask_Lo_4_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Lo_4_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_1_26_2.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_27_2 : statsWU 190 71 33 = (206193, 23100467, 9408701, 3026361845) := by decide +kernel
private def ivs_Lo_4_1_27 : List AQInterval := [⟨2,217,3,3536363,3859099,58231465154,58013351766,0⟩,⟨2,223,3,3859100,3970000,18043465154,17829340425,0⟩]
private def mask_Lo_4_1_27 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (206193, 23100467, 9408701, 3026361845)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_27 : checkProfileFor 2550 false 27 4 1 ivs_Lo_4_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_27) (mask := mask_Lo_4_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Lo_4_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_1_27_2.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_28_2 : statsWU 189 71 33 = (204867, 22848527, 9346294, 2978493245) := by decide +kernel
private def ivs_Lo_4_1_28 : List AQInterval := [⟨2,219,3,3667434,3970000,34003469411,33789450681,0⟩]
private def mask_Lo_4_1_28 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (204867, 22848527, 9346294, 2978493245)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_28 : checkProfileFor 2550 false 28 4 1 ivs_Lo_4_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_28) (mask := mask_Lo_4_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Lo_4_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_1_28_2.symm)
    (by decide +kernel)

private theorem hst_Lo_4_1_29_2 : statsWU 188 71 33 = (203541, 22597913, 9283887, 2931127199) := by decide +kernel
private def ivs_Lo_4_1_29 : List AQInterval := [⟨2,221,3,3798505,3970000,9735473685,9525560332,0⟩]
private def mask_Lo_4_1_29 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_4_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (203541, 22597913, 9283887, 2931127199)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_4_1_29 : checkProfileFor 2550 false 29 4 1 ivs_Lo_4_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_4_1) (ySt := yStLit) (pSt := pSt_Lo_4_1_29) (mask := mask_Lo_4_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_4_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Lo_4_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_4_1_29_2.symm)
    (by decide +kernel)

theorem groupLo_4_1_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 29) :
    ∃ ivs : List AQInterval, checkProfileFor 2550 false d 4 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_Lo_4_1_3, hpr_Lo_4_1_3⟩
  | 4 => exact ⟨ivs_Lo_4_1_4, hpr_Lo_4_1_4⟩
  | 5 => exact ⟨ivs_Lo_4_1_5, hpr_Lo_4_1_5⟩
  | 6 => exact ⟨ivs_Lo_4_1_6, hpr_Lo_4_1_6⟩
  | 7 => exact ⟨ivs_Lo_4_1_7, hpr_Lo_4_1_7⟩
  | 8 => exact ⟨ivs_Lo_4_1_8, hpr_Lo_4_1_8⟩
  | 9 => exact ⟨ivs_Lo_4_1_9, hpr_Lo_4_1_9⟩
  | 10 => exact ⟨ivs_Lo_4_1_10, hpr_Lo_4_1_10⟩
  | 11 => exact ⟨ivs_Lo_4_1_11, hpr_Lo_4_1_11⟩
  | 12 => exact ⟨ivs_Lo_4_1_12, hpr_Lo_4_1_12⟩
  | 13 => exact ⟨ivs_Lo_4_1_13, hpr_Lo_4_1_13⟩
  | 14 => exact ⟨ivs_Lo_4_1_14, hpr_Lo_4_1_14⟩
  | 15 => exact ⟨ivs_Lo_4_1_15, hpr_Lo_4_1_15⟩
  | 16 => exact ⟨ivs_Lo_4_1_16, hpr_Lo_4_1_16⟩
  | 17 => exact ⟨ivs_Lo_4_1_17, hpr_Lo_4_1_17⟩
  | 18 => exact ⟨ivs_Lo_4_1_18, hpr_Lo_4_1_18⟩
  | 19 => exact ⟨ivs_Lo_4_1_19, hpr_Lo_4_1_19⟩
  | 20 => exact ⟨ivs_Lo_4_1_20, hpr_Lo_4_1_20⟩
  | 21 => exact ⟨ivs_Lo_4_1_21, hpr_Lo_4_1_21⟩
  | 22 => exact ⟨ivs_Lo_4_1_22, hpr_Lo_4_1_22⟩
  | 23 => exact ⟨ivs_Lo_4_1_23, hpr_Lo_4_1_23⟩
  | 24 => exact ⟨ivs_Lo_4_1_24, hpr_Lo_4_1_24⟩
  | 25 => exact ⟨ivs_Lo_4_1_25, hpr_Lo_4_1_25⟩
  | 26 => exact ⟨ivs_Lo_4_1_26, hpr_Lo_4_1_26⟩
  | 27 => exact ⟨ivs_Lo_4_1_27, hpr_Lo_4_1_27⟩
  | 28 => exact ⟨ivs_Lo_4_1_28, hpr_Lo_4_1_28⟩
  | 29 => exact ⟨ivs_Lo_4_1_29, hpr_Lo_4_1_29⟩
  | _ + 30 => omega

private def pTbl_Hi_7_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB171, yT171)
  | 1 => (yB180, yT180)
  | 3 => (yB205, yT205)
  | 4 => (yB241, yT241)
  | 6 => (yB131, yT131)
  | 8 => (yB270, yT270)
  | 14 => (yB270, yT270)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_7_3_4_0 : statsWU 226 68 30 = (233337, 30208880, 10226373, 4659303038) := by decide +kernel
private theorem hst_Hi_7_3_4_3 : statsWU 212 62 30 = (186186, 22534303, 7487244, 3257119129) := by decide +kernel
private theorem hst_Hi_7_3_4_4 : statsWU 206 56 26 = (149823, 17470422, 5438601, 2447716662) := by decide +kernel
private def ivs_Hi_7_3_4 : List AQInterval := [⟨4,169,4,511077,800551,3996962949,3782695697,0⟩,⟨3,176,4,800552,943979,8360376468,8110621386,0⟩,⟨3,179,4,943980,1088363,462881404,217176119,0⟩,⟨3,183,4,1088364,1231069,0,0,0⟩,⟨0,196,4,1231070,1377747,13448223217,13136280864,0⟩,⟨0,199,4,1377748,1528345,3921728894,3614561657,0⟩,⟨0,203,4,1528346,1679092,0,0,0⟩,⟨4,182,3,1679093,1948384,6376114209,6221267535,0⟩,⟨0,201,3,1948385,2266370,39672919535,39431974677,0⟩,⟨0,170,0,2266371,4770000,0,0,0⟩]
private def mask_Hi_7_3_4 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_7_3_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (233337, 30208880, 10226373, 4659303038)
  | 3 => (186186, 22534303, 7487244, 3257119129)
  | 4 => (149823, 17470422, 5438601, 2447716662)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_4 : checkProfileFor 0 true 4 7 3 ivs_Hi_7_3_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_4) (mask := mask_Hi_7_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_241.symm)
    (by intro i hi; unfold mask_Hi_7_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_4_3.symm | inr hi => subst hi; exact hst_Hi_7_3_4_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_5_0 : statsWU 225 68 30 = (232128, 29935646, 10172092, 4597552154) := by decide +kernel
private theorem hst_Hi_7_3_5_3 : statsWU 211 62 30 = (185163, 22317427, 7445146, 3211141417) := by decide +kernel
private theorem hst_Hi_7_3_5_4 : statsWU 205 56 26 = (148986, 17298000, 5407560, 2412197730) := by decide +kernel
private def ivs_Hi_7_3_5 : List AQInterval := [⟨4,172,4,642148,901493,0,0,0⟩,⟨3,179,4,901494,1082427,446381404,200680486,0⟩,⟨3,183,4,1082428,1225061,0,0,0⟩,⟨0,196,4,1225062,1370399,13376223217,13064299920,0⟩,⟨0,199,4,1370400,1521697,3882728894,3575571979,0⟩,⟨0,203,4,1521698,1671725,0,0,0⟩,⟨4,182,3,1671726,1942396,6376114209,6221267535,0⟩,⟨4,186,3,1942397,2159827,1705111095,1550264421,0⟩,⟨0,168,0,2159828,4770000,0,0,0⟩]
private def mask_Hi_7_3_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_7_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (232128, 29935646, 10172092, 4597552154)
  | 3 => (185163, 22317427, 7445146, 3211141417)
  | 4 => (148986, 17298000, 5407560, 2412197730)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_5 : checkProfileFor 0 true 5 7 3 ivs_Hi_7_3_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_5) (mask := mask_Hi_7_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_241.symm)
    (by intro i hi; unfold mask_Hi_7_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_5_3.symm | inr hi => subst hi; exact hst_Hi_7_3_5_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_6_0 : statsWU 224 68 30 = (230919, 29663621, 10117811, 4536346529) := by decide +kernel
private theorem hst_Hi_7_3_6_3 : statsWU 210 62 30 = (184140, 22101574, 7403048, 3165596434) := by decide +kernel
private theorem hst_Hi_7_3_6_4 : statsWU 204 56 26 = (148149, 17126415, 5376519, 2377022805) := by decide +kernel
private def ivs_Hi_7_3_6 : List AQInterval := [⟨4,175,4,773219,937632,0,0,0⟩,⟨3,180,4,937633,1114861,648876468,401162363,0⟩,⟨3,183,4,1114862,1219003,0,0,0⟩,⟨0,196,4,1219004,1362786,13284723217,12972824137,0⟩,⟨0,199,4,1362787,1515138,3828728894,3521586271,0⟩,⟨0,202,4,1515139,1631300,0,0,0⟩,⟨4,181,3,1631301,1888063,6037117331,5883599813,0⟩,⟨4,185,3,1888064,2111844,1354114209,1200596691,0⟩,⟨3,193,3,2111845,2335190,10828030501,10638773455,0⟩,⟨0,168,0,2335191,4770000,0,0,0⟩]
private def mask_Hi_7_3_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_7_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (230919, 29663621, 10117811, 4536346529)
  | 3 => (184140, 22101574, 7403048, 3165596434)
  | 4 => (148149, 17126415, 5376519, 2377022805)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_6 : checkProfileFor 0 true 6 7 3 ivs_Hi_7_3_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_6) (mask := mask_Hi_7_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_241.symm)
    (by intro i hi; unfold mask_Hi_7_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_6_3.symm | inr hi => subst hi; exact hst_Hi_7_3_6_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_7_0 : statsWU 223 68 30 = (229710, 29392805, 10063530, 4475683745) := by decide +kernel
private theorem hst_Hi_7_3_7_3 : statsWU 209 62 30 = (183117, 21886744, 7360950, 3120482134) := by decide +kernel
private theorem hst_Hi_7_3_7_4 : statsWU 203 56 26 = (147312, 16955667, 5345478, 2342190213) := by decide +kernel
private theorem hst_Hi_7_3_7_8 : statsWU 188 51 22 = (112815, 12001975, 3704771, 1534846235) := by decide +kernel
private def ivs_Hi_7_3_7 : List AQInterval := [⟨3,183,4,904290,1208007,1281861766,1028143433,0⟩,⟨8,163,3,1208008,1404283,6334195104,6211474861,0⟩,⟨0,200,4,1404284,1543356,4217223217,3907724002,0⟩,⟨0,203,4,1543357,1657037,0,0,0⟩,⟨4,181,3,1657038,1881355,6037117331,5883599813,0⟩,⟨4,185,3,1881356,2105817,1354114209,1200596691,0⟩,⟨3,193,3,2105818,2327525,10826530501,10637273852,0⟩,⟨0,207,3,2327526,2577450,25155919535,24918816843,0⟩,⟨0,168,0,2577451,4770000,0,0,0⟩]
private def mask_Hi_7_3_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_7_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (229710, 29392805, 10063530, 4475683745)
  | 3 => (183117, 21886744, 7360950, 3120482134)
  | 4 => (147312, 16955667, 5345478, 2342190213)
  | 8 => (112815, 12001975, 3704771, 1534846235)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_7 : checkProfileFor 0 true 7 7 3 ivs_Hi_7_3_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_7) (mask := mask_Hi_7_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_241.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Hi_7_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_7_4.symm | inr hi => subst hi; exact hst_Hi_7_3_7_8.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_8_0 : statsWU 222 68 30 = (228501, 29123198, 10009249, 4415561384) := by decide +kernel
private theorem hst_Hi_7_3_8_3 : statsWU 208 62 30 = (182094, 21672937, 7318852, 3075796471) := by decide +kernel
private theorem hst_Hi_7_3_8_4 : statsWU 202 56 26 = (146475, 16785756, 5314437, 2307698280) := by decide +kernel
private theorem hst_Hi_7_3_8_8 : statsWU 187 51 22 = (112125, 11872255, 3681610, 1510458875) := by decide +kernel
private def ivs_Hi_7_3_8 : List AQInterval := [⟨3,186,4,1035361,1270286,1793347250,1533730688,0⟩,⟨8,164,3,1270287,1482201,1798200359,1678766879,0⟩,⟨0,202,4,1482202,1616806,0,0,0⟩,⟨4,181,3,1616807,1874752,6037117331,5883599813,0⟩,⟨4,185,3,1874753,2099183,1354114209,1200596691,0⟩,⟨3,193,3,2099184,2319977,10822030501,10632775043,0⟩,⟨3,197,3,2319978,2550408,5297526818,5108271360,0⟩,⟨0,211,3,2550409,2866256,8975428082,8746000988,0⟩,⟨0,169,0,2866257,4770000,0,0,0⟩]
private def mask_Hi_7_3_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_7_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (228501, 29123198, 10009249, 4415561384)
  | 3 => (182094, 21672937, 7318852, 3075796471)
  | 4 => (146475, 16785756, 5314437, 2307698280)
  | 8 => (112125, 11872255, 3681610, 1510458875)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_8 : checkProfileFor 0 true 8 7 3 ivs_Hi_7_3_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_8) (mask := mask_Hi_7_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_241.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Hi_7_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_8_4.symm | inr hi => subst hi; exact hst_Hi_7_3_8_8.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_9_0 : statsWU 221 68 30 = (227292, 28854800, 9954968, 4355977028) := by decide +kernel
private theorem hst_Hi_7_3_9_3 : statsWU 207 62 30 = (181071, 21460153, 7276754, 3031537399) := by decide +kernel
private theorem hst_Hi_7_3_9_4 : statsWU 201 56 26 = (145638, 16616682, 5283396, 2273545332) := by decide +kernel
private def ivs_Hi_7_3_9 : List AQInterval := [⟨0,199,4,1166432,1433352,14036206323,13717401428,0⟩,⟨0,200,4,1433353,1528295,3963723217,3654291095,0⟩,⟨4,179,3,1528296,1727349,11396614209,11240438776,0⟩,⟨4,182,3,1727350,1916349,6376114209,6221267535,0⟩,⟨4,186,3,1916350,2134492,1705111095,1550264421,0⟩,⟨3,194,3,2134493,2356846,11410026818,11219153585,0⟩,⟨3,197,3,2356847,2572075,0,0,0⟩,⟨0,211,3,2572076,2859413,8973928082,8744501385,0⟩,⟨0,216,3,2859414,3132067,3402919535,3171574137,0⟩,⟨0,169,0,3132068,4770000,0,0,0⟩]
private def mask_Hi_7_3_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_7_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (227292, 28854800, 9954968, 4355977028)
  | 3 => (181071, 21460153, 7276754, 3031537399)
  | 4 => (145638, 16616682, 5283396, 2273545332)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_9 : checkProfileFor 0 true 9 7 3 ivs_Hi_7_3_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_9) (mask := mask_Hi_7_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_241.symm)
    (by intro i hi; unfold mask_Hi_7_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_9_3.symm | inr hi => subst hi; exact hst_Hi_7_3_9_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_10_0 : statsWU 220 68 30 = (226083, 28587611, 9900687, 4296928259) := by decide +kernel
private theorem hst_Hi_7_3_10_3 : statsWU 206 62 30 = (180048, 21248392, 7234656, 2987702872) := by decide +kernel
private theorem hst_Hi_7_3_10_4 : statsWU 200 56 26 = (144801, 16448445, 5252355, 2239729695) := by decide +kernel
private def ivs_Hi_7_3_10 : List AQInterval := [⟨0,202,4,1297503,1581317,4575711930,4261636893,0⟩,⟨4,180,3,1581318,1768602,11734111095,11576610079,0⟩,⟨4,183,3,1768603,1954488,6721111095,6564936853,0⟩,⟨4,186,3,1954489,2128144,1703611095,1548764818,0⟩,⟨3,194,3,2128145,2349728,11384526818,11193660334,0⟩,⟨3,197,3,2349729,2564841,0,0,0⟩,⟨0,211,3,2564842,2852175,8969428082,8740002576,0⟩,⟨0,216,3,2852176,3125459,3393919535,3162576519,0⟩,⟨0,168,0,3125460,4770000,0,0,0⟩]
private def mask_Hi_7_3_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_7_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226083, 28587611, 9900687, 4296928259)
  | 3 => (180048, 21248392, 7234656, 2987702872)
  | 4 => (144801, 16448445, 5252355, 2239729695)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_10 : checkProfileFor 0 true 10 7 3 ivs_Hi_7_3_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_10) (mask := mask_Hi_7_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_241.symm)
    (by intro i hi; unfold mask_Hi_7_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_10_3.symm | inr hi => subst hi; exact hst_Hi_7_3_10_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_11_0 : statsWU 219 68 30 = (224874, 28321631, 9846406, 4238412659) := by decide +kernel
private theorem hst_Hi_7_3_11_3 : statsWU 205 62 30 = (179025, 21037654, 7192558, 2944290844) := by decide +kernel
private theorem hst_Hi_7_3_11_4 : statsWU 199 56 26 = (143964, 16281045, 5221314, 2206249695) := by decide +kernel
private def ivs_Hi_7_3_11 : List AQInterval := [⟨0,205,4,1428574,1617440,5373695188,5052762373,0⟩,⟨4,181,3,1617441,1855010,6035617331,5882100210,0⟩,⟨4,185,3,1855011,2079906,1352614209,1199097088,0⟩,⟨3,193,3,2079907,2297061,10771030501,10581788541,0⟩,⟨3,196,3,2297062,2486467,4658530501,4470906316,0⟩,⟨0,210,3,2486468,2741113,17823919535,17588757379,0⟩,⟨0,214,3,2741114,3032914,1715428082,1487922468,0⟩,⟨0,219,3,3032915,3265696,0,0,0⟩,⟨0,168,0,3265697,4770000,0,0,0⟩]
private def mask_Hi_7_3_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_7_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (224874, 28321631, 9846406, 4238412659)
  | 3 => (179025, 21037654, 7192558, 2944290844)
  | 4 => (143964, 16281045, 5221314, 2206249695)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_11 : checkProfileFor 0 true 11 7 3 ivs_Hi_7_3_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_11) (mask := mask_Hi_7_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_241.symm)
    (by intro i hi; unfold mask_Hi_7_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_11_3.symm | inr hi => subst hi; exact hst_Hi_7_3_11_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_12_0 : statsWU 218 68 30 = (223665, 28056860, 9792125, 4180427810) := by decide +kernel
private theorem hst_Hi_7_3_12_1 : statsWU 188 66 30 = (178932, 19660727, 7592458, 2540431803) := by decide +kernel
private theorem hst_Hi_7_3_12_3 : statsWU 204 62 30 = (178002, 20827939, 7150460, 2901299269) := by decide +kernel
private theorem hst_Hi_7_3_12_4 : statsWU 198 56 26 = (143127, 16114482, 5190273, 2173103658) := by decide +kernel
private def ivs_Hi_7_3_12 : List AQInterval := [⟨0,208,4,1559645,1681256,0,0,0⟩,⟨4,182,3,1681257,1896779,6361114209,6206271505,0⟩,⟨4,185,3,1896780,2073700,1348114209,1194598279,0⟩,⟨3,193,3,2073701,2288749,10735030501,10545798069,0⟩,⟨3,196,3,2288750,2479316,4633030501,4445413065,0⟩,⟨0,210,3,2479317,2733083,17774419535,17539270480,0⟩,⟨0,214,3,2733084,3026256,1706428082,1478924850,0⟩,⟨0,219,3,3026257,3258752,0,0,0⟩,⟨1,183,2,3258753,3873866,31666194272,31536439189,0⟩,⟨0,170,0,3873867,4770000,0,0,0⟩]
private def mask_Hi_7_3_12 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_7_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (223665, 28056860, 9792125, 4180427810)
  | 1 => (178932, 19660727, 7592458, 2540431803)
  | 3 => (178002, 20827939, 7150460, 2901299269)
  | 4 => (143127, 16114482, 5190273, 2173103658)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_12 : checkProfileFor 0 true 12 7 3 ivs_Hi_7_3_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_12) (mask := mask_Hi_7_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_241.symm)
    (by intro i hi; unfold mask_Hi_7_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_12_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_12_3.symm | inr hi => subst hi; exact hst_Hi_7_3_12_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_13_0 : statsWU 217 68 30 = (222456, 27793298, 9737844, 4122971294) := by decide +kernel
private theorem hst_Hi_7_3_13_1 : statsWU 187 66 30 = (177785, 19445091, 7542362, 2499892235) := by decide +kernel
private theorem hst_Hi_7_3_13_3 : statsWU 203 62 30 = (176979, 20619247, 7108362, 2858726101) := by decide +kernel
private theorem hst_Hi_7_3_13_4 : statsWU 197 56 26 = (142290, 15948756, 5159232, 2140289910) := by decide +kernel
private def ivs_Hi_7_3_13 : List AQInterval := [⟨4,184,3,1690716,1975230,6998607990,6841127618,0⟩,⟨4,187,3,1975231,2159620,0,0,0⟩,⟨3,194,3,2159621,2375207,3488537905,3304162768,0⟩,⟨3,198,3,2375208,2591687,0,0,0⟩,⟨0,211,3,2591688,2829860,8918428082,8689016074,0⟩,⟨0,215,3,2829861,3064079,2496923801,2267511793,0⟩,⟨0,220,3,3064080,3292796,0,0,0⟩,⟨0,224,3,3292797,3436524,0,0,0⟩,⟨1,185,2,3436525,4057996,26504694272,26376305266,0⟩,⟨0,170,0,4057997,4770000,0,0,0⟩]
private def mask_Hi_7_3_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_7_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222456, 27793298, 9737844, 4122971294)
  | 1 => (177785, 19445091, 7542362, 2499892235)
  | 3 => (176979, 20619247, 7108362, 2858726101)
  | 4 => (142290, 15948756, 5159232, 2140289910)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_13 : checkProfileFor 0 true 13 7 3 ivs_Hi_7_3_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_13) (mask := mask_Hi_7_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_241.symm)
    (by intro i hi; unfold mask_Hi_7_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_13_3.symm | inr hi => subst hi; exact hst_Hi_7_3_13_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_14_0 : statsWU 216 68 30 = (221247, 27530945, 9683563, 4066040693) := by decide +kernel
private theorem hst_Hi_7_3_14_1 : statsWU 186 66 30 = (176638, 19230602, 7492266, 2459782792) := by decide +kernel
private theorem hst_Hi_7_3_14_3 : statsWU 202 62 30 = (175956, 20411578, 7066264, 2816569294) := by decide +kernel
private theorem hst_Hi_7_3_14_4 : statsWU 196 56 26 = (141453, 15783867, 5128191, 2107806777) := by decide +kernel
private def ivs_Hi_7_3_14 : List AQInterval := [⟨4,186,3,1821787,2102092,1648111095,1493279507,0⟩,⟨3,193,3,2102093,2272518,10621030501,10431828241,0⟩,⟨3,196,3,2272519,2464586,4547530501,4359935694,0⟩,⟨0,209,3,2464587,2669993,16854923801,16621711709,0⟩,⟨0,213,3,2669994,2914482,10455919535,10222707443,0⟩,⟨0,217,3,2914483,3158573,0,0,0⟩,⟨0,221,3,3158574,3323690,0,0,0⟩,⟨0,224,3,3323691,3427268,0,0,0⟩,⟨1,184,2,3427269,3939250,25325696927,25198673998,0⟩,⟨0,168,0,3939251,4770000,0,0,0⟩]
private def mask_Hi_7_3_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_7_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (221247, 27530945, 9683563, 4066040693)
  | 1 => (176638, 19230602, 7492266, 2459782792)
  | 3 => (175956, 20411578, 7066264, 2816569294)
  | 4 => (141453, 15783867, 5128191, 2107806777)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_14 : checkProfileFor 0 true 14 7 3 ivs_Hi_7_3_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_14) (mask := mask_Hi_7_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_241.symm)
    (by intro i hi; unfold mask_Hi_7_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_14_3.symm | inr hi => subst hi; exact hst_Hi_7_3_14_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_15_0 : statsWU 215 68 30 = (220038, 27269801, 9629282, 4009633589) := by decide +kernel
private theorem hst_Hi_7_3_15_1 : statsWU 185 66 30 = (175491, 19017260, 7442170, 2420101180) := by decide +kernel
private theorem hst_Hi_7_3_15_3 : statsWU 201 62 30 = (174933, 20204932, 7024166, 2774826802) := by decide +kernel
private theorem hst_Hi_7_3_15_4 : statsWU 195 56 26 = (140616, 15619815, 5097150, 2075652585) := by decide +kernel
private def ivs_Hi_7_3_15 : List AQInterval := [⟨4,188,3,1952858,2166893,2242104895,2084654695,0⟩,⟨3,194,3,2166894,2358122,3427037905,3242679045,0⟩,⟨3,198,3,2358123,2575291,0,0,0⟩,⟨0,211,3,2575292,2814825,8832928082,8603538703,0⟩,⟨0,215,3,2814826,3049866,2411423801,2182034422,0⟩,⟨0,219,3,3049867,3237062,0,0,0⟩,⟨0,223,3,3237063,3386438,0,0,0⟩,⟨1,184,2,3386439,3806095,32620191631,32489135579,0⟩,⟨1,189,2,3806096,4426480,16181694272,16056037420,0⟩,⟨0,170,0,4426481,4770000,0,0,0⟩]
private def mask_Hi_7_3_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_7_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220038, 27269801, 9629282, 4009633589)
  | 1 => (175491, 19017260, 7442170, 2420101180)
  | 3 => (174933, 20204932, 7024166, 2774826802)
  | 4 => (140616, 15619815, 5097150, 2075652585)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_15 : checkProfileFor 0 true 15 7 3 ivs_Hi_7_3_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_15) (mask := mask_Hi_7_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_241.symm)
    (by intro i hi; unfold mask_Hi_7_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_15_3.symm | inr hi => subst hi; exact hst_Hi_7_3_15_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_16_0 : statsWU 214 68 30 = (218829, 27009866, 9575001, 3953747564) := by decide +kernel
private theorem hst_Hi_7_3_16_1 : statsWU 184 66 30 = (174344, 18805065, 7392074, 2380845105) := by decide +kernel
private theorem hst_Hi_7_3_16_3 : statsWU 200 62 30 = (173910, 19999309, 6982068, 2733496579) := by decide +kernel
private theorem hst_Hi_7_3_16_14 : statsWU 164 51 22 = (96255, 9079135, 3148907, 1018171475) := by decide +kernel
private def ivs_Hi_7_3_16 : List AQInterval := [⟨3,195,3,2083929,2341455,11422023149,11229690147,0⟩,⟨3,197,3,2341456,2518533,0,0,0⟩,⟨0,210,3,2518534,2753445,8021432377,7793962890,0⟩,⟨0,214,3,2753446,2997697,1578928082,1351458595,0⟩,⟨0,218,3,2997698,3187369,0,0,0⟩,⟨0,222,3,3187370,3343535,0,0,0⟩,⟨14,169,2,3343536,3640712,557817178,485089160,0⟩,⟨1,186,2,3640713,4121190,20122196927,19996551191,0⟩,⟨1,192,2,4121191,4670164,12178191631,12052545895,0⟩,⟨0,170,0,4670165,4770000,0,0,0⟩]
private def mask_Hi_7_3_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 14))))
private def pSt_Hi_7_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218829, 27009866, 9575001, 3953747564)
  | 1 => (174344, 18805065, 7392074, 2380845105)
  | 3 => (173910, 19999309, 6982068, 2733496579)
  | 14 => (96255, 9079135, 3148907, 1018171475)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_16 : checkProfileFor 0 true 16 7 3 ivs_Hi_7_3_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_16) (mask := mask_Hi_7_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Hi_7_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_16_3.symm | inr hi => subst hi; exact hst_Hi_7_3_16_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_17_0 : statsWU 213 68 30 = (217620, 26751140, 9520720, 3898380200) := by decide +kernel
private theorem hst_Hi_7_3_17_1 : statsWU 183 66 30 = (173197, 18594017, 7341978, 2342012273) := by decide +kernel
private theorem hst_Hi_7_3_17_3 : statsWU 199 62 30 = (172887, 19794709, 6939970, 2692576579) := by decide +kernel
private theorem hst_Hi_7_3_17_14 : statsWU 163 51 22 = (95565, 8965975, 3125746, 999613235) := by decide +kernel
private def ivs_Hi_7_3_17 : List AQInterval := [⟨3,197,3,2215000,2483593,4793526818,4604404752,0⟩,⟨0,210,3,2483594,2692096,17262919535,17027905857,0⟩,⟨0,213,3,2692097,2941921,767432377,541882782,0⟩,⟨0,217,3,2941922,3136047,0,0,0⟩,⟨0,221,3,3136048,3298953,0,0,0⟩,⟨0,224,3,3298954,3395365,0,0,0⟩,⟨14,169,2,3395366,3631343,553317178,480590351,0⟩,⟨1,186,2,3631344,4112788,20068196927,19942565483,0⟩,⟨1,192,2,4112789,4656601,12124191631,11998560187,0⟩,⟨0,169,0,4656602,4770000,0,0,0⟩]
private def mask_Hi_7_3_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 14))))
private def pSt_Hi_7_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217620, 26751140, 9520720, 3898380200)
  | 1 => (173197, 18594017, 7341978, 2342012273)
  | 3 => (172887, 19794709, 6939970, 2692576579)
  | 14 => (95565, 8965975, 3125746, 999613235)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_17 : checkProfileFor 0 true 17 7 3 ivs_Hi_7_3_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_17) (mask := mask_Hi_7_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Hi_7_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_17_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_17_3.symm | inr hi => subst hi; exact hst_Hi_7_3_17_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_18_0 : statsWU 212 68 30 = (216411, 26493623, 9466439, 3843529079) := by decide +kernel
private theorem hst_Hi_7_3_18_1 : statsWU 182 66 30 = (172050, 18384116, 7291882, 2303600390) := by decide +kernel
private theorem hst_Hi_7_3_18_3 : statsWU 198 62 30 = (171864, 19591132, 6897872, 2652064756) := by decide +kernel
private theorem hst_Hi_7_3_18_14 : statsWU 162 51 22 = (94875, 8853505, 3102585, 981280625) := by decide +kernel
private def ivs_Hi_7_3_18 : List AQInterval := [⟨3,200,3,2346071,2636909,0,0,0⟩,⟨0,212,3,2636910,2840030,9297923801,9066711795,0⟩,⟨0,216,3,2840031,3071017,2898919535,2667707529,0⟩,⟨0,220,3,3071018,3252623,0,0,0⟩,⟨0,223,3,3252624,3355349,0,0,0⟩,⟨14,169,2,3355350,3622181,544317178,471592733,0⟩,⟨1,186,2,3622182,4104226,20000696927,19875083348,0⟩,⟨1,192,2,4104227,4650141,12056691631,11931078052,0⟩,⟨0,168,0,4650142,4770000,0,0,0⟩]
private def mask_Hi_7_3_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 14))))
private def pSt_Hi_7_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216411, 26493623, 9466439, 3843529079)
  | 1 => (172050, 18384116, 7291882, 2303600390)
  | 3 => (171864, 19591132, 6897872, 2652064756)
  | 14 => (94875, 8853505, 3102585, 981280625)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_18 : checkProfileFor 0 true 18 7 3 ivs_Hi_7_3_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_18) (mask := mask_Hi_7_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Hi_7_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_18_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_18_3.symm | inr hi => subst hi; exact hst_Hi_7_3_18_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_19_0 : statsWU 211 68 30 = (215202, 26237315, 9412158, 3789191783) := by decide +kernel
private theorem hst_Hi_7_3_19_1 : statsWU 181 66 30 = (170903, 18175362, 7241786, 2265607162) := by decide +kernel
private theorem hst_Hi_7_3_19_3 : statsWU 197 62 30 = (170841, 19388578, 6855774, 2611959064) := by decide +kernel
private theorem hst_Hi_7_3_19_14 : statsWU 161 51 22 = (94185, 8741725, 3079424, 963172265) := by decide +kernel
private def ivs_Hi_7_3_19 : List AQInterval := [⟨3,203,3,2477142,2726351,0,0,0⟩,⟨0,214,3,2726352,2975312,1332928082,1105523703,0⟩,⟨0,218,3,2975313,3163851,0,0,0⟩,⟨0,221,3,3163852,3278947,0,0,0⟩,⟨14,168,2,3278948,3554425,31318906,0,0⟩,⟨1,185,2,3554426,3933348,26042694272,25914427542,0⟩,⟨1,190,2,3933349,4441416,17036691631,16909760012,0⟩,⟨1,196,2,4441417,4770000,1801191631,1678292341,0⟩]
private def mask_Hi_7_3_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 14))))
private def pSt_Hi_7_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215202, 26237315, 9412158, 3789191783)
  | 1 => (170903, 18175362, 7241786, 2265607162)
  | 3 => (170841, 19388578, 6855774, 2611959064)
  | 14 => (94185, 8741725, 3079424, 963172265)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_19 : checkProfileFor 0 true 19 7 3 ivs_Hi_7_3_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_19) (mask := mask_Hi_7_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Hi_7_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_19_3.symm | inr hi => subst hi; exact hst_Hi_7_3_19_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_20_0 : statsWU 210 68 30 = (213993, 25982216, 9357877, 3735365894) := by decide +kernel
private theorem hst_Hi_7_3_20_1 : statsWU 180 66 30 = (169756, 17967755, 7191690, 2228030295) := by decide +kernel
private theorem hst_Hi_7_3_20_14 : statsWU 160 51 22 = (93495, 8630635, 3056263, 945286775) := by decide +kernel
private def ivs_Hi_7_3_20 : List AQInterval := [⟨0,213,3,2608213,2869314,9642919535,9409922617,0⟩,⟨0,216,3,2869315,3066801,0,0,0⟩,⟨0,220,3,3066802,3232848,0,0,0⟩,⟨0,223,3,3232849,3328502,0,0,0⟩,⟨14,169,2,3328503,3604426,506817178,434102658,0⟩,⟨1,186,2,3604427,4085988,19819196927,19693631385,0⟩,⟨1,191,2,4085989,4578197,10774194272,10649968605,0⟩,⟨1,197,2,4578198,4770000,0,0,0⟩]
private def mask_Hi_7_3_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Hi_7_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213993, 25982216, 9357877, 3735365894)
  | 1 => (169756, 17967755, 7191690, 2228030295)
  | 14 => (93495, 8630635, 3056263, 945286775)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_20 : checkProfileFor 0 true 20 7 3 ivs_Hi_7_3_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_20) (mask := mask_Hi_7_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Hi_7_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_20_1.symm | inr hi => subst hi; exact hst_Hi_7_3_20_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_21_0 : statsWU 209 68 30 = (212784, 25728326, 9303596, 3682048994) := by decide +kernel
private theorem hst_Hi_7_3_21_1 : statsWU 179 66 30 = (168609, 17761295, 7141594, 2190867495) := by decide +kernel
private theorem hst_Hi_7_3_21_14 : statsWU 159 51 22 = (92805, 8520235, 3033102, 927622775) := by decide +kernel
private def ivs_Hi_7_3_21 : List AQInterval := [⟨0,216,3,2739284,3048104,2388919535,2157842509,0⟩,⟨0,219,3,3048105,3184943,0,0,0⟩,⟨0,222,3,3184944,3286860,0,0,0⟩,⟨14,168,2,3286861,3535445,0,0,0⟩,⟨1,185,2,3535446,3913668,25748694272,25620505354,0⟩,⟨1,189,2,3913669,4366518,15719694272,15594159696,0⟩,⟨1,195,2,4366519,4770000,533694272,412178924,0⟩]
private def mask_Hi_7_3_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Hi_7_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212784, 25728326, 9303596, 3682048994)
  | 1 => (168609, 17761295, 7141594, 2190867495)
  | 14 => (92805, 8520235, 3033102, 927622775)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_21 : checkProfileFor 0 true 21 7 3 ivs_Hi_7_3_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_21) (mask := mask_Hi_7_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Hi_7_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_21_1.symm | inr hi => subst hi; exact hst_Hi_7_3_21_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_22_0 : statsWU 208 68 30 = (211575, 25475645, 9249315, 3629238665) := by decide +kernel
private theorem hst_Hi_7_3_22_1 : statsWU 178 66 30 = (167462, 17555982, 7091498, 2154116468) := by decide +kernel
private theorem hst_Hi_7_3_22_14 : statsWU 158 51 22 = (92115, 8410525, 3009941, 910178885) := by decide +kernel
private def ivs_Hi_7_3_22 : List AQInterval := [⟨0,218,3,2870355,3135174,0,0,0⟩,⟨0,221,3,3135175,3243170,0,0,0⟩,⟨14,168,2,3243171,3524346,0,0,0⟩,⟨1,185,2,3524347,3902703,25568694272,25440552994,0⟩,⟨1,189,2,3902704,4359048,15583194272,15457695823,0⟩,⟨1,195,2,4359049,4770000,451194272,329700759,0⟩]
private def mask_Hi_7_3_22 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Hi_7_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211575, 25475645, 9249315, 3629238665)
  | 1 => (167462, 17555982, 7091498, 2154116468)
  | 14 => (92115, 8410525, 3009941, 910178885)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_22 : checkProfileFor 0 true 22 7 3 ivs_Hi_7_3_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_22) (mask := mask_Hi_7_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Hi_7_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_22_1.symm | inr hi => subst hi; exact hst_Hi_7_3_22_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_23_0 : statsWU 207 68 30 = (210366, 25224173, 9195034, 3576932489) := by decide +kernel
private theorem hst_Hi_7_3_23_1 : statsWU 177 66 30 = (166315, 17351816, 7041402, 2117774920) := by decide +kernel
private theorem hst_Hi_7_3_23_14 : statsWU 157 51 22 = (91425, 8301505, 2986780, 892953725) := by decide +kernel
private def ivs_Hi_7_3_23 : List AQInterval := [⟨0,221,3,3001426,3229224,0,0,0⟩,⟨14,168,2,3229225,3512649,0,0,0⟩,⟨1,185,2,3512650,3891087,25364694272,25236606986,0⟩,⟨1,189,2,3891088,4351649,15425694272,15300237508,0⟩,⟨1,195,2,4351650,4770000,352194272,230726961,0⟩]
private def mask_Hi_7_3_23 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Hi_7_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210366, 25224173, 9195034, 3576932489)
  | 1 => (166315, 17351816, 7041402, 2117774920)
  | 14 => (91425, 8301505, 2986780, 892953725)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_23 : checkProfileFor 0 true 23 7 3 ivs_Hi_7_3_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_23) (mask := mask_Hi_7_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Hi_7_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_23_1.symm | inr hi => subst hi; exact hst_Hi_7_3_23_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_24_0 : statsWU 206 68 30 = (209157, 24973910, 9140753, 3525128048) := by decide +kernel
private theorem hst_Hi_7_3_24_1 : statsWU 176 66 30 = (165168, 17148797, 6991306, 2081840557) := by decide +kernel
private theorem hst_Hi_7_3_24_14 : statsWU 156 51 22 = (90735, 8193175, 2963619, 875945915) := by decide +kernel
private def ivs_Hi_7_3_24 : List AQInterval := [⟨0,224,3,3132497,3244873,0,0,0⟩,⟨14,168,2,3244874,3500712,0,0,0⟩,⟨1,185,2,3500713,3879304,25135194272,25007167727,0⟩,⟨1,189,2,3879305,4344295,15245694272,15120285148,0⟩,⟨1,195,2,4344296,4770000,235194272,113757927,0⟩]
private def mask_Hi_7_3_24 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Hi_7_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209157, 24973910, 9140753, 3525128048)
  | 1 => (165168, 17148797, 6991306, 2081840557)
  | 14 => (90735, 8193175, 2963619, 875945915)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_24 : checkProfileFor 0 true 24 7 3 ivs_Hi_7_3_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_24) (mask := mask_Hi_7_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Hi_7_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_3_24_1.symm | inr hi => subst hi; exact hst_Hi_7_3_24_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_25_1 : statsWU 175 66 30 = (164021, 16946925, 6941210, 2046311085) := by decide +kernel
private theorem hst_Hi_7_3_25_6 : statsWU 230 75 35 = (285606, 38016840, 13838910, 5986804830) := by decide +kernel
private def ivs_Hi_7_3_25 : List AQInterval := [⟨6,242,3,3263568,3605166,6920231870,6613452502,0⟩,⟨6,247,3,3605167,3869801,0,0,0⟩,⟨1,189,2,3869802,4336948,15041694272,14916339140,0⟩,⟨1,194,2,4336949,4770000,0,0,0⟩]
private def mask_Hi_7_3_25 (i : Nat) : Bool := (i == 1) || ((i == 6))
private def pSt_Hi_7_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (164021, 16946925, 6941210, 2046311085)
  | 6 => (285606, 38016840, 13838910, 5986804830)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_25 : checkProfileFor 0 true 25 7 3 ivs_Hi_7_3_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_25) (mask := mask_Hi_7_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_131.symm)
    (by intro i hi; unfold mask_Hi_7_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_25_1.symm | inr hi => subst hi; exact hst_Hi_7_3_25_6.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_26_1 : statsWU 174 66 30 = (162874, 16746200, 6891114, 2011184210) := by decide +kernel
private theorem hst_Hi_7_3_26_6 : statsWU 229 75 35 = (284130, 37677360, 13765500, 5908724430) := by decide +kernel
private def ivs_Hi_7_3_26 : List AQInterval := [⟨6,244,3,3394639,3682801,8450221596,8138958510,0⟩,⟨6,248,3,3682802,3902022,0,0,0⟩,⟨1,189,2,3902023,4329569,14812194272,14686899881,0⟩,⟨1,194,2,4329570,4770000,0,0,0⟩]
private def mask_Hi_7_3_26 (i : Nat) : Bool := (i == 1) || ((i == 6))
private def pSt_Hi_7_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162874, 16746200, 6891114, 2011184210)
  | 6 => (284130, 37677360, 13765500, 5908724430)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_26 : checkProfileFor 0 true 26 7 3 ivs_Hi_7_3_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_26) (mask := mask_Hi_7_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_131.symm)
    (by intro i hi; unfold mask_Hi_7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_26_1.symm | inr hi => subst hi; exact hst_Hi_7_3_26_6.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_27_1 : statsWU 173 66 30 = (161727, 16546622, 6841018, 1976457638) := by decide +kernel
private theorem hst_Hi_7_3_27_14 : statsWU 153 51 22 = (88665, 7872325, 2894136, 826212785) := by decide +kernel
private def ivs_Hi_7_3_27 : List AQInterval := [⟨14,172,2,3525710,3676800,0,0,0⟩,⟨1,187,2,3676801,4095784,19432194272,19305677121,0⟩,⟨1,192,2,4095785,4592204,10594191631,10468965127,0⟩,⟨1,197,2,4592205,4770000,0,0,0⟩]
private def mask_Hi_7_3_27 (i : Nat) : Bool := (i == 1) || ((i == 14))
private def pSt_Hi_7_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161727, 16546622, 6841018, 1976457638)
  | 14 => (88665, 7872325, 2894136, 826212785)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_27 : checkProfileFor 0 true 27 7 3 ivs_Hi_7_3_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_27) (mask := mask_Hi_7_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Hi_7_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_3_27_1.symm | inr hi => subst hi; exact hst_Hi_7_3_27_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_28_1 : statsWU 172 66 30 = (160580, 16348191, 6790922, 1942129075) := by decide +kernel
private def ivs_Hi_7_3_28 : List AQInterval := [⟨1,187,2,3656781,4085314,19117194272,18990760491,0⟩,⟨1,191,2,4085315,4523129,9394194272,9270333845,0⟩,⟨1,196,2,4523130,4770000,0,0,0⟩]
private def mask_Hi_7_3_28 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_7_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (160580, 16348191, 6790922, 1942129075)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_28 : checkProfileFor 0 true 28 7 3 ivs_Hi_7_3_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_28) (mask := mask_Hi_7_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Hi_7_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_7_3_28_1.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_29_1 : statsWU 171 66 30 = (159433, 16150907, 6740826, 1908196227) := by decide +kernel
private def ivs_Hi_7_3_29 : List AQInterval := [⟨1,188,2,3787852,4231910,13091696927,12967911930,0⟩,⟨1,193,2,4231911,4716117,4232694272,4110199922,0⟩,⟨1,199,2,4716118,4770000,0,0,0⟩]
private def mask_Hi_7_3_29 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_7_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (159433, 16150907, 6740826, 1908196227)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_29 : checkProfileFor 0 true 29 7 3 ivs_Hi_7_3_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_29) (mask := mask_Hi_7_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Hi_7_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_7_3_29_1.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_30_1 : statsWU 170 66 30 = (158286, 15954770, 6690730, 1874656800) := by decide +kernel
private def ivs_Hi_7_3_30 : List AQInterval := [⟨1,189,2,3918923,4295681,13609194272,13484218275,0⟩,⟨1,194,2,4295682,4769465,4832691631,4708990004,0⟩,⟨1,200,2,4769466,4770000,0,0,0⟩]
private def mask_Hi_7_3_30 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_7_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (158286, 15954770, 6690730, 1874656800)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_30 : checkProfileFor 0 true 30 7 3 ivs_Hi_7_3_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_30) (mask := mask_Hi_7_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Hi_7_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_7_3_30_1.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_31_1 : statsWU 169 66 30 = (157139, 15759780, 6640634, 1841508500) := by decide +kernel
private def ivs_Hi_7_3_31 : List AQInterval := [⟨1,191,2,4049994,4499325,8447694272,8324084352,0⟩,⟨1,196,2,4499326,4770000,0,0,0⟩]
private def mask_Hi_7_3_31 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_7_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (157139, 15759780, 6640634, 1841508500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_31 : checkProfileFor 0 true 31 7 3 ivs_Hi_7_3_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_31) (mask := mask_Hi_7_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Hi_7_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_7_3_31_1.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_32_1 : statsWU 168 66 30 = (155992, 15565937, 6590538, 1808749033) := by decide +kernel
private def ivs_Hi_7_3_32 : List AQInterval := [⟨1,193,2,4181065,4693735,3286194272,3163950429,0⟩,⟨1,199,2,4693736,4770000,0,0,0⟩]
private def mask_Hi_7_3_32 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_7_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (155992, 15565937, 6590538, 1808749033)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_32 : checkProfileFor 0 true 32 7 3 ivs_Hi_7_3_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_32) (mask := mask_Hi_7_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Hi_7_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_7_3_32_1.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_33_1 : statsWU 167 66 30 = (154845, 15373241, 6540442, 1776376105) := by decide +kernel
private def ivs_Hi_7_3_33 : List AQInterval := [⟨1,194,2,4312136,4770000,0,0,0⟩]
private def mask_Hi_7_3_33 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_7_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (154845, 15373241, 6540442, 1776376105)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_33 : checkProfileFor 0 true 33 7 3 ivs_Hi_7_3_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_33) (mask := mask_Hi_7_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Hi_7_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_7_3_33_1.symm)
    (by decide +kernel)

private theorem hst_Hi_7_3_34_1 : statsWU 166 66 30 = (153698, 15181692, 6490346, 1744387422) := by decide +kernel
private def ivs_Hi_7_3_34 : List AQInterval := [⟨1,197,2,4443207,4770000,0,0,0⟩]
private def mask_Hi_7_3_34 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_7_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (153698, 15181692, 6490346, 1744387422)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_3_34 : checkProfileFor 0 true 34 7 3 ivs_Hi_7_3_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_3) (ySt := yStLit) (pSt := pSt_Hi_7_3_34) (mask := mask_Hi_7_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Hi_7_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_7_3_34_1.symm)
    (by decide +kernel)

theorem groupHi_7_3_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 7 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_Hi_7_3_4, hpr_Hi_7_3_4⟩
  | 5 => exact ⟨ivs_Hi_7_3_5, hpr_Hi_7_3_5⟩
  | 6 => exact ⟨ivs_Hi_7_3_6, hpr_Hi_7_3_6⟩
  | 7 => exact ⟨ivs_Hi_7_3_7, hpr_Hi_7_3_7⟩
  | 8 => exact ⟨ivs_Hi_7_3_8, hpr_Hi_7_3_8⟩
  | 9 => exact ⟨ivs_Hi_7_3_9, hpr_Hi_7_3_9⟩
  | 10 => exact ⟨ivs_Hi_7_3_10, hpr_Hi_7_3_10⟩
  | 11 => exact ⟨ivs_Hi_7_3_11, hpr_Hi_7_3_11⟩
  | 12 => exact ⟨ivs_Hi_7_3_12, hpr_Hi_7_3_12⟩
  | 13 => exact ⟨ivs_Hi_7_3_13, hpr_Hi_7_3_13⟩
  | 14 => exact ⟨ivs_Hi_7_3_14, hpr_Hi_7_3_14⟩
  | 15 => exact ⟨ivs_Hi_7_3_15, hpr_Hi_7_3_15⟩
  | 16 => exact ⟨ivs_Hi_7_3_16, hpr_Hi_7_3_16⟩
  | 17 => exact ⟨ivs_Hi_7_3_17, hpr_Hi_7_3_17⟩
  | 18 => exact ⟨ivs_Hi_7_3_18, hpr_Hi_7_3_18⟩
  | 19 => exact ⟨ivs_Hi_7_3_19, hpr_Hi_7_3_19⟩
  | 20 => exact ⟨ivs_Hi_7_3_20, hpr_Hi_7_3_20⟩
  | 21 => exact ⟨ivs_Hi_7_3_21, hpr_Hi_7_3_21⟩
  | 22 => exact ⟨ivs_Hi_7_3_22, hpr_Hi_7_3_22⟩
  | 23 => exact ⟨ivs_Hi_7_3_23, hpr_Hi_7_3_23⟩
  | 24 => exact ⟨ivs_Hi_7_3_24, hpr_Hi_7_3_24⟩
  | 25 => exact ⟨ivs_Hi_7_3_25, hpr_Hi_7_3_25⟩
  | 26 => exact ⟨ivs_Hi_7_3_26, hpr_Hi_7_3_26⟩
  | 27 => exact ⟨ivs_Hi_7_3_27, hpr_Hi_7_3_27⟩
  | 28 => exact ⟨ivs_Hi_7_3_28, hpr_Hi_7_3_28⟩
  | 29 => exact ⟨ivs_Hi_7_3_29, hpr_Hi_7_3_29⟩
  | 30 => exact ⟨ivs_Hi_7_3_30, hpr_Hi_7_3_30⟩
  | 31 => exact ⟨ivs_Hi_7_3_31, hpr_Hi_7_3_31⟩
  | 32 => exact ⟨ivs_Hi_7_3_32, hpr_Hi_7_3_32⟩
  | 33 => exact ⟨ivs_Hi_7_3_33, hpr_Hi_7_3_33⟩
  | 34 => exact ⟨ivs_Hi_7_3_34, hpr_Hi_7_3_34⟩
  | _ + 35 => omega

private def pTbl_Up_10_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB187, yT187)
  | 1 => (yB199, yT199)
  | 3 => (yB225, yT225)
  | 4 => (yB258, yT258)
  | 6 => (yB147, yT147)
  | 8 => (yB282, yT282)
  | 10 => (yB205, yT205)
  | 14 => (yB282, yT282)
  | 15 => (yB186, yT186)
  | 16 => (yB198, yT198)
  | 17 => (yB180, yT180)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_10_4_6_0 : statsWU 224 65 29 = (213675, 27298970, 8967740, 4167644480) := by decide +kernel
private theorem hst_Up_10_4_6_3 : statsWU 210 59 29 = (168795, 20141165, 6467065, 2879712605) := by decide +kernel
private theorem hst_Up_10_4_6_4 : statsWU 204 53 25 = (134589, 15463786, 4631666, 2142559614) := by decide +kernel
private theorem hst_Up_10_4_6_8 : statsWU 189 48 21 = (102256, 10857770, 3168858, 1393091238) := by decide +kernel
private def ivs_Up_10_4_6 : List AQInterval := [⟨3,177,3,761216,1093830,0,0,0⟩,⟨0,187,3,1093831,1352162,1247428082,1020046332,0⟩,⟨0,192,3,1352163,1577990,0,0,0⟩,⟨8,161,2,1577991,1994368,4256795862,4174626390,0⟩,⟨4,176,2,1994369,2466124,7658743845,7555023228,0⟩,⟨4,181,2,2466125,2873942,1147241766,1044419163,0⟩,⟨0,168,0,2873943,4770000,0,0,0⟩]
private def mask_Up_10_4_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213675, 27298970, 8967740, 4167644480)
  | 3 => (168795, 20141165, 6467065, 2879712605)
  | 4 => (134589, 15463786, 4631666, 2142559614)
  | 8 => (102256, 10857770, 3168858, 1393091238)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_6 : checkProfileFor 3301 true 6 10 4 ivs_Up_10_4_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_6) (mask := mask_Up_10_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Up_10_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_6_4.symm | inr hi => subst hi; exact hst_Up_10_4_6_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_7_0 : statsWU 223 65 29 = (212565, 27050330, 8920065, 4111949120) := by decide +kernel
private theorem hst_Up_10_4_7_3 : statsWU 209 59 29 = (167865, 19945865, 6430640, 2838699605) := by decide +kernel
private theorem hst_Up_10_4_7_4 : statsWU 203 53 25 = (133835, 15309970, 4605185, 2111181150) := by decide +kernel
private theorem hst_Up_10_4_7_8 : statsWU 188 48 21 = (101640, 10741346, 3149377, 1371087102) := by decide +kernel
private def ivs_Up_10_4_7 : List AQInterval := [⟨0,189,3,892287,1301387,16184394310,15939651750,0⟩,⟨0,191,3,1301388,1530267,0,0,0⟩,⟨8,160,2,1530268,1929828,4105297609,4023861793,0⟩,⟨4,175,2,1929829,2335439,11326241766,11220725121,0⟩,⟨4,180,2,2335440,2808207,872743845,770819256,0⟩,⟨3,189,2,2808208,3238714,7342188230,7216472225,0⟩,⟨0,169,0,3238715,4770000,0,0,0⟩]
private def mask_Up_10_4_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212565, 27050330, 8920065, 4111949120)
  | 3 => (167865, 19945865, 6430640, 2838699605)
  | 4 => (133835, 15309970, 4605185, 2111181150)
  | 8 => (101640, 10741346, 3149377, 1371087102)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_7 : checkProfileFor 3301 true 7 10 4 ivs_Up_10_4_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_7) (mask := mask_Up_10_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Up_10_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_7_4.symm | inr hi => subst hi; exact hst_Up_10_4_7_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_8_0 : statsWU 222 65 29 = (211455, 26802800, 8872390, 4056749930) := by decide +kernel
private theorem hst_Up_10_4_8_3 : statsWU 208 59 29 = (166935, 19751495, 6394215, 2798076275) := by decide +kernel
private theorem hst_Up_10_4_8_4 : statsWU 202 53 25 = (133081, 15156908, 4578704, 2080109564) := by decide +kernel
private theorem hst_Up_10_4_8_8 : statsWU 187 48 21 = (101024, 10625538, 3129896, 1349315198) := by decide +kernel
private def ivs_Up_10_4_8 : List AQInterval := [⟨0,192,3,1023358,1465233,9524394310,9281414430,0⟩,⟨8,159,2,1465234,1859950,3961299361,3880597201,0⟩,⟨4,174,2,1859951,2261159,11051743845,10947125214,0⟩,⟨4,179,2,2261160,2688593,4540241766,4436521149,0⟩,⟨3,188,2,2688594,3165103,6859190698,6734582323,0⟩,⟨0,203,2,3165104,3673341,17843617291,17686959106,0⟩,⟨0,170,0,3673342,4770000,0,0,0⟩]
private def mask_Up_10_4_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211455, 26802800, 8872390, 4056749930)
  | 3 => (166935, 19751495, 6394215, 2798076275)
  | 4 => (133081, 15156908, 4578704, 2080109564)
  | 8 => (101024, 10625538, 3129896, 1349315198)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_8 : checkProfileFor 3301 true 8 10 4 ivs_Up_10_4_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_8) (mask := mask_Up_10_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Up_10_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_8_4.symm | inr hi => subst hi; exact hst_Up_10_4_8_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_9_0 : statsWU 221 65 29 = (210345, 26556380, 8824715, 4002044690) := by decide +kernel
private theorem hst_Up_10_4_9_3 : statsWU 207 59 29 = (166005, 19558055, 6357790, 2757840755) := by decide +kernel
private theorem hst_Up_10_4_9_4 : statsWU 201 53 25 = (132327, 15004600, 4552223, 2049343348) := by decide +kernel
private theorem hst_Up_10_4_9_8 : statsWU 186 48 21 = (100408, 10510346, 3110415, 1327774294) := by decide +kernel
private def ivs_Up_10_4_9 : List AQInterval := [⟨0,194,3,1154429,1595634,2633398465,2393891938,0⟩,⟨8,161,2,1595635,1972242,4256795862,4174626390,0⟩,⟨4,176,2,1972243,2440381,7658743845,7555023228,0⟩,⟨4,181,2,2440382,2849967,1147241766,1044419163,0⟩,⟨3,190,2,2849968,3278539,7837185770,7710362135,0⟩,⟨0,205,2,3278540,3843802,12848617291,12693281116,0⟩,⟨0,170,0,3843803,4770000,0,0,0⟩]
private def mask_Up_10_4_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210345, 26556380, 8824715, 4002044690)
  | 3 => (166005, 19558055, 6357790, 2757840755)
  | 4 => (132327, 15004600, 4552223, 2049343348)
  | 8 => (100408, 10510346, 3110415, 1327774294)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_9 : checkProfileFor 3301 true 9 10 4 ivs_Up_10_4_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_9) (mask := mask_Up_10_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Up_10_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_9_4.symm | inr hi => subst hi; exact hst_Up_10_4_9_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_10_0 : statsWU 220 65 29 = (209235, 26311070, 8777040, 3947831180) := by decide +kernel
private theorem hst_Up_10_4_10_3 : statsWU 206 59 29 = (165075, 19365545, 6321365, 2717991185) := by decide +kernel
private theorem hst_Up_10_4_10_4 : statsWU 200 53 25 = (131573, 14853046, 4525742, 2018880994) := by decide +kernel
private theorem hst_Up_10_4_10_8 : statsWU 185 48 21 = (99792, 10395770, 3090934, 1306463158) := by decide +kernel
private def ivs_Up_10_4_10 : List AQInterval := [⟨0,196,3,1285500,1652293,0,0,0⟩,⟨8,161,2,1652294,2015723,1189299361,1109330857,0⟩,⟨4,176,2,2015724,2432044,7658743845,7555023228,0⟩,⟨4,181,2,2432045,2841450,1147241766,1044419163,0⟩,⟨3,190,2,2841451,3269237,7837185770,7710362135,0⟩,⟨0,204,2,3269238,3757337,12142120150,11988105985,0⟩,⟨0,169,0,3757338,4770000,0,0,0⟩]
private def mask_Up_10_4_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209235, 26311070, 8777040, 3947831180)
  | 3 => (165075, 19365545, 6321365, 2717991185)
  | 4 => (131573, 14853046, 4525742, 2018880994)
  | 8 => (99792, 10395770, 3090934, 1306463158)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_10 : checkProfileFor 3301 true 10 10 4 ivs_Up_10_4_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_10) (mask := mask_Up_10_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Up_10_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_10_4.symm | inr hi => subst hi; exact hst_Up_10_4_10_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_11_0 : statsWU 219 65 29 = (208125, 26066870, 8729365, 3894107180) := by decide +kernel
private theorem hst_Up_10_4_11_3 : statsWU 205 59 29 = (164145, 19173965, 6284940, 2678525705) := by decide +kernel
private theorem hst_Up_10_4_11_4 : statsWU 199 53 25 = (130819, 14702246, 4499261, 1988720994) := by decide +kernel
private theorem hst_Up_10_4_11_8 : statsWU 184 48 21 = (99176, 10281810, 3071453, 1285380558) := by decide +kernel
private def ivs_Up_10_4_11 : List AQInterval := [⟨0,198,3,1416571,1646729,0,0,0⟩,⟨8,161,2,1646730,2008521,1189299361,1109330857,0⟩,⟨4,176,2,2008522,2423837,7658743845,7555023228,0⟩,⟨4,181,2,2423838,2833063,1147241766,1044419163,0⟩,⟨3,190,2,2833064,3259449,7837185770,7710362135,0⟩,⟨0,204,2,3259450,3746677,12142120150,11988105985,0⟩,⟨0,210,2,3746678,4244753,3580114442,3426100277,0⟩,⟨0,170,0,4244754,4770000,0,0,0⟩]
private def mask_Up_10_4_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208125, 26066870, 8729365, 3894107180)
  | 3 => (164145, 19173965, 6284940, 2678525705)
  | 4 => (130819, 14702246, 4499261, 1988720994)
  | 8 => (99176, 10281810, 3071453, 1285380558)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_11 : checkProfileFor 3301 true 11 10 4 ivs_Up_10_4_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_11) (mask := mask_Up_10_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Up_10_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_11_4.symm | inr hi => subst hi; exact hst_Up_10_4_11_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_12_0 : statsWU 218 65 29 = (207015, 25823780, 8681690, 3840870470) := by decide +kernel
private theorem hst_Up_10_4_12_3 : statsWU 204 59 29 = (163215, 18983315, 6248515, 2639442455) := by decide +kernel
private theorem hst_Up_10_4_12_4 : statsWU 198 53 25 = (130065, 14552200, 4472780, 1958861840) := by decide +kernel
private theorem hst_Up_10_4_12_8 : statsWU 183 48 21 = (98560, 10168466, 3051972, 1264525262) := by decide +kernel
private def ivs_Up_10_4_12 : List AQInterval := [⟨8,163,2,1547642,2048502,4571792386,4488159572,0⟩,⟨4,177,2,2048503,2479189,7933241766,7828623135,0⟩,⟨4,181,2,2479190,2824805,1147241766,1044419163,0⟩,⟨3,190,2,2824806,3249394,7837185770,7710362135,0⟩,⟨0,204,2,3249395,3736141,12142120150,11988105985,0⟩,⟨0,210,2,3736142,4235228,3580114442,3426100277,0⟩,⟨0,169,0,4235229,4770000,0,0,0⟩]
private def mask_Up_10_4_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207015, 25823780, 8681690, 3840870470)
  | 3 => (163215, 18983315, 6248515, 2639442455)
  | 4 => (130065, 14552200, 4472780, 1958861840)
  | 8 => (98560, 10168466, 3051972, 1264525262)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_12 : checkProfileFor 3301 true 12 10 4 ivs_Up_10_4_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_12) (mask := mask_Up_10_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Up_10_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_12_4.symm | inr hi => subst hi; exact hst_Up_10_4_12_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_13_0 : statsWU 217 65 29 = (205905, 25581800, 8634015, 3788118830) := by decide +kernel
private theorem hst_Up_10_4_13_3 : statsWU 203 59 29 = (162285, 18793595, 6212090, 2600739575) := by decide +kernel
private theorem hst_Up_10_4_13_4 : statsWU 197 53 25 = (129311, 14402908, 4446299, 1929302024) := by decide +kernel
private theorem hst_Up_10_4_13_8 : statsWU 182 48 21 = (97944, 10055738, 3032491, 1243896038) := by decide +kernel
private def ivs_Up_10_4_13 : List AQInterval := [⟨8,164,2,1678713,2157184,1639294121,1557126237,0⟩,⟨4,178,2,2157185,2587126,4265743845,4162921242,0⟩,⟨4,183,2,2587127,2941112,0,0,0⟩,⟨3,191,2,2941113,3364567,3157188230,3032579855,0⟩,⟨0,205,2,3364568,3792321,12848617291,12693281116,0⟩,⟨0,210,2,3792322,4258997,0,0,0⟩,⟨0,168,0,4258998,4770000,0,0,0⟩]
private def mask_Up_10_4_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205905, 25581800, 8634015, 3788118830)
  | 3 => (162285, 18793595, 6212090, 2600739575)
  | 4 => (129311, 14402908, 4446299, 1929302024)
  | 8 => (97944, 10055738, 3032491, 1243896038)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_13 : checkProfileFor 3301 true 13 10 4 ivs_Up_10_4_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_13) (mask := mask_Up_10_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Up_10_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_13_4.symm | inr hi => subst hi; exact hst_Up_10_4_13_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_14_0 : statsWU 216 65 29 = (204795, 25340930, 8586340, 3735850040) := by decide +kernel
private theorem hst_Up_10_4_14_3 : statsWU 202 59 29 = (161355, 18604805, 6175665, 2562415205) := by decide +kernel
private theorem hst_Up_10_4_14_4 : statsWU 196 53 25 = (128557, 14254370, 4419818, 1900040038) := by decide +kernel
private theorem hst_Up_10_4_14_8 : statsWU 181 48 21 = (97328, 9943626, 3013010, 1223491654) := by decide +kernel
private def ivs_Up_10_4_14 : List AQInterval := [⟨8,166,2,1809784,2272333,0,0,0⟩,⟨4,179,2,2272334,2639565,4540241766,4436521149,0⟩,⟨4,183,2,2639566,2932812,0,0,0⟩,⟨3,191,2,2932813,3354502,3157188230,3032579855,0⟩,⟨0,205,2,3354503,3782195,12848617291,12693281116,0⟩,⟨0,210,2,3782196,4249379,0,0,0⟩,⟨0,191,1,4249380,4770000,86998309359,86899599279,0⟩]
private def mask_Up_10_4_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204795, 25340930, 8586340, 3735850040)
  | 3 => (161355, 18604805, 6175665, 2562415205)
  | 4 => (128557, 14254370, 4419818, 1900040038)
  | 8 => (97328, 9943626, 3013010, 1223491654)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_14 : checkProfileFor 3301 true 14 10 4 ivs_Up_10_4_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_14) (mask := mask_Up_10_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Up_10_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_14_4.symm | inr hi => subst hi; exact hst_Up_10_4_14_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_15_0 : statsWU 215 65 29 = (203685, 25101170, 8538665, 3684061880) := by decide +kernel
private theorem hst_Up_10_4_15_3 : statsWU 201 59 29 = (160425, 18416945, 6139240, 2524467485) := by decide +kernel
private theorem hst_Up_10_4_15_4 : statsWU 195 53 25 = (127803, 14106586, 4393337, 1871074374) := by decide +kernel
private def ivs_Up_10_4_15 : List AQInterval := [⟨4,178,2,1940855,2432737,12152735566,12044538774,0⟩,⟨4,181,2,2432738,2800808,1147241766,1044419163,0⟩,⟨3,189,2,2800809,3160232,7340688230,7214972622,0⟩,⟨3,193,2,3160233,3506267,0,0,0⟩,⟨0,207,2,3506268,3963975,7853617291,7699603126,0⟩,⟨0,213,2,3963976,4425222,0,0,0⟩,⟨0,192,1,4425223,4770000,83668309359,83570480619,0⟩]
private def mask_Up_10_4_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203685, 25101170, 8538665, 3684061880)
  | 3 => (160425, 18416945, 6139240, 2524467485)
  | 4 => (127803, 14106586, 4393337, 1871074374)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_15 : checkProfileFor 3301 true 15 10 4 ivs_Up_10_4_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_15) (mask := mask_Up_10_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => subst hi; exact hyWU_258.symm)
    (by intro i hi; unfold mask_Up_10_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_15_3.symm | inr hi => subst hi; exact hst_Up_10_4_15_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_16_0 : statsWU 214 65 29 = (202575, 24862520, 8490990, 3632752130) := by decide +kernel
private theorem hst_Up_10_4_16_3 : statsWU 200 59 29 = (159495, 18230015, 6102815, 2486894555) := by decide +kernel
private theorem hst_Up_10_4_16_4 : statsWU 194 53 25 = (127049, 13959556, 4366856, 1842403524) := by decide +kernel
private def ivs_Up_10_4_16 : List AQInterval := [⟨4,179,2,2071926,2555751,8479237626,8372830907,0⟩,⟨4,182,2,2555752,2862194,0,0,0⟩,⟨3,190,2,2862195,3210150,7822185770,7695366105,0⟩,⟨0,204,2,3210151,3621560,18550114442,18392138217,0⟩,⟨0,208,2,3621561,4078452,2152120150,2000750005,0⟩,⟨0,214,2,4078453,4472283,0,0,0⟩,⟨0,192,1,4472284,4770000,83668309359,83570480619,0⟩]
private def mask_Up_10_4_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202575, 24862520, 8490990, 3632752130)
  | 3 => (159495, 18230015, 6102815, 2486894555)
  | 4 => (127049, 13959556, 4366856, 1842403524)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_16 : checkProfileFor 3301 true 16 10 4 ivs_Up_10_4_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_16) (mask := mask_Up_10_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => subst hi; exact hyWU_258.symm)
    (by intro i hi; unfold mask_Up_10_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_16_3.symm | inr hi => subst hi; exact hst_Up_10_4_16_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_17_0 : statsWU 213 65 29 = (201465, 24624980, 8443315, 3581918570) := by decide +kernel
private theorem hst_Up_10_4_17_3 : statsWU 199 59 29 = (158565, 18044015, 6066390, 2449694555) := by decide +kernel
private theorem hst_Up_10_4_17_4 : statsWU 193 53 25 = (126295, 13813280, 4340375, 1814025980) := by decide +kernel
private def ivs_Up_10_4_17 : List AQInterval := [⟨4,180,2,2202997,2669709,4808739693,4704125032,0⟩,⟨4,184,2,2669710,2956767,0,0,0⟩,⟨3,191,2,2956768,3325198,3151188230,3026581443,0⟩,⟨0,205,2,3325199,3750012,12842617291,12687282704,0⟩,⟨0,210,2,3750013,4187369,3578614442,3424600674,0⟩,⟨0,215,2,4187370,4513191,0,0,0⟩,⟨0,219,2,4513192,4679967,0,0,0⟩,⟨0,194,1,4679968,4770000,77008309359,76912243299,0⟩]
private def mask_Up_10_4_17 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201465, 24624980, 8443315, 3581918570)
  | 3 => (158565, 18044015, 6066390, 2449694555)
  | 4 => (126295, 13813280, 4340375, 1814025980)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_17 : checkProfileFor 3301 true 17 10 4 ivs_Up_10_4_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_17) (mask := mask_Up_10_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => subst hi; exact hyWU_258.symm)
    (by intro i hi; unfold mask_Up_10_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_17_3.symm | inr hi => subst hi; exact hst_Up_10_4_17_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_18_0 : statsWU 212 65 29 = (200355, 24388550, 8395640, 3531558980) := by decide +kernel
private theorem hst_Up_10_4_18_1 : statsWU 182 63 29 = (159075, 16888375, 6450695, 2111237975) := by decide +kernel
private theorem hst_Up_10_4_18_3 : statsWU 198 59 29 = (157635, 17858945, 6029965, 2412865625) := by decide +kernel
private theorem hst_Up_10_4_18_4 : statsWU 192 53 25 = (125541, 13667758, 4313894, 1785940234) := by decide +kernel
private def ivs_Up_10_4_18 : List AQInterval := [⟨4,182,2,2334068,2828095,1415739693,1312023046,0⟩,⟨3,190,2,2828096,3189575,7784685770,7657876030,0⟩,⟨3,194,2,3189576,3538588,0,0,0⟩,⟨0,207,2,3538589,3934121,7847617291,7693604714,0⟩,⟨0,212,2,3934122,4336979,0,0,0⟩,⟨0,217,2,4336980,4593075,0,0,0⟩,⟨0,220,2,4593076,4697934,0,0,0⟩,⟨1,172,1,4697935,4770000,48896847798,48823482198,0⟩]
private def mask_Up_10_4_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_10_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200355, 24388550, 8395640, 3531558980)
  | 1 => (159075, 16888375, 6450695, 2111237975)
  | 3 => (157635, 17858945, 6029965, 2412865625)
  | 4 => (125541, 13667758, 4313894, 1785940234)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_18 : checkProfileFor 3301 true 18 10 4 ivs_Up_10_4_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_18) (mask := mask_Up_10_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_199.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => subst hi; exact hyWU_258.symm)
    (by intro i hi; unfold mask_Up_10_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_18_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_18_3.symm | inr hi => subst hi; exact hst_Up_10_4_18_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_19_0 : statsWU 211 65 29 = (199245, 24153230, 8347965, 3481671140) := by decide +kernel
private theorem hst_Up_10_4_19_3 : statsWU 197 59 29 = (156705, 17674805, 5993540, 2376405905) := by decide +kernel
private theorem hst_Up_10_4_19_4 : statsWU 191 53 25 = (124787, 13522990, 4287413, 1758144778) := by decide +kernel
private theorem hst_Up_10_4_19_14 : statsWU 161 48 21 = (85008, 7830746, 2623390, 860723094) := by decide +kernel
private def ivs_Up_10_4_19 : List AQInterval := [⟨4,183,2,2465139,2867002,1670737626,1566132890,0⟩,⟨3,190,2,2867003,3179606,7753185770,7626384367,0⟩,⟨3,194,2,3179607,3528125,0,0,0⟩,⟨0,207,2,3528126,3923492,7838617291,7684607096,0⟩,⟨0,212,2,3923493,4327553,0,0,0⟩,⟨0,217,2,4327554,4582588,0,0,0⟩,⟨0,220,2,4582589,4684197,0,0,0⟩,⟨14,157,1,4684198,4770000,13592909886,13553537014,0⟩]
private def mask_Up_10_4_19 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Up_10_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199245, 24153230, 8347965, 3481671140)
  | 3 => (156705, 17674805, 5993540, 2376405905)
  | 4 => (124787, 13522990, 4287413, 1758144778)
  | 14 => (85008, 7830746, 2623390, 860723094)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_19 : checkProfileFor 3301 true 19 10 4 ivs_Up_10_4_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_19) (mask := mask_Up_10_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Up_10_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_19_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_19_4.symm | inr hi => subst hi; exact hst_Up_10_4_19_14.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_20_0 : statsWU 210 65 29 = (198135, 23919020, 8300290, 3432252830) := by decide +kernel
private theorem hst_Up_10_4_20_3 : statsWU 196 59 29 = (155775, 17491595, 5957115, 2340313535) := by decide +kernel
private theorem hst_Up_10_4_20_4 : statsWU 190 53 25 = (124033, 13378976, 4260932, 1730638104) := by decide +kernel
private theorem hst_Up_10_4_20_14 : statsWU 160 48 21 = (84392, 7731570, 2603909, 844755758) := by decide +kernel
private def ivs_Up_10_4_20 : List AQInterval := [⟨4,185,2,2596210,2973158,0,0,0⟩,⟨3,191,2,2973159,3294870,3104688230,2980093750,0⟩,⟨0,205,2,3294871,3717648,12796117291,12640795011,0⟩,⟨0,210,2,3717649,4158793,3550114442,3396108217,0⟩,⟨0,215,2,4158794,4482912,0,0,0⟩,⟨0,219,2,4482913,4643120,0,0,0⟩,⟨0,221,2,4643121,4688503,0,0,0⟩,⟨14,157,1,4688504,4770000,13592909886,13553537014,0⟩]
private def mask_Up_10_4_20 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Up_10_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198135, 23919020, 8300290, 3432252830)
  | 3 => (155775, 17491595, 5957115, 2340313535)
  | 4 => (124033, 13378976, 4260932, 1730638104)
  | 14 => (84392, 7731570, 2603909, 844755758)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_20 : checkProfileFor 3301 true 20 10 4 ivs_Up_10_4_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_20) (mask := mask_Up_10_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Up_10_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_20_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_20_4.symm | inr hi => subst hi; exact hst_Up_10_4_20_14.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_21_3 : statsWU 195 59 29 = (154845, 17309315, 5920690, 2304586655) := by decide +kernel
private theorem hst_Up_10_4_21_6 : statsWU 234 72 34 = (271635, 36514660, 12663665, 5835862760) := by decide +kernel
private theorem hst_Up_10_4_21_10 : statsWU 225 62 30 = (199485, 25446784, 8034518, 3895138654) := by decide +kernel
private theorem hst_Up_10_4_21_16 : statsWU 225 63 30 = (205003, 26198751, 8382152, 4012402509) := by decide +kernel
private def ivs_Up_10_4_21 : List AQInterval := [⟨3,191,2,2727281,3214370,8098183319,7970317559,0⟩,⟨10,215,2,3214371,3583009,16001605560,15840777684,0⟩,⟨16,219,2,3583010,3960119,9517096866,9354533703,0⟩,⟨6,230,2,3960120,4507370,19707993075,19501527667,0⟩,⟨6,236,2,4507371,4770000,1281993075,1080404415,0⟩]
private def mask_Up_10_4_21 (i : Nat) : Bool := (i == 3) || ((i == 6) || ((i == 10) || ((i == 16))))
private def pSt_Up_10_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (154845, 17309315, 5920690, 2304586655)
  | 6 => (271635, 36514660, 12663665, 5835862760)
  | 10 => (199485, 25446784, 8034518, 3895138654)
  | 16 => (205003, 26198751, 8382152, 4012402509)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_21 : checkProfileFor 3301 true 21 10 4 ivs_Up_10_4_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_21) (mask := mask_Up_10_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_147.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_198.symm)
    (by intro i hi; unfold mask_Up_10_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_21_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_21_10.symm | inr hi => subst hi; exact hst_Up_10_4_21_16.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_22_3 : statsWU 194 59 29 = (153915, 17127965, 5884265, 2269223405) := by decide +kernel
private theorem hst_Up_10_4_22_6 : statsWU 233 72 34 = (270270, 36195250, 12598460, 5761120820) := by decide +kernel
private theorem hst_Up_10_4_22_10 : statsWU 224 62 30 = (198462, 25216609, 7992420, 3843349279) := by decide +kernel
private theorem hst_Up_10_4_22_15 : statsWU 224 65 30 = (214830, 27447090, 9039910, 4190208000) := by decide +kernel
private def ivs_Up_10_4_22 : List AQInterval := [⟨3,193,2,2858352,3294266,8861678447,8731676430,0⟩,⟨10,216,2,3294267,3699969,10865608274,10707217184,0⟩,⟨15,221,2,3699970,4150650,9862079706,9692612713,0⟩,⟨6,232,2,4150651,4696681,13565493075,13360653382,0⟩,⟨6,238,2,4696682,4770000,0,0,0⟩]
private def mask_Up_10_4_22 (i : Nat) : Bool := (i == 3) || ((i == 6) || ((i == 10) || ((i == 15))))
private def pSt_Up_10_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (153915, 17127965, 5884265, 2269223405)
  | 6 => (270270, 36195250, 12598460, 5761120820)
  | 10 => (198462, 25216609, 7992420, 3843349279)
  | 15 => (214830, 27447090, 9039910, 4190208000)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_22 : checkProfileFor 3301 true 22 10 4 ivs_Up_10_4_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_22) (mask := mask_Up_10_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_147.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Up_10_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_22_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_22_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_22_10.symm | inr hi => subst hi; exact hst_Up_10_4_22_15.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_23_6 : statsWU 232 72 34 = (268905, 35877205, 12533255, 5687016335) := by decide +kernel
private theorem hst_Up_10_4_23_10 : statsWU 223 62 30 = (197439, 24987457, 7950322, 3792019231) := by decide +kernel
private theorem hst_Up_10_4_23_17 : statsWU 223 66 30 = (219077, 27930597, 9345818, 4248119813) := by decide +kernel
private def ivs_Up_10_4_23 : List AQInterval := [⟨10,214,2,2989423,3426610,21115102851,20951846129,0⟩,⟨10,218,2,3426611,3873031,6262108274,6104935577,0⟩,⟨17,223,2,3873032,4334270,7204071241,7031947127,0⟩,⟨6,234,2,4334271,4770000,7422993075,7219779097,0⟩]
private def mask_Up_10_4_23 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Up_10_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (268905, 35877205, 12533255, 5687016335)
  | 10 => (197439, 24987457, 7950322, 3792019231)
  | 17 => (219077, 27930597, 9345818, 4248119813)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_23 : checkProfileFor 3301 true 23 10 4 ivs_Up_10_4_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_23) (mask := mask_Up_10_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_147.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_10_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_23_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_23_10.symm | inr hi => subst hi; exact hst_Up_10_4_23_17.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_24_6 : statsWU 231 72 34 = (267540, 35560525, 12468050, 5613546575) := by decide +kernel
private theorem hst_Up_10_4_24_10 : statsWU 222 62 30 = (196416, 24759328, 7908224, 3741146464) := by decide +kernel
private theorem hst_Up_10_4_24_16 : statsWU 222 63 30 = (201841, 25490463, 8249999, 3853743889) := by decide +kernel
private def ivs_Up_10_4_24 : List AQInterval := [⟨10,216,2,3120494,3612179,16511602851,16349564522,0⟩,⟨16,220,2,3612180,4052835,4199599645,4039547110,0⟩,⟨6,231,2,4052836,4542739,20631989630,20423912005,0⟩,⟨6,237,2,4542740,4770000,2250989630,2047776843,0⟩]
private def mask_Up_10_4_24 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Up_10_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (267540, 35560525, 12468050, 5613546575)
  | 10 => (196416, 24759328, 7908224, 3741146464)
  | 16 => (201841, 25490463, 8249999, 3853743889)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_24 : checkProfileFor 3301 true 24 10 4 ivs_Up_10_4_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_24) (mask := mask_Up_10_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_147.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_198.symm)
    (by intro i hi; unfold mask_Up_10_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_24_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_24_10.symm | inr hi => subst hi; exact hst_Up_10_4_24_16.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_25_6 : statsWU 230 72 34 = (266175, 35245210, 12402845, 5540708810) := by decide +kernel
private theorem hst_Up_10_4_25_10 : statsWU 221 62 30 = (195393, 24532222, 7866126, 3690728932) := by decide +kernel
private theorem hst_Up_10_4_25_15 : statsWU 221 65 30 = (211482, 26700486, 8895760, 4023713076) := by decide +kernel
private def ivs_Up_10_4_25 : List AQInterval := [⟨10,217,2,3251565,3733781,11383105560,11223500047,0⟩,⟨15,221,2,3733782,4121668,9833579706,9664120256,0⟩,⟨6,232,2,4121669,4594343,21548486195,21338802308,0⟩,⟨6,237,2,4594344,4770000,2241989630,2038779225,0⟩]
private def mask_Up_10_4_25 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_10_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (266175, 35245210, 12402845, 5540708810)
  | 10 => (195393, 24532222, 7866126, 3690728932)
  | 15 => (211482, 26700486, 8895760, 4023713076)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_25 : checkProfileFor 3301 true 25 10 4 ivs_Up_10_4_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_25) (mask := mask_Up_10_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_147.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Up_10_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_25_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_25_10.symm | inr hi => subst hi; exact hst_Up_10_4_25_15.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_26_6 : statsWU 229 72 34 = (264810, 34931260, 12337640, 5468500310) := by decide +kernel
private theorem hst_Up_10_4_26_10 : statsWU 220 62 30 = (194370, 24306139, 7824028, 3640764589) := by decide +kernel
private theorem hst_Up_10_4_26_17 : statsWU 220 66 30 = (215636, 27166695, 9195530, 4078531275) := by decide +kernel
private def ivs_Up_10_4_26 : List AQInterval := [⟨10,218,2,3382636,3779267,11885602851,11724788870,0⟩,⟨17,222,2,3779268,4245596,6473574211,6302822526,0⟩,⟨6,233,2,4245597,4721261,14457989630,14251546057,0⟩,⟨6,239,2,4721262,4770000,0,0,0⟩]
private def mask_Up_10_4_26 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Up_10_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (264810, 34931260, 12337640, 5468500310)
  | 10 => (194370, 24306139, 7824028, 3640764589)
  | 17 => (215636, 27166695, 9195530, 4078531275)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_26 : checkProfileFor 3301 true 26 10 4 ivs_Up_10_4_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_26) (mask := mask_Up_10_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_147.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_10_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_26_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_26_10.symm | inr hi => subst hi; exact hst_Up_10_4_26_17.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_27_6 : statsWU 228 72 34 = (263445, 34618675, 12272435, 5396918345) := by decide +kernel
private theorem hst_Up_10_4_27_16 : statsWU 219 63 30 = (198679, 24791661, 8117846, 3699306539) := by decide +kernel
private theorem hst_Up_10_4_27_17 : statsWU 219 66 30 = (214489, 26914355, 9145434, 4023016475) := by decide +kernel
private def ivs_Up_10_4_27 : List AQInterval := [⟨16,220,2,3513707,3959226,10016594093,9852797848,0⟩,⟨17,224,2,3959227,4417574,1312074211,1142688603,0⟩,⟨6,235,2,4417575,4770000,8315489630,8110671772,0⟩]
private def mask_Up_10_4_27 (i : Nat) : Bool := (i == 6) || ((i == 16) || ((i == 17)))
private def pSt_Up_10_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (263445, 34618675, 12272435, 5396918345)
  | 16 => (198679, 24791661, 8117846, 3699306539)
  | 17 => (214489, 26914355, 9145434, 4023016475)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_27 : checkProfileFor 3301 true 27 10 4 ivs_Up_10_4_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_27) (mask := mask_Up_10_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_147.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_10_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_27_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_4_27_16.symm | inr hi => subst hi; exact hst_Up_10_4_27_17.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_28_6 : statsWU 227 72 34 = (262080, 34307455, 12207230, 5325960185) := by decide +kernel
private theorem hst_Up_10_4_28_16 : statsWU 218 63 30 = (197625, 24560835, 8073795, 3648755645) := by decide +kernel
private def ivs_Up_10_4_28 : List AQInterval := [⟨16,222,2,3644778,4126973,5273594093,5111053162,0⟩,⟨6,232,2,4126974,4636169,13440993075,13236186333,0⟩,⟨6,238,2,4636170,4770000,3120986195,2916179453,0⟩]
private def mask_Up_10_4_28 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Up_10_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (262080, 34307455, 12207230, 5325960185)
  | 16 => (197625, 24560835, 8073795, 3648755645)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_28 : checkProfileFor 3301 true 28 10 4 ivs_Up_10_4_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_28) (mask := mask_Up_10_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_147.symm | inr hi => subst hi; exact hyWU_198.symm)
    (by intro i hi; unfold mask_Up_10_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_28_6.symm | inr hi => subst hi; exact hst_Up_10_4_28_16.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_29_6 : statsWU 226 72 34 = (260715, 33997600, 12142025, 5255623100) := by decide +kernel
private theorem hst_Up_10_4_29_15 : statsWU 217 65 30 = (207018, 25720638, 8703560, 3808630860) := by decide +kernel
private def ivs_Up_10_4_29 : List AQInterval := [⟨15,223,2,3775849,4266189,4715579706,4547474820,0⟩,⟨6,234,2,4266190,4753067,15201986195,14993982015,0⟩,⟨6,239,2,4753068,4770000,0,0,0⟩]
private def mask_Up_10_4_29 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Up_10_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (260715, 33997600, 12142025, 5255623100)
  | 15 => (207018, 25720638, 8703560, 3808630860)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_29 : checkProfileFor 3301 true 29 10 4 ivs_Up_10_4_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_29) (mask := mask_Up_10_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_147.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Up_10_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_29_6.symm | inr hi => subst hi; exact hst_Up_10_4_29_15.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_30_6 : statsWU 225 72 34 = (259350, 33689110, 12076820, 5185904360) := by decide +kernel
private theorem hst_Up_10_4_30_17 : statsWU 216 66 30 = (211048, 26164217, 8995146, 3859484097) := by decide +kernel
private def ivs_Up_10_4_30 : List AQInterval := [⟨17,225,2,3906920,4372337,8230065325,8055321011,0⟩,⟨6,235,2,4372338,4770000,8151989630,7947215045,0⟩]
private def mask_Up_10_4_30 (i : Nat) : Bool := (i == 6) || ((i == 17))
private def pSt_Up_10_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (259350, 33689110, 12076820, 5185904360)
  | 17 => (211048, 26164217, 8995146, 3859484097)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_30 : checkProfileFor 3301 true 30 10 4 ivs_Up_10_4_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_30) (mask := mask_Up_10_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_147.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_10_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_4_30_6.symm | inr hi => subst hi; exact hst_Up_10_4_30_17.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_31_6 : statsWU 224 72 34 = (257985, 33381985, 12011615, 5116801235) := by decide +kernel
private def ivs_Up_10_4_31 : List AQInterval := [⟨6,232,2,4037991,4533677,20991986195,20782449595,0⟩,⟨6,236,2,4533678,4770000,1101993075,900452055,0⟩]
private def mask_Up_10_4_31 (i : Nat) : Bool := (i == 6)
private def pSt_Up_10_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (257985, 33381985, 12011615, 5116801235)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_31 : checkProfileFor 3301 true 31 10 4 ivs_Up_10_4_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_31) (mask := mask_Up_10_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_147.symm)
    (by intro i hi; unfold mask_Up_10_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_4_31_6.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_32_6 : statsWU 223 72 34 = (256620, 33076225, 11946410, 5048310995) := by decide +kernel
private def ivs_Up_10_4_32 : List AQInterval := [⟨6,234,2,4169062,4724538,14849486195,14641575310,0⟩,⟨6,239,2,4724539,4770000,0,0,0⟩]
private def mask_Up_10_4_32 (i : Nat) : Bool := (i == 6)
private def pSt_Up_10_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (256620, 33076225, 11946410, 5048310995)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_32 : checkProfileFor 3301 true 32 10 4 ivs_Up_10_4_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_32) (mask := mask_Up_10_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_147.symm)
    (by intro i hi; unfold mask_Up_10_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_4_32_6.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_33_6 : statsWU 222 72 34 = (255255, 32771830, 11881205, 4980430910) := by decide +kernel
private def ivs_Up_10_4_33 : List AQInterval := [⟨6,235,2,4300133,4770000,15516982770,15307535495,0⟩]
private def mask_Up_10_4_33 (i : Nat) : Bool := (i == 6)
private def pSt_Up_10_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (255255, 32771830, 11881205, 4980430910)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_33 : checkProfileFor 3301 true 33 10 4 ivs_Up_10_4_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_33) (mask := mask_Up_10_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_147.symm)
    (by intro i hi; unfold mask_Up_10_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_4_33_6.symm)
    (by decide +kernel)

private theorem hst_Up_10_4_34_6 : statsWU 221 72 34 = (253890, 32468800, 11816000, 4913158250) := by decide +kernel
private def ivs_Up_10_4_34 : List AQInterval := [⟨6,237,2,4431204,4770000,9374482770,9166661210,0⟩]
private def mask_Up_10_4_34 (i : Nat) : Bool := (i == 6)
private def pSt_Up_10_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (253890, 32468800, 11816000, 4913158250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_4_34 : checkProfileFor 3301 true 34 10 4 ivs_Up_10_4_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_4) (ySt := yStLit) (pSt := pSt_Up_10_4_34) (mask := mask_Up_10_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_147.symm)
    (by intro i hi; unfold mask_Up_10_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_4_34_6.symm)
    (by decide +kernel)

theorem groupUp_10_4_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 10 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_Up_10_4_6, hpr_Up_10_4_6⟩
  | 7 => exact ⟨ivs_Up_10_4_7, hpr_Up_10_4_7⟩
  | 8 => exact ⟨ivs_Up_10_4_8, hpr_Up_10_4_8⟩
  | 9 => exact ⟨ivs_Up_10_4_9, hpr_Up_10_4_9⟩
  | 10 => exact ⟨ivs_Up_10_4_10, hpr_Up_10_4_10⟩
  | 11 => exact ⟨ivs_Up_10_4_11, hpr_Up_10_4_11⟩
  | 12 => exact ⟨ivs_Up_10_4_12, hpr_Up_10_4_12⟩
  | 13 => exact ⟨ivs_Up_10_4_13, hpr_Up_10_4_13⟩
  | 14 => exact ⟨ivs_Up_10_4_14, hpr_Up_10_4_14⟩
  | 15 => exact ⟨ivs_Up_10_4_15, hpr_Up_10_4_15⟩
  | 16 => exact ⟨ivs_Up_10_4_16, hpr_Up_10_4_16⟩
  | 17 => exact ⟨ivs_Up_10_4_17, hpr_Up_10_4_17⟩
  | 18 => exact ⟨ivs_Up_10_4_18, hpr_Up_10_4_18⟩
  | 19 => exact ⟨ivs_Up_10_4_19, hpr_Up_10_4_19⟩
  | 20 => exact ⟨ivs_Up_10_4_20, hpr_Up_10_4_20⟩
  | 21 => exact ⟨ivs_Up_10_4_21, hpr_Up_10_4_21⟩
  | 22 => exact ⟨ivs_Up_10_4_22, hpr_Up_10_4_22⟩
  | 23 => exact ⟨ivs_Up_10_4_23, hpr_Up_10_4_23⟩
  | 24 => exact ⟨ivs_Up_10_4_24, hpr_Up_10_4_24⟩
  | 25 => exact ⟨ivs_Up_10_4_25, hpr_Up_10_4_25⟩
  | 26 => exact ⟨ivs_Up_10_4_26, hpr_Up_10_4_26⟩
  | 27 => exact ⟨ivs_Up_10_4_27, hpr_Up_10_4_27⟩
  | 28 => exact ⟨ivs_Up_10_4_28, hpr_Up_10_4_28⟩
  | 29 => exact ⟨ivs_Up_10_4_29, hpr_Up_10_4_29⟩
  | 30 => exact ⟨ivs_Up_10_4_30, hpr_Up_10_4_30⟩
  | 31 => exact ⟨ivs_Up_10_4_31, hpr_Up_10_4_31⟩
  | 32 => exact ⟨ivs_Up_10_4_32, hpr_Up_10_4_32⟩
  | 33 => exact ⟨ivs_Up_10_4_33, hpr_Up_10_4_33⟩
  | 34 => exact ⟨ivs_Up_10_4_34, hpr_Up_10_4_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
