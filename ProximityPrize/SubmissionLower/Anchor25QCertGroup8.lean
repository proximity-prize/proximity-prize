import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Lo_5_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (yB160, yT160)
  | 5 => (yB234, yT234)
  | 7 => (yB181, yT181)
  | 9 => (yB260, yT260)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo_5_2_3_2 : statsWU 214 70 32 = (231660, 28701816, 10457832, 4206600684) := by decide +kernel
private theorem hst_Lo_5_2_3_5 : statsWU 207 58 27 = (160384, 18857888, 6027406, 2657568928) := by decide +kernel
private theorem hst_Lo_5_2_3_9 : statsWU 192 53 23 = (123876, 13485868, 4229168, 1762221784) := by decide +kernel
private def ivs_Lo_5_2_3 : List AQInterval := [⟨5,171,6,388108,566148,0,0,0⟩,⟨9,159,5,566149,690243,2287500605,2089013706,0⟩,⟨9,162,5,690244,777905,3315487490,3111691907,0⟩,⟨5,176,5,777906,908878,19311357024,19054178836,0⟩,⟨5,179,5,908879,1017647,0,0,0⟩,⟨5,183,5,1017648,1138465,0,0,0⟩,⟨5,186,5,1138466,1210442,0,0,0⟩,⟨9,170,4,1210443,1320907,26039591730,25874924070,0⟩,⟨5,183,4,1320908,1452074,47419487695,47211396175,0⟩,⟨2,159,0,1452075,3970000,0,0,0⟩]
private def mask_Lo_5_2_3 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_5_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (231660, 28701816, 10457832, 4206600684)
  | 5 => (160384, 18857888, 6027406, 2657568928)
  | 9 => (123876, 13485868, 4229168, 1762221784)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_3 : checkProfileFor 2550 false 3 5 2 ivs_Lo_5_2_3 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_3) (mask := mask_Lo_5_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => subst hi; exact hyWU_260.symm)
    (by intro i hi; unfold mask_Lo_5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_2_3_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_2_3_5.symm | inr hi => subst hi; exact hst_Lo_5_2_3_9.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_4_2 : statsWU 213 70 32 = (230373, 28426398, 10398179, 4147661232) := by decide +kernel
private theorem hst_Lo_5_2_4_5 : statsWU 206 58 27 = (159488, 18672416, 5992980, 2619176224) := by decide +kernel
private theorem hst_Lo_5_2_4_9 : statsWU 191 53 23 = (123132, 13343020, 4203196, 1734794968) := by decide +kernel
private def ivs_Lo_5_2_4 : List AQInterval := [⟨9,161,5,519179,705252,22387470221,22174925949,0⟩,⟨5,174,5,705253,811764,42847341504,42581665928,0⟩,⟨5,177,5,811765,937809,19991351835,19732046124,0⟩,⟨5,180,5,937810,1047800,0,0,0⟩,⟨5,183,5,1047801,1136413,0,0,0⟩,⟨5,186,5,1136414,1208067,0,0,0⟩,⟨9,170,4,1208068,1318007,26035591730,25870924467,0⟩,⟨9,172,4,1318008,1428735,9383598726,9223361586,0⟩,⟨9,175,4,1428736,1529658,12107588248,11942920985,0⟩,⟨2,202,5,1529659,1625061,3419101546,3062075873,0⟩,⟨2,159,0,1625062,3970000,0,0,0⟩]
private def mask_Lo_5_2_4 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_5_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (230373, 28426398, 10398179, 4147661232)
  | 5 => (159488, 18672416, 5992980, 2619176224)
  | 9 => (123132, 13343020, 4203196, 1734794968)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_4 : checkProfileFor 2550 false 4 5 2 ivs_Lo_5_2_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_4) (mask := mask_Lo_5_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => subst hi; exact hyWU_260.symm)
    (by intro i hi; unfold mask_Lo_5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_2_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_2_4_5.symm | inr hi => subst hi; exact hst_Lo_5_2_4_9.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_5_2 : statsWU 212 70 32 = (229086, 28152267, 10338526, 4089271329) := by decide +kernel
private theorem hst_Lo_5_2_5_5 : statsWU 205 58 27 = (158592, 18487840, 5958554, 2581153568) := by decide +kernel
private theorem hst_Lo_5_2_5_9 : statsWU 190 53 23 = (122388, 13200916, 4177224, 1707653104) := by decide +kernel
private def ivs_Lo_5_2_5 : List AQInterval := [⟨9,164,5,650250,824198,3807478819,3600192018,0⟩,⟨5,177,5,824199,935919,19919351835,19660053270,0⟩,⟨5,180,5,935920,1045854,0,0,0⟩,⟨5,183,5,1045855,1134329,0,0,0⟩,⟨5,186,5,1134330,1205710,0,0,0⟩,⟨9,170,4,1205711,1315167,26023591730,25858925658,0⟩,⟨9,172,4,1315168,1425740,9383598726,9223361586,0⟩,⟨9,175,4,1425741,1526820,12095588248,11930922176,0⟩,⟨2,202,5,1526821,1621660,3011101546,2654116367,0⟩,⟨2,205,5,1621661,1708828,0,0,0⟩,⟨5,192,4,1708829,1841737,12871483538,12665170578,0⟩,⟨2,159,0,1841738,3970000,0,0,0⟩]
private def mask_Lo_5_2_5 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_5_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (229086, 28152267, 10338526, 4089271329)
  | 5 => (158592, 18487840, 5958554, 2581153568)
  | 9 => (122388, 13200916, 4177224, 1707653104)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_5 : checkProfileFor 2550 false 5 5 2 ivs_Lo_5_2_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_5) (mask := mask_Lo_5_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => subst hi; exact hyWU_260.symm)
    (by intro i hi; unfold mask_Lo_5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_2_5_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_2_5_5.symm | inr hi => subst hi; exact hst_Lo_5_2_5_9.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_6_2 : statsWU 211 70 32 = (227799, 27879423, 10278873, 4031428401) := by decide +kernel
private theorem hst_Lo_5_2_6_5 : statsWU 204 58 27 = (157696, 18304160, 5924128, 2543499168) := by decide +kernel
private theorem hst_Lo_5_2_6_9 : statsWU 189 53 23 = (121644, 13059556, 4151252, 1680794704) := by decide +kernel
private def ivs_Lo_5_2_6 : List AQInterval := [⟨5,179,5,781321,990827,21139341504,20875820447,0⟩,⟨5,182,5,990828,1104070,0,0,0⟩,⟨5,185,5,1104071,1182504,0,0,0⟩,⟨9,169,4,1182505,1275486,25115595223,24952405991,0⟩,⟨9,171,4,1275487,1381923,8551602238,8392841938,0⟩,⟨9,174,4,1381924,1493715,11143591730,10980402498,0⟩,⟨2,201,5,1493716,1586776,379108610,25189065,0⟩,⟨2,204,5,1586777,1673930,6903087515,6540145748,0⟩,⟨5,191,4,1673931,1802675,11579487695,11374953295,0⟩,⟨5,194,4,1802676,1925962,0,0,0⟩,⟨2,202,4,1925963,2081413,72599278411,72305602028,0⟩,⟨2,160,0,2081414,3970000,0,0,0⟩]
private def mask_Lo_5_2_6 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_5_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (227799, 27879423, 10278873, 4031428401)
  | 5 => (157696, 18304160, 5924128, 2543499168)
  | 9 => (121644, 13059556, 4151252, 1680794704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_6 : checkProfileFor 2550 false 6 5 2 ivs_Lo_5_2_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_6) (mask := mask_Lo_5_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => subst hi; exact hyWU_260.symm)
    (by intro i hi; unfold mask_Lo_5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_2_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_2_6_5.symm | inr hi => subst hi; exact hst_Lo_5_2_6_9.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_7_2 : statsWU 210 70 32 = (226512, 27607866, 10219220, 3974129874) := by decide +kernel
private theorem hst_Lo_5_2_7_5 : statsWU 203 58 27 = (156800, 18121376, 5889702, 2506211232) := by decide +kernel
private theorem hst_Lo_5_2_7_7 : statsWU 203 66 29 = (194940, 22891675, 8268515, 3182117435) := by decide +kernel
private theorem hst_Lo_5_2_7_9 : statsWU 188 53 23 = (120900, 12918940, 4125280, 1654218280) := by decide +kernel
private def ivs_Lo_5_2_7 : List AQInterval := [⟨5,182,5,912392,1101970,0,0,0⟩,⟨5,185,5,1101971,1180195,0,0,0⟩,⟨9,169,4,1180196,1272704,25091595223,24928408373,0⟩,⟨9,171,4,1272705,1378995,8551602238,8392841938,0⟩,⟨9,174,4,1378996,1490941,11119591730,10956404880,0⟩,⟨2,201,5,1490942,1582122,0,0,0⟩,⟨2,203,5,1582123,1643763,4011094514,3651218381,0⟩,⟨5,190,4,1643764,1759499,10327491862,10124736022,0⟩,⟨5,193,4,1759500,1869529,14191479392,13983389460,0⟩,⟨7,195,4,1869530,1980142,33859381566,33610502663,0⟩,⟨7,198,4,1980143,2137959,8899386664,8655008947,0⟩,⟨2,207,4,2137960,2304599,49775272798,49481633336,0⟩,⟨2,160,0,2304600,3970000,0,0,0⟩]
private def mask_Lo_5_2_7 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_5_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (226512, 27607866, 10219220, 3974129874)
  | 5 => (156800, 18121376, 5889702, 2506211232)
  | 7 => (194940, 22891675, 8268515, 3182117435)
  | 9 => (120900, 12918940, 4125280, 1654218280)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_7 : checkProfileFor 2550 false 7 5 2 ivs_Lo_5_2_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_7) (mask := mask_Lo_5_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => subst hi; exact hyWU_260.symm)
    (by intro i hi; unfold mask_Lo_5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_2_7_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_2_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_2_7_7.symm | inr hi => subst hi; exact hst_Lo_5_2_7_9.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_8_2 : statsWU 209 70 32 = (225225, 27337596, 10159567, 3917373174) := by decide +kernel
private theorem hst_Lo_5_2_8_5 : statsWU 202 58 27 = (155904, 17939488, 5855276, 2469287968) := by decide +kernel
private theorem hst_Lo_5_2_8_7 : statsWU 202 66 29 = (193800, 22660255, 8218860, 3135139175) := by decide +kernel
private theorem hst_Lo_5_2_8_9 : statsWU 187 53 23 = (120156, 12779068, 4099308, 1627922344) := by decide +kernel
private def ivs_Lo_5_2_8 : List AQInterval := [⟨5,186,5,1043463,1198139,607331246,341775564,0⟩,⟨9,170,4,1198140,1306675,25883591730,25718939553,0⟩,⟨9,172,4,1306676,1417080,9367598726,9207363174,0⟩,⟨9,175,4,1417081,1518761,11955588248,11790936071,0⟩,⟨2,202,5,1518762,1610497,1251101546,894291047,0⟩,⟨5,190,4,1610498,1716026,33359475259,33147842102,0⟩,⟨5,192,4,1716027,1833213,12855483538,12649172166,0⟩,⟨5,195,4,1833214,1956587,0,0,0⟩,⟨7,197,4,1956588,2055377,38191371434,37938040176,0⟩,⟨2,205,4,2055378,2221373,43675284050,43386717057,0⟩,⟨2,209,4,2221374,2418212,18239284050,17953241580,0⟩,⟨2,160,0,2418213,3970000,0,0,0⟩]
private def mask_Lo_5_2_8 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_5_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (225225, 27337596, 10159567, 3917373174)
  | 5 => (155904, 17939488, 5855276, 2469287968)
  | 7 => (193800, 22660255, 8218860, 3135139175)
  | 9 => (120156, 12779068, 4099308, 1627922344)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_8 : checkProfileFor 2550 false 8 5 2 ivs_Lo_5_2_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_8) (mask := mask_Lo_5_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => subst hi; exact hyWU_260.symm)
    (by intro i hi; unfold mask_Lo_5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_2_8_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_2_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_2_8_7.symm | inr hi => subst hi; exact hst_Lo_5_2_8_9.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_9_2 : statsWU 208 70 32 = (223938, 27068613, 10099914, 3861155727) := by decide +kernel
private theorem hst_Lo_5_2_9_5 : statsWU 201 58 27 = (155008, 17758496, 5820850, 2432727584) := by decide +kernel
private theorem hst_Lo_5_2_9_7 : statsWU 201 66 29 = (192660, 22429975, 8169205, 3088622615) := by decide +kernel
private theorem hst_Lo_5_2_9_9 : statsWU 186 53 23 = (119412, 12639940, 4073336, 1601905408) := by decide +kernel
private def ivs_Lo_5_2_9 : List AQInterval := [⟨5,190,5,1174534,1224253,0,0,0⟩,⟨9,170,4,1224254,1303309,25779591730,25614949875,0⟩,⟨9,172,4,1303310,1414296,9343598726,9183365556,0⟩,⟨9,175,4,1414297,1516232,11851588248,11686946393,0⟩,⟨5,188,4,1516233,1644045,30707483538,30499400355,0⟩,⟨5,190,4,1644046,1752994,10323491862,10120736419,0⟩,⟨5,193,4,1752995,1863445,14123479392,13915396209,0⟩,⟨5,195,4,1863446,1953630,0,0,0⟩,⟨7,197,4,1953631,2052066,37819371434,37566077097,0⟩,⟨2,205,4,2052067,2218001,43303284050,43014753978,0⟩,⟨2,208,4,2218002,2376922,15155289714,14871801939,0⟩,⟨2,212,4,2376923,2550567,0,0,0⟩,⟨2,159,0,2550568,3970000,0,0,0⟩]
private def mask_Lo_5_2_9 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_5_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (223938, 27068613, 10099914, 3861155727)
  | 5 => (155008, 17758496, 5820850, 2432727584)
  | 7 => (192660, 22429975, 8169205, 3088622615)
  | 9 => (119412, 12639940, 4073336, 1601905408)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_9 : checkProfileFor 2550 false 9 5 2 ivs_Lo_5_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_9) (mask := mask_Lo_5_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => subst hi; exact hyWU_260.symm)
    (by intro i hi; unfold mask_Lo_5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_2_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_2_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_2_9_7.symm | inr hi => subst hi; exact hst_Lo_5_2_9_9.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_10_2 : statsWU 207 70 32 = (222651, 26800917, 10040261, 3805474959) := by decide +kernel
private theorem hst_Lo_5_2_10_5 : statsWU 200 58 27 = (154112, 17578400, 5786424, 2396528288) := by decide +kernel
private theorem hst_Lo_5_2_10_7 : statsWU 200 66 29 = (191520, 22200835, 8119550, 3042565475) := by decide +kernel
private theorem hst_Lo_5_2_10_9 : statsWU 185 53 23 = (118668, 12501556, 4047364, 1576165984) := by decide +kernel
private def ivs_Lo_5_2_10 : List AQInterval := [⟨9,173,4,1305605,1449023,10095595223,9933896726,0⟩,⟨9,175,4,1449024,1532840,0,0,0⟩,⟨5,188,4,1532841,1641066,30635483538,30427407501,0⟩,⟨5,190,4,1641067,1749817,10311491862,10108737610,0⟩,⟨5,193,4,1749818,1860512,14051479392,13843403355,0⟩,⟨5,195,4,1860513,1950696,0,0,0⟩,⟨7,197,4,1950697,2048741,37375371434,37122121164,0⟩,⟨7,200,4,2048742,2208056,12811376489,12562571031,0⟩,⟨2,208,4,2208057,2373983,14851289714,14567832111,0⟩,⟨2,212,4,2373984,2547343,0,0,0⟩,⟨2,216,4,2547344,2697971,0,0,0⟩,⟨2,159,0,2697972,3970000,0,0,0⟩]
private def mask_Lo_5_2_10 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_5_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (222651, 26800917, 10040261, 3805474959)
  | 5 => (154112, 17578400, 5786424, 2396528288)
  | 7 => (191520, 22200835, 8119550, 3042565475)
  | 9 => (118668, 12501556, 4047364, 1576165984)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_10 : checkProfileFor 2550 false 10 5 2 ivs_Lo_5_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_10) (mask := mask_Lo_5_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => subst hi; exact hyWU_260.symm)
    (by intro i hi; unfold mask_Lo_5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_2_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_2_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_2_10_7.symm | inr hi => subst hi; exact hst_Lo_5_2_10_9.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_11_2 : statsWU 206 70 32 = (221364, 26534508, 9980608, 3750328296) := by decide +kernel
private theorem hst_Lo_5_2_11_5 : statsWU 199 58 27 = (153216, 17399200, 5751998, 2360688288) := by decide +kernel
private theorem hst_Lo_5_2_11_7 : statsWU 199 66 29 = (190380, 21972835, 8069895, 2996965475) := by decide +kernel
private def ivs_Lo_5_2_11 : List AQInterval := [⟨7,198,5,1436676,1476515,0,0,0⟩,⟨5,187,4,1476516,1596179,29343487695,29137190218,0⟩,⟨5,189,4,1596180,1674268,31723479392,31513649409,0⟩,⟨5,191,4,1674269,1787193,11495487695,11290961632,0⟩,⟨5,194,4,1787194,1887951,15191475259,14981645276,0⟩,⟨5,196,4,1887952,1982385,0,0,0⟩,⟨7,198,4,1982386,2124026,8215386664,7971076834,0⟩,⟨2,206,4,2124027,2249748,44907278411,44616350459,0⟩,⟨2,209,4,2249749,2409703,17119284050,16833352740,0⟩,⟨2,213,4,2409704,2583078,0,0,0⟩,⟨2,217,4,2583079,2725222,0,0,0⟩,⟨2,204,3,2725223,3034492,90903469411,90683803356,0⟩,⟨2,160,0,3034493,3970000,0,0,0⟩]
private def mask_Lo_5_2_11 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_5_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (221364, 26534508, 9980608, 3750328296)
  | 5 => (153216, 17399200, 5751998, 2360688288)
  | 7 => (190380, 21972835, 8069895, 2996965475)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_11 : checkProfileFor 2550 false 11 5 2 ivs_Lo_5_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_11) (mask := mask_Lo_5_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Lo_5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_2_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_2_11_5.symm | inr hi => subst hi; exact hst_Lo_5_2_11_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_12_2 : statsWU 205 70 32 = (220077, 26269386, 9920955, 3695713164) := by decide +kernel
private theorem hst_Lo_5_2_12_5 : statsWU 198 58 27 = (152320, 17220896, 5717572, 2325205792) := by decide +kernel
private theorem hst_Lo_5_2_12_7 : statsWU 198 66 29 = (189240, 21745975, 8020240, 2951820335) := by decide +kernel
private def ivs_Lo_5_2_12 : List AQInterval := [⟨2,206,5,1567747,1665558,3083073624,2714996265,0⟩,⟨5,191,4,1665559,1784176,11423487695,11218968778,0⟩,⟨5,194,4,1784177,1885253,14999475259,14789664332,0⟩,⟨5,196,4,1885254,1979344,0,0,0⟩,⟨7,198,4,1979345,2120130,7911386664,7667107006,0⟩,⟨2,206,4,2120131,2246452,44203278411,43912420331,0⟩,⟨2,209,4,2246453,2406804,16595284050,16309404747,0⟩,⟨2,213,4,2406805,2579392,0,0,0⟩,⟨2,217,4,2579393,2721741,0,0,0⟩,⟨2,220,4,2721742,2804607,0,0,0⟩,⟨2,206,3,2804608,3103233,97447460915,97223772456,0⟩,⟨2,159,0,3103234,3970000,0,0,0⟩]
private def mask_Lo_5_2_12 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_5_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (220077, 26269386, 9920955, 3695713164)
  | 5 => (152320, 17220896, 5717572, 2325205792)
  | 7 => (189240, 21745975, 8020240, 2951820335)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_12 : checkProfileFor 2550 false 12 5 2 ivs_Lo_5_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_12) (mask := mask_Lo_5_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Lo_5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_2_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_2_12_5.symm | inr hi => subst hi; exact hst_Lo_5_2_12_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_13_2 : statsWU 204 70 32 = (218790, 26005551, 9861302, 3641626989) := by decide +kernel
private theorem hst_Lo_5_2_13_5 : statsWU 197 58 27 = (151424, 17043488, 5683146, 2290079008) := by decide +kernel
private theorem hst_Lo_5_2_13_7 : statsWU 197 66 29 = (188100, 21520255, 7970585, 2907127775) := by decide +kernel
private def ivs_Lo_5_2_13 : List AQInterval := [⟨5,193,4,1698818,1852031,13611479392,13403447025,0⟩,⟨5,195,4,1852032,1941431,0,0,0⟩,⟨7,197,4,1941432,2036914,35535371434,35282303784,0⟩,⟨7,199,4,2036915,2158959,9503381566,9256919996,0⟩,⟨2,207,4,2158960,2323177,11043295401,10762473481,0⟩,⟨2,211,4,2323178,2474332,20947272798,20656494515,0⟩,⟨2,215,4,2474333,2649627,0,0,0⟩,⟨2,218,4,2649628,2747131,0,0,0⟩,⟨7,199,3,2747132,2966638,58019538080,57830397355,0⟩,⟨2,208,3,2966639,3250266,73487465154,73267837608,0⟩,⟨2,159,0,3250267,3970000,0,0,0⟩]
private def mask_Lo_5_2_13 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_5_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (218790, 26005551, 9861302, 3641626989)
  | 5 => (151424, 17043488, 5683146, 2290079008)
  | 7 => (188100, 21520255, 7970585, 2907127775)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_13 : checkProfileFor 2550 false 13 5 2 ivs_Lo_5_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_13) (mask := mask_Lo_5_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Lo_5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_2_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_5_2_13_5.symm | inr hi => subst hi; exact hst_Lo_5_2_13_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_14_2 : statsWU 203 70 32 = (217503, 25743003, 9801649, 3588067197) := by decide +kernel
private theorem hst_Lo_5_2_14_7 : statsWU 196 66 29 = (186960, 21295675, 7920930, 2862885515) := by decide +kernel
private def ivs_Lo_5_2_14 : List AQInterval := [⟨7,196,4,1829889,1992108,32955376489,32704571739,0⟩,⟨7,198,4,1992109,2111978,7095386664,6851187994,0⟩,⟨2,206,4,2111979,2239532,42487278411,42196590644,0⟩,⟨2,209,4,2239533,2400764,15279284050,14993535360,0⟩,⟨2,213,4,2400765,2571371,0,0,0⟩,⟨2,217,4,2571372,2714039,0,0,0⟩,⟨2,220,4,2714040,2793562,0,0,0⟩,⟨7,200,3,2793563,3016857,60607534264,60416621728,0⟩,⟨2,209,3,3016858,3287930,76531460915,76309848369,0⟩,⟨2,214,3,3287931,3646646,32519465154,32303903682,0⟩,⟨2,160,0,3646647,3970000,0,0,0⟩]
private def mask_Lo_5_2_14 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_5_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (217503, 25743003, 9801649, 3588067197)
  | 7 => (186960, 21295675, 7920930, 2862885515)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_14 : checkProfileFor 2550 false 14 5 2 ivs_Lo_5_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_14) (mask := mask_Lo_5_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Lo_5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_2_14_2.symm | inr hi => subst hi; exact hst_Lo_5_2_14_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_15_2 : statsWU 202 70 32 = (216216, 25481742, 9741996, 3535031214) := by decide +kernel
private theorem hst_Lo_5_2_15_7 : statsWU 195 66 29 = (185820, 21072235, 7871275, 2819091275) := by decide +kernel
private def ivs_Lo_5_2_15 : List AQInterval := [⟨7,199,4,1960960,2094815,37095361395,36838153432,0⟩,⟨2,206,4,2094816,2235821,41463278411,41172692276,0⟩,⟨2,209,4,2235822,2397556,14475284050,14189615157,0⟩,⟨2,213,4,2397557,2566970,0,0,0⟩,⟨2,217,4,2566971,2707807,0,0,0⟩,⟨2,220,4,2707808,2786776,0,0,0⟩,⟨7,200,3,2786777,3013133,60339534264,60148648327,0⟩,⟨2,209,3,3013134,3285049,76147460915,75925886481,0⟩,⟨2,213,3,3285050,3596530,28955469411,28741951695,0⟩,⟨2,159,0,3596531,3970000,0,0,0⟩]
private def mask_Lo_5_2_15 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_5_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (216216, 25481742, 9741996, 3535031214)
  | 7 => (185820, 21072235, 7871275, 2819091275)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_15 : checkProfileFor 2550 false 15 5 2 ivs_Lo_5_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_15) (mask := mask_Lo_5_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Lo_5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_2_15_2.symm | inr hi => subst hi; exact hst_Lo_5_2_15_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_16_2 : statsWU 201 70 32 = (214929, 25221768, 9682343, 3482516466) := by decide +kernel
private theorem hst_Lo_5_2_16_7 : statsWU 194 66 29 = (184680, 20849935, 7821620, 2775742775) := by decide +kernel
private def ivs_Lo_5_2_16 : List AQInterval := [⟨7,202,4,2092031,2255374,12667366402,12414570697,0⟩,⟨2,209,4,2255375,2393879,13563284050,13277705673,0⟩,⟨2,212,4,2393880,2523566,0,0,0⟩,⟨2,216,4,2523567,2667479,0,0,0⟩,⟨2,219,4,2667480,2756941,0,0,0⟩,⟨7,199,3,2756942,2954631,57363538080,57174462463,0⟩,⟨2,208,3,2954632,3233156,72511465154,72291934476,0⟩,⟨2,213,3,3233157,3593971,28739469411,28525973133,0⟩,⟨2,219,3,3593972,3944360,0,0,0⟩,⟨2,159,0,3944361,3970000,0,0,0⟩]
private def mask_Lo_5_2_16 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_5_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (214929, 25221768, 9682343, 3482516466)
  | 7 => (184680, 20849935, 7821620, 2775742775)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_16 : checkProfileFor 2550 false 16 5 2 ivs_Lo_5_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_16) (mask := mask_Lo_5_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Lo_5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_2_16_2.symm | inr hi => subst hi; exact hst_Lo_5_2_16_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_17_2 : statsWU 200 70 32 = (213642, 24963081, 9622690, 3430520379) := by decide +kernel
private theorem hst_Lo_5_2_17_7 : statsWU 193 66 29 = (183540, 20628775, 7771965, 2732837735) := by decide +kernel
private def ivs_Lo_5_2_17 : List AQInterval := [⟨2,210,4,2223102,2426626,14579278411,14291360513,0⟩,⟨2,213,4,2426627,2555587,0,0,0⟩,⟨2,216,4,2555588,2659699,0,0,0⟩,⟨2,219,4,2659700,2749523,0,0,0⟩,⟨7,199,3,2749524,2950633,57039538080,56850494620,0⟩,⟨2,208,3,2950634,3230097,72059465154,71839979337,0⟩,⟨2,213,3,3230098,3591439,28471469411,28257999732,0⟩,⟨2,219,3,3591440,3941776,0,0,0⟩,⟨2,202,2,3941777,3970000,158327642019,158169809508,0⟩]
private def mask_Lo_5_2_17 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_5_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (213642, 24963081, 9622690, 3430520379)
  | 7 => (183540, 20628775, 7771965, 2732837735)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_17 : checkProfileFor 2550 false 17 5 2 ivs_Lo_5_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_17) (mask := mask_Lo_5_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Lo_5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_2_17_2.symm | inr hi => subst hi; exact hst_Lo_5_2_17_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_18_2 : statsWU 199 70 32 = (212355, 24705681, 9563037, 3379040379) := by decide +kernel
private theorem hst_Lo_5_2_18_7 : statsWU 192 66 29 = (182400, 20408755, 7722310, 2690373875) := by decide +kernel
private def ivs_Lo_5_2_18 : List AQInterval := [⟨2,213,4,2354173,2549059,0,0,0⟩,⟨2,216,4,2549060,2651269,0,0,0⟩,⟨2,219,4,2651270,2736469,0,0,0⟩,⟨7,199,3,2736470,2946589,56655538080,56466532732,0⟩,⟨7,203,3,2946590,3215354,41391534264,41202528916,0⟩,⟨2,212,3,3215355,3484537,54579460915,54360027105,0⟩,⟨2,217,3,3484538,3824358,11119465154,10906027632,0⟩,⟨2,223,3,3824359,3970000,0,0,0⟩]
private def mask_Lo_5_2_18 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_5_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (212355, 24705681, 9563037, 3379040379)
  | 7 => (182400, 20408755, 7722310, 2690373875)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_18 : checkProfileFor 2550 false 18 5 2 ivs_Lo_5_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_18) (mask := mask_Lo_5_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Lo_5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_2_18_2.symm | inr hi => subst hi; exact hst_Lo_5_2_18_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_19_2 : statsWU 198 70 32 = (211068, 24449568, 9503384, 3328073892) := by decide +kernel
private theorem hst_Lo_5_2_19_7 : statsWU 191 66 29 = (181260, 20189875, 7672655, 2648348915) := by decide +kernel
private def ivs_Lo_5_2_19 : List AQInterval := [⟨2,217,4,2485244,2670015,0,0,0⟩,⟨2,219,4,2670016,2719961,0,0,0⟩,⟨7,199,3,2719962,2942469,56203538080,56014577593,0⟩,⟨7,203,3,2942470,3212312,40939534264,40750573777,0⟩,⟨2,212,3,3212313,3482113,53979460915,53760086655,0⟩,⟨2,217,3,3482114,3822212,10735465154,10522065744,0⟩,⟨2,223,3,3822213,3970000,0,0,0⟩]
private def mask_Lo_5_2_19 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_5_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (211068, 24449568, 9503384, 3328073892)
  | 7 => (181260, 20189875, 7672655, 2648348915)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_19 : checkProfileFor 2550 false 19 5 2 ivs_Lo_5_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_19) (mask := mask_Lo_5_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Lo_5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_2_19_2.symm | inr hi => subst hi; exact hst_Lo_5_2_19_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_20_2 : statsWU 197 70 32 = (209781, 24194742, 9443731, 3277618344) := by decide +kernel
private theorem hst_Lo_5_2_20_7 : statsWU 190 66 29 = (180120, 19972135, 7623000, 2606760575) := by decide +kernel
private def ivs_Lo_5_2_20 : List AQInterval := [⟨2,221,4,2616315,2707026,0,0,0⟩,⟨7,198,3,2707027,2871541,53287541911,53100391744,0⟩,⟨7,201,3,2871542,3102153,35499541911,35314157203,0⟩,⟨2,210,3,3102154,3381702,47379469411,47164123113,0⟩,⟨2,215,3,3381703,3675846,33387460915,33170130411,0⟩,⟨2,220,3,3675847,3970000,0,0,0⟩]
private def mask_Lo_5_2_20 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_5_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (209781, 24194742, 9443731, 3277618344)
  | 7 => (180120, 19972135, 7623000, 2606760575)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_20 : checkProfileFor 2550 false 20 5 2 ivs_Lo_5_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_20) (mask := mask_Lo_5_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Lo_5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_2_20_2.symm | inr hi => subst hi; exact hst_Lo_5_2_20_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_21_2 : statsWU 196 70 32 = (208494, 23941203, 9384078, 3227671161) := by decide +kernel
private theorem hst_Lo_5_2_21_7 : statsWU 189 66 29 = (178980, 19755535, 7573345, 2565606575) := by decide +kernel
private def ivs_Lo_5_2_21 : List AQInterval := [⟨7,199,3,2747386,2932472,55079538080,54890689150,0⟩,⟨7,202,3,2932473,3154406,37439538080,37252439920,0⟩,⟨2,211,3,3154407,3429584,49659465154,49442202537,0⟩,⟨2,216,3,3429585,3772423,6719469411,6508158618,0⟩,⟨2,222,3,3772424,3970000,0,0,0⟩]
private def mask_Lo_5_2_21 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_5_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (208494, 23941203, 9384078, 3227671161)
  | 7 => (178980, 19755535, 7573345, 2565606575)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_21 : checkProfileFor 2550 false 21 5 2 ivs_Lo_5_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_21) (mask := mask_Lo_5_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Lo_5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_2_21_2.symm | inr hi => subst hi; exact hst_Lo_5_2_21_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_22_2 : statsWU 195 70 32 = (207207, 23688951, 9324425, 3178229769) := by decide +kernel
private theorem hst_Lo_5_2_22_7 : statsWU 188 66 29 = (177840, 19540075, 7523690, 2524884635) := by decide +kernel
private def ivs_Lo_5_2_22 : List AQInterval := [⟨7,201,3,2878457,3094722,34523541911,34338254071,0⟩,⟨2,210,3,3094723,3375805,46095469411,45880250550,0⟩,⟨2,215,3,3375806,3671580,31931460915,31714274919,0⟩,⟨2,220,3,3671581,3970000,0,0,0⟩]
private def mask_Lo_5_2_22 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_5_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (207207, 23688951, 9324425, 3178229769)
  | 7 => (177840, 19540075, 7523690, 2524884635)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_22 : checkProfileFor 2550 false 22 5 2 ivs_Lo_5_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_22) (mask := mask_Lo_5_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Lo_5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_5_2_22_2.symm | inr hi => subst hi; exact hst_Lo_5_2_22_7.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_23_2 : statsWU 194 70 32 = (205920, 23437986, 9264772, 3129291594) := by decide +kernel
private def ivs_Lo_5_2_23 : List AQInterval := [⟨2,209,3,3009528,3261664,70219460915,69998474835,0⟩,⟨2,213,3,3261665,3575844,25503469411,25290294306,0⟩,⟨2,218,3,3575845,3856718,11339460915,11124318675,0⟩,⟨2,224,3,3856719,3970000,0,0,0⟩]
private def mask_Lo_5_2_23 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_5_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (205920, 23437986, 9264772, 3129291594)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_23 : checkProfileFor 2550 false 23 5 2 ivs_Lo_5_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_23) (mask := mask_Lo_5_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Lo_5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_5_2_23_2.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_24_2 : statsWU 193 70 32 = (204633, 23188308, 9205119, 3080854062) := by decide +kernel
private def ivs_Lo_5_2_24 : List AQInterval := [⟨2,211,3,3140599,3420863,47059465154,46842460587,0⟩,⟨2,216,3,3420864,3764944,4911469411,4700338062,0⟩,⟨2,222,3,3764945,3970000,0,0,0⟩]
private def mask_Lo_5_2_24 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_5_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (204633, 23188308, 9205119, 3080854062)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_24 : checkProfileFor 2550 false 24 5 2 ivs_Lo_5_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_24) (mask := mask_Lo_5_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Lo_5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_5_2_24_2.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_25_2 : statsWU 192 70 32 = (203346, 22939917, 9145466, 3032914599) := by decide +kernel
private def ivs_Lo_5_2_25 : List AQInterval := [⟨2,213,3,3271670,3569929,23867469411,23654456679,0⟩,⟨2,218,3,3569930,3851736,9511460915,9296500104,0⟩,⟨2,224,3,3851737,3970000,0,0,0⟩]
private def mask_Lo_5_2_25 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_5_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (203346, 22939917, 9145466, 3032914599)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_25 : checkProfileFor 2550 false 25 5 2 ivs_Lo_5_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_25) (mask := mask_Lo_5_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Lo_5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_5_2_25_2.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_26_2 : statsWU 191 70 32 = (202059, 22692813, 9085813, 2985470631) := by decide +kernel
private def ivs_Lo_5_2_26 : List AQInterval := [⟨2,215,3,3402741,3662156,27859460915,27642679065,0⟩,⟨2,220,3,3662157,3956895,0,0,0⟩,⟨2,225,3,3956896,3970000,0,0,0⟩]
private def mask_Lo_5_2_26 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_5_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (202059, 22692813, 9085813, 2985470631)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_26 : checkProfileFor 2550 false 26 5 2 ivs_Lo_5_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_26) (mask := mask_Lo_5_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Lo_5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_5_2_26_2.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_27_2 : statsWU 190 70 32 = (200772, 22446996, 9026160, 2938519584) := by decide +kernel
private def ivs_Lo_5_2_27 : List AQInterval := [⟨2,217,3,3533812,3802347,4807465154,4594654098,0⟩,⟨2,222,3,3802348,3970000,0,0,0⟩]
private def mask_Lo_5_2_27 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_5_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (200772, 22446996, 9026160, 2938519584)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_27 : checkProfileFor 2550 false 27 5 2 ivs_Lo_5_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_27) (mask := mask_Lo_5_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Lo_5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_5_2_27_2.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_28_2 : statsWU 189 70 32 = (199485, 22202466, 8966507, 2892058884) := by decide +kernel
private def ivs_Lo_5_2_28 : List AQInterval := [⟨2,220,3,3664883,3945927,0,0,0⟩,⟨2,225,3,3945928,3970000,0,0,0⟩]
private def mask_Lo_5_2_28 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_5_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (199485, 22202466, 8966507, 2892058884)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_28 : checkProfileFor 2550 false 28 5 2 ivs_Lo_5_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_28) (mask := mask_Lo_5_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Lo_5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_5_2_28_2.symm)
    (by decide +kernel)

private theorem hst_Lo_5_2_29_2 : statsWU 188 70 32 = (198198, 21959223, 8906854, 2846085957) := by decide +kernel
private def ivs_Lo_5_2_29 : List AQInterval := [⟨2,223,3,3795954,3970000,0,0,0⟩]
private def mask_Lo_5_2_29 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_5_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198198, 21959223, 8906854, 2846085957)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_5_2_29 : checkProfileFor 2550 false 29 5 2 ivs_Lo_5_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_5_2) (ySt := yStLit) (pSt := pSt_Lo_5_2_29) (mask := mask_Lo_5_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_5_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Lo_5_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_5_2_29_2.symm)
    (by decide +kernel)

theorem groupLo_5_2_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 29) :
    ∃ ivs : List AQInterval, checkProfileFor 2550 false d 5 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_Lo_5_2_3, hpr_Lo_5_2_3⟩
  | 4 => exact ⟨ivs_Lo_5_2_4, hpr_Lo_5_2_4⟩
  | 5 => exact ⟨ivs_Lo_5_2_5, hpr_Lo_5_2_5⟩
  | 6 => exact ⟨ivs_Lo_5_2_6, hpr_Lo_5_2_6⟩
  | 7 => exact ⟨ivs_Lo_5_2_7, hpr_Lo_5_2_7⟩
  | 8 => exact ⟨ivs_Lo_5_2_8, hpr_Lo_5_2_8⟩
  | 9 => exact ⟨ivs_Lo_5_2_9, hpr_Lo_5_2_9⟩
  | 10 => exact ⟨ivs_Lo_5_2_10, hpr_Lo_5_2_10⟩
  | 11 => exact ⟨ivs_Lo_5_2_11, hpr_Lo_5_2_11⟩
  | 12 => exact ⟨ivs_Lo_5_2_12, hpr_Lo_5_2_12⟩
  | 13 => exact ⟨ivs_Lo_5_2_13, hpr_Lo_5_2_13⟩
  | 14 => exact ⟨ivs_Lo_5_2_14, hpr_Lo_5_2_14⟩
  | 15 => exact ⟨ivs_Lo_5_2_15, hpr_Lo_5_2_15⟩
  | 16 => exact ⟨ivs_Lo_5_2_16, hpr_Lo_5_2_16⟩
  | 17 => exact ⟨ivs_Lo_5_2_17, hpr_Lo_5_2_17⟩
  | 18 => exact ⟨ivs_Lo_5_2_18, hpr_Lo_5_2_18⟩
  | 19 => exact ⟨ivs_Lo_5_2_19, hpr_Lo_5_2_19⟩
  | 20 => exact ⟨ivs_Lo_5_2_20, hpr_Lo_5_2_20⟩
  | 21 => exact ⟨ivs_Lo_5_2_21, hpr_Lo_5_2_21⟩
  | 22 => exact ⟨ivs_Lo_5_2_22, hpr_Lo_5_2_22⟩
  | 23 => exact ⟨ivs_Lo_5_2_23, hpr_Lo_5_2_23⟩
  | 24 => exact ⟨ivs_Lo_5_2_24, hpr_Lo_5_2_24⟩
  | 25 => exact ⟨ivs_Lo_5_2_25, hpr_Lo_5_2_25⟩
  | 26 => exact ⟨ivs_Lo_5_2_26, hpr_Lo_5_2_26⟩
  | 27 => exact ⟨ivs_Lo_5_2_27, hpr_Lo_5_2_27⟩
  | 28 => exact ⟨ivs_Lo_5_2_28, hpr_Lo_5_2_28⟩
  | 29 => exact ⟨ivs_Lo_5_2_29, hpr_Lo_5_2_29⟩
  | _ + 30 => omega

private def pTbl_Hi_10_4 (idx : Nat) : BTree Nat × BTree Nat :=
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

private theorem hst_Hi_10_4_6_0 : statsWU 224 65 29 = (213675, 27298970, 8967740, 4167644480) := by decide +kernel
private theorem hst_Hi_10_4_6_3 : statsWU 210 59 29 = (168795, 20141165, 6467065, 2879712605) := by decide +kernel
private theorem hst_Hi_10_4_6_4 : statsWU 204 53 25 = (134589, 15463786, 4631666, 2142559614) := by decide +kernel
private theorem hst_Hi_10_4_6_8 : statsWU 189 48 21 = (102256, 10857770, 3168858, 1393091238) := by decide +kernel
private def ivs_Hi_10_4_6 : List AQInterval := [⟨3,177,3,763316,1101027,0,0,0⟩,⟨0,188,3,1101028,1392039,1469423801,1240283738,0⟩,⟨0,192,3,1392040,1569139,0,0,0⟩,⟨8,161,2,1569140,1979279,4256795862,4174626390,0⟩,⟨4,176,2,1979280,2439679,7658743845,7555023228,0⟩,⟨4,181,2,2439680,2844773,1147241766,1044419163,0⟩,⟨0,200,2,2844774,3357597,28555114442,28394490227,0⟩,⟨0,171,0,3357598,4770000,0,0,0⟩]
private def mask_Hi_10_4_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213675, 27298970, 8967740, 4167644480)
  | 3 => (168795, 20141165, 6467065, 2879712605)
  | 4 => (134589, 15463786, 4631666, 2142559614)
  | 8 => (102256, 10857770, 3168858, 1393091238)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_6 : checkProfileFor 0 true 6 10 4 ivs_Hi_10_4_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_6) (mask := mask_Hi_10_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Hi_10_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_6_4.symm | inr hi => subst hi; exact hst_Hi_10_4_6_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_7_0 : statsWU 223 65 29 = (212565, 27050330, 8920065, 4111949120) := by decide +kernel
private theorem hst_Hi_10_4_7_3 : statsWU 209 59 29 = (167865, 19945865, 6430640, 2838699605) := by decide +kernel
private theorem hst_Hi_10_4_7_4 : statsWU 203 53 25 = (133835, 15309970, 4605185, 2111181150) := by decide +kernel
private theorem hst_Hi_10_4_7_8 : statsWU 188 48 21 = (101640, 10741346, 3149377, 1371087102) := by decide +kernel
private def ivs_Hi_10_4_7 : List AQInterval := [⟨0,189,3,894387,1302556,16184394310,15939651750,0⟩,⟨0,191,3,1302557,1523398,0,0,0⟩,⟨8,160,2,1523399,1916418,4105297609,4023861793,0⟩,⟨4,175,2,1916419,2313211,11326241766,11220725121,0⟩,⟨4,180,2,2313212,2726020,4823739693,4719121062,0⟩,⟨3,189,2,2726021,3199355,7342188230,7216472225,0⟩,⟨0,169,0,3199356,4770000,0,0,0⟩]
private def mask_Hi_10_4_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212565, 27050330, 8920065, 4111949120)
  | 3 => (167865, 19945865, 6430640, 2838699605)
  | 4 => (133835, 15309970, 4605185, 2111181150)
  | 8 => (101640, 10741346, 3149377, 1371087102)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_7 : checkProfileFor 0 true 7 10 4 ivs_Hi_10_4_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_7) (mask := mask_Hi_10_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Hi_10_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_7_4.symm | inr hi => subst hi; exact hst_Hi_10_4_7_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_8_0 : statsWU 222 65 29 = (211455, 26802800, 8872390, 4056749930) := by decide +kernel
private theorem hst_Hi_10_4_8_3 : statsWU 208 59 29 = (166935, 19751495, 6394215, 2798076275) := by decide +kernel
private theorem hst_Hi_10_4_8_4 : statsWU 202 53 25 = (133081, 15156908, 4578704, 2080109564) := by decide +kernel
private theorem hst_Hi_10_4_8_8 : statsWU 187 48 21 = (101024, 10625538, 3129896, 1349315198) := by decide +kernel
private def ivs_Hi_10_4_8 : List AQInterval := [⟨0,192,3,1025458,1466392,9524394310,9281414430,0⟩,⟨8,160,2,1466393,1910743,4105297609,4023861793,0⟩,⟨4,175,2,1910744,2306779,11326241766,11220725121,0⟩,⟨4,180,2,2306780,2719463,4823739693,4719121062,0⟩,⟨3,188,2,2719464,3127351,6859190698,6734582323,0⟩,⟨0,203,2,3127352,3624788,17843617291,17686959106,0⟩,⟨0,170,0,3624789,4770000,0,0,0⟩]
private def mask_Hi_10_4_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211455, 26802800, 8872390, 4056749930)
  | 3 => (166935, 19751495, 6394215, 2798076275)
  | 4 => (133081, 15156908, 4578704, 2080109564)
  | 8 => (101024, 10625538, 3129896, 1349315198)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_8 : checkProfileFor 0 true 8 10 4 ivs_Hi_10_4_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_8) (mask := mask_Hi_10_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Hi_10_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_8_4.symm | inr hi => subst hi; exact hst_Hi_10_4_8_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_9_0 : statsWU 221 65 29 = (210345, 26556380, 8824715, 4002044690) := by decide +kernel
private theorem hst_Hi_10_4_9_3 : statsWU 207 59 29 = (166005, 19558055, 6357790, 2757840755) := by decide +kernel
private theorem hst_Hi_10_4_9_4 : statsWU 201 53 25 = (132327, 15004600, 4552223, 2049343348) := by decide +kernel
private theorem hst_Hi_10_4_9_8 : statsWU 186 48 21 = (100408, 10510346, 3110415, 1327774294) := by decide +kernel
private def ivs_Hi_10_4_9 : List AQInterval := [⟨0,194,3,1156529,1595959,2633398465,2393891938,0⟩,⟨8,161,2,1595960,1962365,4256795862,4174626390,0⟩,⟨4,176,2,1962366,2361297,11609739693,11503325034,0⟩,⟨4,180,2,2361298,2767888,872743845,770819256,0⟩,⟨3,189,2,2767889,3184230,7342188230,7216472225,0⟩,⟨0,204,2,3184231,3660669,18565114442,18407134247,0⟩,⟨0,169,0,3660670,4770000,0,0,0⟩]
private def mask_Hi_10_4_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210345, 26556380, 8824715, 4002044690)
  | 3 => (166005, 19558055, 6357790, 2757840755)
  | 4 => (132327, 15004600, 4552223, 2049343348)
  | 8 => (100408, 10510346, 3110415, 1327774294)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_9 : checkProfileFor 0 true 9 10 4 ivs_Hi_10_4_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_9) (mask := mask_Hi_10_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Hi_10_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_9_4.symm | inr hi => subst hi; exact hst_Hi_10_4_9_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_10_0 : statsWU 220 65 29 = (209235, 26311070, 8777040, 3947831180) := by decide +kernel
private theorem hst_Hi_10_4_10_3 : statsWU 206 59 29 = (165075, 19365545, 6321365, 2717991185) := by decide +kernel
private theorem hst_Hi_10_4_10_4 : statsWU 200 53 25 = (131573, 14853046, 4525742, 2018880994) := by decide +kernel
private theorem hst_Hi_10_4_10_8 : statsWU 185 48 21 = (99792, 10395770, 3090934, 1306463158) := by decide +kernel
private def ivs_Hi_10_4_10 : List AQInterval := [⟨0,196,3,1287600,1657742,0,0,0⟩,⟨8,162,2,1657743,2065477,1333297609,1252595449,0⟩,⟨4,177,2,2065478,2476989,7933241766,7828623135,0⟩,⟨4,181,2,2476990,2819154,1147241766,1044419163,0⟩,⟨3,190,2,2819155,3235795,7837185770,7710362135,0⟩,⟨0,204,2,3235796,3709396,12142120150,11988105985,0⟩,⟨0,169,0,3709397,4770000,0,0,0⟩]
private def mask_Hi_10_4_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209235, 26311070, 8777040, 3947831180)
  | 3 => (165075, 19365545, 6321365, 2717991185)
  | 4 => (131573, 14853046, 4525742, 2018880994)
  | 8 => (99792, 10395770, 3090934, 1306463158)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_10 : checkProfileFor 0 true 10 10 4 ivs_Hi_10_4_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_10) (mask := mask_Hi_10_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Hi_10_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_10_4.symm | inr hi => subst hi; exact hst_Hi_10_4_10_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_11_0 : statsWU 219 65 29 = (208125, 26066870, 8729365, 3894107180) := by decide +kernel
private theorem hst_Hi_10_4_11_3 : statsWU 205 59 29 = (164145, 19173965, 6284940, 2678525705) := by decide +kernel
private theorem hst_Hi_10_4_11_4 : statsWU 199 53 25 = (130819, 14702246, 4499261, 1988720994) := by decide +kernel
private theorem hst_Hi_10_4_11_8 : statsWU 184 48 21 = (99176, 10281810, 3071453, 1285380558) := by decide +kernel
private def ivs_Hi_10_4_11 : List AQInterval := [⟨0,198,3,1418671,1658187,0,0,0⟩,⟨8,162,2,1658188,2060008,1333297609,1252595449,0⟩,⟨4,177,2,2060009,2470758,7933241766,7828623135,0⟩,⟨4,181,2,2470759,2812733,1147241766,1044419163,0⟩,⟨3,190,2,2812734,3227983,7837185770,7710362135,0⟩,⟨0,204,2,3227984,3701215,12142120150,11988105985,0⟩,⟨0,210,2,3701216,4198398,3580114442,3426100277,0⟩,⟨0,170,0,4198399,4770000,0,0,0⟩]
private def mask_Hi_10_4_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208125, 26066870, 8729365, 3894107180)
  | 3 => (164145, 19173965, 6284940, 2678525705)
  | 4 => (130819, 14702246, 4499261, 1988720994)
  | 8 => (99176, 10281810, 3071453, 1285380558)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_11 : checkProfileFor 0 true 11 10 4 ivs_Hi_10_4_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_11) (mask := mask_Hi_10_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Hi_10_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_11_4.symm | inr hi => subst hi; exact hst_Hi_10_4_11_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_12_0 : statsWU 218 65 29 = (207015, 25823780, 8681690, 3840870470) := by decide +kernel
private theorem hst_Hi_10_4_12_3 : statsWU 204 59 29 = (163215, 18983315, 6248515, 2639442455) := by decide +kernel
private theorem hst_Hi_10_4_12_4 : statsWU 198 53 25 = (130065, 14552200, 4472780, 1958861840) := by decide +kernel
private theorem hst_Hi_10_4_12_8 : statsWU 183 48 21 = (98560, 10168466, 3051972, 1264525262) := by decide +kernel
private def ivs_Hi_10_4_12 : List AQInterval := [⟨8,163,2,1549742,2044794,4571792386,4488159572,0⟩,⟨4,177,2,2044795,2464626,7933241766,7828623135,0⟩,⟨4,181,2,2464627,2806411,1147241766,1044419163,0⟩,⟨3,190,2,2806412,3220277,7837185770,7710362135,0⟩,⟨0,204,2,3220278,3623784,18565114442,18407134247,0⟩,⟨0,209,2,3623785,4133762,2858617291,2705925136,0⟩,⟨0,169,0,4133763,4770000,0,0,0⟩]
private def mask_Hi_10_4_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207015, 25823780, 8681690, 3840870470)
  | 3 => (163215, 18983315, 6248515, 2639442455)
  | 4 => (130065, 14552200, 4472780, 1958861840)
  | 8 => (98560, 10168466, 3051972, 1264525262)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_12 : checkProfileFor 0 true 12 10 4 ivs_Hi_10_4_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_12) (mask := mask_Hi_10_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Hi_10_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_12_4.symm | inr hi => subst hi; exact hst_Hi_10_4_12_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_13_0 : statsWU 217 65 29 = (205905, 25581800, 8634015, 3788118830) := by decide +kernel
private theorem hst_Hi_10_4_13_3 : statsWU 203 59 29 = (162285, 18793595, 6212090, 2600739575) := by decide +kernel
private theorem hst_Hi_10_4_13_4 : statsWU 197 53 25 = (129311, 14402908, 4446299, 1929302024) := by decide +kernel
private theorem hst_Hi_10_4_13_8 : statsWU 182 48 21 = (97944, 10055738, 3032491, 1243896038) := by decide +kernel
private def ivs_Hi_10_4_13 : List AQInterval := [⟨8,164,2,1680813,2153407,1639294121,1557126237,0⟩,⟨4,178,2,2153408,2572413,4265743845,4162921242,0⟩,⟨4,183,2,2572414,2924006,0,0,0⟩,⟨3,191,2,2924007,3334974,3157188230,3032579855,0⟩,⟨0,205,2,3334975,3751895,12848617291,12693281116,0⟩,⟨0,210,2,3751896,4183353,3580114442,3426100277,0⟩,⟨0,168,0,4183354,4770000,0,0,0⟩]
private def mask_Hi_10_4_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205905, 25581800, 8634015, 3788118830)
  | 3 => (162285, 18793595, 6212090, 2600739575)
  | 4 => (129311, 14402908, 4446299, 1929302024)
  | 8 => (97944, 10055738, 3032491, 1243896038)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_13 : checkProfileFor 0 true 13 10 4 ivs_Hi_10_4_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_13) (mask := mask_Hi_10_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Hi_10_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_13_4.symm | inr hi => subst hi; exact hst_Hi_10_4_13_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_14_0 : statsWU 216 65 29 = (204795, 25340930, 8586340, 3735850040) := by decide +kernel
private theorem hst_Hi_10_4_14_3 : statsWU 202 59 29 = (161355, 18604805, 6175665, 2562415205) := by decide +kernel
private theorem hst_Hi_10_4_14_4 : statsWU 196 53 25 = (128557, 14254370, 4419818, 1900040038) := by decide +kernel
private theorem hst_Hi_10_4_14_8 : statsWU 181 48 21 = (97328, 9943626, 3013010, 1223491654) := by decide +kernel
private def ivs_Hi_10_4_14 : List AQInterval := [⟨8,166,2,1811884,2270146,0,0,0⟩,⟨4,179,2,2270147,2626840,4540241766,4436521149,0⟩,⟨4,183,2,2626841,2917655,0,0,0⟩,⟨3,191,2,2917656,3327261,3157188230,3032579855,0⟩,⟨0,205,2,3327262,3743253,12848617291,12693281116,0⟩,⟨0,210,2,3743254,4175521,3580114442,3426100277,0⟩,⟨0,215,2,4175522,4499772,0,0,0⟩,⟨0,169,0,4499773,4770000,0,0,0⟩]
private def mask_Hi_10_4_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204795, 25340930, 8586340, 3735850040)
  | 3 => (161355, 18604805, 6175665, 2562415205)
  | 4 => (128557, 14254370, 4419818, 1900040038)
  | 8 => (97328, 9943626, 3013010, 1223491654)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_14 : checkProfileFor 0 true 14 10 4 ivs_Hi_10_4_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_14) (mask := mask_Hi_10_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Hi_10_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_14_4.symm | inr hi => subst hi; exact hst_Hi_10_4_14_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_15_0 : statsWU 215 65 29 = (203685, 25101170, 8538665, 3684061880) := by decide +kernel
private theorem hst_Hi_10_4_15_3 : statsWU 201 59 29 = (160425, 18416945, 6139240, 2524467485) := by decide +kernel
private theorem hst_Hi_10_4_15_4 : statsWU 195 53 25 = (127803, 14106586, 4393337, 1871074374) := by decide +kernel
private def ivs_Hi_10_4_15 : List AQInterval := [⟨4,178,2,1942955,2427717,12152735566,12044538774,0⟩,⟨4,181,2,2427718,2788048,1147241766,1044419163,0⟩,⟨3,189,2,2788049,3137586,7340688230,7214972622,0⟩,⟨3,193,2,3137587,3479912,0,0,0⟩,⟨0,207,2,3479913,3926350,7853617291,7699603126,0⟩,⟨0,212,2,3926351,4325515,0,0,0⟩,⟨0,217,2,4325516,4582521,0,0,0⟩,⟨0,168,0,4582522,4770000,0,0,0⟩]
private def mask_Hi_10_4_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203685, 25101170, 8538665, 3684061880)
  | 3 => (160425, 18416945, 6139240, 2524467485)
  | 4 => (127803, 14106586, 4393337, 1871074374)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_15 : checkProfileFor 0 true 15 10 4 ivs_Hi_10_4_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_15) (mask := mask_Hi_10_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => subst hi; exact hyWU_258.symm)
    (by intro i hi; unfold mask_Hi_10_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_15_3.symm | inr hi => subst hi; exact hst_Hi_10_4_15_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_16_0 : statsWU 214 65 29 = (202575, 24862520, 8490990, 3632752130) := by decide +kernel
private theorem hst_Hi_10_4_16_3 : statsWU 200 59 29 = (159495, 18230015, 6102815, 2486894555) := by decide +kernel
private theorem hst_Hi_10_4_16_4 : statsWU 194 53 25 = (127049, 13959556, 4366856, 1842403524) := by decide +kernel
private def ivs_Hi_10_4_16 : List AQInterval := [⟨4,179,2,2074026,2549583,8479237626,8372830907,0⟩,⟨4,182,2,2549584,2850842,0,0,0⟩,⟨3,190,2,2850843,3189775,7822185770,7695366105,0⟩,⟨3,194,2,3189776,3533642,0,0,0⟩,⟨0,208,2,3533643,3978084,8573614442,8418278664,0⟩,⟨0,213,2,3978085,4377364,0,0,0⟩,⟨0,218,2,4377365,4614320,0,0,0⟩,⟨0,194,1,4614321,4770000,81527807932,81429979192,0⟩]
private def mask_Hi_10_4_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202575, 24862520, 8490990, 3632752130)
  | 3 => (159495, 18230015, 6102815, 2486894555)
  | 4 => (127049, 13959556, 4366856, 1842403524)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_16 : checkProfileFor 0 true 16 10 4 ivs_Hi_10_4_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_16) (mask := mask_Hi_10_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => subst hi; exact hyWU_258.symm)
    (by intro i hi; unfold mask_Hi_10_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_16_3.symm | inr hi => subst hi; exact hst_Hi_10_4_16_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_17_0 : statsWU 213 65 29 = (201465, 24624980, 8443315, 3581918570) := by decide +kernel
private theorem hst_Hi_10_4_17_1 : statsWU 183 63 29 = (160125, 17080525, 6494500, 2146401425) := by decide +kernel
private theorem hst_Hi_10_4_17_3 : statsWU 199 59 29 = (158565, 18044015, 6066390, 2449694555) := by decide +kernel
private theorem hst_Hi_10_4_17_4 : statsWU 193 53 25 = (126295, 13813280, 4340375, 1814025980) := by decide +kernel
private def ivs_Hi_10_4_17 : List AQInterval := [⟨4,180,2,2205097,2663438,4808739693,4704125032,0⟩,⟨4,184,2,2663439,2948071,0,0,0⟩,⟨3,191,2,2948072,3304819,3151188230,3026581443,0⟩,⟨0,205,2,3304820,3717992,12842617291,12687282704,0⟩,⟨0,210,2,3717993,4152597,3578614442,3424600674,0⟩,⟨0,215,2,4152598,4476563,0,0,0⟩,⟨0,219,2,4476564,4640148,0,0,0⟩,⟨1,172,1,4640149,4770000,53209346474,53134313871,0⟩]
private def mask_Hi_10_4_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_10_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201465, 24624980, 8443315, 3581918570)
  | 1 => (160125, 17080525, 6494500, 2146401425)
  | 3 => (158565, 18044015, 6066390, 2449694555)
  | 4 => (126295, 13813280, 4340375, 1814025980)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_17 : checkProfileFor 0 true 17 10 4 ivs_Hi_10_4_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_17) (mask := mask_Hi_10_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_199.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => subst hi; exact hyWU_258.symm)
    (by intro i hi; unfold mask_Hi_10_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_17_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_17_3.symm | inr hi => subst hi; exact hst_Hi_10_4_17_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_18_0 : statsWU 212 65 29 = (200355, 24388550, 8395640, 3531558980) := by decide +kernel
private theorem hst_Hi_10_4_18_1 : statsWU 182 63 29 = (159075, 16888375, 6450695, 2111237975) := by decide +kernel
private theorem hst_Hi_10_4_18_3 : statsWU 198 59 29 = (157635, 17858945, 6029965, 2412865625) := by decide +kernel
private theorem hst_Hi_10_4_18_4 : statsWU 192 53 25 = (125541, 13667758, 4313894, 1785940234) := by decide +kernel
private def ivs_Hi_10_4_18 : List AQInterval := [⟨4,182,2,2336168,2821785,1415739693,1312023046,0⟩,⟨3,190,2,2821786,3174088,7784685770,7657876030,0⟩,⟨3,194,2,3174089,3518590,0,0,0⟩,⟨0,207,2,3518591,3902118,7847617291,7693604714,0⟩,⟨0,212,2,3902119,4303286,0,0,0⟩,⟨0,217,2,4303287,4557931,0,0,0⟩,⟨0,220,2,4557932,4658291,0,0,0⟩,⟨1,172,1,4658292,4770000,53204846474,53129815062,0⟩]
private def mask_Hi_10_4_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_10_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200355, 24388550, 8395640, 3531558980)
  | 1 => (159075, 16888375, 6450695, 2111237975)
  | 3 => (157635, 17858945, 6029965, 2412865625)
  | 4 => (125541, 13667758, 4313894, 1785940234)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_18 : checkProfileFor 0 true 18 10 4 ivs_Hi_10_4_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_18) (mask := mask_Hi_10_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_199.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => subst hi; exact hyWU_258.symm)
    (by intro i hi; unfold mask_Hi_10_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_18_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_18_3.symm | inr hi => subst hi; exact hst_Hi_10_4_18_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_19_0 : statsWU 211 65 29 = (199245, 24153230, 8347965, 3481671140) := by decide +kernel
private theorem hst_Hi_10_4_19_3 : statsWU 197 59 29 = (156705, 17674805, 5993540, 2376405905) := by decide +kernel
private theorem hst_Hi_10_4_19_4 : statsWU 191 53 25 = (124787, 13522990, 4287413, 1758144778) := by decide +kernel
private theorem hst_Hi_10_4_19_14 : statsWU 161 48 21 = (85008, 7830746, 2623390, 860723094) := by decide +kernel
private def ivs_Hi_10_4_19 : List AQInterval := [⟨4,183,2,2467239,2862973,1670737626,1566132890,0⟩,⟨3,190,2,2862974,3166508,7753185770,7626384367,0⟩,⟨3,194,2,3166509,3510543,0,0,0⟩,⟨0,207,2,3510544,3893979,7838617291,7684607096,0⟩,⟨0,212,2,3893980,4295294,0,0,0⟩,⟨0,217,2,4295295,4548905,0,0,0⟩,⟨0,220,2,4548906,4647646,0,0,0⟩,⟨14,157,1,4647647,4770000,15989909020,15949557940,0⟩]
private def mask_Hi_10_4_19 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Hi_10_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199245, 24153230, 8347965, 3481671140)
  | 3 => (156705, 17674805, 5993540, 2376405905)
  | 4 => (124787, 13522990, 4287413, 1758144778)
  | 14 => (85008, 7830746, 2623390, 860723094)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_19 : checkProfileFor 0 true 19 10 4 ivs_Hi_10_4_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_19) (mask := mask_Hi_10_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Hi_10_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_19_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_19_4.symm | inr hi => subst hi; exact hst_Hi_10_4_19_14.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_20_0 : statsWU 210 65 29 = (198135, 23919020, 8300290, 3432252830) := by decide +kernel
private theorem hst_Hi_10_4_20_3 : statsWU 196 59 29 = (155775, 17491595, 5957115, 2340313535) := by decide +kernel
private theorem hst_Hi_10_4_20_4 : statsWU 190 53 25 = (124033, 13378976, 4260932, 1730638104) := by decide +kernel
private theorem hst_Hi_10_4_20_14 : statsWU 160 48 21 = (84392, 7731570, 2603909, 844755758) := by decide +kernel
private def ivs_Hi_10_4_20 : List AQInterval := [⟨4,185,2,2598310,2972367,0,0,0⟩,⟨3,191,2,2972368,3281517,3104688230,2980093750,0⟩,⟨0,205,2,3281518,3692266,12796117291,12640795011,0⟩,⟨0,210,2,3692267,4129823,3550114442,3396108217,0⟩,⟨0,215,2,4129824,4452578,0,0,0⟩,⟨0,219,2,4452579,4609623,0,0,0⟩,⟨0,221,2,4609624,4650460,0,0,0⟩,⟨14,157,1,4650461,4770000,15989909020,15949557940,0⟩]
private def mask_Hi_10_4_20 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Hi_10_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198135, 23919020, 8300290, 3432252830)
  | 3 => (155775, 17491595, 5957115, 2340313535)
  | 4 => (124033, 13378976, 4260932, 1730638104)
  | 14 => (84392, 7731570, 2603909, 844755758)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_20 : checkProfileFor 0 true 20 10 4 ivs_Hi_10_4_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_20) (mask := mask_Hi_10_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_258.symm | inr hi => subst hi; exact hyWU_282.symm)
    (by intro i hi; unfold mask_Hi_10_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_20_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_20_4.symm | inr hi => subst hi; exact hst_Hi_10_4_20_14.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_21_3 : statsWU 195 59 29 = (154845, 17309315, 5920690, 2304586655) := by decide +kernel
private theorem hst_Hi_10_4_21_6 : statsWU 234 72 34 = (271635, 36514660, 12663665, 5835862760) := by decide +kernel
private theorem hst_Hi_10_4_21_10 : statsWU 225 62 30 = (199485, 25446784, 8034518, 3895138654) := by decide +kernel
private theorem hst_Hi_10_4_21_16 : statsWU 225 63 30 = (205003, 26198751, 8382152, 4012402509) := by decide +kernel
private def ivs_Hi_10_4_21 : List AQInterval := [⟨3,191,2,2729381,3207394,8098183319,7970317559,0⟩,⟨10,215,2,3207395,3565424,16001605560,15840777684,0⟩,⟨16,219,2,3565425,3937280,9517096866,9354533703,0⟩,⟨6,230,2,3937281,4394941,27786986195,27575651185,0⟩,⟨6,235,2,4394942,4770000,8399489630,8194649540,0⟩]
private def mask_Hi_10_4_21 (i : Nat) : Bool := (i == 3) || ((i == 6) || ((i == 10) || ((i == 16))))
private def pSt_Hi_10_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (154845, 17309315, 5920690, 2304586655)
  | 6 => (271635, 36514660, 12663665, 5835862760)
  | 10 => (199485, 25446784, 8034518, 3895138654)
  | 16 => (205003, 26198751, 8382152, 4012402509)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_21 : checkProfileFor 0 true 21 10 4 ivs_Hi_10_4_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_21) (mask := mask_Hi_10_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_147.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_198.symm)
    (by intro i hi; unfold mask_Hi_10_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_21_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_21_10.symm | inr hi => subst hi; exact hst_Hi_10_4_21_16.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_22_3 : statsWU 194 59 29 = (153915, 17127965, 5884265, 2269223405) := by decide +kernel
private theorem hst_Hi_10_4_22_6 : statsWU 233 72 34 = (270270, 36195250, 12598460, 5761120820) := by decide +kernel
private theorem hst_Hi_10_4_22_10 : statsWU 224 62 30 = (198462, 25216609, 7992420, 3843349279) := by decide +kernel
private theorem hst_Hi_10_4_22_15 : statsWU 224 65 30 = (214830, 27447090, 9039910, 4190208000) := by decide +kernel
private def ivs_Hi_10_4_22 : List AQInterval := [⟨3,193,2,2860452,3290570,8861678447,8731676430,0⟩,⟨10,216,2,3290571,3682131,10865608274,10707217184,0⟩,⟨15,221,2,3682132,4125570,9862079706,9692612713,0⟩,⟨6,232,2,4125571,4657699,13565493075,13360653382,0⟩,⟨6,238,2,4657700,4770000,3245486195,3040646502,0⟩]
private def mask_Hi_10_4_22 (i : Nat) : Bool := (i == 3) || ((i == 6) || ((i == 10) || ((i == 15))))
private def pSt_Hi_10_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (153915, 17127965, 5884265, 2269223405)
  | 6 => (270270, 36195250, 12598460, 5761120820)
  | 10 => (198462, 25216609, 7992420, 3843349279)
  | 15 => (214830, 27447090, 9039910, 4190208000)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_22 : checkProfileFor 0 true 22 10 4 ivs_Hi_10_4_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_22) (mask := mask_Hi_10_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_225.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_147.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Hi_10_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_22_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_22_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_22_10.symm | inr hi => subst hi; exact hst_Hi_10_4_22_15.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_23_6 : statsWU 232 72 34 = (268905, 35877205, 12533255, 5687016335) := by decide +kernel
private theorem hst_Hi_10_4_23_10 : statsWU 223 62 30 = (197439, 24987457, 7950322, 3792019231) := by decide +kernel
private theorem hst_Hi_10_4_23_17 : statsWU 223 66 30 = (219077, 27930597, 9345818, 4248119813) := by decide +kernel
private def ivs_Hi_10_4_23 : List AQInterval := [⟨10,214,2,2991523,3416619,21115102851,20951846129,0⟩,⟨10,218,2,3416620,3855156,6262108274,6104935577,0⟩,⟨17,223,2,3855157,4308673,7204071241,7031947127,0⟩,⟨6,234,2,4308674,4770000,7422993075,7219779097,0⟩]
private def mask_Hi_10_4_23 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Hi_10_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (268905, 35877205, 12533255, 5687016335)
  | 10 => (197439, 24987457, 7950322, 3792019231)
  | 17 => (219077, 27930597, 9345818, 4248119813)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_23 : checkProfileFor 0 true 23 10 4 ivs_Hi_10_4_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_23) (mask := mask_Hi_10_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_147.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Hi_10_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_23_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_23_10.symm | inr hi => subst hi; exact hst_Hi_10_4_23_17.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_24_6 : statsWU 231 72 34 = (267540, 35560525, 12468050, 5613546575) := by decide +kernel
private theorem hst_Hi_10_4_24_10 : statsWU 222 62 30 = (196416, 24759328, 7908224, 3741146464) := by decide +kernel
private theorem hst_Hi_10_4_24_16 : statsWU 222 63 30 = (201841, 25490463, 8249999, 3853743889) := by decide +kernel
private def ivs_Hi_10_4_24 : List AQInterval := [⟨10,216,2,3122594,3602147,16511602851,16349564522,0⟩,⟨16,220,2,3602148,4033927,4199599645,4039547110,0⟩,⟨6,231,2,4033928,4510284,20631989630,20423912005,0⟩,⟨6,236,2,4510285,4770000,1280493075,1078904812,0⟩]
private def mask_Hi_10_4_24 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Hi_10_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (267540, 35560525, 12468050, 5613546575)
  | 10 => (196416, 24759328, 7908224, 3741146464)
  | 16 => (201841, 25490463, 8249999, 3853743889)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_24 : checkProfileFor 0 true 24 10 4 ivs_Hi_10_4_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_24) (mask := mask_Hi_10_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_147.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_198.symm)
    (by intro i hi; unfold mask_Hi_10_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_24_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_24_10.symm | inr hi => subst hi; exact hst_Hi_10_4_24_16.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_25_6 : statsWU 230 72 34 = (266175, 35245210, 12402845, 5540708810) := by decide +kernel
private theorem hst_Hi_10_4_25_10 : statsWU 221 62 30 = (195393, 24532222, 7866126, 3690728932) := by decide +kernel
private theorem hst_Hi_10_4_25_15 : statsWU 221 65 30 = (211482, 26700486, 8895760, 4023713076) := by decide +kernel
private def ivs_Hi_10_4_25 : List AQInterval := [⟨10,217,2,3253665,3722710,11383105560,11223500047,0⟩,⟨15,221,2,3722711,4103395,9833579706,9664120256,0⟩,⟨6,232,2,4103396,4564930,21548486195,21338802308,0⟩,⟨6,237,2,4564931,4770000,2241989630,2038779225,0⟩]
private def mask_Hi_10_4_25 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_10_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (266175, 35245210, 12402845, 5540708810)
  | 10 => (195393, 24532222, 7866126, 3690728932)
  | 15 => (211482, 26700486, 8895760, 4023713076)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_25 : checkProfileFor 0 true 25 10 4 ivs_Hi_10_4_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_25) (mask := mask_Hi_10_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_147.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Hi_10_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_25_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_25_10.symm | inr hi => subst hi; exact hst_Hi_10_4_25_15.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_26_6 : statsWU 229 72 34 = (264810, 34931260, 12337640, 5468500310) := by decide +kernel
private theorem hst_Hi_10_4_26_10 : statsWU 220 62 30 = (194370, 24306139, 7824028, 3640764589) := by decide +kernel
private theorem hst_Hi_10_4_26_17 : statsWU 220 66 30 = (215636, 27166695, 9195530, 4078531275) := by decide +kernel
private def ivs_Hi_10_4_26 : List AQInterval := [⟨10,218,2,3384736,3771519,11885602851,11724788870,0⟩,⟨17,222,2,3771520,4226103,6473574211,6302822526,0⟩,⟨6,233,2,4226104,4692116,14457989630,14251546057,0⟩,⟨6,239,2,4692117,4770000,0,0,0⟩]
private def mask_Hi_10_4_26 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Hi_10_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (264810, 34931260, 12337640, 5468500310)
  | 10 => (194370, 24306139, 7824028, 3640764589)
  | 17 => (215636, 27166695, 9195530, 4078531275)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_26 : checkProfileFor 0 true 26 10 4 ivs_Hi_10_4_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_26) (mask := mask_Hi_10_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_147.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Hi_10_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_26_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_26_10.symm | inr hi => subst hi; exact hst_Hi_10_4_26_17.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_27_6 : statsWU 228 72 34 = (263445, 34618675, 12272435, 5396918345) := by decide +kernel
private theorem hst_Hi_10_4_27_16 : statsWU 219 63 30 = (198679, 24791661, 8117846, 3699306539) := by decide +kernel
private theorem hst_Hi_10_4_27_17 : statsWU 219 66 30 = (214489, 26914355, 9145434, 4023016475) := by decide +kernel
private def ivs_Hi_10_4_27 : List AQInterval := [⟨16,220,2,3515807,3949751,10016594093,9852797848,0⟩,⟨17,224,2,3949752,4398045,1312074211,1142688603,0⟩,⟨6,235,2,4398046,4770000,8315489630,8110671772,0⟩]
private def mask_Hi_10_4_27 (i : Nat) : Bool := (i == 6) || ((i == 16) || ((i == 17)))
private def pSt_Hi_10_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (263445, 34618675, 12272435, 5396918345)
  | 16 => (198679, 24791661, 8117846, 3699306539)
  | 17 => (214489, 26914355, 9145434, 4023016475)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_27 : checkProfileFor 0 true 27 10 4 ivs_Hi_10_4_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_27) (mask := mask_Hi_10_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_147.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Hi_10_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_27_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_4_27_16.symm | inr hi => subst hi; exact hst_Hi_10_4_27_17.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_28_6 : statsWU 227 72 34 = (262080, 34307455, 12207230, 5325960185) := by decide +kernel
private theorem hst_Hi_10_4_28_16 : statsWU 218 63 30 = (197625, 24560835, 8073795, 3648755645) := by decide +kernel
private def ivs_Hi_10_4_28 : List AQInterval := [⟨16,222,2,3646878,4117462,5273594093,5111053162,0⟩,⟨6,232,2,4117463,4542298,21344486195,21134856300,0⟩,⟨6,237,2,4542299,4770000,2172989630,1969797487,0⟩]
private def mask_Hi_10_4_28 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Hi_10_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (262080, 34307455, 12207230, 5325960185)
  | 16 => (197625, 24560835, 8073795, 3648755645)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_28 : checkProfileFor 0 true 28 10 4 ivs_Hi_10_4_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_28) (mask := mask_Hi_10_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_147.symm | inr hi => subst hi; exact hyWU_198.symm)
    (by intro i hi; unfold mask_Hi_10_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_28_6.symm | inr hi => subst hi; exact hst_Hi_10_4_28_16.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_29_6 : statsWU 226 72 34 = (260715, 33997600, 12142025, 5255623100) := by decide +kernel
private theorem hst_Hi_10_4_29_15 : statsWU 217 65 30 = (207018, 25720638, 8703560, 3808630860) := by decide +kernel
private def ivs_Hi_10_4_29 : List AQInterval := [⟨15,223,2,3777949,4254947,4715579706,4547474820,0⟩,⟨6,234,2,4254948,4730758,15201986195,14993982015,0⟩,⟨6,239,2,4730759,4770000,0,0,0⟩]
private def mask_Hi_10_4_29 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Hi_10_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (260715, 33997600, 12142025, 5255623100)
  | 15 => (207018, 25720638, 8703560, 3808630860)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_29 : checkProfileFor 0 true 29 10 4 ivs_Hi_10_4_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_29) (mask := mask_Hi_10_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_147.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Hi_10_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_29_6.symm | inr hi => subst hi; exact hst_Hi_10_4_29_15.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_30_6 : statsWU 225 72 34 = (259350, 33689110, 12076820, 5185904360) := by decide +kernel
private theorem hst_Hi_10_4_30_17 : statsWU 216 66 30 = (211048, 26164217, 8995146, 3859484097) := by decide +kernel
private def ivs_Hi_10_4_30 : List AQInterval := [⟨17,225,2,3909020,4363570,8230065325,8055321011,0⟩,⟨6,235,2,4363571,4770000,8151989630,7947215045,0⟩]
private def mask_Hi_10_4_30 (i : Nat) : Bool := (i == 6) || ((i == 17))
private def pSt_Hi_10_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (259350, 33689110, 12076820, 5185904360)
  | 17 => (211048, 26164217, 8995146, 3859484097)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_30 : checkProfileFor 0 true 30 10 4 ivs_Hi_10_4_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_30) (mask := mask_Hi_10_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_147.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Hi_10_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_4_30_6.symm | inr hi => subst hi; exact hst_Hi_10_4_30_17.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_31_6 : statsWU 224 72 34 = (257985, 33381985, 12011615, 5116801235) := by decide +kernel
private def ivs_Hi_10_4_31 : List AQInterval := [⟨6,232,2,4040091,4518894,20991986195,20782449595,0⟩,⟨6,237,2,4518895,4770000,2009489630,1806340760,0⟩]
private def mask_Hi_10_4_31 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_10_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (257985, 33381985, 12011615, 5116801235)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_31 : checkProfileFor 0 true 31 10 4 ivs_Hi_10_4_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_31) (mask := mask_Hi_10_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_147.symm)
    (by intro i hi; unfold mask_Hi_10_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_4_31_6.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_32_6 : statsWU 223 72 34 = (256620, 33076225, 11946410, 5048310995) := by decide +kernel
private def ivs_Hi_10_4_32 : List AQInterval := [⟨6,234,2,4171162,4709120,14849486195,14641575310,0⟩,⟨6,239,2,4709121,4770000,0,0,0⟩]
private def mask_Hi_10_4_32 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_10_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (256620, 33076225, 11946410, 5048310995)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_32 : checkProfileFor 0 true 32 10 4 ivs_Hi_10_4_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_32) (mask := mask_Hi_10_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_147.symm)
    (by intro i hi; unfold mask_Hi_10_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_4_32_6.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_33_6 : statsWU 222 72 34 = (255255, 32771830, 11881205, 4980430910) := by decide +kernel
private def ivs_Hi_10_4_33 : List AQInterval := [⟨6,235,2,4302233,4770000,7853489630,7648794048,0⟩]
private def mask_Hi_10_4_33 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_10_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (255255, 32771830, 11881205, 4980430910)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_33 : checkProfileFor 0 true 33 10 4 ivs_Hi_10_4_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_33) (mask := mask_Hi_10_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_147.symm)
    (by intro i hi; unfold mask_Hi_10_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_4_33_6.symm)
    (by decide +kernel)

private theorem hst_Hi_10_4_34_6 : statsWU 221 72 34 = (253890, 32468800, 11816000, 4913158250) := by decide +kernel
private def ivs_Hi_10_4_34 : List AQInterval := [⟨6,237,2,4433304,4770000,9374482770,9166661210,0⟩]
private def mask_Hi_10_4_34 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_10_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (253890, 32468800, 11816000, 4913158250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_4_34 : checkProfileFor 0 true 34 10 4 ivs_Hi_10_4_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_4) (ySt := yStLit) (pSt := pSt_Hi_10_4_34) (mask := mask_Hi_10_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_147.symm)
    (by intro i hi; unfold mask_Hi_10_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_4_34_6.symm)
    (by decide +kernel)

theorem groupHi_10_4_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 10 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_Hi_10_4_6, hpr_Hi_10_4_6⟩
  | 7 => exact ⟨ivs_Hi_10_4_7, hpr_Hi_10_4_7⟩
  | 8 => exact ⟨ivs_Hi_10_4_8, hpr_Hi_10_4_8⟩
  | 9 => exact ⟨ivs_Hi_10_4_9, hpr_Hi_10_4_9⟩
  | 10 => exact ⟨ivs_Hi_10_4_10, hpr_Hi_10_4_10⟩
  | 11 => exact ⟨ivs_Hi_10_4_11, hpr_Hi_10_4_11⟩
  | 12 => exact ⟨ivs_Hi_10_4_12, hpr_Hi_10_4_12⟩
  | 13 => exact ⟨ivs_Hi_10_4_13, hpr_Hi_10_4_13⟩
  | 14 => exact ⟨ivs_Hi_10_4_14, hpr_Hi_10_4_14⟩
  | 15 => exact ⟨ivs_Hi_10_4_15, hpr_Hi_10_4_15⟩
  | 16 => exact ⟨ivs_Hi_10_4_16, hpr_Hi_10_4_16⟩
  | 17 => exact ⟨ivs_Hi_10_4_17, hpr_Hi_10_4_17⟩
  | 18 => exact ⟨ivs_Hi_10_4_18, hpr_Hi_10_4_18⟩
  | 19 => exact ⟨ivs_Hi_10_4_19, hpr_Hi_10_4_19⟩
  | 20 => exact ⟨ivs_Hi_10_4_20, hpr_Hi_10_4_20⟩
  | 21 => exact ⟨ivs_Hi_10_4_21, hpr_Hi_10_4_21⟩
  | 22 => exact ⟨ivs_Hi_10_4_22, hpr_Hi_10_4_22⟩
  | 23 => exact ⟨ivs_Hi_10_4_23, hpr_Hi_10_4_23⟩
  | 24 => exact ⟨ivs_Hi_10_4_24, hpr_Hi_10_4_24⟩
  | 25 => exact ⟨ivs_Hi_10_4_25, hpr_Hi_10_4_25⟩
  | 26 => exact ⟨ivs_Hi_10_4_26, hpr_Hi_10_4_26⟩
  | 27 => exact ⟨ivs_Hi_10_4_27, hpr_Hi_10_4_27⟩
  | 28 => exact ⟨ivs_Hi_10_4_28, hpr_Hi_10_4_28⟩
  | 29 => exact ⟨ivs_Hi_10_4_29, hpr_Hi_10_4_29⟩
  | 30 => exact ⟨ivs_Hi_10_4_30, hpr_Hi_10_4_30⟩
  | 31 => exact ⟨ivs_Hi_10_4_31, hpr_Hi_10_4_31⟩
  | 32 => exact ⟨ivs_Hi_10_4_32, hpr_Hi_10_4_32⟩
  | 33 => exact ⟨ivs_Hi_10_4_33, hpr_Hi_10_4_33⟩
  | 34 => exact ⟨ivs_Hi_10_4_34, hpr_Hi_10_4_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
