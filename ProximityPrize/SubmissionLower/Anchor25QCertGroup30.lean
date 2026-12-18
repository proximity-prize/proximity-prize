import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Hi_6_2 (idx : Nat) : BTree Nat × BTree Nat :=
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

private theorem hst_Hi_6_2_4_0 : statsWU 226 69 31 = (240240, 31159024, 10697248, 4808540672) := by decide +kernel
private theorem hst_Hi_6_2_4_3 : statsWU 212 63 31 = (191664, 23242208, 7832176, 3361426288) := by decide +kernel
private theorem hst_Hi_6_2_4_4 : statsWU 206 57 27 = (154938, 18103442, 5729080, 2537866212) := by decide +kernel
private theorem hst_Hi_6_2_4_8 : statsWU 191 52 23 = (119520, 12923700, 4011760, 1679211900) := by decide +kernel
private def ivs_Hi_6_2_4 : List AQInterval := [⟨4,173,5,514378,670382,0,0,0⟩,⟨8,158,4,670383,819647,8579591730,8415237700,0⟩,⟨8,161,4,819648,962941,3032595223,2871096020,0⟩,⟨4,175,4,962942,1122440,9486987695,9281091585,0⟩,⟨4,179,4,1122441,1305766,2976987695,2772814565,0⟩,⟨4,183,4,1305767,1457149,0,0,0⟩,⟨3,191,4,1457150,1648277,2703881404,2457583001,0⟩,⟨3,195,4,1648278,1803139,0,0,0⟩,⟨0,168,0,1803140,4770000,0,0,0⟩]
private def mask_Hi_6_2_4 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_6_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (240240, 31159024, 10697248, 4808540672)
  | 3 => (191664, 23242208, 7832176, 3361426288)
  | 4 => (154938, 18103442, 5729080, 2537866212)
  | 8 => (119520, 12923700, 4011760, 1679211900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_4 : checkProfileFor 0 true 4 6 2 ivs_Hi_6_2_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_4) (mask := mask_Hi_6_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Hi_6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_4_4.symm | inr hi => subst hi; exact hst_Hi_6_2_4_8.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_5_0 : statsWU 225 69 31 = (238992, 30876976, 10640304, 4744797824) := by decide +kernel
private theorem hst_Hi_6_2_5_3 : statsWU 211 63 31 = (190608, 23018336, 7788000, 3313965424) := by decide +kernel
private theorem hst_Hi_6_2_5_4 : statsWU 205 57 27 = (154070, 17924634, 5696278, 2501031764) := by decide +kernel
private theorem hst_Hi_6_2_5_8 : statsWU 190 52 23 = (118800, 12786180, 3987060, 1652945580) := by decide +kernel
private def ivs_Hi_6_2_5 : List AQInterval := [⟨3,182,5,645449,863595,5567181076,5240594584,0⟩,⟨8,162,4,863596,992628,3179591730,3016666900,0⟩,⟨4,176,4,992629,1155746,9755483538,9547866036,0⟩,⟨4,179,4,1155747,1300184,2976987695,2772814565,0⟩,⟨4,183,4,1300185,1451434,0,0,0⟩,⟨3,190,4,1451435,1601000,2210386355,1966184112,0⟩,⟨3,194,4,1601001,1748127,4272866648,4020294851,0⟩,⟨0,207,4,1748128,1907245,17961728894,17650845737,0⟩,⟨0,211,4,1907246,2101826,8628728894,8320315871,0⟩,⟨0,169,0,2101827,4770000,0,0,0⟩]
private def mask_Hi_6_2_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_6_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (238992, 30876976, 10640304, 4744797824)
  | 3 => (190608, 23018336, 7788000, 3313965424)
  | 4 => (154070, 17924634, 5696278, 2501031764)
  | 8 => (118800, 12786180, 3987060, 1652945580)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_5 : checkProfileFor 0 true 5 6 2 ivs_Hi_6_2_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_5) (mask := mask_Hi_6_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Hi_6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_5_4.symm | inr hi => subst hi; exact hst_Hi_6_2_5_8.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_6_0 : statsWU 224 69 31 = (237744, 30596176, 10583360, 4681617824) := by decide +kernel
private theorem hst_Hi_6_2_6_3 : statsWU 210 63 31 = (189552, 22795520, 7743824, 3266951248) := by decide +kernel
private theorem hst_Hi_6_2_6_4 : statsWU 204 57 27 = (153202, 17746694, 5663476, 2464554064) := by decide +kernel
private def ivs_Hi_6_2_6 : List AQInterval := [⟨3,185,5,776520,917006,0,0,0⟩,⟨4,174,4,917007,1068398,9225991862,9021819129,0⟩,⟨4,178,4,1068399,1220654,10304475259,10093425692,0⟩,⟨4,181,4,1220655,1364978,3527479392,3319864272,0⟩,⟨4,184,4,1364979,1477482,0,0,0⟩,⟨3,191,4,1477483,1634855,2690381404,2444086574,0⟩,⟨3,195,4,1634856,1789930,0,0,0⟩,⟨0,208,4,1789931,1936377,18713223217,18399887394,0⟩,⟨0,211,4,1936378,2095087,8601728894,8293323017,0⟩,⟨0,215,4,2095088,2274610,0,0,0⟩,⟨0,169,0,2274611,4770000,0,0,0⟩]
private def mask_Hi_6_2_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_6_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (237744, 30596176, 10583360, 4681617824)
  | 3 => (189552, 22795520, 7743824, 3266951248)
  | 4 => (153202, 17746694, 5663476, 2464554064)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_6 : checkProfileFor 0 true 6 6 2 ivs_Hi_6_2_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_6) (mask := mask_Hi_6_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_237.symm)
    (by intro i hi; unfold mask_Hi_6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_6_3.symm | inr hi => subst hi; exact hst_Hi_6_2_6_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_7_0 : statsWU 223 69 31 = (236496, 30316624, 10526416, 4618998176) := by decide +kernel
private theorem hst_Hi_6_2_7_3 : statsWU 209 63 31 = (188496, 22573760, 7699648, 3220381648) := by decide +kernel
private theorem hst_Hi_6_2_7_4 : statsWU 203 57 27 = (152334, 17569622, 5630674, 2428431376) := by decide +kernel
private theorem hst_Hi_6_2_7_8 : statsWU 188 52 23 = (117360, 12513300, 3937660, 1601234460) := by decide +kernel
private def ivs_Hi_6_2_7 : List AQInterval := [⟨8,166,4,907591,1124396,0,0,0⟩,⟨4,179,4,1124397,1289294,2970987695,2766816153,0⟩,⟨4,182,4,1289295,1405736,0,0,0⟩,⟨3,189,4,1405737,1514096,11531371549,11278824366,0⟩,⟨3,192,4,1514097,1665997,3162876468,2914496991,0⟩,⟨3,195,4,1665998,1783428,0,0,0⟩,⟨0,208,4,1783429,1928534,18641223217,18327906450,0⟩,⟨0,211,4,1928535,2088261,8562728894,8254333339,0⟩,⟨0,215,4,2088262,2268352,0,0,0⟩,⟨0,206,3,2268353,2611171,49221923801,48980145243,0⟩,⟨0,169,0,2611172,4770000,0,0,0⟩]
private def mask_Hi_6_2_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_6_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (236496, 30316624, 10526416, 4618998176)
  | 3 => (188496, 22573760, 7699648, 3220381648)
  | 4 => (152334, 17569622, 5630674, 2428431376)
  | 8 => (117360, 12513300, 3937660, 1601234460)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_7 : checkProfileFor 0 true 7 6 2 ivs_Hi_6_2_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_7) (mask := mask_Hi_6_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_237.symm | inr hi => subst hi; exact hyWU_266.symm)
    (by intro i hi; unfold mask_Hi_6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_7_4.symm | inr hi => subst hi; exact hst_Hi_6_2_7_8.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_8_0 : statsWU 222 69 31 = (235248, 30038320, 10469472, 4556936384) := by decide +kernel
private theorem hst_Hi_6_2_8_3 : statsWU 208 63 31 = (187440, 22353056, 7655472, 3174254512) := by decide +kernel
private theorem hst_Hi_6_2_8_4 : statsWU 202 57 27 = (151466, 17393418, 5597872, 2392661964) := by decide +kernel
private def ivs_Hi_6_2_8 : List AQInterval := [⟨4,180,4,1038662,1268380,10733467036,10519039396,0⟩,⟨4,182,4,1268381,1399981,0,0,0⟩,⟨4,185,4,1399982,1495164,0,0,0⟩,⟨3,191,4,1495165,1620408,2646881404,2400598087,0⟩,⟨3,194,4,1620409,1740037,0,0,0⟩,⟨0,207,4,1740038,1883742,17796728894,17485889407,0⟩,⟨0,210,4,1883743,2044433,7749734592,7443816317,0⟩,⟨0,214,4,2044434,2223201,0,0,0⟩,⟨0,218,4,2223202,2362333,0,0,0⟩,⟨3,197,3,2362334,2629794,16489037905,16301221969,0⟩,⟨0,168,0,2629795,4770000,0,0,0⟩]
private def mask_Hi_6_2_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_6_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (235248, 30038320, 10469472, 4556936384)
  | 3 => (187440, 22353056, 7655472, 3174254512)
  | 4 => (151466, 17393418, 5597872, 2392661964)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_8 : checkProfileFor 0 true 8 6 2 ivs_Hi_6_2_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_8) (mask := mask_Hi_6_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_237.symm)
    (by intro i hi; unfold mask_Hi_6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_8_3.symm | inr hi => subst hi; exact hst_Hi_6_2_8_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_9_0 : statsWU 221 69 31 = (234000, 29761264, 10412528, 4495429952) := by decide +kernel
private theorem hst_Hi_6_2_9_3 : statsWU 207 63 31 = (186384, 22133408, 7611296, 3128567728) := by decide +kernel
private theorem hst_Hi_6_2_9_4 : statsWU 201 57 27 = (150598, 17218082, 5565070, 2357244092) := by decide +kernel
private def ivs_Hi_6_2_9 : List AQInterval := [⟨4,183,4,1169733,1407849,3960971140,3749965243,0⟩,⟨4,185,4,1407850,1488055,0,0,0⟩,⟨3,191,4,1488056,1613309,2607881404,2361608409,0⟩,⟨3,194,4,1613310,1732370,0,0,0⟩,⟨0,207,4,1732371,1875873,17705228894,17394413624,0⟩,⟨0,210,4,1875874,2037645,7695734592,7389830609,0⟩,⟨0,214,4,2037646,2216326,0,0,0⟩,⟨0,218,4,2216327,2355522,0,0,0⟩,⟨4,193,3,2355523,2598892,4084117331,3931116707,0⟩,⟨0,211,3,2598893,2907610,33188428082,32952592614,0⟩,⟨0,169,0,2907611,4770000,0,0,0⟩]
private def mask_Hi_6_2_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_6_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (234000, 29761264, 10412528, 4495429952)
  | 3 => (186384, 22133408, 7611296, 3128567728)
  | 4 => (150598, 17218082, 5565070, 2357244092)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_9 : checkProfileFor 0 true 9 6 2 ivs_Hi_6_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_9) (mask := mask_Hi_6_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_237.symm)
    (by intro i hi; unfold mask_Hi_6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_9_3.symm | inr hi => subst hi; exact hst_Hi_6_2_9_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_10_0 : statsWU 220 69 31 = (232752, 29485456, 10355584, 4434476384) := by decide +kernel
private theorem hst_Hi_6_2_10_1 : statsWU 190 67 31 = (186480, 20721184, 8042288, 2706462384) := by decide +kernel
private theorem hst_Hi_6_2_10_3 : statsWU 206 63 31 = (185328, 21914816, 7567120, 3083319184) := by decide +kernel
private theorem hst_Hi_6_2_10_4 : statsWU 200 57 27 = (149730, 17043614, 5532268, 2322176024) := by decide +kernel
private def ivs_Hi_6_2_10 : List AQInterval := [⟨4,186,4,1300804,1506872,0,0,0⟩,⟨3,192,4,1506873,1644496,2997876468,2749540661,0⟩,⟨3,195,4,1644497,1760204,0,0,0⟩,⟨0,207,4,1760205,1866311,17591228894,17280443796,0⟩,⟨0,210,4,1866312,2029926,7623734592,7317849665,0⟩,⟨0,214,4,2029927,2209452,0,0,0⟩,⟨0,217,4,2209453,2318235,0,0,0⟩,⟨0,220,4,2318236,2402827,0,0,0⟩,⟨3,198,3,2402828,2648034,17257034197,17067542921,0⟩,⟨1,190,3,2648035,2881667,12050539429,11864503244,0⟩,⟨0,168,0,2881668,4770000,0,0,0⟩]
private def mask_Hi_6_2_10 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_6_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (232752, 29485456, 10355584, 4434476384)
  | 1 => (186480, 20721184, 8042288, 2706462384)
  | 3 => (185328, 21914816, 7567120, 3083319184)
  | 4 => (149730, 17043614, 5532268, 2322176024)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_10 : checkProfileFor 0 true 10 6 2 ivs_Hi_6_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_10) (mask := mask_Hi_6_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_237.symm)
    (by intro i hi; unfold mask_Hi_6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_10_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_10_3.symm | inr hi => subst hi; exact hst_Hi_6_2_10_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_11_0 : statsWU 219 69 31 = (231504, 29210896, 10298640, 4374073184) := by decide +kernel
private theorem hst_Hi_6_2_11_1 : statsWU 189 67 31 = (185296, 20496224, 7989728, 2663719984) := by decide +kernel
private theorem hst_Hi_6_2_11_3 : statsWU 205 63 31 = (184272, 21697280, 7522944, 3038506768) := by decide +kernel
private theorem hst_Hi_6_2_11_4 : statsWU 199 57 27 = (148862, 16870014, 5499466, 2287456024) := by decide +kernel
private def ivs_Hi_6_2_11 : List AQInterval := [⟨3,193,4,1431875,1596683,12713352066,12452757296,0⟩,⟨3,194,4,1596684,1704936,3762866648,3510429831,0⟩,⟨3,196,4,1704937,1784370,0,0,0⟩,⟨0,208,4,1784371,1894911,18129723217,17816541827,0⟩,⟨0,210,4,1894912,2021946,7532234592,7226373882,0⟩,⟨0,213,4,2021947,2162123,0,0,0⟩,⟨0,217,4,2162124,2311285,0,0,0⟩,⟨0,220,4,2311286,2394473,0,0,0⟩,⟨4,193,3,2394474,2582511,4084117331,3931116707,0⟩,⟨1,189,3,2582512,2824092,10904543401,10720387408,0⟩,⟨1,193,3,2824093,3075318,4946539429,4762383436,0⟩,⟨0,168,0,3075319,4770000,0,0,0⟩]
private def mask_Hi_6_2_11 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_6_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (231504, 29210896, 10298640, 4374073184)
  | 1 => (185296, 20496224, 7989728, 2663719984)
  | 3 => (184272, 21697280, 7522944, 3038506768)
  | 4 => (148862, 16870014, 5499466, 2287456024)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_11 : checkProfileFor 0 true 11 6 2 ivs_Hi_6_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_11) (mask := mask_Hi_6_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_237.symm)
    (by intro i hi; unfold mask_Hi_6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_11_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_11_3.symm | inr hi => subst hi; exact hst_Hi_6_2_11_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_12_0 : statsWU 218 69 31 = (230256, 28937584, 10241696, 4314217856) := by decide +kernel
private theorem hst_Hi_6_2_12_1 : statsWU 188 67 31 = (184112, 20272448, 7937168, 2621426320) := by decide +kernel
private theorem hst_Hi_6_2_12_3 : statsWU 204 63 31 = (183216, 21480800, 7478768, 2994128368) := by decide +kernel
private theorem hst_Hi_6_2_12_4 : statsWU 198 57 27 = (147994, 16697282, 5466664, 2253082356) := by decide +kernel
private def ivs_Hi_6_2_12 : List AQInterval := [⟨3,196,4,1562946,1749779,4395856905,4139384583,0⟩,⟨0,207,4,1749780,1846899,17285228894,16974524784,0⟩,⟨0,209,4,1846900,1972843,6747740309,6444356879,0⟩,⟨0,212,4,1972844,2112639,0,0,0⟩,⟨0,216,4,2112640,2268326,0,0,0⟩,⟨0,219,4,2268327,2360060,0,0,0⟩,⟨4,193,3,2360061,2574443,4084117331,3931116707,0⟩,⟨1,189,3,2574444,2815943,10783043401,10598919565,0⟩,⟨1,193,3,2815944,3068643,4825039429,4640915593,0⟩,⟨1,198,3,3068644,3343463,0,0,0⟩,⟨0,168,0,3343464,4770000,0,0,0⟩]
private def mask_Hi_6_2_12 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_6_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (230256, 28937584, 10241696, 4314217856)
  | 1 => (184112, 20272448, 7937168, 2621426320)
  | 3 => (183216, 21480800, 7478768, 2994128368)
  | 4 => (147994, 16697282, 5466664, 2253082356)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_12 : checkProfileFor 0 true 12 6 2 ivs_Hi_6_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_12) (mask := mask_Hi_6_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_237.symm)
    (by intro i hi; unfold mask_Hi_6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_12_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_12_3.symm | inr hi => subst hi; exact hst_Hi_6_2_12_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_13_0 : statsWU 217 69 31 = (229008, 28665520, 10184752, 4254907904) := by decide +kernel
private theorem hst_Hi_6_2_13_1 : statsWU 187 67 31 = (182928, 20049856, 7884608, 2579579024) := by decide +kernel
private theorem hst_Hi_6_2_13_3 : statsWU 203 63 31 = (182160, 21265376, 7434592, 2950181872) := by decide +kernel
private theorem hst_Hi_6_2_13_4 : statsWU 197 57 27 = (147126, 16525418, 5433862, 2219053284) := by decide +kernel
private def ivs_Hi_6_2_13 : List AQInterval := [⟨3,200,4,1694017,1825421,0,0,0⟩,⟨0,209,4,1825422,1962785,6633740309,6330387051,0⟩,⟨0,212,4,1962786,2079766,8573223217,8262571114,0⟩,⟨0,215,4,2079767,2223302,0,0,0⟩,⟨0,218,4,2223303,2324349,0,0,0⟩,⟨4,192,3,2324350,2466327,10339111095,10181979289,0⟩,⟨3,199,3,2466328,2671094,17962030501,17770885323,0⟩,⟨1,191,3,2671095,2905939,12596535478,12408786238,0⟩,⟨1,195,3,2905940,3186964,0,0,0⟩,⟨0,221,3,3186965,3485891,11765423801,11533558730,0⟩,⟨0,168,0,3485892,4770000,0,0,0⟩]
private def mask_Hi_6_2_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_6_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (229008, 28665520, 10184752, 4254907904)
  | 1 => (182928, 20049856, 7884608, 2579579024)
  | 3 => (182160, 21265376, 7434592, 2950181872)
  | 4 => (147126, 16525418, 5433862, 2219053284)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_13 : checkProfileFor 0 true 13 6 2 ivs_Hi_6_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_13) (mask := mask_Hi_6_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_237.symm)
    (by intro i hi; unfold mask_Hi_6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_13_3.symm | inr hi => subst hi; exact hst_Hi_6_2_13_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_14_0 : statsWU 216 69 31 = (227760, 28394704, 10127808, 4196140832) := by decide +kernel
private theorem hst_Hi_6_2_14_1 : statsWU 186 67 31 = (181744, 19828448, 7832048, 2538175728) := by decide +kernel
private theorem hst_Hi_6_2_14_3 : statsWU 202 63 31 = (181104, 21051008, 7390416, 2906665168) := by decide +kernel
private theorem hst_Hi_6_2_14_4 : statsWU 196 57 27 = (146258, 16354422, 5401060, 2185367072) := by decide +kernel
private def ivs_Hi_6_2_14 : List AQInterval := [⟨0,212,4,1825088,2070448,8343723217,8033131855,0⟩,⟨0,214,4,2070449,2176979,0,0,0⟩,⟨0,217,4,2176980,2284715,0,0,0⟩,⟨0,219,4,2284716,2339959,0,0,0⟩,⟨4,192,3,2339960,2504850,3569620460,3417998220,0⟩,⟨3,199,3,2504851,2661265,17912530501,17721398424,0⟩,⟨1,191,3,2661266,2897546,12371535478,12183845788,0⟩,⟨1,195,3,2897547,3178739,0,0,0⟩,⟨0,221,3,3178740,3479363,11739923801,11508065479,0⟩,⟨0,226,3,3479364,3778792,0,0,0⟩,⟨0,168,0,3778793,4770000,0,0,0⟩]
private def mask_Hi_6_2_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_6_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (227760, 28394704, 10127808, 4196140832)
  | 1 => (181744, 19828448, 7832048, 2538175728)
  | 3 => (181104, 21051008, 7390416, 2906665168)
  | 4 => (146258, 16354422, 5401060, 2185367072)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_14 : checkProfileFor 0 true 14 6 2 ivs_Hi_6_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_14) (mask := mask_Hi_6_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_237.symm)
    (by intro i hi; unfold mask_Hi_6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_14_3.symm | inr hi => subst hi; exact hst_Hi_6_2_14_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_15_0 : statsWU 215 69 31 = (226512, 28125136, 10070864, 4137914144) := by decide +kernel
private theorem hst_Hi_6_2_15_1 : statsWU 185 67 31 = (180560, 19608224, 7779488, 2497214064) := by decide +kernel
private theorem hst_Hi_6_2_15_3 : statsWU 201 63 31 = (180048, 20837696, 7346240, 2863576144) := by decide +kernel
private theorem hst_Hi_6_2_15_4 : statsWU 195 57 27 = (145390, 16184294, 5368258, 2152021984) := by decide +kernel
private def ivs_Hi_6_2_15 : List AQInterval := [⟨0,215,4,1956159,2144793,9791206323,9473524938,0⟩,⟨0,216,4,2144794,2239482,0,0,0⟩,⟨0,218,4,2239483,2303918,0,0,0⟩,⟨4,192,3,2303919,2448492,10297111095,10139990405,0⟩,⟨4,194,3,2448493,2596260,4594114209,4439739171,0⟩,⟨3,201,3,2596261,2811001,10834034197,10646242875,0⟩,⟨1,193,3,2811002,3046580,4315039429,4131050573,0⟩,⟨1,198,3,3046581,3319164,0,0,0⟩,⟨0,223,3,3319165,3616760,3210928082,2983026659,0⟩,⟨1,186,2,3616761,4276868,32776196927,32647202099,0⟩,⟨0,170,0,4276869,4770000,0,0,0⟩]
private def mask_Hi_6_2_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_6_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226512, 28125136, 10070864, 4137914144)
  | 1 => (180560, 19608224, 7779488, 2497214064)
  | 3 => (180048, 20837696, 7346240, 2863576144)
  | 4 => (145390, 16184294, 5368258, 2152021984)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_15 : checkProfileFor 0 true 15 6 2 ivs_Hi_6_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_15) (mask := mask_Hi_6_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_237.symm)
    (by intro i hi; unfold mask_Hi_6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_15_3.symm | inr hi => subst hi; exact hst_Hi_6_2_15_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_16_0 : statsWU 214 69 31 = (225264, 27856816, 10013920, 4080225344) := by decide +kernel
private theorem hst_Hi_6_2_16_1 : statsWU 184 67 31 = (179376, 19389184, 7726928, 2456691664) := by decide +kernel
private theorem hst_Hi_6_2_16_3 : statsWU 200 63 31 = (178992, 20625440, 7302064, 2820912688) := by decide +kernel
private theorem hst_Hi_6_2_16_4 : statsWU 194 57 27 = (144522, 16015034, 5335456, 2119016284) := by decide +kernel
private def ivs_Hi_6_2_16 : List AQInterval := [⟨0,218,4,2087230,2290320,0,0,0⟩,⟨4,192,3,2290321,2437530,10261111095,10103999933,0⟩,⟨4,194,3,2437531,2587288,4577614209,4423243538,0⟩,⟨3,201,3,2587289,2802748,10784534197,10596755976,0⟩,⟨1,193,3,2802749,3038874,4090039429,3906110123,0⟩,⟨1,197,3,3038875,3261528,0,0,0⟩,⟨0,222,3,3261529,3564108,2165432377,1939512778,0⟩,⟨0,228,3,3564109,3856985,0,0,0⟩,⟨1,189,2,3856986,4529821,28739694272,28610713736,0⟩,⟨0,170,0,4529822,4770000,0,0,0⟩]
private def mask_Hi_6_2_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_6_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (225264, 27856816, 10013920, 4080225344)
  | 1 => (179376, 19389184, 7726928, 2456691664)
  | 3 => (178992, 20625440, 7302064, 2820912688)
  | 4 => (144522, 16015034, 5335456, 2119016284)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_16 : checkProfileFor 0 true 16 6 2 ivs_Hi_6_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_16) (mask := mask_Hi_6_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_237.symm)
    (by intro i hi; unfold mask_Hi_6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_16_3.symm | inr hi => subst hi; exact hst_Hi_6_2_16_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_17_0 : statsWU 213 69 31 = (224016, 27589744, 9956976, 4023071936) := by decide +kernel
private theorem hst_Hi_6_2_17_1 : statsWU 183 67 31 = (178192, 19171328, 7674368, 2416606160) := by decide +kernel
private theorem hst_Hi_6_2_17_3 : statsWU 199 63 31 = (177936, 20414240, 7257888, 2778672688) := by decide +kernel
private theorem hst_Hi_6_2_17_4 : statsWU 193 57 27 = (143654, 15846642, 5302654, 2086348236) := by decide +kernel
private def ivs_Hi_6_2_17 : List AQInterval := [⟨0,221,4,2218301,2307452,0,0,0⟩,⟨4,192,3,2307453,2426744,10211611095,10054513034,0⟩,⟨4,194,3,2426745,2578463,4552114209,4397750287,0⟩,⟨3,201,3,2578464,2794600,10720034197,10532273047,0⟩,⟨1,193,3,2794601,3031044,3833539429,3649678010,0⟩,⟨1,197,3,3031045,3251861,0,0,0⟩,⟨0,222,3,3251862,3557461,2139932377,1914019527,0⟩,⟨0,228,3,3557462,3850546,0,0,0⟩,⟨1,189,2,3850547,4492452,28672194272,28543231601,0⟩,⟨0,169,0,4492453,4770000,0,0,0⟩]
private def mask_Hi_6_2_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_6_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (224016, 27589744, 9956976, 4023071936)
  | 1 => (178192, 19171328, 7674368, 2416606160)
  | 3 => (177936, 20414240, 7257888, 2778672688)
  | 4 => (143654, 15846642, 5302654, 2086348236)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_17 : checkProfileFor 0 true 17 6 2 ivs_Hi_6_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_17) (mask := mask_Hi_6_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_237.symm)
    (by intro i hi; unfold mask_Hi_6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_17_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_17_3.symm | inr hi => subst hi; exact hst_Hi_6_2_17_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_18_1 : statsWU 182 67 31 = (177008, 18954656, 7621808, 2376955184) := by decide +kernel
private theorem hst_Hi_6_2_18_6 : statsWU 237 76 36 = (303400, 41524841, 14917882, 6733014875) := by decide +kernel
private theorem hst_Hi_6_2_18_13 : statsWU 212 74 32 = (249744, 30919537, 11836066, 4503073993) := by decide +kernel
private def ivs_Hi_6_2_18 : List AQInterval := [⟨6,240,4,2349372,2583058,3934979270,3528707732,0⟩,⟨6,244,4,2583059,2737637,0,0,0⟩,⟨6,248,4,2737638,2864834,0,0,0⟩,⟨1,194,3,2864835,3068933,4397535478,4211956240,0⟩,⟨13,219,3,3068934,3387291,18506374224,18253042966,0⟩,⟨13,224,3,3387292,3689322,12587364715,12331824946,0⟩,⟨13,230,3,3689323,4040426,0,0,0⟩,⟨6,253,3,4040427,4386702,0,0,0⟩,⟨6,186,0,4386703,4770000,0,0,0⟩]
private def mask_Hi_6_2_18 (i : Nat) : Bool := (i == 1) || ((i == 6) || ((i == 13)))
private def pSt_Hi_6_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (177008, 18954656, 7621808, 2376955184)
  | 6 => (303400, 41524841, 14917882, 6733014875)
  | 13 => (249744, 30919537, 11836066, 4503073993)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_18 : checkProfileFor 0 true 18 6 2 ivs_Hi_6_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_18) (mask := mask_Hi_6_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_125.symm | inr hi => subst hi; exact hyWU_139.symm)
    (by intro i hi; unfold mask_Hi_6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_18_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_18_6.symm | inr hi => subst hi; exact hst_Hi_6_2_18_13.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_19_1 : statsWU 181 67 31 = (175824, 18739168, 7569248, 2337736368) := by decide +kernel
private theorem hst_Hi_6_2_19_6 : statsWU 236 76 36 = (301883, 41165312, 14841366, 6647806502) := by decide +kernel
private theorem hst_Hi_6_2_19_13 : statsWU 211 74 32 = (248325, 30618709, 11766843, 4439298457) := by decide +kernel
private def ivs_Hi_6_2_19 : List AQInterval := [⟨6,244,4,2480443,2707240,6898951920,6481037960,0⟩,⟨6,247,4,2707241,2825625,0,0,0⟩,⟨1,193,3,2825626,3012603,3220039429,3036340383,0⟩,⟨13,218,3,3012604,3266768,28937364715,28677497646,0⟩,⟨13,222,3,3266769,3586882,9992374224,9741296338,0⟩,⟨13,228,3,3586883,3937759,0,0,0⟩,⟨6,251,3,3937760,4251411,8216231870,7909109494,0⟩,⟨6,257,3,4251412,4560557,0,0,0⟩,⟨6,186,0,4560558,4770000,0,0,0⟩]
private def mask_Hi_6_2_19 (i : Nat) : Bool := (i == 1) || ((i == 6) || ((i == 13)))
private def pSt_Hi_6_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (175824, 18739168, 7569248, 2337736368)
  | 6 => (301883, 41165312, 14841366, 6647806502)
  | 13 => (248325, 30618709, 11766843, 4439298457)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_19 : checkProfileFor 0 true 19 6 2 ivs_Hi_6_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_19) (mask := mask_Hi_6_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_125.symm | inr hi => subst hi; exact hyWU_139.symm)
    (by intro i hi; unfold mask_Hi_6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_19_6.symm | inr hi => subst hi; exact hst_Hi_6_2_19_13.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_20_0 : statsWU 210 69 31 = (220272, 26796016, 9786144, 3854799104) := by decide +kernel
private theorem hst_Hi_6_2_20_1 : statsWU 180 67 31 = (174640, 18524864, 7516688, 2298947344) := by decide +kernel
private theorem hst_Hi_6_2_20_3 : statsWU 196 63 31 = (174768, 19786976, 7125360, 2654472304) := by decide +kernel
private theorem hst_Hi_6_2_20_12 : statsWU 190 65 29 = (175935, 19467920, 7346790, 2539069130) := by decide +kernel
private def ivs_Hi_6_2_20 : List AQInterval := [⟨3,202,3,2611514,2815066,11065030501,10875710729,0⟩,⟨1,193,3,2815067,3002493,2858539429,2674936060,0⟩,⟨12,204,3,3002494,3232744,635530464,448956344,0⟩,⟨0,222,3,3232745,3537228,1989932377,1764059227,0⟩,⟨0,227,3,3537229,3784640,0,0,0⟩,⟨1,187,2,3784641,4303952,25918199595,25792079047,0⟩,⟨1,193,2,4303953,4770000,10138199595,10016255487,0⟩]
private def mask_Hi_6_2_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 12))))
private def pSt_Hi_6_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220272, 26796016, 9786144, 3854799104)
  | 1 => (174640, 18524864, 7516688, 2298947344)
  | 3 => (174768, 19786976, 7125360, 2654472304)
  | 12 => (175935, 19467920, 7346790, 2539069130)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_20 : checkProfileFor 0 true 20 6 2 ivs_Hi_6_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_20) (mask := mask_Hi_6_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Hi_6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_20_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_20_3.symm | inr hi => subst hi; exact hst_Hi_6_2_20_12.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_21_0 : statsWU 209 69 31 = (219024, 26533936, 9729200, 3799762304) := by decide +kernel
private theorem hst_Hi_6_2_21_1 : statsWU 179 67 31 = (173456, 18311744, 7464128, 2260585744) := by decide +kernel
private theorem hst_Hi_6_2_21_3 : statsWU 195 63 31 = (173712, 19580000, 7081184, 2613905008) := by decide +kernel
private theorem hst_Hi_6_2_21_12 : statsWU 189 65 29 = (174825, 19257020, 7299115, 2498998130) := by decide +kernel
private def ivs_Hi_6_2_21 : List AQInterval := [⟨3,204,3,2742585,2958697,4081034197,3895030169,0⟩,⟨12,203,3,2958698,3177239,0,0,0⟩,⟨0,221,3,3177240,3432451,11142923801,10911223485,0⟩,⟨0,225,3,3432452,3684746,0,0,0⟩,⟨0,230,3,3684747,3906207,0,0,0⟩,⟨1,189,2,3906208,4435209,28237194272,28108346731,0⟩,⟨1,195,2,4435210,4770000,12605694272,12480983868,0⟩]
private def mask_Hi_6_2_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 12))))
private def pSt_Hi_6_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (219024, 26533936, 9729200, 3799762304)
  | 1 => (173456, 18311744, 7464128, 2260585744)
  | 3 => (173712, 19580000, 7081184, 2613905008)
  | 12 => (174825, 19257020, 7299115, 2498998130)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_21 : checkProfileFor 0 true 21 6 2 ivs_Hi_6_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_21) (mask := mask_Hi_6_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Hi_6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_21_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_21_3.symm | inr hi => subst hi; exact hst_Hi_6_2_21_12.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_22_0 : statsWU 208 69 31 = (217776, 26273104, 9672256, 3745248416) := by decide +kernel
private theorem hst_Hi_6_2_22_1 : statsWU 178 67 31 = (172272, 18099808, 7411568, 2222649200) := by decide +kernel
private def ivs_Hi_6_2_22 : List AQInterval := [⟨1,196,3,2873656,3140753,0,0,0⟩,⟨0,220,3,3140754,3378345,10076428082,9846709590,0⟩,⟨0,224,3,3378346,3614508,3654923801,3425205309,0⟩,⟨0,229,3,3614509,3856807,0,0,0⟩,⟨1,188,2,3856808,4360723,26891696927,26764259530,0⟩,⟨1,194,2,4360724,4770000,11260196927,11136896667,0⟩]
private def mask_Hi_6_2_22 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_6_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217776, 26273104, 9672256, 3745248416)
  | 1 => (172272, 18099808, 7411568, 2222649200)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_22 : checkProfileFor 0 true 22 6 2 ivs_Hi_6_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_22) (mask := mask_Hi_6_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Hi_6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_22_0.symm | inr hi => subst hi; exact hst_Hi_6_2_22_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_23_0 : statsWU 207 69 31 = (216528, 26013520, 9615312, 3691254944) := by decide +kernel
private theorem hst_Hi_6_2_23_1 : statsWU 177 67 31 = (171088, 17889056, 7359008, 2185135344) := by decide +kernel
private theorem hst_Hi_6_2_23_12 : statsWU 187 65 29 = (172605, 18838550, 7203765, 2420115980) := by decide +kernel
private def ivs_Hi_6_2_23 : List AQInterval := [⟨12,205,3,3004727,3247827,526026681,337979691,0⟩,⟨0,222,3,3247828,3515779,1686932377,1461139421,0⟩,⟨0,227,3,3515780,3762109,0,0,0⟩,⟨0,231,3,3762110,3927080,0,0,0⟩,⟨1,189,2,3927081,4421313,27899694272,27770936056,0⟩,⟨1,195,2,4421314,4770000,12389694272,12265041036,0⟩]
private def mask_Hi_6_2_23 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Hi_6_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216528, 26013520, 9615312, 3691254944)
  | 1 => (171088, 17889056, 7359008, 2185135344)
  | 12 => (172605, 18838550, 7203765, 2420115980)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_23 : checkProfileFor 0 true 23 6 2 ivs_Hi_6_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_23) (mask := mask_Hi_6_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Hi_6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_2_23_1.symm | inr hi => subst hi; exact hst_Hi_6_2_23_12.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_24_0 : statsWU 206 69 31 = (215280, 25755184, 9558368, 3637779392) := by decide +kernel
private theorem hst_Hi_6_2_24_1 : statsWU 176 67 31 = (169904, 17679488, 7306448, 2148041808) := by decide +kernel
private def ivs_Hi_6_2_24 : List AQInterval := [⟨0,220,3,3135798,3362207,9710428082,9480806458,0⟩,⟨0,224,3,3362208,3601050,3288923801,3059302177,0⟩,⟨0,228,3,3601051,3796771,0,0,0⟩,⟨1,187,2,3796772,4269351,25408199595,25282214027,0⟩,⟨1,193,2,4269352,4770000,17423694272,17297708704,0⟩]
private def mask_Hi_6_2_24 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_6_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215280, 25755184, 9558368, 3637779392)
  | 1 => (169904, 17679488, 7306448, 2148041808)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_24 : checkProfileFor 0 true 24 6 2 ivs_Hi_6_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_24) (mask := mask_Hi_6_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Hi_6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_24_0.symm | inr hi => subst hi; exact hst_Hi_6_2_24_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_25_0 : statsWU 205 69 31 = (214032, 25498096, 9501424, 3584819264) := by decide +kernel
private theorem hst_Hi_6_2_25_1 : statsWU 175 67 31 = (168720, 17471104, 7253888, 2111366224) := by decide +kernel
private def ivs_Hi_6_2_25 : List AQInterval := [⟨0,222,3,3266869,3500530,1373432377,1147722394,0⟩,⟨0,226,3,3500531,3699773,0,0,0⟩,⟨0,230,3,3699774,3868338,0,0,0⟩,⟨1,188,2,3868339,4336678,26350196927,26222902847,0⟩,⟨1,194,2,4336679,4770000,10907696927,10784489962,0⟩]
private def mask_Hi_6_2_25 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_6_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214032, 25498096, 9501424, 3584819264)
  | 1 => (168720, 17471104, 7253888, 2111366224)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_25 : checkProfileFor 0 true 25 6 2 ivs_Hi_6_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_25) (mask := mask_Hi_6_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Hi_6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_25_0.symm | inr hi => subst hi; exact hst_Hi_6_2_25_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_26_0 : statsWU 204 69 31 = (212784, 25242256, 9444480, 3532372064) := by decide +kernel
private theorem hst_Hi_6_2_26_1 : statsWU 174 67 31 = (167536, 17263904, 7201328, 2075106224) := by decide +kernel
private def ivs_Hi_6_2_26 : List AQInterval := [⟨0,225,3,3397940,3627532,3606919535,3375520145,0⟩,⟨0,229,3,3627533,3818517,0,0,0⟩,⟨1,188,2,3818518,4328533,26120696927,25993463588,0⟩,⟨1,194,2,4328534,4770000,10750196927,10627031647,0⟩]
private def mask_Hi_6_2_26 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_6_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212784, 25242256, 9444480, 3532372064)
  | 1 => (167536, 17263904, 7201328, 2075106224)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_26 : checkProfileFor 0 true 26 6 2 ivs_Hi_6_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_26) (mask := mask_Hi_6_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Hi_6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_26_0.symm | inr hi => subst hi; exact hst_Hi_6_2_26_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_27_0 : statsWU 203 69 31 = (211536, 24987664, 9387536, 3480435296) := by decide +kernel
private theorem hst_Hi_6_2_27_1 : statsWU 173 67 31 = (166352, 17057888, 7148768, 2039259440) := by decide +kernel
private def ivs_Hi_6_2_27 : List AQInterval := [⟨0,228,3,3529011,3766779,0,0,0⟩,⟨1,187,2,3766780,4242226,24794699595,24668876400,0⟩,⟨1,193,2,4242227,4770000,16810194272,16684371077,0⟩]
private def mask_Hi_6_2_27 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_6_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211536, 24987664, 9387536, 3480435296)
  | 1 => (166352, 17057888, 7148768, 2039259440)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_27 : checkProfileFor 0 true 27 6 2 ivs_Hi_6_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_27) (mask := mask_Hi_6_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Hi_6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_27_0.symm | inr hi => subst hi; exact hst_Hi_6_2_27_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_28_0 : statsWU 202 69 31 = (210288, 24734320, 9330592, 3429006464) := by decide +kernel
private theorem hst_Hi_6_2_28_1 : statsWU 172 67 31 = (165168, 16853056, 7096208, 2003823504) := by decide +kernel
private def ivs_Hi_6_2_28 : List AQInterval := [⟨0,231,3,3660082,3862326,0,0,0⟩,⟨1,188,2,3862327,4312020,25579196927,25452106905,0⟩,⟨1,193,2,4312021,4770000,9244199595,9122492099,0⟩]
private def mask_Hi_6_2_28 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_6_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210288, 24734320, 9330592, 3429006464)
  | 1 => (165168, 16853056, 7096208, 2003823504)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_28 : checkProfileFor 0 true 28 6 2 ivs_Hi_6_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_28) (mask := mask_Hi_6_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Hi_6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_2_28_0.symm | inr hi => subst hi; exact hst_Hi_6_2_28_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_29_1 : statsWU 171 67 31 = (163984, 16649408, 7043648, 1968796048) := by decide +kernel
private def ivs_Hi_6_2_29 : List AQInterval := [⟨1,187,2,3791153,4221500,24253199595,24127519717,0⟩,⟨1,192,2,4221501,4748526,15208196927,15083851763,0⟩,⟨1,198,2,4748527,4770000,0,0,0⟩]
private def mask_Hi_6_2_29 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_6_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163984, 16649408, 7043648, 1968796048)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_29 : checkProfileFor 0 true 29 6 2 ivs_Hi_6_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_29) (mask := mask_Hi_6_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Hi_6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_6_2_29_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_30_1 : statsWU 170 67 31 = (162800, 16446944, 6991088, 1934174704) := by decide +kernel
private def ivs_Hi_6_2_30 : List AQInterval := [⟨1,189,2,3922224,4368102,25883694272,25755469624,0⟩,⟨1,194,2,4368103,4770000,9880196927,9757261907,0⟩]
private def mask_Hi_6_2_30 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_6_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162800, 16446944, 6991088, 1934174704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_30 : checkProfileFor 0 true 30 6 2 ivs_Hi_6_2_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_30) (mask := mask_Hi_6_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Hi_6_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_6_2_30_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_31_1 : statsWU 169 67 31 = (161616, 16245664, 6938528, 1899957104) := by decide +kernel
private def ivs_Hi_6_2_31 : List AQInterval := [⟨1,190,2,4053295,4518027,19589696927,19464192126,0⟩,⟨1,196,2,4518028,4770000,4552196927,4430672051,0⟩]
private def mask_Hi_6_2_31 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_6_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161616, 16245664, 6938528, 1899957104)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_31 : checkProfileFor 0 true 31 6 2 ivs_Hi_6_2_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_31) (mask := mask_Hi_6_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Hi_6_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_6_2_31_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_32_1 : statsWU 168 67 31 = (160432, 16045568, 6885968, 1866140880) := by decide +kernel
private def ivs_Hi_6_2_32 : List AQInterval := [⟨1,192,2,4184366,4728705,14261696927,14137602270,0⟩,⟨1,198,2,4728706,4770000,0,0,0⟩]
private def mask_Hi_6_2_32 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_6_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (160432, 16045568, 6885968, 1866140880)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_32 : checkProfileFor 0 true 32 6 2 ivs_Hi_6_2_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_32) (mask := mask_Hi_6_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Hi_6_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_6_2_32_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_33_1 : statsWU 167 67 31 = (159248, 15846656, 6833408, 1832723664) := by decide +kernel
private def ivs_Hi_6_2_33 : List AQInterval := [⟨1,193,2,4315437,4770000,7954199595,7832833519,0⟩]
private def mask_Hi_6_2_33 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_6_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (159248, 15846656, 6833408, 1832723664)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_33 : checkProfileFor 0 true 33 6 2 ivs_Hi_6_2_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_33) (mask := mask_Hi_6_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Hi_6_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_6_2_33_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_2_34_1 : statsWU 166 67 31 = (158064, 15648928, 6780848, 1799703088) := by decide +kernel
private def ivs_Hi_6_2_34 : List AQInterval := [⟨1,195,2,4446508,4770000,9485694272,9361809628,0⟩]
private def mask_Hi_6_2_34 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_6_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (158064, 15648928, 6780848, 1799703088)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_2_34 : checkProfileFor 0 true 34 6 2 ivs_Hi_6_2_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_2) (ySt := yStLit) (pSt := pSt_Hi_6_2_34) (mask := mask_Hi_6_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Hi_6_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_6_2_34_1.symm)
    (by decide +kernel)

theorem groupHi_6_2_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 6 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_Hi_6_2_4, hpr_Hi_6_2_4⟩
  | 5 => exact ⟨ivs_Hi_6_2_5, hpr_Hi_6_2_5⟩
  | 6 => exact ⟨ivs_Hi_6_2_6, hpr_Hi_6_2_6⟩
  | 7 => exact ⟨ivs_Hi_6_2_7, hpr_Hi_6_2_7⟩
  | 8 => exact ⟨ivs_Hi_6_2_8, hpr_Hi_6_2_8⟩
  | 9 => exact ⟨ivs_Hi_6_2_9, hpr_Hi_6_2_9⟩
  | 10 => exact ⟨ivs_Hi_6_2_10, hpr_Hi_6_2_10⟩
  | 11 => exact ⟨ivs_Hi_6_2_11, hpr_Hi_6_2_11⟩
  | 12 => exact ⟨ivs_Hi_6_2_12, hpr_Hi_6_2_12⟩
  | 13 => exact ⟨ivs_Hi_6_2_13, hpr_Hi_6_2_13⟩
  | 14 => exact ⟨ivs_Hi_6_2_14, hpr_Hi_6_2_14⟩
  | 15 => exact ⟨ivs_Hi_6_2_15, hpr_Hi_6_2_15⟩
  | 16 => exact ⟨ivs_Hi_6_2_16, hpr_Hi_6_2_16⟩
  | 17 => exact ⟨ivs_Hi_6_2_17, hpr_Hi_6_2_17⟩
  | 18 => exact ⟨ivs_Hi_6_2_18, hpr_Hi_6_2_18⟩
  | 19 => exact ⟨ivs_Hi_6_2_19, hpr_Hi_6_2_19⟩
  | 20 => exact ⟨ivs_Hi_6_2_20, hpr_Hi_6_2_20⟩
  | 21 => exact ⟨ivs_Hi_6_2_21, hpr_Hi_6_2_21⟩
  | 22 => exact ⟨ivs_Hi_6_2_22, hpr_Hi_6_2_22⟩
  | 23 => exact ⟨ivs_Hi_6_2_23, hpr_Hi_6_2_23⟩
  | 24 => exact ⟨ivs_Hi_6_2_24, hpr_Hi_6_2_24⟩
  | 25 => exact ⟨ivs_Hi_6_2_25, hpr_Hi_6_2_25⟩
  | 26 => exact ⟨ivs_Hi_6_2_26, hpr_Hi_6_2_26⟩
  | 27 => exact ⟨ivs_Hi_6_2_27, hpr_Hi_6_2_27⟩
  | 28 => exact ⟨ivs_Hi_6_2_28, hpr_Hi_6_2_28⟩
  | 29 => exact ⟨ivs_Hi_6_2_29, hpr_Hi_6_2_29⟩
  | 30 => exact ⟨ivs_Hi_6_2_30, hpr_Hi_6_2_30⟩
  | 31 => exact ⟨ivs_Hi_6_2_31, hpr_Hi_6_2_31⟩
  | 32 => exact ⟨ivs_Hi_6_2_32, hpr_Hi_6_2_32⟩
  | 33 => exact ⟨ivs_Hi_6_2_33, hpr_Hi_6_2_33⟩
  | 34 => exact ⟨ivs_Hi_6_2_34, hpr_Hi_6_2_34⟩
  | _ + 35 => omega

private def pTbl_Up_7_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB171, yT171)
  | 1 => (yB180, yT180)
  | 3 => (yB205, yT205)
  | 4 => (yB241, yT241)
  | 6 => (yB131, yT131)
  | 8 => (yB270, yT270)
  | 14 => (yB270, yT270)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_7_3_4_0 : statsWU 226 68 30 = (233337, 30208880, 10226373, 4659303038) := by decide +kernel
private theorem hst_Up_7_3_4_3 : statsWU 212 62 30 = (186186, 22534303, 7487244, 3257119129) := by decide +kernel
private theorem hst_Up_7_3_4_4 : statsWU 206 56 26 = (149823, 17470422, 5438601, 2447716662) := by decide +kernel
private def ivs_Up_7_3_4 : List AQInterval := [⟨4,169,4,509877,802200,3996962949,3782695697,0⟩,⟨3,176,4,802201,949634,8360376468,8110621386,0⟩,⟨3,179,4,949635,1096516,462881404,217176119,0⟩,⟨3,183,4,1096517,1239261,0,0,0⟩,⟨0,196,4,1239262,1390769,13448223217,13136280864,0⟩,⟨0,199,4,1390770,1543521,3921728894,3614561657,0⟩,⟨0,203,4,1543522,1694910,0,0,0⟩,⟨4,182,3,1694911,1969369,6376114209,6221267535,0⟩,⟨0,201,3,1969370,2298813,39672919535,39431974677,0⟩,⟨0,170,0,2298814,4770000,0,0,0⟩]
private def mask_Up_7_3_4 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_7_3_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (233337, 30208880, 10226373, 4659303038)
  | 3 => (186186, 22534303, 7487244, 3257119129)
  | 4 => (149823, 17470422, 5438601, 2447716662)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_4 : checkProfileFor 3301 true 4 7 3 ivs_Up_7_3_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_4) (mask := mask_Up_7_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_241.symm)
    (by intro i hi; unfold mask_Up_7_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_4_3.symm | inr hi => subst hi; exact hst_Up_7_3_4_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_5_0 : statsWU 225 68 30 = (232128, 29935646, 10172092, 4597552154) := by decide +kernel
private theorem hst_Up_7_3_5_3 : statsWU 211 62 30 = (185163, 22317427, 7445146, 3211141417) := by decide +kernel
private theorem hst_Up_7_3_5_4 : statsWU 205 56 26 = (148986, 17298000, 5407560, 2412197730) := by decide +kernel
private def ivs_Up_7_3_5 : List AQInterval := [⟨4,172,4,640948,900568,0,0,0⟩,⟨3,178,4,900569,1047389,216886355,0,0⟩,⟨3,182,4,1047390,1196037,1209866648,958105525,0⟩,⟨0,195,4,1196038,1344053,12896228894,12586686406,0⟩,⟨0,198,4,1344054,1497832,3401234592,3096467220,0⟩,⟨0,202,4,1497833,1652701,0,0,0⟩,⟨4,181,3,1652702,1914258,6037117331,5883599813,0⟩,⟨4,185,3,1914259,2138794,1354114209,1200596691,0⟩,⟨0,204,3,2138795,2469505,32418919535,32179894569,0⟩,⟨0,169,0,2469506,4770000,0,0,0⟩]
private def mask_Up_7_3_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_7_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (232128, 29935646, 10172092, 4597552154)
  | 3 => (185163, 22317427, 7445146, 3211141417)
  | 4 => (148986, 17298000, 5407560, 2412197730)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_5 : checkProfileFor 3301 true 5 7 3 ivs_Up_7_3_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_5) (mask := mask_Up_7_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_241.symm)
    (by intro i hi; unfold mask_Up_7_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_5_3.symm | inr hi => subst hi; exact hst_Up_7_3_5_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_6_0 : statsWU 224 68 30 = (230919, 29663621, 10117811, 4536346529) := by decide +kernel
private theorem hst_Up_7_3_6_3 : statsWU 210 62 30 = (184140, 22101574, 7403048, 3165596434) := by decide +kernel
private theorem hst_Up_7_3_6_4 : statsWU 204 56 26 = (148149, 17126415, 5376519, 2377022805) := by decide +kernel
private def ivs_Up_7_3_6 : List AQInterval := [⟨4,175,4,772019,927623,0,0,0⟩,⟨3,180,4,927624,1118821,648876468,401162363,0⟩,⟨3,183,4,1118822,1222387,0,0,0⟩,⟨0,196,4,1222388,1371388,13284723217,12972824137,0⟩,⟨0,199,4,1371389,1526276,3828728894,3521586271,0⟩,⟨0,202,4,1526277,1643263,0,0,0⟩,⟨4,181,3,1643264,1906289,6037117331,5883599813,0⟩,⟨4,185,3,1906290,2130992,1354114209,1200596691,0⟩,⟨3,193,3,2130993,2361612,10828030501,10638773455,0⟩,⟨0,168,0,2361613,4770000,0,0,0⟩]
private def mask_Up_7_3_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_7_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (230919, 29663621, 10117811, 4536346529)
  | 3 => (184140, 22101574, 7403048, 3165596434)
  | 4 => (148149, 17126415, 5376519, 2377022805)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_6 : checkProfileFor 3301 true 6 7 3 ivs_Up_7_3_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_6) (mask := mask_Up_7_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_241.symm)
    (by intro i hi; unfold mask_Up_7_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_6_3.symm | inr hi => subst hi; exact hst_Up_7_3_6_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_7_0 : statsWU 223 68 30 = (229710, 29392805, 10063530, 4475683745) := by decide +kernel
private theorem hst_Up_7_3_7_3 : statsWU 209 62 30 = (183117, 21886744, 7360950, 3120482134) := by decide +kernel
private theorem hst_Up_7_3_7_4 : statsWU 203 56 26 = (147312, 16955667, 5345478, 2342190213) := by decide +kernel
private theorem hst_Up_7_3_7_8 : statsWU 188 51 22 = (112815, 12001975, 3704771, 1534846235) := by decide +kernel
private def ivs_Up_7_3_7 : List AQInterval := [⟨3,183,4,903090,1209235,1281861766,1028143433,0⟩,⟨8,163,3,1209236,1410469,6334195104,6211474861,0⟩,⟨0,200,4,1410470,1551967,4217223217,3907724002,0⟩,⟨4,179,3,1551968,1755605,11398114209,11241938379,0⟩,⟨4,183,3,1755606,1989420,6727111095,6570935265,0⟩,⟨4,187,3,1989421,2216944,0,0,0⟩,⟨3,195,3,2216945,2495877,4096034197,3910026199,0⟩,⟨0,210,3,2495878,2814161,17910919535,17675734353,0⟩,⟨0,169,0,2814162,4770000,0,0,0⟩]
private def mask_Up_7_3_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_7_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (229710, 29392805, 10063530, 4475683745)
  | 3 => (183117, 21886744, 7360950, 3120482134)
  | 4 => (147312, 16955667, 5345478, 2342190213)
  | 8 => (112815, 12001975, 3704771, 1534846235)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_7 : checkProfileFor 3301 true 7 7 3 ivs_Up_7_3_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_7) (mask := mask_Up_7_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_241.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Up_7_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_7_4.symm | inr hi => subst hi; exact hst_Up_7_3_7_8.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_8_0 : statsWU 222 68 30 = (228501, 29123198, 10009249, 4415561384) := by decide +kernel
private theorem hst_Up_7_3_8_3 : statsWU 208 62 30 = (182094, 21672937, 7318852, 3075796471) := by decide +kernel
private theorem hst_Up_7_3_8_4 : statsWU 202 56 26 = (146475, 16785756, 5314437, 2307698280) := by decide +kernel
private theorem hst_Up_7_3_8_8 : statsWU 187 51 22 = (112125, 11872255, 3681610, 1510458875) := by decide +kernel
private def ivs_Up_7_3_8 : List AQInterval := [⟨3,186,4,1034161,1262093,1793347250,1533730688,0⟩,⟨8,164,3,1262094,1488522,1798200359,1678766879,0⟩,⟨0,202,4,1488523,1623962,0,0,0⟩,⟨4,181,3,1623963,1888902,6037117331,5883599813,0⟩,⟨4,185,3,1888903,2115215,1354114209,1200596691,0⟩,⟨3,193,3,2115216,2342943,10822030501,10632775043,0⟩,⟨3,197,3,2342944,2604977,0,0,0⟩,⟨0,211,3,2604978,2898266,8975428082,8746000988,0⟩,⟨0,169,0,2898267,4770000,0,0,0⟩]
private def mask_Up_7_3_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_7_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (228501, 29123198, 10009249, 4415561384)
  | 3 => (182094, 21672937, 7318852, 3075796471)
  | 4 => (146475, 16785756, 5314437, 2307698280)
  | 8 => (112125, 11872255, 3681610, 1510458875)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_8 : checkProfileFor 3301 true 8 7 3 ivs_Up_7_3_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_8) (mask := mask_Up_7_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_241.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Up_7_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_8_4.symm | inr hi => subst hi; exact hst_Up_7_3_8_8.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_9_0 : statsWU 221 68 30 = (227292, 28854800, 9954968, 4355977028) := by decide +kernel
private theorem hst_Up_7_3_9_3 : statsWU 207 62 30 = (181071, 21460153, 7276754, 3031537399) := by decide +kernel
private theorem hst_Up_7_3_9_4 : statsWU 201 56 26 = (145638, 16616682, 5283396, 2273545332) := by decide +kernel
private def ivs_Up_7_3_9 : List AQInterval := [⟨0,199,4,1165232,1430580,14036206323,13717401428,0⟩,⟨0,200,4,1430581,1532289,3963723217,3654291095,0⟩,⟨4,179,3,1532290,1737049,11396614209,11240438776,0⟩,⟨4,182,3,1737050,1928402,6376114209,6221267535,0⟩,⟨4,186,3,1928403,2148367,1705111095,1550264421,0⟩,⟨3,194,3,2148368,2377173,11410026818,11219153585,0⟩,⟨0,207,3,2377174,2637461,15416432377,15187005680,0⟩,⟨0,212,3,2637462,2935894,9801923801,9570578403,0⟩,⟨0,168,0,2935895,4770000,0,0,0⟩]
private def mask_Up_7_3_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_7_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (227292, 28854800, 9954968, 4355977028)
  | 3 => (181071, 21460153, 7276754, 3031537399)
  | 4 => (145638, 16616682, 5283396, 2273545332)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_9 : checkProfileFor 3301 true 9 7 3 ivs_Up_7_3_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_9) (mask := mask_Up_7_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_241.symm)
    (by intro i hi; unfold mask_Up_7_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_9_3.symm | inr hi => subst hi; exact hst_Up_7_3_9_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_10_0 : statsWU 220 68 30 = (226083, 28587611, 9900687, 4296928259) := by decide +kernel
private theorem hst_Up_7_3_10_3 : statsWU 206 62 30 = (180048, 21248392, 7234656, 2987702872) := by decide +kernel
private theorem hst_Up_7_3_10_4 : statsWU 200 56 26 = (144801, 16448445, 5252355, 2239729695) := by decide +kernel
private def ivs_Up_7_3_10 : List AQInterval := [⟨0,202,4,1296303,1580586,4575711930,4261636893,0⟩,⟨4,180,3,1580587,1775956,11734111095,11576610079,0⟩,⟨4,183,3,1775957,1964485,6721111095,6564936853,0⟩,⟨4,186,3,1964486,2140071,1703611095,1548764818,0⟩,⟨3,194,3,2140072,2367877,11384526818,11193660334,0⟩,⟨3,197,3,2367878,2586861,0,0,0⟩,⟨0,211,3,2586862,2880544,8969428082,8740002576,0⟩,⟨0,216,3,2880545,3170214,0,0,0⟩,⟨0,168,0,3170215,4770000,0,0,0⟩]
private def mask_Up_7_3_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_7_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226083, 28587611, 9900687, 4296928259)
  | 3 => (180048, 21248392, 7234656, 2987702872)
  | 4 => (144801, 16448445, 5252355, 2239729695)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_10 : checkProfileFor 3301 true 10 7 3 ivs_Up_7_3_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_10) (mask := mask_Up_7_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_241.symm)
    (by intro i hi; unfold mask_Up_7_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_10_3.symm | inr hi => subst hi; exact hst_Up_7_3_10_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_11_0 : statsWU 219 68 30 = (224874, 28321631, 9846406, 4238412659) := by decide +kernel
private theorem hst_Up_7_3_11_3 : statsWU 205 62 30 = (179025, 21037654, 7192558, 2944290844) := by decide +kernel
private theorem hst_Up_7_3_11_4 : statsWU 199 56 26 = (143964, 16281045, 5221314, 2206249695) := by decide +kernel
private def ivs_Up_7_3_11 : List AQInterval := [⟨0,205,4,1427374,1598792,5373695188,5052762373,0⟩,⟨4,180,3,1598793,1766764,11717611095,11560114446,0⟩,⟨4,183,3,1766765,1955862,6712111095,6555939235,0⟩,⟨4,186,3,1955863,2131922,1699111095,1544266009,0⟩,⟨3,193,3,2131923,2313856,10771030501,10581788541,0⟩,⟨3,196,3,2313857,2504918,4658530501,4470906316,0⟩,⟨0,210,3,2504919,2765736,17823919535,17588757379,0⟩,⟨0,214,3,2765737,3060825,1715428082,1487922468,0⟩,⟨0,219,3,3060826,3294367,0,0,0⟩,⟨0,168,0,3294368,4770000,0,0,0⟩]
private def mask_Up_7_3_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_7_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (224874, 28321631, 9846406, 4238412659)
  | 3 => (179025, 21037654, 7192558, 2944290844)
  | 4 => (143964, 16281045, 5221314, 2206249695)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_11 : checkProfileFor 3301 true 11 7 3 ivs_Up_7_3_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_11) (mask := mask_Up_7_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_241.symm)
    (by intro i hi; unfold mask_Up_7_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_11_3.symm | inr hi => subst hi; exact hst_Up_7_3_11_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_12_0 : statsWU 218 68 30 = (223665, 28056860, 9792125, 4180427810) := by decide +kernel
private theorem hst_Up_7_3_12_1 : statsWU 188 66 30 = (178932, 19660727, 7592458, 2540431803) := by decide +kernel
private theorem hst_Up_7_3_12_3 : statsWU 204 62 30 = (178002, 20827939, 7150460, 2901299269) := by decide +kernel
private theorem hst_Up_7_3_12_4 : statsWU 198 56 26 = (143127, 16114482, 5190273, 2173103658) := by decide +kernel
private def ivs_Up_7_3_12 : List AQInterval := [⟨0,208,4,1558445,1666365,0,0,0⟩,⟨4,181,3,1666366,1853079,6031117331,5877601401,0⟩,⟨4,184,3,1853080,2036119,1013617331,861429366,0⟩,⟨4,188,3,2036120,2214242,0,0,0⟩,⟨3,195,3,2214243,2449776,4064534197,3878534536,0⟩,⟨0,209,3,2449777,2709973,16968923801,16735681537,0⟩,⟨0,213,3,2709974,3004987,903932377,678346655,0⟩,⟨0,218,3,3004988,3242815,0,0,0⟩,⟨1,182,2,3242816,3848874,30518696927,30390299584,0⟩,⟨0,170,0,3848875,4770000,0,0,0⟩]
private def mask_Up_7_3_12 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_7_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (223665, 28056860, 9792125, 4180427810)
  | 1 => (178932, 19660727, 7592458, 2540431803)
  | 3 => (178002, 20827939, 7150460, 2901299269)
  | 4 => (143127, 16114482, 5190273, 2173103658)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_12 : checkProfileFor 3301 true 12 7 3 ivs_Up_7_3_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_12) (mask := mask_Up_7_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_241.symm)
    (by intro i hi; unfold mask_Up_7_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_12_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_12_3.symm | inr hi => subst hi; exact hst_Up_7_3_12_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_13_0 : statsWU 217 68 30 = (222456, 27793298, 9737844, 4122971294) := by decide +kernel
private theorem hst_Up_7_3_13_1 : statsWU 187 66 30 = (177785, 19445091, 7542362, 2499892235) := by decide +kernel
private theorem hst_Up_7_3_13_3 : statsWU 203 62 30 = (176979, 20619247, 7108362, 2858726101) := by decide +kernel
private theorem hst_Up_7_3_13_4 : statsWU 197 56 26 = (142290, 15948756, 5159232, 2140289910) := by decide +kernel
private def ivs_Up_7_3_13 : List AQInterval := [⟨4,184,3,1689516,1978261,6998607990,6841127618,0⟩,⟨4,187,3,1978262,2165271,0,0,0⟩,⟨3,194,3,2165272,2389965,3488537905,3304162768,0⟩,⟨3,198,3,2389966,2607457,0,0,0⟩,⟨0,211,3,2607458,2852714,8918428082,8689016074,0⟩,⟨0,215,3,2852715,3087957,2496923801,2267511793,0⟩,⟨0,220,3,3087958,3317323,0,0,0⟩,⟨1,183,2,3317324,3869217,31624194272,31494450305,0⟩,⟨0,169,0,3869218,4770000,0,0,0⟩]
private def mask_Up_7_3_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_7_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222456, 27793298, 9737844, 4122971294)
  | 1 => (177785, 19445091, 7542362, 2499892235)
  | 3 => (176979, 20619247, 7108362, 2858726101)
  | 4 => (142290, 15948756, 5159232, 2140289910)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_13 : checkProfileFor 3301 true 13 7 3 ivs_Up_7_3_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_13) (mask := mask_Up_7_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_241.symm)
    (by intro i hi; unfold mask_Up_7_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_13_3.symm | inr hi => subst hi; exact hst_Up_7_3_13_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_14_0 : statsWU 216 68 30 = (221247, 27530945, 9683563, 4066040693) := by decide +kernel
private theorem hst_Up_7_3_14_1 : statsWU 186 66 30 = (176638, 19230602, 7492266, 2459782792) := by decide +kernel
private theorem hst_Up_7_3_14_3 : statsWU 202 62 30 = (175956, 20411578, 7066264, 2816569294) := by decide +kernel
private theorem hst_Up_7_3_14_4 : statsWU 196 56 26 = (141453, 15783867, 5128191, 2107806777) := by decide +kernel
private def ivs_Up_7_3_14 : List AQInterval := [⟨4,186,3,1820587,2105196,1648111095,1493279507,0⟩,⟨3,193,3,2105197,2281726,10621030501,10431828241,0⟩,⟨3,196,3,2281727,2476300,4547530501,4359935694,0⟩,⟨0,209,3,2476301,2688769,16854923801,16621711709,0⟩,⟨0,213,3,2688770,2987070,878432377,652853404,0⟩,⟨0,218,3,2987071,3225036,0,0,0⟩,⟨0,222,3,3225037,3384058,0,0,0⟩,⟨1,183,2,3384059,3821538,31570194272,31440464597,0⟩,⟨0,168,0,3821539,4770000,0,0,0⟩]
private def mask_Up_7_3_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_7_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (221247, 27530945, 9683563, 4066040693)
  | 1 => (176638, 19230602, 7492266, 2459782792)
  | 3 => (175956, 20411578, 7066264, 2816569294)
  | 4 => (141453, 15783867, 5128191, 2107806777)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_14 : checkProfileFor 3301 true 14 7 3 ivs_Up_7_3_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_14) (mask := mask_Up_7_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_241.symm)
    (by intro i hi; unfold mask_Up_7_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_14_3.symm | inr hi => subst hi; exact hst_Up_7_3_14_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_15_0 : statsWU 215 68 30 = (220038, 27269801, 9629282, 4009633589) := by decide +kernel
private theorem hst_Up_7_3_15_1 : statsWU 185 66 30 = (175491, 19017260, 7442170, 2420101180) := by decide +kernel
private theorem hst_Up_7_3_15_3 : statsWU 201 62 30 = (174933, 20204932, 7024166, 2774826802) := by decide +kernel
private theorem hst_Up_7_3_15_4 : statsWU 195 56 26 = (140616, 15619815, 5097150, 2075652585) := by decide +kernel
private def ivs_Up_7_3_15 : List AQInterval := [⟨4,188,3,1951658,2165542,2242104895,2084654695,0⟩,⟨3,194,3,2165543,2367671,3427037905,3242679045,0⟩,⟨3,197,3,2367672,2537729,0,0,0⟩,⟨0,210,3,2537730,2781305,8070932377,7843449789,0⟩,⟨0,214,3,2781306,3025509,1628428082,1400945494,0⟩,⟨0,219,3,3025510,3258355,0,0,0⟩,⟨0,223,3,3258356,3408336,0,0,0⟩,⟨1,184,2,3408337,3958397,25283696927,25156685114,0⟩,⟨0,167,0,3958398,4770000,0,0,0⟩]
private def mask_Up_7_3_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_7_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220038, 27269801, 9629282, 4009633589)
  | 1 => (175491, 19017260, 7442170, 2420101180)
  | 3 => (174933, 20204932, 7024166, 2774826802)
  | 4 => (140616, 15619815, 5097150, 2075652585)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_15 : checkProfileFor 3301 true 15 7 3 ivs_Up_7_3_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_15) (mask := mask_Up_7_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_241.symm)
    (by intro i hi; unfold mask_Up_7_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_15_3.symm | inr hi => subst hi; exact hst_Up_7_3_15_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_16_0 : statsWU 214 68 30 = (218829, 27009866, 9575001, 3953747564) := by decide +kernel
private theorem hst_Up_7_3_16_1 : statsWU 184 66 30 = (174344, 18805065, 7392074, 2380845105) := by decide +kernel
private theorem hst_Up_7_3_16_3 : statsWU 200 62 30 = (173910, 19999309, 6982068, 2733496579) := by decide +kernel
private def ivs_Up_7_3_16 : List AQInterval := [⟨3,195,3,2082729,2343665,11422023149,11229690147,0⟩,⟨3,197,3,2343666,2527284,0,0,0⟩,⟨0,210,3,2527285,2770371,8021432377,7793962890,0⟩,⟨0,214,3,2770372,3016203,1578928082,1351458595,0⟩,⟨0,219,3,3016204,3248221,0,0,0⟩,⟨0,223,3,3248222,3396113,0,0,0⟩,⟨1,183,2,3396114,3764599,31420194272,31290504297,0⟩,⟨1,188,2,3764600,4386561,15002696927,14878406152,0⟩,⟨0,168,0,4386562,4770000,0,0,0⟩]
private def mask_Up_7_3_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Up_7_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218829, 27009866, 9575001, 3953747564)
  | 1 => (174344, 18805065, 7392074, 2380845105)
  | 3 => (173910, 19999309, 6982068, 2733496579)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_16 : checkProfileFor 3301 true 16 7 3 ivs_Up_7_3_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_16) (mask := mask_Up_7_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_205.symm)
    (by intro i hi; unfold mask_Up_7_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_16_1.symm | inr hi => subst hi; exact hst_Up_7_3_16_3.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_17_0 : statsWU 213 68 30 = (217620, 26751140, 9520720, 3898380200) := by decide +kernel
private theorem hst_Up_7_3_17_1 : statsWU 183 66 30 = (173197, 18594017, 7341978, 2342012273) := by decide +kernel
private theorem hst_Up_7_3_17_3 : statsWU 199 62 30 = (172887, 19794709, 6939970, 2692576579) := by decide +kernel
private theorem hst_Up_7_3_17_14 : statsWU 163 51 22 = (95565, 8965975, 3125746, 999613235) := by decide +kernel
private def ivs_Up_7_3_17 : List AQInterval := [⟨3,197,3,2213800,2487078,4793526818,4604404752,0⟩,⟨0,209,3,2487079,2654146,16551923801,16318791903,0⟩,⟨0,212,3,2654147,2861800,9419423801,9188179638,0⟩,⟨0,216,3,2861801,3094084,3020419535,2789175372,0⟩,⟨0,220,3,3094085,3277874,0,0,0⟩,⟨0,223,3,3277875,3383167,0,0,0⟩,⟨14,169,2,3383168,3659848,553317178,480590351,0⟩,⟨1,186,2,3659849,4158651,20068196927,19942565483,0⟩,⟨1,192,2,4158652,4770000,4711196927,4589629969,0⟩]
private def mask_Up_7_3_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 14))))
private def pSt_Up_7_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217620, 26751140, 9520720, 3898380200)
  | 1 => (173197, 18594017, 7341978, 2342012273)
  | 3 => (172887, 19794709, 6939970, 2692576579)
  | 14 => (95565, 8965975, 3125746, 999613235)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_17 : checkProfileFor 3301 true 17 7 3 ivs_Up_7_3_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_17) (mask := mask_Up_7_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Up_7_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_17_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_17_3.symm | inr hi => subst hi; exact hst_Up_7_3_17_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_18_0 : statsWU 212 68 30 = (216411, 26493623, 9466439, 3843529079) := by decide +kernel
private theorem hst_Up_7_3_18_1 : statsWU 182 66 30 = (172050, 18384116, 7291882, 2303600390) := by decide +kernel
private theorem hst_Up_7_3_18_3 : statsWU 198 62 30 = (171864, 19591132, 6897872, 2652064756) := by decide +kernel
private theorem hst_Up_7_3_18_14 : statsWU 162 51 22 = (94875, 8853505, 3102585, 981280625) := by decide +kernel
private def ivs_Up_7_3_18 : List AQInterval := [⟨3,200,3,2344871,2639128,0,0,0⟩,⟨0,212,3,2639129,2851567,9297923801,9066711795,0⟩,⟨0,216,3,2851568,3084735,2898919535,2667707529,0⟩,⟨0,220,3,3084736,3267253,0,0,0⟩,⟨0,223,3,3267254,3369978,0,0,0⟩,⟨14,169,2,3369979,3648288,544317178,471592733,0⟩,⟨1,186,2,3648289,4147831,20000696927,19875083348,0⟩,⟨1,192,2,4147832,4770000,4679696927,4558138306,0⟩]
private def mask_Up_7_3_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 14))))
private def pSt_Up_7_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216411, 26493623, 9466439, 3843529079)
  | 1 => (172050, 18384116, 7291882, 2303600390)
  | 3 => (171864, 19591132, 6897872, 2652064756)
  | 14 => (94875, 8853505, 3102585, 981280625)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_18 : checkProfileFor 3301 true 18 7 3 ivs_Up_7_3_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_18) (mask := mask_Up_7_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Up_7_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_18_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_18_3.symm | inr hi => subst hi; exact hst_Up_7_3_18_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_19_0 : statsWU 211 68 30 = (215202, 26237315, 9412158, 3789191783) := by decide +kernel
private theorem hst_Up_7_3_19_1 : statsWU 181 66 30 = (170903, 18175362, 7241786, 2265607162) := by decide +kernel
private theorem hst_Up_7_3_19_3 : statsWU 197 62 30 = (170841, 19388578, 6855774, 2611959064) := by decide +kernel
private theorem hst_Up_7_3_19_14 : statsWU 161 51 22 = (94185, 8741725, 3079424, 963172265) := by decide +kernel
private def ivs_Up_7_3_19 : List AQInterval := [⟨3,203,3,2475942,2721014,0,0,0⟩,⟨0,213,3,2721015,2937471,621932377,396421291,0⟩,⟨0,217,3,2937472,3133024,0,0,0⟩,⟨0,221,3,3133025,3291044,0,0,0⟩,⟨14,168,2,3291045,3578388,31318906,0,0⟩,⟨1,185,2,3578389,3975956,26042694272,25914427542,0⟩,⟨1,190,2,3975957,4563466,9745196927,9622297637,0⟩,⟨1,197,2,4563467,4770000,0,0,0⟩]
private def mask_Up_7_3_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 14))))
private def pSt_Up_7_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215202, 26237315, 9412158, 3789191783)
  | 1 => (170903, 18175362, 7241786, 2265607162)
  | 3 => (170841, 19388578, 6855774, 2611959064)
  | 14 => (94185, 8741725, 3079424, 963172265)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_19 : checkProfileFor 3301 true 19 7 3 ivs_Up_7_3_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_19) (mask := mask_Up_7_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Up_7_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_19_3.symm | inr hi => subst hi; exact hst_Up_7_3_19_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_20_0 : statsWU 210 68 30 = (213993, 25982216, 9357877, 3735365894) := by decide +kernel
private theorem hst_Up_7_3_20_1 : statsWU 180 66 30 = (169756, 17967755, 7191690, 2228030295) := by decide +kernel
private theorem hst_Up_7_3_20_14 : statsWU 160 51 22 = (93495, 8630635, 3056263, 945286775) := by decide +kernel
private def ivs_Up_7_3_20 : List AQInterval := [⟨0,213,3,2607013,2874627,9642919535,9409922617,0⟩,⟨0,216,3,2874628,3076401,0,0,0⟩,⟨0,220,3,3076402,3242448,0,0,0⟩,⟨0,223,3,3242449,3337160,0,0,0⟩,⟨14,169,2,3337161,3625015,506817178,434102658,0⟩,⟨1,186,2,3625016,4126631,19819196927,19693631385,0⟩,⟨1,192,2,4126632,4755000,4583696927,4462163714,0⟩,⟨1,200,2,4755001,4770000,0,0,0⟩]
private def mask_Up_7_3_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Up_7_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213993, 25982216, 9357877, 3735365894)
  | 1 => (169756, 17967755, 7191690, 2228030295)
  | 14 => (93495, 8630635, 3056263, 945286775)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_20 : checkProfileFor 3301 true 20 7 3 ivs_Up_7_3_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_20) (mask := mask_Up_7_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Up_7_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_20_1.symm | inr hi => subst hi; exact hst_Up_7_3_20_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_21_0 : statsWU 209 68 30 = (212784, 25728326, 9303596, 3682048994) := by decide +kernel
private theorem hst_Up_7_3_21_1 : statsWU 179 66 30 = (168609, 17761295, 7141594, 2190867495) := by decide +kernel
private theorem hst_Up_7_3_21_14 : statsWU 159 51 22 = (92805, 8520235, 3033102, 927622775) := by decide +kernel
private def ivs_Up_7_3_21 : List AQInterval := [⟨0,216,3,2738084,3054875,2388919535,2157842509,0⟩,⟨0,219,3,3054876,3192079,0,0,0⟩,⟨0,222,3,3192080,3292553,0,0,0⟩,⟨14,168,2,3292554,3553781,0,0,0⟩,⟨1,185,2,3553782,3950260,25748694272,25620505354,0⟩,⟨1,190,2,3950261,4545872,9595196927,9472337337,0⟩,⟨1,197,2,4545873,4770000,0,0,0⟩]
private def mask_Up_7_3_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Up_7_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212784, 25728326, 9303596, 3682048994)
  | 1 => (168609, 17761295, 7141594, 2190867495)
  | 14 => (92805, 8520235, 3033102, 927622775)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_21 : checkProfileFor 3301 true 21 7 3 ivs_Up_7_3_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_21) (mask := mask_Up_7_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Up_7_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_21_1.symm | inr hi => subst hi; exact hst_Up_7_3_21_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_22_0 : statsWU 208 68 30 = (211575, 25475645, 9249315, 3629238665) := by decide +kernel
private theorem hst_Up_7_3_22_1 : statsWU 178 66 30 = (167462, 17555982, 7091498, 2154116468) := by decide +kernel
private theorem hst_Up_7_3_22_14 : statsWU 158 51 22 = (92115, 8410525, 3009941, 910178885) := by decide +kernel
private def ivs_Up_7_3_22 : List AQInterval := [⟨0,218,3,2869155,3139409,0,0,0⟩,⟨0,221,3,3139410,3245938,0,0,0⟩,⟨14,168,2,3245939,3540131,0,0,0⟩,⟨1,185,2,3540132,3937488,25568694272,25440552994,0⟩,⟨1,189,2,3937489,4393915,15583194272,15457695823,0⟩,⟨1,195,2,4393916,4770000,451194272,329700759,0⟩]
private def mask_Up_7_3_22 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Up_7_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211575, 25475645, 9249315, 3629238665)
  | 1 => (167462, 17555982, 7091498, 2154116468)
  | 14 => (92115, 8410525, 3009941, 910178885)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_22 : checkProfileFor 3301 true 22 7 3 ivs_Up_7_3_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_22) (mask := mask_Up_7_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Up_7_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_22_1.symm | inr hi => subst hi; exact hst_Up_7_3_22_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_23_0 : statsWU 207 68 30 = (210366, 25224173, 9195034, 3576932489) := by decide +kernel
private theorem hst_Up_7_3_23_1 : statsWU 177 66 30 = (166315, 17351816, 7041402, 2117774920) := by decide +kernel
private theorem hst_Up_7_3_23_14 : statsWU 157 51 22 = (91425, 8301505, 2986780, 892953725) := by decide +kernel
private def ivs_Up_7_3_23 : List AQInterval := [⟨0,221,3,3000226,3225468,0,0,0⟩,⟨14,167,2,3225469,3393176,3416817178,3343332478,0⟩,⟨14,169,2,3393177,3588275,379317178,306636403,0⟩,⟨1,186,2,3588276,4091749,19408196927,19282740163,0⟩,⟨1,191,2,4091750,4591154,10421694272,10297561900,0⟩,⟨1,197,2,4591155,4770000,0,0,0⟩]
private def mask_Up_7_3_23 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Up_7_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210366, 25224173, 9195034, 3576932489)
  | 1 => (166315, 17351816, 7041402, 2117774920)
  | 14 => (91425, 8301505, 2986780, 892953725)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_23 : checkProfileFor 3301 true 23 7 3 ivs_Up_7_3_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_23) (mask := mask_Up_7_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Up_7_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_23_1.symm | inr hi => subst hi; exact hst_Up_7_3_23_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_24_0 : statsWU 206 68 30 = (209157, 24973910, 9140753, 3525128048) := by decide +kernel
private theorem hst_Up_7_3_24_1 : statsWU 176 66 30 = (165168, 17148797, 6991306, 2081840557) := by decide +kernel
private theorem hst_Up_7_3_24_14 : statsWU 156 51 22 = (90735, 8193175, 2963619, 875945915) := by decide +kernel
private def ivs_Up_7_3_24 : List AQInterval := [⟨0,224,3,3131297,3229481,0,0,0⟩,⟨14,167,2,3229482,3429211,0,0,0⟩,⟨14,170,2,3429212,3636656,0,0,0⟩,⟨1,186,2,3636657,4080143,19228196927,19102787803,0⟩,⟨1,191,2,4080144,4582311,10264194272,10140103585,0⟩,⟨1,197,2,4582312,4770000,0,0,0⟩]
private def mask_Up_7_3_24 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Up_7_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209157, 24973910, 9140753, 3525128048)
  | 1 => (165168, 17148797, 6991306, 2081840557)
  | 14 => (90735, 8193175, 2963619, 875945915)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_24 : checkProfileFor 3301 true 24 7 3 ivs_Up_7_3_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_24) (mask := mask_Up_7_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Up_7_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_3_24_1.symm | inr hi => subst hi; exact hst_Up_7_3_24_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_25_1 : statsWU 175 66 30 = (164021, 16946925, 6941210, 2046311085) := by decide +kernel
private theorem hst_Up_7_3_25_6 : statsWU 230 75 35 = (285606, 38016840, 13838910, 5986804830) := by decide +kernel
private def ivs_Up_7_3_25 : List AQInterval := [⟨6,242,3,3262368,3615692,6920231870,6613452502,0⟩,⟨6,247,3,3615693,3882098,0,0,0⟩,⟨1,189,2,3882099,4365048,15041694272,14916339140,0⟩,⟨1,195,2,4365049,4770000,98694272,0,0⟩]
private def mask_Up_7_3_25 (i : Nat) : Bool := (i == 1) || ((i == 6))
private def pSt_Up_7_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (164021, 16946925, 6941210, 2046311085)
  | 6 => (285606, 38016840, 13838910, 5986804830)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_25 : checkProfileFor 3301 true 25 7 3 ivs_Up_7_3_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_25) (mask := mask_Up_7_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_131.symm)
    (by intro i hi; unfold mask_Up_7_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_25_1.symm | inr hi => subst hi; exact hst_Up_7_3_25_6.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_26_1 : statsWU 174 66 30 = (162874, 16746200, 6891114, 2011184210) := by decide +kernel
private theorem hst_Up_7_3_26_6 : statsWU 229 75 35 = (284130, 37677360, 13765500, 5908724430) := by decide +kernel
private def ivs_Up_7_3_26 : List AQInterval := [⟨6,244,3,3393439,3690844,8450221596,8138958510,0⟩,⟨6,248,3,3690845,3912212,0,0,0⟩,⟨1,189,2,3912213,4355409,14812194272,14686899881,0⟩,⟨1,194,2,4355410,4770000,0,0,0⟩]
private def mask_Up_7_3_26 (i : Nat) : Bool := (i == 1) || ((i == 6))
private def pSt_Up_7_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162874, 16746200, 6891114, 2011184210)
  | 6 => (284130, 37677360, 13765500, 5908724430)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_26 : checkProfileFor 3301 true 26 7 3 ivs_Up_7_3_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_26) (mask := mask_Up_7_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_131.symm)
    (by intro i hi; unfold mask_Up_7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_26_1.symm | inr hi => subst hi; exact hst_Up_7_3_26_6.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_27_1 : statsWU 173 66 30 = (161727, 16546622, 6841018, 1976457638) := by decide +kernel
private theorem hst_Up_7_3_27_14 : statsWU 153 51 22 = (88665, 7872325, 2894136, 826212785) := by decide +kernel
private def ivs_Up_7_3_27 : List AQInterval := [⟨14,172,2,3524510,3665792,0,0,0⟩,⟨1,186,2,3665793,4039815,18538196927,18412970423,0⟩,⟨1,191,2,4039816,4555979,9650694272,9526765958,0⟩,⟨1,197,2,4555980,4770000,0,0,0⟩]
private def mask_Up_7_3_27 (i : Nat) : Bool := (i == 1) || ((i == 14))
private def pSt_Up_7_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161727, 16546622, 6841018, 1976457638)
  | 14 => (88665, 7872325, 2894136, 826212785)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_27 : checkProfileFor 3301 true 27 7 3 ivs_Up_7_3_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_27) (mask := mask_Up_7_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Up_7_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_3_27_1.symm | inr hi => subst hi; exact hst_Up_7_3_27_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_28_1 : statsWU 172 66 30 = (160580, 16348191, 6790922, 1942129075) := by decide +kernel
private def ivs_Up_7_3_28 : List AQInterval := [⟨1,186,2,3655581,4025205,18253196927,18128045853,0⟩,⟨1,190,2,4025206,4480253,8471696927,8349134690,0⟩,⟨1,196,2,4480254,4770000,527691631,405129394,0⟩]
private def mask_Up_7_3_28 (i : Nat) : Bool := (i == 1)
private def pSt_Up_7_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (160580, 16348191, 6790922, 1942129075)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_28 : checkProfileFor 3301 true 28 7 3 ivs_Up_7_3_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_28) (mask := mask_Up_7_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_7_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_7_3_28_1.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_29_1 : statsWU 171 66 30 = (159433, 16150907, 6740826, 1908196227) := by decide +kernel
private def ivs_Up_7_3_29 : List AQInterval := [⟨1,188,2,3786652,4251577,13091696927,12967911930,0⟩,⟨1,193,2,4251578,4739360,4232694272,4110199922,0⟩,⟨1,199,2,4739361,4770000,0,0,0⟩]
private def mask_Up_7_3_29 (i : Nat) : Bool := (i == 1)
private def pSt_Up_7_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (159433, 16150907, 6740826, 1908196227)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_29 : checkProfileFor 3301 true 29 7 3 ivs_Up_7_3_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_29) (mask := mask_Up_7_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_7_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_7_3_29_1.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_30_1 : statsWU 170 66 30 = (158286, 15954770, 6690730, 1874656800) := by decide +kernel
private def ivs_Up_7_3_30 : List AQInterval := [⟨1,189,2,3917723,4312401,13609194272,13484218275,0⟩,⟨1,194,2,4312402,4770000,0,0,0⟩]
private def mask_Up_7_3_30 (i : Nat) : Bool := (i == 1)
private def pSt_Up_7_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (158286, 15954770, 6690730, 1874656800)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_30 : checkProfileFor 3301 true 30 7 3 ivs_Up_7_3_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_30) (mask := mask_Up_7_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_7_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_7_3_30_1.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_31_1 : statsWU 169 66 30 = (157139, 15759780, 6640634, 1841508500) := by decide +kernel
private def ivs_Up_7_3_31 : List AQInterval := [⟨1,191,2,4048794,4516339,8447694272,8324084352,0⟩,⟨1,196,2,4516340,4770000,0,0,0⟩]
private def mask_Up_7_3_31 (i : Nat) : Bool := (i == 1)
private def pSt_Up_7_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (157139, 15759780, 6640634, 1841508500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_31 : checkProfileFor 3301 true 31 7 3 ivs_Up_7_3_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_31) (mask := mask_Up_7_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_7_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_7_3_31_1.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_32_1 : statsWU 168 66 30 = (155992, 15565937, 6590538, 1808749033) := by decide +kernel
private def ivs_Up_7_3_32 : List AQInterval := [⟨1,193,2,4179865,4711004,3286194272,3163950429,0⟩,⟨1,199,2,4711005,4770000,0,0,0⟩]
private def mask_Up_7_3_32 (i : Nat) : Bool := (i == 1)
private def pSt_Up_7_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (155992, 15565937, 6590538, 1808749033)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_32 : checkProfileFor 3301 true 32 7 3 ivs_Up_7_3_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_32) (mask := mask_Up_7_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_7_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_7_3_32_1.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_33_1 : statsWU 167 66 30 = (154845, 15373241, 6540442, 1776376105) := by decide +kernel
private def ivs_Up_7_3_33 : List AQInterval := [⟨1,194,2,4310936,4770000,0,0,0⟩]
private def mask_Up_7_3_33 (i : Nat) : Bool := (i == 1)
private def pSt_Up_7_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (154845, 15373241, 6540442, 1776376105)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_33 : checkProfileFor 3301 true 33 7 3 ivs_Up_7_3_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_33) (mask := mask_Up_7_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_7_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_7_3_33_1.symm)
    (by decide +kernel)

private theorem hst_Up_7_3_34_1 : statsWU 166 66 30 = (153698, 15181692, 6490346, 1744387422) := by decide +kernel
private def ivs_Up_7_3_34 : List AQInterval := [⟨1,197,2,4442007,4770000,0,0,0⟩]
private def mask_Up_7_3_34 (i : Nat) : Bool := (i == 1)
private def pSt_Up_7_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (153698, 15181692, 6490346, 1744387422)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_3_34 : checkProfileFor 3301 true 34 7 3 ivs_Up_7_3_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_3) (ySt := yStLit) (pSt := pSt_Up_7_3_34) (mask := mask_Up_7_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_7_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_7_3_34_1.symm)
    (by decide +kernel)

theorem groupUp_7_3_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 7 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_Up_7_3_4, hpr_Up_7_3_4⟩
  | 5 => exact ⟨ivs_Up_7_3_5, hpr_Up_7_3_5⟩
  | 6 => exact ⟨ivs_Up_7_3_6, hpr_Up_7_3_6⟩
  | 7 => exact ⟨ivs_Up_7_3_7, hpr_Up_7_3_7⟩
  | 8 => exact ⟨ivs_Up_7_3_8, hpr_Up_7_3_8⟩
  | 9 => exact ⟨ivs_Up_7_3_9, hpr_Up_7_3_9⟩
  | 10 => exact ⟨ivs_Up_7_3_10, hpr_Up_7_3_10⟩
  | 11 => exact ⟨ivs_Up_7_3_11, hpr_Up_7_3_11⟩
  | 12 => exact ⟨ivs_Up_7_3_12, hpr_Up_7_3_12⟩
  | 13 => exact ⟨ivs_Up_7_3_13, hpr_Up_7_3_13⟩
  | 14 => exact ⟨ivs_Up_7_3_14, hpr_Up_7_3_14⟩
  | 15 => exact ⟨ivs_Up_7_3_15, hpr_Up_7_3_15⟩
  | 16 => exact ⟨ivs_Up_7_3_16, hpr_Up_7_3_16⟩
  | 17 => exact ⟨ivs_Up_7_3_17, hpr_Up_7_3_17⟩
  | 18 => exact ⟨ivs_Up_7_3_18, hpr_Up_7_3_18⟩
  | 19 => exact ⟨ivs_Up_7_3_19, hpr_Up_7_3_19⟩
  | 20 => exact ⟨ivs_Up_7_3_20, hpr_Up_7_3_20⟩
  | 21 => exact ⟨ivs_Up_7_3_21, hpr_Up_7_3_21⟩
  | 22 => exact ⟨ivs_Up_7_3_22, hpr_Up_7_3_22⟩
  | 23 => exact ⟨ivs_Up_7_3_23, hpr_Up_7_3_23⟩
  | 24 => exact ⟨ivs_Up_7_3_24, hpr_Up_7_3_24⟩
  | 25 => exact ⟨ivs_Up_7_3_25, hpr_Up_7_3_25⟩
  | 26 => exact ⟨ivs_Up_7_3_26, hpr_Up_7_3_26⟩
  | 27 => exact ⟨ivs_Up_7_3_27, hpr_Up_7_3_27⟩
  | 28 => exact ⟨ivs_Up_7_3_28, hpr_Up_7_3_28⟩
  | 29 => exact ⟨ivs_Up_7_3_29, hpr_Up_7_3_29⟩
  | 30 => exact ⟨ivs_Up_7_3_30, hpr_Up_7_3_30⟩
  | 31 => exact ⟨ivs_Up_7_3_31, hpr_Up_7_3_31⟩
  | 32 => exact ⟨ivs_Up_7_3_32, hpr_Up_7_3_32⟩
  | 33 => exact ⟨ivs_Up_7_3_33, hpr_Up_7_3_33⟩
  | 34 => exact ⟨ivs_Up_7_3_34, hpr_Up_7_3_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
