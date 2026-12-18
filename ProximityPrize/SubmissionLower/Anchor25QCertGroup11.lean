import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Lo_8_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (yB173, yT173)
  | 5 => (yB245, yT245)
  | 7 => (yB199, yT199)
  | 9 => (yB272, yT272)
  | 11 => (yB272, yT272)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo_8_2_6_2 : statsWU 211 67 32 = (212058, 25806132, 9192810, 3724470882) := by decide +kernel
private theorem hst_Lo_8_2_6_5 : statsWU 204 55 27 = (144130, 16628136, 5150922, 2306501834) := by decide +kernel
private theorem hst_Lo_8_2_6_7 : statsWU 204 63 29 = (182175, 21358225, 7414405, 2977083725) := by decide +kernel
private theorem hst_Lo_8_2_6_9 : statsWU 189 50 23 = (110880, 11826136, 3591572, 1519151704) := by decide +kernel
private def ivs_Lo_8_2_6 : List AQInterval := [⟨9,159,3,773668,1153337,12091689881,11967372507,0⟩,⟨5,174,3,1153338,1439976,16411611095,16255586919,0⟩,⟨5,178,3,1439977,1656013,0,0,0⟩,⟨5,182,3,1656014,1802648,0,0,0⟩,⟨5,185,3,1802649,1875547,0,0,0⟩,⟨7,186,3,1875548,2051387,20171530464,19983122601,0⟩,⟨7,189,3,2051388,2238018,3415530464,3228785634,0⟩,⟨2,197,3,2238019,2428264,10487460915,10272403236,0⟩,⟨2,200,3,2428265,2588919,0,0,0⟩,⟨2,160,0,2588920,3970000,0,0,0⟩]
private def mask_Lo_8_2_6 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_8_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (212058, 25806132, 9192810, 3724470882)
  | 5 => (144130, 16628136, 5150922, 2306501834)
  | 7 => (182175, 21358225, 7414405, 2977083725)
  | 9 => (110880, 11826136, 3591572, 1519151704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_6 : checkProfileFor 2550 false 6 8 2 ivs_Lo_8_2_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_6) (mask := mask_Lo_8_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_199.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Lo_8_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_6_7.symm | inr hi => subst hi; exact hst_Lo_8_2_6_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_7_2 : statsWU 210 67 32 = (210870, 25555464, 9139988, 3671579934) := by decide +kernel
private theorem hst_Lo_8_2_7_5 : statsWU 203 55 27 = (143318, 16462488, 5121284, 2272709642) := by decide +kernel
private theorem hst_Lo_8_2_7_7 : statsWU 203 63 29 = (181125, 21144025, 7370600, 2933386925) := by decide +kernel
private def ivs_Lo_8_2_7 : List AQInterval := [⟨5,172,3,904739,1307263,29935607990,29777008872,0⟩,⟨5,176,3,1307264,1562084,2883614209,2730168945,0⟩,⟨5,180,3,1562085,1732770,0,0,0⟩,⟨5,183,3,1732771,1829597,0,0,0⟩,⟨7,185,3,1829598,1994838,18571534264,18384793801,0⟩,⟨7,188,3,1994839,2187924,1815534264,1630456834,0⟩,⟨2,196,3,2187925,2374879,8435465154,8222294019,0⟩,⟨2,199,3,2374880,2537353,0,0,0⟩,⟨2,202,3,2537354,2672724,0,0,0⟩,⟨2,189,2,2672725,3209607,160555639199,160396466019,0⟩,⟨2,162,0,3209608,3970000,0,0,0⟩]
private def mask_Lo_8_2_7 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_8_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (210870, 25555464, 9139988, 3671579934)
  | 5 => (143318, 16462488, 5121284, 2272709642)
  | 7 => (181125, 21144025, 7370600, 2933386925)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_7 : checkProfileFor 2550 false 7 8 2 ivs_Lo_8_2_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_7) (mask := mask_Lo_8_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_199.symm)
    (by intro i hi; unfold mask_Lo_8_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_7_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_7_5.symm | inr hi => subst hi; exact hst_Lo_8_2_7_7.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_8_2 : statsWU 209 67 32 = (209682, 25305984, 9087166, 3619189134) := by decide +kernel
private theorem hst_Lo_8_2_8_5 : statsWU 202 55 27 = (142506, 16297652, 5091646, 2239247934) := by decide +kernel
private theorem hst_Lo_8_2_8_7 : statsWU 202 63 29 = (180075, 20930875, 7326795, 2890117475) := by decide +kernel
private def ivs_Lo_8_2_8 : List AQInterval := [⟨5,174,3,1035810,1386681,30995601811,30834444425,0⟩,⟨5,177,3,1386682,1603453,3415611095,3260876772,0⟩,⟨5,181,3,1603454,1766260,0,0,0⟩,⟨5,184,3,1766261,1850902,0,0,0⟩,⟨7,185,3,1850903,1990577,18503534264,18316800550,0⟩,⟨7,188,3,1990578,2184414,1771534264,1586461201,0⟩,⟨2,196,3,2184415,2370582,8367465154,8154300768,0⟩,⟨2,199,3,2370583,2533349,0,0,0⟩,⟨2,202,3,2533350,2668413,0,0,0⟩,⟨2,205,3,2668414,2776095,0,0,0⟩,⟨5,185,2,2776096,3188039,53519741766,53411911008,0⟩,⟨2,161,0,3188040,3970000,0,0,0⟩]
private def mask_Lo_8_2_8 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_8_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (209682, 25305984, 9087166, 3619189134)
  | 5 => (142506, 16297652, 5091646, 2239247934)
  | 7 => (180075, 20930875, 7326795, 2890117475)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_8 : checkProfileFor 2550 false 8 8 2 ivs_Lo_8_2_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_8) (mask := mask_Lo_8_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_199.symm)
    (by intro i hi; unfold mask_Lo_8_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_8_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_8_5.symm | inr hi => subst hi; exact hst_Lo_8_2_8_7.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_9_2 : statsWU 208 67 32 = (208494, 25057692, 9034344, 3567296106) := by decide +kernel
private theorem hst_Lo_8_2_9_5 : statsWU 201 55 27 = (141694, 16133628, 5062008, 2206115086) := by decide +kernel
private theorem hst_Lo_8_2_9_7 : statsWU 201 63 29 = (179025, 20718775, 7282990, 2847273275) := by decide +kernel
private theorem hst_Lo_8_2_9_9 : statsWU 186 50 23 = (108864, 11447128, 3524888, 1447896856) := by decide +kernel
private def ivs_Lo_8_2_9 : List AQInterval := [⟨5,176,3,1166881,1517042,17443604895,17285016893,0⟩,⟨5,180,3,1517043,1728843,0,0,0⟩,⟨5,183,3,1728844,1824861,0,0,0⟩,⟨7,185,3,1824862,1986345,18407534264,18220810078,0⟩,⟨7,188,3,1986346,2180255,1703534264,1518467950,0⟩,⟨2,196,3,2180256,2366325,8271465154,8058310296,0⟩,⟨2,199,3,2366326,2529322,0,0,0⟩,⟨2,202,3,2529323,2663991,0,0,0⟩,⟨2,205,3,2663992,2770845,0,0,0⟩,⟨9,174,2,2770846,3058644,21027797609,20945361353,0⟩,⟨2,159,0,3058645,3970000,0,0,0⟩]
private def mask_Lo_8_2_9 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_8_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (208494, 25057692, 9034344, 3567296106)
  | 5 => (141694, 16133628, 5062008, 2206115086)
  | 7 => (179025, 20718775, 7282990, 2847273275)
  | 9 => (108864, 11447128, 3524888, 1447896856)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_9 : checkProfileFor 2550 false 9 8 2 ivs_Lo_8_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_9) (mask := mask_Lo_8_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_199.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Lo_8_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_9_7.symm | inr hi => subst hi; exact hst_Lo_8_2_9_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_10_2 : statsWU 207 67 32 = (207306, 24810588, 8981522, 3515898474) := by decide +kernel
private theorem hst_Lo_8_2_10_5 : statsWU 200 55 27 = (140882, 15970416, 5032370, 2173309474) := by decide +kernel
private theorem hst_Lo_8_2_10_7 : statsWU 200 63 29 = (177975, 20507725, 7239185, 2804852225) := by decide +kernel
private theorem hst_Lo_8_2_10_11 : statsWU 170 50 23 = (98112, 9527896, 3169240, 1105085464) := by decide +kernel
private def ivs_Lo_8_2_10 : List AQInterval := [⟨5,179,3,1297952,1677973,4451604895,4294306349,0⟩,⟨5,182,3,1677974,1793532,0,0,0⟩,⟨5,185,3,1793533,1861630,0,0,0⟩,⟨7,186,3,1861631,2034954,19703530464,19515169050,0⟩,⟨7,189,3,2034955,2223506,3075530464,2888819379,0⟩,⟨2,197,3,2223507,2412306,10019460915,9804449685,0⟩,⟨2,200,3,2412307,2572452,0,0,0⟩,⟨2,203,3,2572453,2699269,0,0,0⟩,⟨2,205,3,2699270,2765456,0,0,0⟩,⟨11,163,2,2765457,3017136,10599817178,10526184794,0⟩,⟨5,187,2,3017137,3299188,43775741766,43668878100,0⟩,⟨2,160,0,3299189,3970000,0,0,0⟩]
private def mask_Lo_8_2_10 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 11))))
private def pSt_Lo_8_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (207306, 24810588, 8981522, 3515898474)
  | 5 => (140882, 15970416, 5032370, 2173309474)
  | 7 => (177975, 20507725, 7239185, 2804852225)
  | 11 => (98112, 9527896, 3169240, 1105085464)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_10 : checkProfileFor 2550 false 10 8 2 ivs_Lo_8_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_10) (mask := mask_Lo_8_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_199.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Lo_8_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_10_7.symm | inr hi => subst hi; exact hst_Lo_8_2_10_11.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_11_2 : statsWU 206 67 32 = (206118, 24564672, 8928700, 3464993862) := by decide +kernel
private theorem hst_Lo_8_2_11_5 : statsWU 199 55 27 = (140070, 15808016, 5002732, 2140829474) := by decide +kernel
private theorem hst_Lo_8_2_11_7 : statsWU 199 63 29 = (176925, 20297725, 7195380, 2762852225) := by decide +kernel
private theorem hst_Lo_8_2_11_9 : statsWU 184 50 23 = (107520, 11197816, 3480432, 1401649144) := by decide +kernel
private def ivs_Lo_8_2_11 : List AQInterval := [⟨5,181,3,1429023,1740749,5411598739,5251760981,0⟩,⟨5,184,3,1740750,1842215,0,0,0⟩,⟨7,185,3,1842216,1976272,18103534264,17916840250,0⟩,⟨7,187,3,1976273,2118189,71538080,0,0⟩,⟨7,190,3,2118190,2261732,4355526681,4167186705,0⟩,⟨2,197,3,2261733,2408220,9803460915,9588471123,0⟩,⟨2,200,3,2408221,2568135,0,0,0⟩,⟨2,203,3,2568136,2694227,0,0,0⟩,⟨2,205,3,2694228,2759885,0,0,0⟩,⟨9,173,2,2759886,2984589,19971799361,19890163457,0⟩,⟨9,176,2,2984590,3231643,12963797609,12882161705,0⟩,⟨2,195,2,3231644,3734372,97663644851,97512957546,0⟩,⟨2,161,0,3734373,3970000,0,0,0⟩]
private def mask_Lo_8_2_11 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_8_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (206118, 24564672, 8928700, 3464993862)
  | 5 => (140070, 15808016, 5002732, 2140829474)
  | 7 => (176925, 20297725, 7195380, 2762852225)
  | 9 => (107520, 11197816, 3480432, 1401649144)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_11 : checkProfileFor 2550 false 11 8 2 ivs_Lo_8_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_11) (mask := mask_Lo_8_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_199.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Lo_8_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_11_7.symm | inr hi => subst hi; exact hst_Lo_8_2_11_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_12_2 : statsWU 205 67 32 = (204930, 24319944, 8875878, 3414579894) := by decide +kernel
private theorem hst_Lo_8_2_12_5 : statsWU 198 55 27 = (139258, 15646428, 4973094, 2108673462) := by decide +kernel
private theorem hst_Lo_8_2_12_7 : statsWU 198 63 29 = (175875, 20088775, 7151575, 2721271175) := by decide +kernel
private theorem hst_Lo_8_2_12_9 : statsWU 183 50 23 = (106848, 11074168, 3458204, 1378897912) := by decide +kernel
private def ivs_Lo_8_2_12 : List AQInterval := [⟨5,183,3,1560094,1816316,0,0,0⟩,⟨7,185,3,1816317,1970624,17887534264,17700861688,0⟩,⟨7,187,3,1970625,2074341,20563526681,20373578061,0⟩,⟨7,189,3,2074342,2215378,2687530464,2500857888,0⟩,⟨2,197,3,2215379,2404108,9535460915,9320497722,0⟩,⟨2,200,3,2404109,2563673,0,0,0⟩,⟨2,203,3,2563674,2687946,0,0,0⟩,⟨2,205,3,2687947,2754079,0,0,0⟩,⟨9,173,2,2754080,2980459,19971799361,19890163457,0⟩,⟨9,176,2,2980460,3227550,12963797609,12882161705,0⟩,⟨5,189,2,3227551,3518664,21451745929,21348750631,0⟩,⟨2,198,2,3518665,3970000,86323642019,86172955905,0⟩]
private def mask_Lo_8_2_12 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_8_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (204930, 24319944, 8875878, 3414579894)
  | 5 => (139258, 15646428, 4973094, 2108673462)
  | 7 => (175875, 20088775, 7151575, 2721271175)
  | 9 => (106848, 11074168, 3458204, 1378897912)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_12 : checkProfileFor 2550 false 12 8 2 ivs_Lo_8_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_12) (mask := mask_Lo_8_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_199.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Lo_8_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_12_7.symm | inr hi => subst hi; exact hst_Lo_8_2_12_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_13_2 : statsWU 204 67 32 = (203742, 24076404, 8823056, 3364654194) := by decide +kernel
private theorem hst_Lo_8_2_13_5 : statsWU 197 55 27 = (138446, 15485652, 4943456, 2076839814) := by decide +kernel
private theorem hst_Lo_8_2_13_7 : statsWU 197 63 29 = (174825, 19880875, 7107770, 2680106975) := by decide +kernel
private theorem hst_Lo_8_2_13_9 : statsWU 182 50 23 = (106176, 10951192, 3435976, 1356393304) := by decide +kernel
private def ivs_Lo_8_2_13 : List AQInterval := [⟨5,185,3,1691165,1849187,0,0,0⟩,⟨7,186,3,1849188,2020983,18895530464,18707249244,0⟩,⟨7,188,3,2020984,2163356,1087534264,902529088,0⟩,⟨7,191,3,2163357,2301790,0,0,0⟩,⟨2,198,3,2301791,2445602,10955456695,10738677227,0⟩,⟨2,201,3,2445603,2603008,0,0,0⟩,⟨2,204,3,2603009,2715173,0,0,0⟩,⟨9,173,2,2715174,2976400,19971799361,19890163457,0⟩,⟨9,176,2,2976401,3223526,12963797609,12882161705,0⟩,⟨5,189,2,3223527,3452634,34031741766,33925845192,0⟩,⟨5,192,2,3452635,3771137,13115743845,13012748547,0⟩,⟨2,159,0,3771138,3970000,0,0,0⟩]
private def mask_Lo_8_2_13 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_8_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (203742, 24076404, 8823056, 3364654194)
  | 5 => (138446, 15485652, 4943456, 2076839814)
  | 7 => (174825, 19880875, 7107770, 2680106975)
  | 9 => (106176, 10951192, 3435976, 1356393304)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_13 : checkProfileFor 2550 false 13 8 2 ivs_Lo_8_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_13) (mask := mask_Lo_8_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_199.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Lo_8_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_13_7.symm | inr hi => subst hi; exact hst_Lo_8_2_13_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_14_2 : statsWU 203 67 32 = (202554, 23834052, 8770234, 3315214386) := by decide +kernel
private theorem hst_Lo_8_2_14_5 : statsWU 196 55 27 = (137634, 15325688, 4913818, 2045326906) := by decide +kernel
private theorem hst_Lo_8_2_14_7 : statsWU 196 63 29 = (173775, 19674025, 7063965, 2639357525) := by decide +kernel
private theorem hst_Lo_8_2_14_9 : statsWU 181 50 23 = (105504, 10828888, 3413748, 1334133976) := by decide +kernel
private def ivs_Lo_8_2_14 : List AQInterval := [⟨7,188,3,1822236,2105313,20943522916,20752041876,0⟩,⟨7,190,3,2105314,2249744,3379526681,3191283573,0⟩,⟨2,197,3,2249745,2395635,8827460915,8612567991,0⟩,⟨2,200,3,2395636,2553218,0,0,0⟩,⟨2,203,3,2553219,2673490,0,0,0⟩,⟨9,173,2,2673491,2897053,30167795862,30083758902,0⟩,⟨9,175,2,2897054,3159110,11907799361,11826963809,0⟩,⟨5,189,2,3159111,3448085,34031741766,33925845192,0⟩,⟨5,192,2,3448086,3767508,13115743845,13012748547,0⟩,⟨2,201,2,3767509,3970000,54895644851,54749202270,0⟩]
private def mask_Lo_8_2_14 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_8_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (202554, 23834052, 8770234, 3315214386)
  | 5 => (137634, 15325688, 4913818, 2045326906)
  | 7 => (173775, 19674025, 7063965, 2639357525)
  | 9 => (105504, 10828888, 3413748, 1334133976)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_14 : checkProfileFor 2550 false 14 8 2 ivs_Lo_8_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_14) (mask := mask_Lo_8_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_199.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Lo_8_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_14_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_14_7.symm | inr hi => subst hi; exact hst_Lo_8_2_14_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_15_2 : statsWU 202 67 32 = (201366, 23592888, 8717412, 3266258094) := by decide +kernel
private theorem hst_Lo_8_2_15_5 : statsWU 195 55 27 = (136822, 15166536, 4884180, 2014133114) := by decide +kernel
private theorem hst_Lo_8_2_15_7 : statsWU 195 63 29 = (172725, 19468225, 7020160, 2599020725) := by decide +kernel
private theorem hst_Lo_8_2_15_9 : statsWU 180 50 23 = (104832, 10707256, 3391520, 1312118584) := by decide +kernel
private def ivs_Lo_8_2_15 : List AQInterval := [⟨7,191,3,1953307,2163372,23715511739,23519318309,0⟩,⟨7,191,3,2163373,2291189,0,0,0⟩,⟨2,198,3,2291190,2437172,9979456695,9762774095,0⟩,⟨2,201,3,2437173,2589734,0,0,0⟩,⟨2,203,3,2589735,2665469,0,0,0⟩,⟨9,173,2,2665470,2892619,30167795862,30083758902,0⟩,⟨9,175,2,2892620,3155123,11907799361,11826963809,0⟩,⟨5,189,2,3155124,3443409,34031741766,33925845192,0⟩,⟨5,192,2,3443410,3763933,13115743845,13012748547,0⟩,⟨2,201,2,3763934,3970000,54883644851,54737203461,0⟩]
private def mask_Lo_8_2_15 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_8_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (201366, 23592888, 8717412, 3266258094)
  | 5 => (136822, 15166536, 4884180, 2014133114)
  | 7 => (172725, 19468225, 7020160, 2599020725)
  | 9 => (104832, 10707256, 3391520, 1312118584)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_15 : checkProfileFor 2550 false 15 8 2 ivs_Lo_8_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_15) (mask := mask_Lo_8_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_199.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Lo_8_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_15_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_15_7.symm | inr hi => subst hi; exact hst_Lo_8_2_15_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_16_2 : statsWU 201 67 32 = (200178, 23352912, 8664590, 3217782942) := by decide +kernel
private theorem hst_Lo_8_2_16_5 : statsWU 194 55 27 = (136010, 15008196, 4854542, 1983256814) := by decide +kernel
private theorem hst_Lo_8_2_16_7 : statsWU 194 63 29 = (171675, 19263475, 6976355, 2559094475) := by decide +kernel
private theorem hst_Lo_8_2_16_9 : statsWU 179 50 23 = (104160, 10586296, 3369292, 1290345784) := by decide +kernel
private def ivs_Lo_8_2_16 : List AQInterval := [⟨7,193,3,2084378,2327649,5799515444,5606571062,0⟩,⟨2,198,3,2327650,2432080,9379456695,9162833645,0⟩,⟨2,200,3,2432081,2540052,0,0,0⟩,⟨2,202,3,2540053,2621313,0,0,0⟩,⟨2,204,3,2621314,2684120,0,0,0⟩,⟨9,173,2,2684121,2888293,30163795862,30079759299,0⟩,⟨9,175,2,2888294,3151207,11907799361,11826963809,0⟩,⟨5,189,2,3151208,3438807,34031741766,33925845192,0⟩,⟨5,192,2,3438808,3760134,13115743845,13012748547,0⟩,⟨7,196,2,3760135,3970000,46863685711,46734261726,0⟩]
private def mask_Lo_8_2_16 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_8_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (200178, 23352912, 8664590, 3217782942)
  | 5 => (136010, 15008196, 4854542, 1983256814)
  | 7 => (171675, 19263475, 6976355, 2559094475)
  | 9 => (104160, 10586296, 3369292, 1290345784)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_16 : checkProfileFor 2550 false 16 8 2 ivs_Lo_8_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_16) (mask := mask_Lo_8_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_199.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Lo_8_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_16_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_16_7.symm | inr hi => subst hi; exact hst_Lo_8_2_16_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_17_2 : statsWU 200 67 32 = (198990, 23114124, 8611768, 3169786554) := by decide +kernel
private theorem hst_Lo_8_2_17_5 : statsWU 193 55 27 = (135198, 14850668, 4824904, 1952696382) := by decide +kernel
private theorem hst_Lo_8_2_17_7 : statsWU 193 63 29 = (170625, 19059775, 6932550, 2519576675) := by decide +kernel
private theorem hst_Lo_8_2_17_9 : statsWU 178 50 23 = (103488, 10466008, 3347064, 1268814232) := by decide +kernel
private def ivs_Lo_8_2_17 : List AQInterval := [⟨2,200,3,2215449,2501770,11559448316,11339282438,0⟩,⟨2,202,3,2501771,2612428,0,0,0⟩,⟨9,172,2,2612429,2820987,29087797609,29004561398,0⟩,⟨9,174,2,2820988,3024287,21027797609,20945361353,0⟩,⟨9,176,2,3024288,3208129,12963797609,12882161705,0⟩,⟨5,189,2,3208130,3434279,34031741766,33925845192,0⟩,⟨5,192,2,3434280,3756109,13115743845,13012748547,0⟩,⟨7,196,2,3756110,3970000,46803685711,46674267681,0⟩]
private def mask_Lo_8_2_17 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_8_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198990, 23114124, 8611768, 3169786554)
  | 5 => (135198, 14850668, 4824904, 1952696382)
  | 7 => (170625, 19059775, 6932550, 2519576675)
  | 9 => (103488, 10466008, 3347064, 1268814232)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_17 : checkProfileFor 2550 false 17 8 2 ivs_Lo_8_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_17) (mask := mask_Lo_8_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_199.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Lo_8_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_17_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_17_7.symm | inr hi => subst hi; exact hst_Lo_8_2_17_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_18_2 : statsWU 199 67 32 = (197802, 22876524, 8558946, 3122266554) := by decide +kernel
private theorem hst_Lo_8_2_18_5 : statsWU 192 55 27 = (134386, 14693952, 4795266, 1922450194) := by decide +kernel
private theorem hst_Lo_8_2_18_11 : statsWU 162 50 23 = (92736, 8632792, 2991416, 956022424) := by decide +kernel
private def ivs_Lo_8_2_18 : List AQInterval := [⟨2,203,3,2346520,2630380,0,0,0⟩,⟨11,161,2,2630381,2779731,18439817178,18365406674,0⟩,⟨11,163,2,2779732,2984019,10459817178,10386198689,0⟩,⟨11,165,2,2984020,3164754,2455817178,2382993086,0⟩,⟨5,189,2,3164755,3429826,34031741766,33925845192,0⟩,⟨5,192,2,3429827,3752147,13115743845,13012748547,0⟩,⟨2,200,2,3752148,3970000,71747642019,71598402573,0⟩]
private def mask_Lo_8_2_18 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 11)))
private def pSt_Lo_8_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (197802, 22876524, 8558946, 3122266554)
  | 5 => (134386, 14693952, 4795266, 1922450194)
  | 11 => (92736, 8632792, 2991416, 956022424)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_18 : checkProfileFor 2550 false 18 8 2 ivs_Lo_8_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_18) (mask := mask_Lo_8_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Lo_8_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_18_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_18_5.symm | inr hi => subst hi; exact hst_Lo_8_2_18_11.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_19_2 : statsWU 198 67 32 = (196614, 22640112, 8506124, 3075220566) := by decide +kernel
private theorem hst_Lo_8_2_19_5 : statsWU 191 55 27 = (133574, 14538048, 4765628, 1892516626) := by decide +kernel
private theorem hst_Lo_8_2_19_9 : statsWU 176 50 23 = (102144, 10227448, 3302608, 1226469496) := by decide +kernel
private def ivs_Lo_8_2_19 : List AQInterval := [⟨2,205,3,2477591,2631761,0,0,0⟩,⟨9,172,2,2631762,2810051,29051797609,28968564971,0⟩,⟨9,174,2,2810052,3015635,21011797609,20929362941,0⟩,⟨9,176,2,3015636,3200864,12959797609,12878162102,0⟩,⟨5,189,2,3200865,3425465,34027741766,33921845589,0⟩,⟨5,192,2,3425466,3748248,13115743845,13012748547,0⟩,⟨2,200,2,3748249,3970000,71603642019,71454416865,0⟩]
private def mask_Lo_8_2_19 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_8_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (196614, 22640112, 8506124, 3075220566)
  | 5 => (133574, 14538048, 4765628, 1892516626)
  | 9 => (102144, 10227448, 3302608, 1226469496)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_19 : checkProfileFor 2550 false 19 8 2 ivs_Lo_8_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_19) (mask := mask_Lo_8_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Lo_8_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_19_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_19_5.symm | inr hi => subst hi; exact hst_Lo_8_2_19_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_20_2 : statsWU 197 67 32 = (195426, 22404888, 8453302, 3028646214) := by decide +kernel
private theorem hst_Lo_8_2_20_5 : statsWU 190 55 27 = (132762, 14382956, 4735990, 1862894054) := by decide +kernel
private theorem hst_Lo_8_2_20_9 : statsWU 175 50 23 = (101472, 10109176, 3280380, 1205653624) := by decide +kernel
private def ivs_Lo_8_2_20 : List AQInterval := [⟨2,208,3,2608662,2662716,0,0,0⟩,⟨9,172,2,2662717,2804819,29011797609,28928568941,0⟩,⟨9,174,2,2804820,3011506,20987797609,20905365323,0⟩,⟨9,176,2,3011507,3197372,12947797609,12866163293,0⟩,⟨5,189,2,3197373,3421212,34015741766,33909846780,0⟩,⟨5,192,2,3421213,3744412,13115743845,13012748547,0⟩,⟨2,200,2,3744413,3970000,71423642019,71274434730,0⟩]
private def mask_Lo_8_2_20 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_8_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (195426, 22404888, 8453302, 3028646214)
  | 5 => (132762, 14382956, 4735990, 1862894054)
  | 9 => (101472, 10109176, 3280380, 1205653624)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_20 : checkProfileFor 2550 false 20 8 2 ivs_Lo_8_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_20) (mask := mask_Lo_8_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Lo_8_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_20_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_20_5.symm | inr hi => subst hi; exact hst_Lo_8_2_20_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_21_2 : statsWU 196 67 32 = (194238, 22170852, 8400480, 2982541122) := by decide +kernel
private theorem hst_Lo_8_2_21_5 : statsWU 189 55 27 = (131950, 14228676, 4706352, 1833580854) := by decide +kernel
private theorem hst_Lo_8_2_21_9 : statsWU 174 50 23 = (100800, 9991576, 3258152, 1185073624) := by decide +kernel
private def ivs_Lo_8_2_21 : List AQInterval := [⟨9,173,2,2739733,2940505,19931799361,19850167427,0⟩,⟨9,176,2,2940506,3193991,12923797609,12842165675,0⟩,⟨5,189,2,3193992,3417080,33991741766,33885849162,0⟩,⟨5,192,2,3417081,3740639,13115743845,13012748547,0⟩,⟨2,200,2,3740640,3970000,71203642019,71054456565,0⟩]
private def mask_Lo_8_2_21 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_8_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (194238, 22170852, 8400480, 2982541122)
  | 5 => (131950, 14228676, 4706352, 1833580854)
  | 9 => (100800, 9991576, 3258152, 1185073624)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_21 : checkProfileFor 2550 false 21 8 2 ivs_Lo_8_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_21) (mask := mask_Lo_8_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Lo_8_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_21_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_21_5.symm | inr hi => subst hi; exact hst_Lo_8_2_21_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_22_2 : statsWU 195 67 32 = (193050, 21938004, 8347658, 2936902914) := by decide +kernel
private theorem hst_Lo_8_2_22_5 : statsWU 188 55 27 = (131138, 14075208, 4676714, 1804575402) := by decide +kernel
private theorem hst_Lo_8_2_22_9 : statsWU 173 50 23 = (100128, 9874648, 3235924, 1164728152) := by decide +kernel
private def ivs_Lo_8_2_22 : List AQInterval := [⟨9,175,2,2870804,3128195,11867799361,11786967779,0⟩,⟨9,178,2,3128196,3362641,4859797609,4778966027,0⟩,⟨5,191,2,3362642,3612753,24247741766,24142816254,0⟩,⟨5,194,2,3612754,3912447,3371743845,3269715639,0⟩,⟨2,202,2,3912448,3970000,56947642019,56799871473,0⟩]
private def mask_Lo_8_2_22 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_8_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (193050, 21938004, 8347658, 2936902914)
  | 5 => (131138, 14075208, 4676714, 1804575402)
  | 9 => (100128, 9874648, 3235924, 1164728152)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_22 : checkProfileFor 2550 false 22 8 2 ivs_Lo_8_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_22) (mask := mask_Lo_8_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Lo_8_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_22_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_2_22_5.symm | inr hi => subst hi; exact hst_Lo_8_2_22_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_23_2 : statsWU 194 67 32 = (191862, 21706344, 8294836, 2891729214) := by decide +kernel
private theorem hst_Lo_8_2_23_5 : statsWU 187 55 27 = (130326, 13922552, 4647076, 1775876074) := by decide +kernel
private def ivs_Lo_8_2_23 : List AQInterval := [⟨5,187,2,3001875,3185029,43551741766,43444900332,0⟩,⟨5,189,2,3185030,3409173,33891741766,33785859087,0⟩,⟨5,192,2,3409174,3733327,13099743845,12996750135,0⟩,⟨2,200,2,3733328,3970000,70627642019,70478513733,0⟩]
private def mask_Lo_8_2_23 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (191862, 21706344, 8294836, 2891729214)
  | 5 => (130326, 13922552, 4647076, 1775876074)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_23 : checkProfileFor 2550 false 23 8 2 ivs_Lo_8_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_23) (mask := mask_Lo_8_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_245.symm)
    (by intro i hi; unfold mask_Lo_8_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_23_2.symm | inr hi => subst hi; exact hst_Lo_8_2_23_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_24_2 : statsWU 193 67 32 = (190674, 21475872, 8242014, 2847017646) := by decide +kernel
private theorem hst_Lo_8_2_24_5 : statsWU 186 55 27 = (129514, 13770708, 4617438, 1747481246) := by decide +kernel
private def ivs_Lo_8_2_24 : List AQInterval := [⟨5,189,2,3132946,3405390,33807741766,33701867424,0⟩,⟨5,192,2,3405391,3729807,13075743845,12972752517,0⟩,⟨2,200,2,3729808,3970000,70263642019,70114549860,0⟩]
private def mask_Lo_8_2_24 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (190674, 21475872, 8242014, 2847017646)
  | 5 => (129514, 13770708, 4617438, 1747481246)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_24 : checkProfileFor 2550 false 24 8 2 ivs_Lo_8_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_24) (mask := mask_Lo_8_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_245.symm)
    (by intro i hi; unfold mask_Lo_8_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_24_2.symm | inr hi => subst hi; exact hst_Lo_8_2_24_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_25_2 : statsWU 192 67 32 = (189486, 21246588, 8189192, 2802765834) := by decide +kernel
private theorem hst_Lo_8_2_25_5 : statsWU 185 55 27 = (128702, 13619676, 4587800, 1719389294) := by decide +kernel
private def ivs_Lo_8_2_25 : List AQInterval := [⟨5,190,2,3264017,3536574,22719743845,22615795350,0⟩,⟨5,193,2,3536575,3785008,14403741766,14299793271,0⟩,⟨2,201,2,3785009,3970000,53443644851,53297346381,0⟩]
private def mask_Lo_8_2_25 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (189486, 21246588, 8189192, 2802765834)
  | 5 => (128702, 13619676, 4587800, 1719389294)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_25 : checkProfileFor 2550 false 25 8 2 ivs_Lo_8_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_25) (mask := mask_Lo_8_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_245.symm)
    (by intro i hi; unfold mask_Lo_8_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_25_2.symm | inr hi => subst hi; exact hst_Lo_8_2_25_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_26_2 : statsWU 191 67 32 = (188298, 21018492, 8136370, 2758971402) := by decide +kernel
private theorem hst_Lo_8_2_26_5 : statsWU 184 55 27 = (127890, 13469456, 4558162, 1691598594) := by decide +kernel
private def ivs_Lo_8_2_26 : List AQInterval := [⟨5,191,2,3395088,3597625,23951741766,23846845632,0⟩,⟨5,194,2,3597626,3898179,3291743845,3189723579,0⟩,⟨2,202,2,3898180,3970000,55587642019,55440006453,0⟩]
private def mask_Lo_8_2_26 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (188298, 21018492, 8136370, 2758971402)
  | 5 => (127890, 13469456, 4558162, 1691598594)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_26 : checkProfileFor 2550 false 26 8 2 ivs_Lo_8_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_26) (mask := mask_Lo_8_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_245.symm)
    (by intro i hi; unfold mask_Lo_8_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_26_2.symm | inr hi => subst hi; exact hst_Lo_8_2_26_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_27_2 : statsWU 190 67 32 = (187110, 20791584, 8083548, 2715631974) := by decide +kernel
private theorem hst_Lo_8_2_27_5 : statsWU 183 55 27 = (127078, 13320048, 4528524, 1664107522) := by decide +kernel
private def ivs_Lo_8_2_27 : List AQInterval := [⟨5,193,2,3526159,3778775,14207741766,14103812724,0⟩,⟨2,201,2,3778776,3970000,52659644851,52513424193,0⟩]
private def mask_Lo_8_2_27 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (187110, 20791584, 8083548, 2715631974)
  | 5 => (127078, 13320048, 4528524, 1664107522)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_27 : checkProfileFor 2550 false 27 8 2 ivs_Lo_8_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_27) (mask := mask_Lo_8_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_245.symm)
    (by intro i hi; unfold mask_Lo_8_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_27_2.symm | inr hi => subst hi; exact hst_Lo_8_2_27_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_28_2 : statsWU 189 67 32 = (185922, 20565864, 8030726, 2672745174) := by decide +kernel
private theorem hst_Lo_8_2_28_5 : statsWU 182 55 27 = (126266, 13171452, 4498886, 1636914454) := by decide +kernel
private def ivs_Lo_8_2_28 : List AQInterval := [⟨5,194,2,3657230,3891489,3147743845,3045737871,0⟩,⟨2,202,2,3891490,3970000,54563642019,54416108085,0⟩]
private def mask_Lo_8_2_28 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (185922, 20565864, 8030726, 2672745174)
  | 5 => (126266, 13171452, 4498886, 1636914454)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_28 : checkProfileFor 2550 false 28 8 2 ivs_Lo_8_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_28) (mask := mask_Lo_8_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_245.symm)
    (by intro i hi; unfold mask_Lo_8_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_2_28_2.symm | inr hi => subst hi; exact hst_Lo_8_2_28_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_2_29_2 : statsWU 188 67 32 = (184734, 20341332, 7977904, 2630308626) := by decide +kernel
private def ivs_Lo_8_2_29 : List AQInterval := [⟨2,201,2,3788301,3970000,51635644851,51489525825,0⟩]
private def mask_Lo_8_2_29 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_8_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (184734, 20341332, 7977904, 2630308626)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_2_29 : checkProfileFor 2550 false 29 8 2 ivs_Lo_8_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_2) (ySt := yStLit) (pSt := pSt_Lo_8_2_29) (mask := mask_Lo_8_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Lo_8_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_8_2_29_2.symm)
    (by decide +kernel)

theorem groupLo_8_2_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 29) :
    ∃ ivs : List AQInterval, checkProfileFor 2550 false d 8 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_Lo_8_2_6, hpr_Lo_8_2_6⟩
  | 7 => exact ⟨ivs_Lo_8_2_7, hpr_Lo_8_2_7⟩
  | 8 => exact ⟨ivs_Lo_8_2_8, hpr_Lo_8_2_8⟩
  | 9 => exact ⟨ivs_Lo_8_2_9, hpr_Lo_8_2_9⟩
  | 10 => exact ⟨ivs_Lo_8_2_10, hpr_Lo_8_2_10⟩
  | 11 => exact ⟨ivs_Lo_8_2_11, hpr_Lo_8_2_11⟩
  | 12 => exact ⟨ivs_Lo_8_2_12, hpr_Lo_8_2_12⟩
  | 13 => exact ⟨ivs_Lo_8_2_13, hpr_Lo_8_2_13⟩
  | 14 => exact ⟨ivs_Lo_8_2_14, hpr_Lo_8_2_14⟩
  | 15 => exact ⟨ivs_Lo_8_2_15, hpr_Lo_8_2_15⟩
  | 16 => exact ⟨ivs_Lo_8_2_16, hpr_Lo_8_2_16⟩
  | 17 => exact ⟨ivs_Lo_8_2_17, hpr_Lo_8_2_17⟩
  | 18 => exact ⟨ivs_Lo_8_2_18, hpr_Lo_8_2_18⟩
  | 19 => exact ⟨ivs_Lo_8_2_19, hpr_Lo_8_2_19⟩
  | 20 => exact ⟨ivs_Lo_8_2_20, hpr_Lo_8_2_20⟩
  | 21 => exact ⟨ivs_Lo_8_2_21, hpr_Lo_8_2_21⟩
  | 22 => exact ⟨ivs_Lo_8_2_22, hpr_Lo_8_2_22⟩
  | 23 => exact ⟨ivs_Lo_8_2_23, hpr_Lo_8_2_23⟩
  | 24 => exact ⟨ivs_Lo_8_2_24, hpr_Lo_8_2_24⟩
  | 25 => exact ⟨ivs_Lo_8_2_25, hpr_Lo_8_2_25⟩
  | 26 => exact ⟨ivs_Lo_8_2_26, hpr_Lo_8_2_26⟩
  | 27 => exact ⟨ivs_Lo_8_2_27, hpr_Lo_8_2_27⟩
  | 28 => exact ⟨ivs_Lo_8_2_28, hpr_Lo_8_2_28⟩
  | 29 => exact ⟨ivs_Lo_8_2_29, hpr_Lo_8_2_29⟩
  | _ + 30 => omega

private def pTbl_Hi_11_5 (idx : Nat) : BTree Nat × BTree Nat :=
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

private theorem hst_Hi_11_5_6_0 : statsWU 224 64 28 = (207089, 26408676, 8545082, 4029531324) := by decide +kernel
private theorem hst_Hi_11_5_6_3 : statsWU 210 58 28 = (163618, 19484926, 6161804, 2784289304) := by decide +kernel
private theorem hst_Hi_11_5_6_4 : statsWU 204 52 24 = (129775, 14879900, 4377600, 2060518150) := by decide +kernel
private def ivs_Hi_11_5_6 : List AQInterval := [⟨0,188,3,760015,1021463,0,0,0⟩,⟨4,166,2,1021464,1513258,14089239693,13982168793,0⟩,⟨4,171,2,1513259,1980686,4148741766,4045124766,0⟩,⟨4,176,2,1980687,2317188,0,0,0⟩,⟨3,184,2,2317189,2701052,6023685770,5897342108,0⟩,⟨0,199,2,2701053,3214234,10184617291,10029986188,0⟩,⟨0,169,0,3214235,4770000,0,0,0⟩]
private def mask_Hi_11_5_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_5_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207089, 26408676, 8545082, 4029531324)
  | 3 => (163618, 19484926, 6161804, 2784289304)
  | 4 => (129775, 14879900, 4377600, 2060518150)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_6 : checkProfileFor 0 true 6 11 5 ivs_Hi_11_5_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_6) (mask := mask_Hi_11_5_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Hi_11_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_6_3.symm | inr hi => subst hi; exact hst_Hi_11_5_6_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_7_0 : statsWU 223 64 28 = (206016, 26168324, 8499784, 3975692476) := by decide +kernel
private theorem hst_Hi_11_5_7_3 : statsWU 209 58 28 = (162719, 19296136, 6127207, 2744643404) := by decide +kernel
private theorem hst_Hi_11_5_7_4 : statsWU 203 52 24 = (129050, 14732000, 4352650, 2030346550) := by decide +kernel
private theorem hst_Hi_11_5_7_8 : statsWU 188 47 20 = (97314, 10260992, 2945222, 1309003346) := by decide +kernel
private def ivs_Hi_11_5_7 : List AQInterval := [⟨8,156,2,891086,1444566,2177790658,2094105440,0⟩,⟨4,170,2,1444567,1914034,4004743845,3901990320,0⟩,⟨4,176,2,1914035,2311938,0,0,0⟩,⟨3,184,2,2311939,2694043,6023685770,5897342108,0⟩,⟨0,199,2,2694044,3206279,10184617291,10029986188,0⟩,⟨0,204,2,3206280,3628607,1082614442,929261282,0⟩,⟨0,170,0,3628608,4770000,0,0,0⟩]
private def mask_Hi_11_5_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_11_5_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (206016, 26168324, 8499784, 3975692476)
  | 3 => (162719, 19296136, 6127207, 2744643404)
  | 4 => (129050, 14732000, 4352650, 2030346550)
  | 8 => (97314, 10260992, 2945222, 1309003346)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_7 : checkProfileFor 0 true 7 11 5 ivs_Hi_11_5_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_7) (mask := mask_Hi_11_5_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_265.symm | inr hi => subst hi; exact hyWU_288.symm)
    (by intro i hi; unfold mask_Hi_11_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_7_4.symm | inr hi => subst hi; exact hst_Hi_11_5_7_8.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_8_0 : statsWU 222 64 28 = (204943, 25929045, 8454486, 3922333259) := by decide +kernel
private theorem hst_Hi_11_5_8_3 : statsWU 208 58 28 = (161820, 19108245, 6092610, 2705374185) := by decide +kernel
private theorem hst_Hi_11_5_8_4 : statsWU 202 52 24 = (128325, 14584825, 4327700, 2000470025) := by decide +kernel
private def ivs_Hi_11_5_8 : List AQInterval := [⟨4,168,2,1022157,1618973,14417735566,14308939304,0⟩,⟨4,172,2,1618974,2075399,742243845,640353795,0⟩,⟨3,182,2,2075400,2507487,10069185770,9941771399,0⟩,⟨3,186,2,2507488,2860185,1978185770,1852912817,0⟩,⟨0,201,2,2860186,3319618,11309611603,11152424614,0⟩,⟨0,206,2,3319619,3746579,0,0,0⟩,⟨0,170,0,3746580,4770000,0,0,0⟩]
private def mask_Hi_11_5_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204943, 25929045, 8454486, 3922333259)
  | 3 => (161820, 19108245, 6092610, 2705374185)
  | 4 => (128325, 14584825, 4327700, 2000470025)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_8 : checkProfileFor 0 true 8 11 5 ivs_Hi_11_5_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_8) (mask := mask_Hi_11_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Hi_11_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_8_3.symm | inr hi => subst hi; exact hst_Hi_11_5_8_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_9_0 : statsWU 221 64 28 = (203870, 25690839, 8409188, 3869451527) := by decide +kernel
private theorem hst_Hi_11_5_9_3 : statsWU 207 58 28 = (160921, 18921253, 6058013, 2666479849) := by decide +kernel
private theorem hst_Hi_11_5_9_4 : statsWU 201 52 24 = (127600, 14438375, 4302750, 1970887125) := by decide +kernel
private def ivs_Hi_11_5_9 : List AQInterval := [⟨4,170,2,1153228,1790731,11155235566,11047302779,0⟩,⟨4,174,2,1790732,2184572,1039239693,935622693,0⟩,⟨3,183,2,2184573,2619700,5668188230,5542915277,0⟩,⟨0,198,2,2619701,3062542,15568114442,15410927453,0⟩,⟨0,203,2,3062543,3556098,527617291,375542074,0⟩,⟨0,188,1,3556099,4770000,90130307932,90030202397,0⟩]
private def mask_Hi_11_5_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203870, 25690839, 8409188, 3869451527)
  | 3 => (160921, 18921253, 6058013, 2666479849)
  | 4 => (127600, 14438375, 4302750, 1970887125)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_9 : checkProfileFor 0 true 9 11 5 ivs_Hi_11_5_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_9) (mask := mask_Hi_11_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Hi_11_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_9_3.symm | inr hi => subst hi; exact hst_Hi_11_5_9_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_10_0 : statsWU 220 64 28 = (202797, 25453706, 8363890, 3817045134) := by decide +kernel
private theorem hst_Hi_11_5_10_3 : statsWU 206 58 28 = (160022, 18735160, 6023416, 2627958598) := by decide +kernel
private theorem hst_Hi_11_5_10_4 : statsWU 200 52 24 = (126875, 14292650, 4277800, 1941596400) := by decide +kernel
private def ivs_Hi_11_5_10 : List AQInterval := [⟨4,171,2,1284299,1905025,7724737626,7618530598,0⟩,⟨4,175,2,1905026,2245378,0,0,0⟩,⟨3,184,2,2245379,2673598,6023685770,5897342108,0⟩,⟨0,198,2,2673599,3054224,15568114442,15410927453,0⟩,⟨0,203,2,3054225,3548906,527617291,375542074,0⟩,⟨0,209,2,3548907,3884602,0,0,0⟩,⟨0,169,0,3884603,4770000,0,0,0⟩]
private def mask_Hi_11_5_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202797, 25453706, 8363890, 3817045134)
  | 3 => (160022, 18735160, 6023416, 2627958598)
  | 4 => (126875, 14292650, 4277800, 1941596400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_10 : checkProfileFor 0 true 10 11 5 ivs_Hi_11_5_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_10) (mask := mask_Hi_11_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Hi_11_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_10_3.symm | inr hi => subst hi; exact hst_Hi_11_5_10_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_11_0 : statsWU 219 64 28 = (201724, 25217646, 8318592, 3765111934) := by decide +kernel
private theorem hst_Hi_11_5_11_3 : statsWU 205 58 28 = (159123, 18549966, 5988819, 2589808634) := by decide +kernel
private theorem hst_Hi_11_5_11_4 : statsWU 199 52 24 = (126150, 14147650, 4252850, 1912596400) := by decide +kernel
private def ivs_Hi_11_5_11 : List AQInterval := [⟨4,173,2,1415370,1997135,8053233514,7945307079,0⟩,⟨4,176,2,1997136,2290247,0,0,0⟩,⟨3,184,2,2290248,2666978,6023685770,5897342108,0⟩,⟨0,198,2,2666979,3046012,15568114442,15410927453,0⟩,⟨0,203,2,3046013,3478422,6481111603,6325202557,0⟩,⟨0,208,2,3478423,3829153,0,0,0⟩,⟨0,190,1,3829154,4770000,83692307932,83593906321,0⟩]
private def mask_Hi_11_5_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201724, 25217646, 8318592, 3765111934)
  | 3 => (159123, 18549966, 5988819, 2589808634)
  | 4 => (126150, 14147650, 4252850, 1912596400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_11 : checkProfileFor 0 true 11 11 5 ivs_Hi_11_5_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_11) (mask := mask_Hi_11_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Hi_11_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_11_3.symm | inr hi => subst hi; exact hst_Hi_11_5_11_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_12_0 : statsWU 218 64 28 = (200651, 24982659, 8273294, 3713649781) := by decide +kernel
private theorem hst_Hi_11_5_12_3 : statsWU 204 58 28 = (158224, 18365671, 5954222, 2552028159) := by decide +kernel
private theorem hst_Hi_11_5_12_4 : statsWU 198 52 24 = (125425, 14003375, 4227900, 1883885675) := by decide +kernel
private def ivs_Hi_11_5_12 : List AQInterval := [⟨4,174,2,1546441,2109067,4621235566,4515032111,0⟩,⟨3,182,2,2109068,2478939,10063185770,9935772987,0⟩,⟨3,186,2,2478940,2833120,1978185770,1852912817,0⟩,⟨0,200,2,2833121,3230969,10739614442,10583705396,0⟩,⟨0,205,2,3230970,3659916,0,0,0⟩,⟨0,210,2,3659917,3912653,0,0,0⟩,⟨0,190,1,3912654,4770000,83692307932,83593906321,0⟩]
private def mask_Hi_11_5_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200651, 24982659, 8273294, 3713649781)
  | 3 => (158224, 18365671, 5954222, 2552028159)
  | 4 => (125425, 14003375, 4227900, 1883885675)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_12 : checkProfileFor 0 true 12 11 5 ivs_Hi_11_5_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_12) (mask := mask_Hi_11_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_265.symm)
    (by intro i hi; unfold mask_Hi_11_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_12_3.symm | inr hi => subst hi; exact hst_Hi_11_5_12_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_13_0 : statsWU 217 64 28 = (199578, 24748745, 8227996, 3662656529) := by decide +kernel
private theorem hst_Hi_11_5_13_3 : statsWU 203 58 28 = (157325, 18182275, 5919625, 2514615375) := by decide +kernel
private theorem hst_Hi_11_5_13_4 : statsWU 197 52 24 = (124700, 13859825, 4202950, 1855462775) := by decide +kernel
private theorem hst_Hi_11_5_13_14 : statsWU 167 47 20 = (84966, 8063048, 2563904, 917316554) := by decide +kernel
private def ivs_Hi_11_5_13 : List AQInterval := [⟨4,175,2,1677512,2214690,1195237626,1090758739,0⟩,⟨3,183,2,2214691,2591973,5666688230,5541415674,0⟩,⟨3,188,2,2591974,2961486,0,0,0⟩,⟨0,202,2,2961487,3407923,5911114442,5756483339,0⟩,⟨0,207,2,3407924,3763090,0,0,0⟩,⟨0,211,2,3763091,3943388,0,0,0⟩,⟨0,213,2,3943389,4001072,0,0,0⟩,⟨14,154,1,4001073,4770000,15233909020,15193758028,0⟩]
private def mask_Hi_11_5_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Hi_11_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199578, 24748745, 8227996, 3662656529)
  | 3 => (157325, 18182275, 5919625, 2514615375)
  | 4 => (124700, 13859825, 4202950, 1855462775)
  | 14 => (84966, 8063048, 2563904, 917316554)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_13 : checkProfileFor 0 true 13 11 5 ivs_Hi_11_5_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_13) (mask := mask_Hi_11_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_265.symm | inr hi => subst hi; exact hyWU_288.symm)
    (by intro i hi; unfold mask_Hi_11_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_13_4.symm | inr hi => subst hi; exact hst_Hi_11_5_13_14.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_14_0 : statsWU 216 64 28 = (198505, 24515904, 8182698, 3612130032) := by decide +kernel
private theorem hst_Hi_11_5_14_3 : statsWU 202 58 28 = (156426, 17999778, 5885028, 2477568484) := by decide +kernel
private theorem hst_Hi_11_5_14_4 : statsWU 196 52 24 = (123975, 13717000, 4178000, 1827326250) := by decide +kernel
private theorem hst_Hi_11_5_14_14 : statsWU 166 47 20 = (84378, 7964852, 2545746, 900917822) := by decide +kernel
private def ivs_Hi_11_5_14 : List AQInterval := [⟨4,177,2,1808583,2320989,0,0,0⟩,⟨3,185,2,2320990,2701748,6362683319,6235276888,0⟩,⟨0,199,2,2701749,3150742,10183117291,10028486585,0⟩,⟨0,204,2,3150743,3576843,1082614442,929261282,0⟩,⟨0,209,2,3576844,3853050,0,0,0⟩,⟨0,212,2,3853051,3967287,0,0,0⟩,⟨0,214,2,3967288,3998153,0,0,0⟩,⟨14,154,1,3998154,4707453,15233909020,15193758028,0⟩,⟨0,169,0,4707454,4770000,0,0,0⟩]
private def mask_Hi_11_5_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Hi_11_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198505, 24515904, 8182698, 3612130032)
  | 3 => (156426, 17999778, 5885028, 2477568484)
  | 4 => (123975, 13717000, 4178000, 1827326250)
  | 14 => (84378, 7964852, 2545746, 900917822)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_14 : checkProfileFor 0 true 14 11 5 ivs_Hi_11_5_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_14) (mask := mask_Hi_11_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_265.symm | inr hi => subst hi; exact hyWU_288.symm)
    (by intro i hi; unfold mask_Hi_11_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_14_4.symm | inr hi => subst hi; exact hst_Hi_11_5_14_14.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_15_4 : statsWU 195 52 24 = (123250, 13574900, 4153050, 1799474650) := by decide +kernel
private theorem hst_Hi_11_5_15_6 : statsWU 240 71 33 = (272493, 37388117, 12529051, 6119157395) := by decide +kernel
private theorem hst_Hi_11_5_15_10 : statsWU 231 61 29 = (199485, 26000700, 7907155, 4080335490) := by decide +kernel
private theorem hst_Hi_11_5_15_15 : statsWU 231 64 29 = (216000, 28305270, 8947540, 4448888010) := by decide +kernel
private def ivs_Hi_11_5_15 : List AQInterval := [⟨4,178,2,1939654,2355537,0,0,0⟩,⟨10,206,2,2355538,2844149,16063108274,15903341579,0⟩,⟨10,212,2,2844150,3319220,7928602851,7768836156,0⟩,⟨15,217,2,3319221,3788763,1358579706,1191363306,0⟩,⟨6,229,2,3788764,4360591,7170989630,6966474683,0⟩,⟨6,235,2,4360592,4770000,0,0,0⟩]
private def mask_Hi_11_5_15 (i : Nat) : Bool := (i == 4) || ((i == 6) || ((i == 10) || ((i == 15))))
private def pSt_Hi_11_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (123250, 13574900, 4153050, 1799474650)
  | 6 => (272493, 37388117, 12529051, 6119157395)
  | 10 => (199485, 26000700, 7907155, 4080335490)
  | 15 => (216000, 28305270, 8947540, 4448888010)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_15 : checkProfileFor 0 true 15 11 5 ivs_Hi_11_5_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_15) (mask := mask_Hi_11_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_265.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_193.symm)
    (by intro i hi; unfold mask_Hi_11_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_15_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_15_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_15_10.symm | inr hi => subst hi; exact hst_Hi_11_5_15_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_16_6 : statsWU 239 71 33 = (271167, 37069877, 12466644, 6042779795) := by decide +kernel
private theorem hst_Hi_11_5_16_10 : statsWU 230 61 29 = (198495, 25772010, 7867100, 4027508100) := by decide +kernel
private theorem hst_Hi_11_5_16_16 : statsWU 230 62 29 = (204000, 26534705, 8208410, 4148829005) := by decide +kernel
private def ivs_Hi_11_5_16 : List AQInterval := [⟨10,205,2,2070725,2644952,26143100148,25977439591,0⟩,⟨10,209,2,2644953,3082921,11992105560,11832338865,0⟩,⟨16,214,2,3082922,3542781,757099645,597958225,0⟩,⟨6,226,2,3542782,4038238,19919486195,19710233450,0⟩,⟨6,231,2,4038239,4532867,1203989630,1001053949,0⟩,⟨6,238,2,4532868,4770000,0,0,0⟩]
private def mask_Hi_11_5_16 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Hi_11_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (271167, 37069877, 12466644, 6042779795)
  | 10 => (198495, 25772010, 7867100, 4027508100)
  | 16 => (204000, 26534705, 8208410, 4148829005)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_16 : checkProfileFor 0 true 16 11 5 ivs_Hi_11_5_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_16) (mask := mask_Hi_11_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_206.symm)
    (by intro i hi; unfold mask_Hi_11_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_16_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_16_10.symm | inr hi => subst hi; exact hst_Hi_11_5_16_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_17_6 : statsWU 238 71 33 = (269841, 36752963, 12404237, 5967037349) := by decide +kernel
private theorem hst_Hi_11_5_17_10 : statsWU 229 61 29 = (197505, 25544310, 7827045, 3975137100) := by decide +kernel
private theorem hst_Hi_11_5_17_15 : statsWU 229 64 29 = (213840, 27807390, 8856090, 4334126130) := by decide +kernel
private def ivs_Hi_11_5_17 : List AQInterval := [⟨10,206,2,2201796,2771047,21292102851,21128799283,0⟩,⟨10,211,2,2771048,3251191,7537105560,7378517955,0⟩,⟨15,216,2,3251192,3717394,859082613,693152493,0⟩,⟨6,228,2,3717395,4221397,13952486195,13744812716,0⟩,⟨6,234,2,4221398,4716315,0,0,0⟩,⟨6,240,2,4716316,4770000,0,0,0⟩]
private def mask_Hi_11_5_17 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_11_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (269841, 36752963, 12404237, 5967037349)
  | 10 => (197505, 25544310, 7827045, 3975137100)
  | 15 => (213840, 27807390, 8856090, 4334126130)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_17 : checkProfileFor 0 true 17 11 5 ivs_Hi_11_5_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_17) (mask := mask_Hi_11_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_193.symm)
    (by intro i hi; unfold mask_Hi_11_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_17_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_17_10.symm | inr hi => subst hi; exact hst_Hi_11_5_17_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_18_6 : statsWU 237 71 33 = (268515, 36437375, 12341830, 5891927405) := by decide +kernel
private theorem hst_Hi_11_5_18_10 : statsWU 228 61 29 = (196515, 25317600, 7786990, 3923220510) := by decide +kernel
private theorem hst_Hi_11_5_18_17 : statsWU 228 65 29 = (218115, 28304630, 9158440, 4395432020) := by decide +kernel
private def ivs_Hi_11_5_18 : List AQInterval := [⟨10,208,2,2332867,2950531,16837102851,16674978373,0⟩,⟨10,213,2,2950532,3413787,3082105560,2924697045,0⟩,⟨17,218,2,3413788,3866444,0,0,0⟩,⟨6,230,2,3866445,4398034,7985486195,7779391982,0⟩,⟨6,236,2,4398035,4770000,0,0,0⟩]
private def mask_Hi_11_5_18 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Hi_11_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (268515, 36437375, 12341830, 5891927405)
  | 10 => (196515, 25317600, 7786990, 3923220510)
  | 17 => (218115, 28304630, 9158440, 4395432020)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_18 : checkProfileFor 0 true 18 11 5 ivs_Hi_11_5_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_18) (mask := mask_Hi_11_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Hi_11_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_18_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_18_10.symm | inr hi => subst hi; exact hst_Hi_11_5_18_17.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_19_6 : statsWU 236 71 33 = (267189, 36123113, 12279423, 5817447311) := by decide +kernel
private theorem hst_Hi_11_5_19_10 : statsWU 227 61 29 = (195525, 25091880, 7746935, 3871756350) := by decide +kernel
private theorem hst_Hi_11_5_19_16 : statsWU 227 62 29 = (200940, 25833965, 8082665, 3988357505) := by decide +kernel
private theorem hst_Hi_11_5_19_17 : statsWU 227 65 29 = (217005, 28051550, 9110765, 4337729780) := by decide +kernel
private def ivs_Hi_11_5_19 : List AQInterval := [⟨10,209,2,2463938,3000280,17224100148,17060800153,0⟩,⟨16,213,2,3000281,3414349,5768596866,5607025806,0⟩,⟨17,218,2,3414350,3859511,0,0,0⟩,⟨6,230,2,3859512,4390943,7983986195,7777892379,0⟩,⟨6,236,2,4390944,4770000,0,0,0⟩]
private def mask_Hi_11_5_19 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16) || ((i == 17))))
private def pSt_Hi_11_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (267189, 36123113, 12279423, 5817447311)
  | 10 => (195525, 25091880, 7746935, 3871756350)
  | 16 => (200940, 25833965, 8082665, 3988357505)
  | 17 => (217005, 28051550, 9110765, 4337729780)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_19 : checkProfileFor 0 true 19 11 5 ivs_Hi_11_5_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_19) (mask := mask_Hi_11_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_206.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Hi_11_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_19_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_19_10.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_19_16.symm | inr hi => subst hi; exact hst_Hi_11_5_19_17.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_20_6 : statsWU 235 71 33 = (265863, 35810177, 12217016, 5743594415) := by decide +kernel
private theorem hst_Hi_11_5_20_10 : statsWU 226 61 29 = (194535, 24867150, 7706880, 3820742640) := by decide +kernel
private theorem hst_Hi_11_5_20_16 : statsWU 226 62 29 = (199920, 25602425, 8040750, 3935797925) := by decide +kernel
private def ivs_Hi_11_5_20 : List AQInterval := [⟨10,211,2,2595009,3171190,12769100148,12606979243,0⟩,⟨16,215,2,3171191,3575322,1178596866,1018240626,0⟩,⟨6,226,2,3575323,4007971,19889486195,19680241390,0⟩,⟨6,231,2,4007972,4503738,1203989630,1001053949,0⟩,⟨6,237,2,4503739,4770000,0,0,0⟩]
private def mask_Hi_11_5_20 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Hi_11_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (265863, 35810177, 12217016, 5743594415)
  | 10 => (194535, 24867150, 7706880, 3820742640)
  | 16 => (199920, 25602425, 8040750, 3935797925)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_20 : checkProfileFor 0 true 20 11 5 ivs_Hi_11_5_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_20) (mask := mask_Hi_11_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_206.symm)
    (by intro i hi; unfold mask_Hi_11_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_20_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_20_10.symm | inr hi => subst hi; exact hst_Hi_11_5_20_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_21_6 : statsWU 234 71 33 = (264537, 35498567, 12154609, 5670366065) := by decide +kernel
private theorem hst_Hi_11_5_21_10 : statsWU 225 61 29 = (193545, 24643410, 7666825, 3770177400) := by decide +kernel
private theorem hst_Hi_11_5_21_15 : statsWU 225 64 29 = (209520, 26824590, 8673190, 4110533730) := by decide +kernel
private def ivs_Hi_11_5_21 : List AQInterval := [⟨10,212,2,2726080,3284318,7922602851,7762837744,0⟩,⟨15,217,2,3284319,3749529,1357079706,1189863703,0⟩,⟨6,228,2,3749530,4191512,13922486195,13714820656,0⟩,⟨6,233,2,4191513,4628456,0,0,0⟩,⟨6,239,2,4628457,4770000,0,0,0⟩]
private def mask_Hi_11_5_21 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_11_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (264537, 35498567, 12154609, 5670366065)
  | 10 => (193545, 24643410, 7666825, 3770177400)
  | 15 => (209520, 26824590, 8673190, 4110533730)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_21 : checkProfileFor 0 true 21 11 5 ivs_Hi_11_5_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_21) (mask := mask_Hi_11_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_193.symm)
    (by intro i hi; unfold mask_Hi_11_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_21_10.symm | inr hi => subst hi; exact hst_Hi_11_5_21_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_22_6 : statsWU 233 71 33 = (263211, 35188283, 12092202, 5597759609) := by decide +kernel
private theorem hst_Hi_11_5_22_10 : statsWU 224 61 29 = (192555, 24420660, 7626770, 3720058650) := by decide +kernel
private theorem hst_Hi_11_5_22_17 : statsWU 224 65 29 = (213675, 27298970, 8967740, 4167644480) := by decide +kernel
private def ivs_Hi_11_5_22 : List AQInterval := [⟨10,214,2,2857151,3377139,8686097451,8523986471,0⟩,⟨17,218,2,3377140,3802594,4235568279,4063053914,0⟩,⟨6,229,2,3802595,4309530,7155989630,6951478653,0⟩,⟨6,235,2,4309531,4736937,0,0,0⟩,⟨6,240,2,4736938,4770000,0,0,0⟩]
private def mask_Hi_11_5_22 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Hi_11_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (263211, 35188283, 12092202, 5597759609)
  | 10 => (192555, 24420660, 7626770, 3720058650)
  | 17 => (213675, 27298970, 8967740, 4167644480)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_22 : checkProfileFor 0 true 22 11 5 ivs_Hi_11_5_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_22) (mask := mask_Hi_11_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Hi_11_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_22_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_22_10.symm | inr hi => subst hi; exact hst_Hi_11_5_22_17.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_23_6 : statsWU 232 71 33 = (261885, 34879325, 12029795, 5525772395) := by decide +kernel
private theorem hst_Hi_11_5_23_10 : statsWU 223 61 29 = (191565, 24198900, 7586715, 3670384410) := by decide +kernel
private theorem hst_Hi_11_5_23_17 : statsWU 223 65 29 = (212565, 27050330, 8920065, 4111949120) := by decide +kernel
private def ivs_Hi_11_5_23 : List AQInterval := [⟨10,215,2,2988222,3488399,3844100148,3684341393,0⟩,⟨17,219,2,3488400,3894541,0,0,0⟩,⟨6,230,2,3894542,4362306,7932986195,7726905877,0⟩,⟨6,236,2,4362307,4770000,0,0,0⟩]
private def mask_Hi_11_5_23 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Hi_11_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (261885, 34879325, 12029795, 5525772395)
  | 10 => (191565, 24198900, 7586715, 3670384410)
  | 17 => (212565, 27050330, 8920065, 4111949120)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_23 : checkProfileFor 0 true 23 11 5 ivs_Hi_11_5_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_23) (mask := mask_Hi_11_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Hi_11_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_23_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_5_23_10.symm | inr hi => subst hi; exact hst_Hi_11_5_23_17.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_24_6 : statsWU 231 71 33 = (260559, 34571693, 11967388, 5454401771) := by decide +kernel
private theorem hst_Hi_11_5_24_16 : statsWU 222 62 29 = (195840, 24686465, 7873090, 3730159805) := by decide +kernel
private def ivs_Hi_11_5_24 : List AQInterval := [⟨16,217,2,3119293,3653321,1996091326,1833319341,0⟩,⟨6,227,2,3653322,4107548,13053989630,12847917649,0⟩,⟨6,232,2,4107549,4533169,1965986195,1761485143,0⟩,⟨6,238,2,4533170,4770000,0,0,0⟩]
private def mask_Hi_11_5_24 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Hi_11_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (260559, 34571693, 11967388, 5454401771)
  | 16 => (195840, 24686465, 7873090, 3730159805)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_24 : checkProfileFor 0 true 24 11 5 ivs_Hi_11_5_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_24) (mask := mask_Hi_11_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => subst hi; exact hyWU_206.symm)
    (by intro i hi; unfold mask_Hi_11_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_24_6.symm | inr hi => subst hi; exact hst_Hi_11_5_24_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_25_6 : statsWU 230 71 33 = (259233, 34265387, 11904981, 5383645085) := by decide +kernel
private theorem hst_Hi_11_5_25_15 : statsWU 221 64 29 = (205200, 25859070, 8490290, 3894734610) := by decide +kernel
private def ivs_Hi_11_5_25 : List AQInterval := [⟨15,218,2,3250364,3778916,1784576806,1616096358,0⟩,⟨6,229,2,3778917,4287632,7086989630,6882496915,0⟩,⟨6,235,2,4287633,4715360,0,0,0⟩,⟨6,240,2,4715361,4770000,0,0,0⟩]
private def mask_Hi_11_5_25 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Hi_11_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (259233, 34265387, 11904981, 5383645085)
  | 15 => (205200, 25859070, 8490290, 3894734610)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_25 : checkProfileFor 0 true 25 11 5 ivs_Hi_11_5_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_25) (mask := mask_Hi_11_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => subst hi; exact hyWU_193.symm)
    (by intro i hi; unfold mask_Hi_11_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_25_6.symm | inr hi => subst hi; exact hst_Hi_11_5_25_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_26_6 : statsWU 229 71 33 = (257907, 33960407, 11842574, 5313499685) := by decide +kernel
private theorem hst_Hi_11_5_26_17 : statsWU 220 65 29 = (209235, 26311070, 8777040, 3947831180) := by decide +kernel
private def ivs_Hi_11_5_26 : List AQInterval := [⟨17,220,2,3381435,3875259,5077062380,4901983395,0⟩,⟨6,230,2,3875260,4341342,7805486195,7599439622,0⟩,⟨6,235,2,4341343,4707625,0,0,0⟩,⟨6,240,2,4707626,4770000,0,0,0⟩]
private def mask_Hi_11_5_26 (i : Nat) : Bool := (i == 6) || ((i == 17))
private def pSt_Hi_11_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (257907, 33960407, 11842574, 5313499685)
  | 17 => (209235, 26311070, 8777040, 3947831180)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_26 : checkProfileFor 0 true 26 11 5 ivs_Hi_11_5_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_26) (mask := mask_Hi_11_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Hi_11_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_26_6.symm | inr hi => subst hi; exact hst_Hi_11_5_26_17.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_27_6 : statsWU 228 71 33 = (256581, 33656753, 11780167, 5243962919) := by decide +kernel
private theorem hst_Hi_11_5_27_17 : statsWU 219 65 29 = (208125, 26066870, 8729365, 3894107180) := by decide +kernel
private def ivs_Hi_11_5_27 : List AQInterval := [⟨17,222,2,3512506,4030923,82062380,0,0⟩,⟨6,231,2,4030924,4453941,1077989630,875087297,0⟩,⟨6,237,2,4453942,4770000,0,0,0⟩]
private def mask_Hi_11_5_27 (i : Nat) : Bool := (i == 6) || ((i == 17))
private def pSt_Hi_11_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (256581, 33656753, 11780167, 5243962919)
  | 17 => (208125, 26066870, 8729365, 3894107180)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_27 : checkProfileFor 0 true 27 11 5 ivs_Hi_11_5_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_27) (mask := mask_Hi_11_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Hi_11_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_5_27_6.symm | inr hi => subst hi; exact hst_Hi_11_5_27_17.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_28_6 : statsWU 227 71 33 = (255255, 33354425, 11717760, 5175032135) := by decide +kernel
private def ivs_Hi_11_5_28 : List AQInterval := [⟨6,229,2,3643577,4199942,14235982770,14026874533,0⟩,⟨6,233,2,4199943,4577703,0,0,0⟩,⟨6,238,2,4577704,4770000,0,0,0⟩]
private def mask_Hi_11_5_28 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (255255, 33354425, 11717760, 5175032135)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_28 : checkProfileFor 0 true 28 11 5 ivs_Hi_11_5_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_28) (mask := mask_Hi_11_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Hi_11_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_5_28_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_29_6 : statsWU 226 71 33 = (253929, 33053423, 11655353, 5106704681) := by decide +kernel
private def ivs_Hi_11_5_29 : List AQInterval := [⟨6,231,2,3774648,4376512,8268982770,8061453799,0⟩,⟨6,236,2,4376513,4736960,0,0,0⟩,⟨6,240,2,4736961,4770000,0,0,0⟩]
private def mask_Hi_11_5_29 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (253929, 33053423, 11655353, 5106704681)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_29 : checkProfileFor 0 true 29 11 5 ivs_Hi_11_5_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_29) (mask := mask_Hi_11_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Hi_11_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_5_29_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_30_6 : statsWU 225 71 33 = (252603, 32753747, 11592946, 5038977905) := by decide +kernel
private def ivs_Hi_11_5_30 : List AQInterval := [⟨6,232,2,3905719,4421027,8820979356,8611948931,0⟩,⟨6,236,2,4421028,4728759,0,0,0⟩,⟨6,240,2,4728760,4770000,0,0,0⟩]
private def mask_Hi_11_5_30 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (252603, 32753747, 11592946, 5038977905)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_30 : checkProfileFor 0 true 30 11 5 ivs_Hi_11_5_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_30) (mask := mask_Hi_11_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Hi_11_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_5_30_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_31_6 : statsWU 224 71 33 = (251277, 32455397, 11530539, 4971849155) := by decide +kernel
private def ivs_Hi_11_5_31 : List AQInterval := [⟨6,234,2,4036790,4588461,2853979356,2646528197,0⟩,⟨6,238,2,4588462,4770000,0,0,0⟩]
private def mask_Hi_11_5_31 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (251277, 32455397, 11530539, 4971849155)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_31 : checkProfileFor 0 true 31 11 5 ivs_Hi_11_5_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_31) (mask := mask_Hi_11_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Hi_11_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_5_31_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_32_6 : statsWU 223 71 33 = (249951, 32158373, 11468132, 4905315779) := by decide +kernel
private def ivs_Hi_11_5_32 : List AQInterval := [⟨6,236,2,4167861,4710104,0,0,0⟩,⟨6,240,2,4710105,4770000,0,0,0⟩]
private def mask_Hi_11_5_32 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (249951, 32158373, 11468132, 4905315779)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_32 : checkProfileFor 0 true 32 11 5 ivs_Hi_11_5_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_32) (mask := mask_Hi_11_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Hi_11_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_5_32_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_33_6 : statsWU 222 71 33 = (248625, 31862675, 11405725, 4839375125) := by decide +kernel
private def ivs_Hi_11_5_33 : List AQInterval := [⟨6,238,2,4298932,4770000,0,0,0⟩]
private def mask_Hi_11_5_33 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (248625, 31862675, 11405725, 4839375125)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_33 : checkProfileFor 0 true 33 11 5 ivs_Hi_11_5_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_33) (mask := mask_Hi_11_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Hi_11_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_5_33_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_5_34_6 : statsWU 221 71 33 = (247299, 31568303, 11343318, 4774024541) := by decide +kernel
private def ivs_Hi_11_5_34 : List AQInterval := [⟨6,240,2,4430003,4770000,0,0,0⟩]
private def mask_Hi_11_5_34 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (247299, 31568303, 11343318, 4774024541)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_5_34 : checkProfileFor 0 true 34 11 5 ivs_Hi_11_5_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_5) (ySt := yStLit) (pSt := pSt_Hi_11_5_34) (mask := mask_Hi_11_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Hi_11_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_5_34_6.symm)
    (by decide +kernel)

theorem groupHi_11_5_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 11 5 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_Hi_11_5_6, hpr_Hi_11_5_6⟩
  | 7 => exact ⟨ivs_Hi_11_5_7, hpr_Hi_11_5_7⟩
  | 8 => exact ⟨ivs_Hi_11_5_8, hpr_Hi_11_5_8⟩
  | 9 => exact ⟨ivs_Hi_11_5_9, hpr_Hi_11_5_9⟩
  | 10 => exact ⟨ivs_Hi_11_5_10, hpr_Hi_11_5_10⟩
  | 11 => exact ⟨ivs_Hi_11_5_11, hpr_Hi_11_5_11⟩
  | 12 => exact ⟨ivs_Hi_11_5_12, hpr_Hi_11_5_12⟩
  | 13 => exact ⟨ivs_Hi_11_5_13, hpr_Hi_11_5_13⟩
  | 14 => exact ⟨ivs_Hi_11_5_14, hpr_Hi_11_5_14⟩
  | 15 => exact ⟨ivs_Hi_11_5_15, hpr_Hi_11_5_15⟩
  | 16 => exact ⟨ivs_Hi_11_5_16, hpr_Hi_11_5_16⟩
  | 17 => exact ⟨ivs_Hi_11_5_17, hpr_Hi_11_5_17⟩
  | 18 => exact ⟨ivs_Hi_11_5_18, hpr_Hi_11_5_18⟩
  | 19 => exact ⟨ivs_Hi_11_5_19, hpr_Hi_11_5_19⟩
  | 20 => exact ⟨ivs_Hi_11_5_20, hpr_Hi_11_5_20⟩
  | 21 => exact ⟨ivs_Hi_11_5_21, hpr_Hi_11_5_21⟩
  | 22 => exact ⟨ivs_Hi_11_5_22, hpr_Hi_11_5_22⟩
  | 23 => exact ⟨ivs_Hi_11_5_23, hpr_Hi_11_5_23⟩
  | 24 => exact ⟨ivs_Hi_11_5_24, hpr_Hi_11_5_24⟩
  | 25 => exact ⟨ivs_Hi_11_5_25, hpr_Hi_11_5_25⟩
  | 26 => exact ⟨ivs_Hi_11_5_26, hpr_Hi_11_5_26⟩
  | 27 => exact ⟨ivs_Hi_11_5_27, hpr_Hi_11_5_27⟩
  | 28 => exact ⟨ivs_Hi_11_5_28, hpr_Hi_11_5_28⟩
  | 29 => exact ⟨ivs_Hi_11_5_29, hpr_Hi_11_5_29⟩
  | 30 => exact ⟨ivs_Hi_11_5_30, hpr_Hi_11_5_30⟩
  | 31 => exact ⟨ivs_Hi_11_5_31, hpr_Hi_11_5_31⟩
  | 32 => exact ⟨ivs_Hi_11_5_32, hpr_Hi_11_5_32⟩
  | 33 => exact ⟨ivs_Hi_11_5_33, hpr_Hi_11_5_33⟩
  | 34 => exact ⟨ivs_Hi_11_5_34, hpr_Hi_11_5_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
