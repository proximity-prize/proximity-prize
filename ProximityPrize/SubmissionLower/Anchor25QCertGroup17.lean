import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Lo_8_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (yB175, yT175)
  | 5 => (yB247, yT247)
  | 7 => (yB201, yT201)
  | 9 => (yB274, yT274)
  | 25 => (yB212, yT212)
  | 52 => (yB215, yT215)
  | 58 => (yB187, yT187)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo_8_4_4_2 : statsWU 213 67 30 = (212629, 26088577, 9181332, 3799444041) := by decide +kernel
private theorem hst_Lo_8_4_4_5 : statsWU 206 55 25 = (144677, 16836131, 5152225, 2357512521) := by decide +kernel
private theorem hst_Lo_8_4_4_9 : statsWU 191 50 21 = (110220, 11865755, 3541043, 1539895115) := by decide +kernel
private def ivs_Lo_8_4_4 : List AQInterval := [⟨9,155,3,511526,890967,11119684698,10993406144,0⟩,⟨5,169,3,890968,1138386,31059607990,30900897315,0⟩,⟨5,173,3,1138387,1393707,4355614209,4202022849,0⟩,⟨5,178,3,1393708,1607670,0,0,0⟩,⟨5,181,3,1607671,1699516,0,0,0⟩,⟨5,183,3,1699517,1737300,0,0,0⟩,⟨2,189,3,1737301,1877740,50595456695,50374742957,0⟩,⟨2,191,3,1877741,2044732,29943460915,29726472228,0⟩,⟨5,177,2,2044733,2549973,84179741766,84068868003,0⟩,⟨2,162,0,2549974,3970000,0,0,0⟩]
private def mask_Lo_8_4_4 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_8_4_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (212629, 26088577, 9181332, 3799444041)
  | 5 => (144677, 16836131, 5152225, 2357512521)
  | 9 => (110220, 11865755, 3541043, 1539895115)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_4 : checkProfileFor 2550 false 4 8 4 ivs_Lo_8_4_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_4) (mask := mask_Lo_8_4_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => subst hi; exact hyWU_274.symm)
    (by intro i hi; unfold mask_Lo_8_4_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_4_4_5.symm | inr hi => subst hi; exact hst_Lo_8_4_4_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_5_2 : statsWU 212 67 30 = (211451, 25837663, 9129159, 3745999359) := by decide +kernel
private theorem hst_Lo_8_4_5_5 : statsWU 205 55 25 = (143871, 16670095, 5122910, 2323309105) := by decide +kernel
private theorem hst_Lo_8_4_5_25 : statsWU 211 61 30 = (180048, 21658832, 7128016, 3114533792) := by decide +kernel
private def ivs_Lo_8_4_5 : List AQInterval := [⟨5,168,3,642597,1039880,44883601811,44721066041,0⟩,⟨5,172,3,1039881,1310754,18163607990,18006177243,0⟩,⟨5,176,3,1310755,1529521,0,0,0⟩,⟨25,184,3,1529522,1742128,23651529754,23462494631,0⟩,⟨25,188,3,1742129,1963186,8895526065,8706490942,0⟩,⟨25,192,3,1963187,2146314,0,0,0⟩,⟨2,196,3,2146315,2324244,14947452495,14728609421,0⟩,⟨25,184,2,2324245,2824807,127895685270,127758043782,0⟩,⟨2,162,0,2824808,3970000,0,0,0⟩]
private def mask_Lo_8_4_5 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 25)))
private def pSt_Lo_8_4_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (211451, 25837663, 9129159, 3745999359)
  | 5 => (143871, 16670095, 5122910, 2323309105)
  | 25 => (180048, 21658832, 7128016, 3114533792)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_5 : checkProfileFor 2550 false 5 8 4 ivs_Lo_8_4_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_5) (mask := mask_Lo_8_4_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => subst hi; exact hyWU_212.symm)
    (by intro i hi; unfold mask_Lo_8_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_5_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_4_5_5.symm | inr hi => subst hi; exact hst_Lo_8_4_5_25.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_6_2 : statsWU 211 67 30 = (210273, 25587927, 9076986, 3693055327) := by decide +kernel
private theorem hst_Lo_8_4_6_5 : statsWU 204 55 25 = (143065, 16504865, 5093595, 2289436955) := by decide +kernel
private theorem hst_Lo_8_4_6_25 : statsWU 210 61 30 = (179056, 21449520, 7087840, 3070368960) := by decide +kernel
private def ivs_Lo_8_4_6 : List AQInterval := [⟨5,170,3,773668,1177712,31495604895,31335622232,0⟩,⟨5,174,3,1177713,1433800,4795611095,4640739807,0⟩,⟨5,178,3,1433801,1603766,0,0,0⟩,⟨25,186,3,1603767,1826592,25859522390,25667344615,0⟩,⟨25,189,3,1826593,2020897,0,0,0⟩,⟨25,193,3,2020898,2179637,0,0,0⟩,⟨2,196,3,2179638,2349819,0,0,0⟩,⟨2,199,3,2349820,2485828,0,0,0⟩,⟨25,186,2,2485829,2983264,115991685270,115855225254,0⟩,⟨2,162,0,2983265,3970000,0,0,0⟩]
private def mask_Lo_8_4_6 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 25)))
private def pSt_Lo_8_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (210273, 25587927, 9076986, 3693055327)
  | 5 => (143065, 16504865, 5093595, 2289436955)
  | 25 => (179056, 21449520, 7087840, 3070368960)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_6 : checkProfileFor 2550 false 6 8 4 ivs_Lo_8_4_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_6) (mask := mask_Lo_8_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => subst hi; exact hyWU_212.symm)
    (by intro i hi; unfold mask_Lo_8_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_4_6_5.symm | inr hi => subst hi; exact hst_Lo_8_4_6_25.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_7_2 : statsWU 210 67 30 = (209095, 25339369, 9024813, 3640609589) := by decide +kernel
private theorem hst_Lo_8_4_7_5 : statsWU 203 55 25 = (142259, 16340441, 5064280, 2255894459) := by decide +kernel
private theorem hst_Lo_8_4_7_25 : statsWU 209 61 30 = (178064, 21241200, 7047664, 3026621760) := by decide +kernel
private def ivs_Lo_8_4_7 : List AQInterval := [⟨5,172,3,904739,1307243,18127607990,17970180816,0⟩,⟨5,176,3,1307244,1525684,0,0,0⟩,⟨25,184,3,1525685,1736357,23615529754,23426498204,0⟩,⟨25,188,3,1736358,1958173,8859526065,8670494515,0⟩,⟨25,192,3,1958174,2140717,0,0,0⟩,⟨2,195,3,2140718,2275900,12767456695,12550497386,0⟩,⟨2,198,3,2275901,2438940,0,0,0⟩,⟨2,201,3,2438941,2558500,0,0,0⟩,⟨5,182,2,2558501,2939693,53807743845,53700709866,0⟩,⟨2,161,0,2939694,3970000,0,0,0⟩]
private def mask_Lo_8_4_7 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 25)))
private def pSt_Lo_8_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (209095, 25339369, 9024813, 3640609589)
  | 5 => (142259, 16340441, 5064280, 2255894459)
  | 25 => (178064, 21241200, 7047664, 3026621760)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_7 : checkProfileFor 2550 false 7 8 4 ivs_Lo_8_4_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_7) (mask := mask_Lo_8_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => subst hi; exact hyWU_212.symm)
    (by intro i hi; unfold mask_Lo_8_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_7_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_4_7_5.symm | inr hi => subst hi; exact hst_Lo_8_4_7_25.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_8_2 : statsWU 209 67 30 = (207917, 25091989, 8972640, 3588659789) := by decide +kernel
private theorem hst_Lo_8_4_8_5 : statsWU 202 55 25 = (141453, 16176823, 5034965, 2222680005) := by decide +kernel
private theorem hst_Lo_8_4_8_9 : statsWU 187 50 21 = (107580, 11365475, 3454407, 1445088755) := by decide +kernel
private theorem hst_Lo_8_4_8_25 : statsWU 208 61 30 = (177072, 21033872, 7007488, 2983290208) := by decide +kernel
private def ivs_Lo_8_4_8 : List AQInterval := [⟨5,174,3,1035810,1383638,18995601811,18835635425,0⟩,⟨5,178,3,1383639,1599694,0,0,0⟩,⟨25,186,3,1599695,1821327,25695522390,25503360892,0⟩,⟨25,189,3,1821328,2015466,0,0,0⟩,⟨25,193,3,2015467,2173176,0,0,0⟩,⟨2,196,3,2173177,2341335,0,0,0⟩,⟨2,199,3,2341336,2476903,0,0,0⟩,⟨9,170,2,2476904,2712468,22035797609,21953261309,0⟩,⟨5,184,2,2712469,3101526,44135743845,44029669812,0⟩,⟨2,161,0,3101527,3970000,0,0,0⟩]
private def mask_Lo_8_4_8 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9) || ((i == 25))))
private def pSt_Lo_8_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (207917, 25091989, 8972640, 3588659789)
  | 5 => (141453, 16176823, 5034965, 2222680005)
  | 9 => (107580, 11365475, 3454407, 1445088755)
  | 25 => (177072, 21033872, 7007488, 2983290208)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_8 : checkProfileFor 2550 false 8 8 4 ivs_Lo_8_4_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_8) (mask := mask_Lo_8_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_274.symm | inr hi => subst hi; exact hyWU_212.symm)
    (by intro i hi; unfold mask_Lo_8_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_8_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_4_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_4_8_9.symm | inr hi => subst hi; exact hst_Lo_8_4_8_25.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_9_2 : statsWU 208 67 30 = (206739, 24845787, 8920467, 3537203571) := by decide +kernel
private theorem hst_Lo_8_4_9_5 : statsWU 201 55 25 = (140647, 16014011, 5005650, 2189791981) := by decide +kernel
private theorem hst_Lo_8_4_9_9 : statsWU 186 50 21 = (106920, 11242055, 3432748, 1422009215) := by decide +kernel
private theorem hst_Lo_8_4_9_25 : statsWU 207 61 30 = (176080, 20827536, 6967312, 2940372320) := by decide +kernel
private def ivs_Lo_8_4_9 : List AQInterval := [⟨5,176,3,1166881,1507831,5635604895,5478188837,0⟩,⟨25,184,3,1507832,1730852,23503529754,23314509320,0⟩,⟨25,188,3,1730853,1953380,8747526065,8558505631,0⟩,⟨25,192,3,1953381,2135079,0,0,0⟩,⟨2,195,3,2135080,2268591,12379456695,12162535895,0⟩,⟨2,198,3,2268592,2429725,0,0,0⟩,⟨2,201,3,2429726,2547347,0,0,0⟩,⟨9,171,2,2547348,2829036,13203799361,13122835181,0⟩,⟨9,174,2,2829037,3063326,6195797609,6114833429,0⟩,⟨2,159,0,3063327,3970000,0,0,0⟩]
private def mask_Lo_8_4_9 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9) || ((i == 25))))
private def pSt_Lo_8_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (206739, 24845787, 8920467, 3537203571)
  | 5 => (140647, 16014011, 5005650, 2189791981)
  | 9 => (106920, 11242055, 3432748, 1422009215)
  | 25 => (176080, 20827536, 6967312, 2940372320)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_9 : checkProfileFor 2550 false 9 8 4 ivs_Lo_8_4_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_9) (mask := mask_Lo_8_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_274.symm | inr hi => subst hi; exact hyWU_212.symm)
    (by intro i hi; unfold mask_Lo_8_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_4_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_4_9_9.symm | inr hi => subst hi; exact hst_Lo_8_4_9_25.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_10_2 : statsWU 207 67 30 = (205561, 24600763, 8868294, 3486238579) := by decide +kernel
private theorem hst_Lo_8_4_10_9 : statsWU 185 50 21 = (106260, 11119295, 3411089, 1399175855) := by decide +kernel
private theorem hst_Lo_8_4_10_52 : statsWU 206 61 27 = (172970, 20371750, 6801844, 2862752480) := by decide +kernel
private def ivs_Lo_8_4_10 : List AQInterval := [⟨52,184,3,1297952,1677749,36563523320,36370652383,0⟩,⟨52,187,3,1677750,1905667,2711534236,2526356762,0⟩,⟨52,191,3,1905668,2072552,0,0,0⟩,⟨2,194,3,2072553,2217862,10411460915,10196410779,0⟩,⟨2,197,3,2217863,2379916,0,0,0⟩,⟨2,200,3,2379917,2505335,0,0,0⟩,⟨9,171,2,2505336,2762333,22967795862,22884473502,0⟩,⟨9,174,2,2762334,3059757,6195797609,6114833429,0⟩,⟨52,192,2,3059758,3477464,60351693158,60223886948,0⟩,⟨2,160,0,3477465,3970000,0,0,0⟩]
private def mask_Lo_8_4_10 (i : Nat) : Bool := (i == 2) || ((i == 9) || ((i == 52)))
private def pSt_Lo_8_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (205561, 24600763, 8868294, 3486238579)
  | 9 => (106260, 11119295, 3411089, 1399175855)
  | 52 => (172970, 20371750, 6801844, 2862752480)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_10 : checkProfileFor 2550 false 10 8 4 ivs_Lo_8_4_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_10) (mask := mask_Lo_8_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_274.symm | inr hi => subst hi; exact hyWU_215.symm)
    (by intro i hi; unfold mask_Lo_8_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_4_10_9.symm | inr hi => subst hi; exact hst_Lo_8_4_10_52.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_11_2 : statsWU 206 67 30 = (204383, 24356917, 8816121, 3435762457) := by decide +kernel
private theorem hst_Lo_8_4_11_9 : statsWU 184 50 21 = (105600, 10997195, 3389430, 1376587355) := by decide +kernel
private theorem hst_Lo_8_4_11_52 : statsWU 205 61 27 = (171990, 20169870, 6762378, 2821165200) := by decide +kernel
private def ivs_Lo_8_4_11 : List AQInterval := [⟨52,186,3,1429023,1743867,37967516121,37771647834,0⟩,⟨52,188,3,1743868,1945461,3551530583,3364819498,0⟩,⟨52,191,3,1945462,2069482,0,0,0⟩,⟨2,194,3,2069483,2213215,10143460915,9928437378,0⟩,⟨2,197,3,2213216,2374926,0,0,0⟩,⟨2,200,3,2374927,2499370,0,0,0⟩,⟨9,171,2,2499371,2758414,22967795862,22884473502,0⟩,⟨9,174,2,2758415,3056247,6195797609,6114833429,0⟩,⟨9,177,2,3056248,3261653,0,0,0⟩,⟨2,196,2,3261654,3799741,87679642019,87528821322,0⟩,⟨2,161,0,3799742,3970000,0,0,0⟩]
private def mask_Lo_8_4_11 (i : Nat) : Bool := (i == 2) || ((i == 9) || ((i == 52)))
private def pSt_Lo_8_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (204383, 24356917, 8816121, 3435762457)
  | 9 => (105600, 10997195, 3389430, 1376587355)
  | 52 => (171990, 20169870, 6762378, 2821165200)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_11 : checkProfileFor 2550 false 11 8 4 ivs_Lo_8_4_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_11) (mask := mask_Lo_8_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_274.symm | inr hi => subst hi; exact hyWU_215.symm)
    (by intro i hi; unfold mask_Lo_8_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_4_11_9.symm | inr hi => subst hi; exact hst_Lo_8_4_11_52.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_12_2 : statsWU 205 67 30 = (203205, 24114249, 8763948, 3385772849) := by decide +kernel
private theorem hst_Lo_8_4_12_9 : statsWU 183 50 21 = (104940, 10875755, 3367771, 1354242395) := by decide +kernel
private theorem hst_Lo_8_4_12_25 : statsWU 204 61 30 = (173104, 20214480, 6846784, 2814080800) := by decide +kernel
private def ivs_Lo_8_4_12 : List AQInterval := [⟨25,188,3,1560094,1886072,26727515086,26532351474,0⟩,⟨25,190,3,1886073,2047735,0,0,0⟩,⟨25,193,3,2047736,2158743,0,0,0⟩,⟨2,196,3,2158744,2322457,0,0,0⟩,⟨2,199,3,2322458,2454973,0,0,0⟩,⟨9,170,2,2454974,2697236,22035797609,21953261309,0⟩,⟨9,173,2,2697237,2994046,5283799361,5203621241,0⟩,⟨9,176,2,2994047,3203497,0,0,0⟩,⟨25,194,2,3203498,3524829,68375685270,68243951142,0⟩,⟨2,199,2,3524830,3970000,76375639199,76224820884,0⟩]
private def mask_Lo_8_4_12 (i : Nat) : Bool := (i == 2) || ((i == 9) || ((i == 25)))
private def pSt_Lo_8_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (203205, 24114249, 8763948, 3385772849)
  | 9 => (104940, 10875755, 3367771, 1354242395)
  | 25 => (173104, 20214480, 6846784, 2814080800)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_12 : checkProfileFor 2550 false 12 8 4 ivs_Lo_8_4_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_12) (mask := mask_Lo_8_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_274.symm | inr hi => subst hi; exact hyWU_212.symm)
    (by intro i hi; unfold mask_Lo_8_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_4_12_9.symm | inr hi => subst hi; exact hst_Lo_8_4_12_25.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_13_2 : statsWU 204 67 30 = (202027, 23872759, 8711775, 3336267399) := by decide +kernel
private theorem hst_Lo_8_4_13_9 : statsWU 182 50 21 = (104280, 10754975, 3346112, 1332139655) := by decide +kernel
private theorem hst_Lo_8_4_13_25 : statsWU 203 61 30 = (172112, 20012112, 6806608, 2772797728) := by decide +kernel
private def ivs_Lo_8_4_13 : List AQInterval := [⟨25,190,3,1691165,2019356,9943518730,9751467598,0⟩,⟨25,193,3,2019357,2154692,0,0,0⟩,⟨2,196,3,2154693,2317311,0,0,0⟩,⟨2,199,3,2317312,2448689,0,0,0⟩,⟨9,170,2,2448690,2693367,22035797609,21953261309,0⟩,⟨9,173,2,2693368,2990589,5283799361,5203621241,0⟩,⟨9,176,2,2990590,3200175,0,0,0⟩,⟨9,179,2,3200176,3339375,0,0,0⟩,⟨25,195,2,3339376,3654668,54423687734,54294316550,0⟩,⟨2,200,2,3654669,3970000,59407642019,59259627318,0⟩]
private def mask_Lo_8_4_13 (i : Nat) : Bool := (i == 2) || ((i == 9) || ((i == 25)))
private def pSt_Lo_8_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (202027, 23872759, 8711775, 3336267399)
  | 9 => (104280, 10754975, 3346112, 1332139655)
  | 25 => (172112, 20012112, 6806608, 2772797728)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_13 : checkProfileFor 2550 false 13 8 4 ivs_Lo_8_4_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_13) (mask := mask_Lo_8_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_274.symm | inr hi => subst hi; exact hyWU_212.symm)
    (by intro i hi; unfold mask_Lo_8_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_4_13_9.symm | inr hi => subst hi; exact hst_Lo_8_4_13_25.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_14_2 : statsWU 203 67 30 = (200849, 23632447, 8659602, 3287243751) := by decide +kernel
private theorem hst_Lo_8_4_14_9 : statsWU 181 50 21 = (103620, 10634855, 3324453, 1310277815) := by decide +kernel
private theorem hst_Lo_8_4_14_25 : statsWU 202 61 30 = (171120, 19810736, 6766432, 2731918400) := by decide +kernel
private def ivs_Lo_8_4_14 : List AQInterval := [⟨25,192,3,1822236,2117262,0,0,0⟩,⟨2,195,3,2117263,2245534,10427456695,10210729631,0⟩,⟨2,197,3,2245535,2358462,0,0,0⟩,⟨2,199,3,2358463,2440511,0,0,0⟩,⟨9,170,2,2440512,2689570,22035797609,21953261309,0⟩,⟨9,173,2,2689571,2987192,5283799361,5203621241,0⟩,⟨9,176,2,2987193,3196911,0,0,0⟩,⟨9,179,2,3196912,3335544,0,0,0⟩,⟨25,195,2,3335545,3641362,54423687734,54294316550,0⟩,⟨2,200,2,3641363,3970000,59383642019,59235629700,0⟩]
private def mask_Lo_8_4_14 (i : Nat) : Bool := (i == 2) || ((i == 9) || ((i == 25)))
private def pSt_Lo_8_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (200849, 23632447, 8659602, 3287243751)
  | 9 => (103620, 10634855, 3324453, 1310277815)
  | 25 => (171120, 19810736, 6766432, 2731918400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_14 : checkProfileFor 2550 false 14 8 4 ivs_Lo_8_4_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_14) (mask := mask_Lo_8_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_274.symm | inr hi => subst hi; exact hyWU_212.symm)
    (by intro i hi; unfold mask_Lo_8_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_14_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_4_14_9.symm | inr hi => subst hi; exact hst_Lo_8_4_14_25.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_15_2 : statsWU 202 67 30 = (199671, 23393313, 8607429, 3238699549) := by decide +kernel
private theorem hst_Lo_8_4_15_9 : statsWU 180 50 21 = (102960, 10515395, 3302794, 1288655555) := by decide +kernel
private theorem hst_Lo_8_4_15_25 : statsWU 201 61 30 = (170128, 19610352, 6726256, 2691440832) := by decide +kernel
private def ivs_Lo_8_4_15 : List AQInterval := [⟨25,195,3,1953307,2193501,0,0,0⟩,⟨2,196,3,2193502,2304395,0,0,0⟩,⟨2,198,3,2304396,2393182,0,0,0⟩,⟨9,170,2,2393183,2685845,22035797609,21953261309,0⟩,⟨9,173,2,2685846,2924576,15047795862,14965259562,0⟩,⟨9,176,2,2924577,3193289,0,0,0⟩,⟨9,179,2,3193290,3331782,0,0,0⟩,⟨25,195,2,3331783,3636715,54423687734,54294316550,0⟩,⟨2,199,2,3636716,3970000,56575644851,56429035530,0⟩]
private def mask_Lo_8_4_15 (i : Nat) : Bool := (i == 2) || ((i == 9) || ((i == 25)))
private def pSt_Lo_8_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (199671, 23393313, 8607429, 3238699549)
  | 9 => (102960, 10515395, 3302794, 1288655555)
  | 25 => (170128, 19610352, 6726256, 2691440832)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_15 : checkProfileFor 2550 false 15 8 4 ivs_Lo_8_4_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_15) (mask := mask_Lo_8_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_274.symm | inr hi => subst hi; exact hyWU_212.symm)
    (by intro i hi; unfold mask_Lo_8_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_15_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_4_15_9.symm | inr hi => subst hi; exact hst_Lo_8_4_15_25.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_16_2 : statsWU 201 67 30 = (198493, 23155357, 8555256, 3190632437) := by decide +kernel
private theorem hst_Lo_8_4_16_7 : statsWU 194 63 27 = (169386, 19005420, 6839238, 2524898278) := by decide +kernel
private theorem hst_Lo_8_4_16_9 : statsWU 179 50 21 = (102300, 10396595, 3281135, 1267271555) := by decide +kernel
private def ivs_Lo_8_4_16 : List AQInterval := [⟨2,198,3,2084378,2338491,12943444159,12721490590,0⟩,⟨9,169,2,2338492,2615557,21123799361,21042049121,0⟩,⟨9,172,2,2615558,2867120,14115797609,14034047369,0⟩,⟨9,175,2,2867121,3091444,7127795862,7046045622,0⟩,⟨9,178,2,3091445,3291297,0,0,0⟩,⟨7,190,2,3291298,3595623,49743690778,49615992552,0⟩,⟨7,194,2,3595624,3970000,24943690778,24818453952,0⟩]
private def mask_Lo_8_4_16 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 9)))
private def pSt_Lo_8_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198493, 23155357, 8555256, 3190632437)
  | 7 => (169386, 19005420, 6839238, 2524898278)
  | 9 => (102300, 10396595, 3281135, 1267271555)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_16 : checkProfileFor 2550 false 16 8 4 ivs_Lo_8_4_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_16) (mask := mask_Lo_8_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_201.symm | inr hi => subst hi; exact hyWU_274.symm)
    (by intro i hi; unfold mask_Lo_8_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_16_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_4_16_7.symm | inr hi => subst hi; exact hst_Lo_8_4_16_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_17_2 : statsWU 200 67 30 = (197315, 22918579, 8503083, 3143040059) := by decide +kernel
private theorem hst_Lo_8_4_17_9 : statsWU 178 50 21 = (101640, 10278455, 3259476, 1246124495) := by decide +kernel
private theorem hst_Lo_8_4_17_58 : statsWU 183 65 29 = (168165, 18014930, 7013065, 2267328920) := by decide +kernel
private def ivs_Lo_8_4_17 : List AQInterval := [⟨2,201,3,2215449,2447581,0,0,0⟩,⟨9,170,2,2447582,2678681,22019797609,21937262897,0⟩,⟨9,173,2,2678682,2917470,15031795862,14949261150,0⟩,⟨9,175,2,2917471,3126690,0,0,0⟩,⟨9,178,2,3126691,3287672,0,0,0⟩,⟨58,183,2,3287673,3580827,48267694272,48141529657,0⟩,⟨58,187,2,3580828,3946360,40251689004,40124228581,0⟩,⟨2,203,2,3946361,3970000,28303644851,28159841526,0⟩]
private def mask_Lo_8_4_17 (i : Nat) : Bool := (i == 2) || ((i == 9) || ((i == 58)))
private def pSt_Lo_8_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (197315, 22918579, 8503083, 3143040059)
  | 9 => (101640, 10278455, 3259476, 1246124495)
  | 58 => (168165, 18014930, 7013065, 2267328920)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_17 : checkProfileFor 2550 false 17 8 4 ivs_Lo_8_4_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_17) (mask := mask_Lo_8_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_274.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Lo_8_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_17_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_4_17_9.symm | inr hi => subst hi; exact hst_Lo_8_4_17_58.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_18_2 : statsWU 199 67 30 = (196137, 22682979, 8450910, 3095920059) := by decide +kernel
private theorem hst_Lo_8_4_18_9 : statsWU 177 50 21 = (100980, 10160975, 3237817, 1225213055) := by decide +kernel
private theorem hst_Lo_8_4_18_58 : statsWU 182 65 29 = (167055, 17811800, 6965390, 2230156130) := by decide +kernel
private def ivs_Lo_8_4_18 : List AQInterval := [⟨2,204,3,2346520,2455678,0,0,0⟩,⟨9,170,2,2455679,2675273,21995797609,21913265279,0⟩,⟨9,173,2,2675274,2914111,15007795862,14925263532,0⟩,⟨9,175,2,2914112,3123134,0,0,0⟩,⟨9,178,2,3123135,3284115,0,0,0⟩,⟨58,183,2,3284116,3575621,48003694272,47877555859,0⟩,⟨58,187,2,3575622,3942899,39939689004,39812259547,0⟩,⟨58,191,2,3942900,3970000,0,0,0⟩]
private def mask_Lo_8_4_18 (i : Nat) : Bool := (i == 2) || ((i == 9) || ((i == 58)))
private def pSt_Lo_8_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (196137, 22682979, 8450910, 3095920059)
  | 9 => (100980, 10160975, 3237817, 1225213055)
  | 58 => (167055, 17811800, 6965390, 2230156130)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_18 : checkProfileFor 2550 false 18 8 4 ivs_Lo_8_4_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_18) (mask := mask_Lo_8_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_274.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Lo_8_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_18_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_4_18_9.symm | inr hi => subst hi; exact hst_Lo_8_4_18_58.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_19_9 : statsWU 176 50 21 = (100320, 10044155, 3216158, 1204535915) := by decide +kernel
private theorem hst_Lo_8_4_19_58 : statsWU 181 65 29 = (165945, 17609780, 6917715, 2193388490) := by decide +kernel
private def ivs_Lo_8_4_19 : List AQInterval := [⟨9,171,2,2477591,2730301,22827795862,22744487397,0⟩,⟨9,173,2,2730302,2971125,5279799361,5199621638,0⟩,⟨9,176,2,2971126,3178901,0,0,0⟩,⟨9,178,2,3178902,3280628,0,0,0⟩,⟨58,183,2,3280629,3569149,47691694272,47565586825,0⟩,⟨58,186,2,3569150,3877203,37127691631,37001584184,0⟩,⟨58,190,2,3877204,3970000,11063691631,10940171036,0⟩]
private def mask_Lo_8_4_19 (i : Nat) : Bool := (i == 9) || ((i == 58))
private def pSt_Lo_8_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (100320, 10044155, 3216158, 1204535915)
  | 58 => (165945, 17609780, 6917715, 2193388490)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_19 : checkProfileFor 2550 false 19 8 4 ivs_Lo_8_4_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_19) (mask := mask_Lo_8_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_274.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Lo_8_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_19_9.symm | inr hi => subst hi; exact hst_Lo_8_4_19_58.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_20_2 : statsWU 197 67 30 = (193781, 22215313, 8346564, 3003087769) := by decide +kernel
private theorem hst_Lo_8_4_20_7 : statsWU 190 63 27 = (165242, 18207700, 6667374, 2371331998) := by decide +kernel
private theorem hst_Lo_8_4_20_9 : statsWU 175 50 21 = (99660, 9927995, 3194499, 1184091755) := by decide +kernel
private def ivs_Lo_8_4_20 : List AQInterval := [⟨9,173,2,2608662,2907807,14907795862,14825273457,0⟩,⟨9,175,2,2907808,3116201,0,0,0⟩,⟨9,178,2,3116202,3277183,0,0,0⟩,⟨7,190,2,3277184,3575408,49343690778,49216032252,0⟩,⟨7,194,2,3575409,3928879,41327685711,41198811174,0⟩,⟨2,203,2,3928880,3970000,47483639199,47335688415,0⟩]
private def mask_Lo_8_4_20 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 9)))
private def pSt_Lo_8_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (193781, 22215313, 8346564, 3003087769)
  | 7 => (165242, 18207700, 6667374, 2371331998)
  | 9 => (99660, 9927995, 3194499, 1184091755)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_20 : checkProfileFor 2550 false 20 8 4 ivs_Lo_8_4_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_20) (mask := mask_Lo_8_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_201.symm | inr hi => subst hi; exact hyWU_274.symm)
    (by intro i hi; unfold mask_Lo_8_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_20_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_4_20_7.symm | inr hi => subst hi; exact hst_Lo_8_4_20_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_21_7 : statsWU 189 63 27 = (164206, 18010860, 6624408, 2333932398) := by decide +kernel
private theorem hst_Lo_8_4_21_9 : statsWU 174 50 21 = (99000, 9812495, 3172840, 1163879255) := by decide +kernel
private def ivs_Lo_8_4_21 : List AQInterval := [⟨9,174,2,2739733,3023558,6115797609,6034841369,0⟩,⟨9,177,2,3023559,3225427,0,0,0⟩,⟨7,190,2,3225428,3474885,65395685711,65264422425,0⟩,⟨7,192,2,3474886,3794982,36911690778,36785266128,0⟩,⟨7,196,2,3794983,3970000,12303690778,12179708472,0⟩]
private def mask_Lo_8_4_21 (i : Nat) : Bool := (i == 7) || ((i == 9))
private def pSt_Lo_8_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (164206, 18010860, 6624408, 2333932398)
  | 9 => (99000, 9812495, 3172840, 1163879255)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_21 : checkProfileFor 2550 false 21 8 4 ivs_Lo_8_4_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_21) (mask := mask_Lo_8_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_201.symm | inr hi => subst hi; exact hyWU_274.symm)
    (by intro i hi; unfold mask_Lo_8_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_21_7.symm | inr hi => subst hi; exact hst_Lo_8_4_21_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_22_2 : statsWU 195 67 30 = (191425, 21752359, 8242218, 2912116719) := by decide +kernel
private theorem hst_Lo_8_4_22_5 : statsWU 188 55 25 = (130169, 13970801, 4624555, 1791219339) := by decide +kernel
private def ivs_Lo_8_4_22 : List AQInterval := [⟨5,186,2,2870804,3156201,34383743845,34278637698,0⟩,⟨5,189,2,3156202,3428172,26067741766,25962635619,0⟩,⟨5,192,2,3428173,3730885,5443743845,5341509993,0⟩,⟨2,200,2,3730886,3970000,58279642019,58131739272,0⟩]
private def mask_Lo_8_4_22 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (191425, 21752359, 8242218, 2912116719)
  | 5 => (130169, 13970801, 4624555, 1791219339)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_22 : checkProfileFor 2550 false 22 8 4 ivs_Lo_8_4_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_22) (mask := mask_Lo_8_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_247.symm)
    (by intro i hi; unfold mask_Lo_8_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_22_2.symm | inr hi => subst hi; exact hst_Lo_8_4_22_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_23_2 : statsWU 194 67 30 = (190247, 21522649, 8190045, 2867323269) := by decide +kernel
private theorem hst_Lo_8_4_23_5 : statsWU 187 55 25 = (129363, 13819273, 4595240, 1762732075) := by decide +kernel
private def ivs_Lo_8_4_23 : List AQInterval := [⟨5,187,2,3001875,3224067,35595741766,35489689965,0⟩,⟨5,189,2,3224068,3424575,26007741766,25902641574,0⟩,⟨5,192,2,3424576,3727497,5431743845,5329511184,0⟩,⟨2,200,2,3727498,3970000,57967642019,57819770238,0⟩]
private def mask_Lo_8_4_23 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (190247, 21522649, 8190045, 2867323269)
  | 5 => (129363, 13819273, 4595240, 1762732075)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_23 : checkProfileFor 2550 false 23 8 4 ivs_Lo_8_4_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_23) (mask := mask_Lo_8_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_247.symm)
    (by intro i hi; unfold mask_Lo_8_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_23_2.symm | inr hi => subst hi; exact hst_Lo_8_4_23_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_24_2 : statsWU 193 67 30 = (189069, 21294117, 8137872, 2822988061) := by decide +kernel
private theorem hst_Lo_8_4_24_5 : statsWU 186 55 25 = (128557, 13668551, 4565925, 1734547061) := by decide +kernel
private def ivs_Lo_8_4_24 : List AQInterval := [⟨5,189,2,3132946,3421090,25923741766,25818649911,0⟩,⟨5,192,2,3421091,3724196,5407743845,5305513566,0⟩,⟨2,200,2,3724197,3970000,57603642019,57455806365,0⟩]
private def mask_Lo_8_4_24 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (189069, 21294117, 8137872, 2822988061)
  | 5 => (128557, 13668551, 4565925, 1734547061)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_24 : checkProfileFor 2550 false 24 8 4 ivs_Lo_8_4_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_24) (mask := mask_Lo_8_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_247.symm)
    (by intro i hi; unfold mask_Lo_8_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_24_2.symm | inr hi => subst hi; exact hst_Lo_8_4_24_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_25_2 : statsWU 192 67 30 = (187891, 21066763, 8085699, 2779108739) := by decide +kernel
private theorem hst_Lo_8_4_25_7 : statsWU 185 63 27 = (160062, 17233860, 6452544, 2188239718) := by decide +kernel
private def ivs_Lo_8_4_25 : List AQInterval := [⟨7,190,2,3264017,3549485,48003690778,47876165247,0⟩,⟨7,193,2,3549486,3849611,37847688239,37720162708,0⟩,⟨2,202,2,3849612,3970000,43467642019,43321209363,0⟩]
private def mask_Lo_8_4_25 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_8_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (187891, 21066763, 8085699, 2779108739)
  | 7 => (160062, 17233860, 6452544, 2188239718)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_25 : checkProfileFor 2550 false 25 8 4 ivs_Lo_8_4_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_25) (mask := mask_Lo_8_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Lo_8_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_25_2.symm | inr hi => subst hi; exact hst_Lo_8_4_25_7.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_26_7 : statsWU 184 63 27 = (159026, 17042200, 6409578, 2152782618) := by decide +kernel
private def ivs_Lo_8_4_26 : List AQInterval := [⟨7,192,2,3395088,3693081,51155685711,51025835745,0⟩,⟨7,195,2,3693082,3970000,25415688239,25289396584,0⟩]
private def mask_Lo_8_4_26 (i : Nat) : Bool := (i == 7)
private def pSt_Lo_8_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (159026, 17042200, 6409578, 2152782618)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_26 : checkProfileFor 2550 false 26 8 4 ivs_Lo_8_4_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_26) (mask := mask_Lo_8_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Lo_8_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_8_4_26_7.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_27_2 : statsWU 190 67 30 = (185535, 20615589, 7981353, 2692708329) := by decide +kernel
private theorem hst_Lo_8_4_27_5 : statsWU 183 55 25 = (126139, 13221221, 4477980, 1651789399) := by decide +kernel
private def ivs_Lo_8_4_27 : List AQInterval := [⟨5,193,2,3526159,3772213,6467741766,6364580919,0⟩,⟨2,201,2,3772214,3970000,40239644851,40094656878,0⟩]
private def mask_Lo_8_4_27 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (185535, 20615589, 7981353, 2692708329)
  | 5 => (126139, 13221221, 4477980, 1651789399)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_27 : checkProfileFor 2550 false 27 8 4 ivs_Lo_8_4_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_27) (mask := mask_Lo_8_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_247.symm)
    (by intro i hi; unfold mask_Lo_8_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_4_27_2.symm | inr hi => subst hi; exact hst_Lo_8_4_27_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_28_2 : statsWU 189 67 30 = (184357, 20391769, 7929180, 2650182529) := by decide +kernel
private def ivs_Lo_8_4_28 : List AQInterval := [⟨2,200,2,3657230,3970000,55547642019,55400010423,0⟩]
private def mask_Lo_8_4_28 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_8_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (184357, 20391769, 7929180, 2650182529)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_28 : checkProfileFor 2550 false 28 8 4 ivs_Lo_8_4_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_28) (mask := mask_Lo_8_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Lo_8_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_8_4_28_2.symm)
    (by decide +kernel)

private theorem hst_Lo_8_4_29_2 : statsWU 188 67 30 = (183179, 20169127, 7877007, 2608103191) := by decide +kernel
private def ivs_Lo_8_4_29 : List AQInterval := [⟨2,201,2,3788301,3970000,39215644851,39070758510,0⟩]
private def mask_Lo_8_4_29 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_8_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (183179, 20169127, 7877007, 2608103191)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_4_29 : checkProfileFor 2550 false 29 8 4 ivs_Lo_8_4_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_4) (ySt := yStLit) (pSt := pSt_Lo_8_4_29) (mask := mask_Lo_8_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Lo_8_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_8_4_29_2.symm)
    (by decide +kernel)

theorem groupLo_8_4_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 29) :
    ∃ ivs : List AQInterval, checkProfileFor 2550 false d 8 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_Lo_8_4_4, hpr_Lo_8_4_4⟩
  | 5 => exact ⟨ivs_Lo_8_4_5, hpr_Lo_8_4_5⟩
  | 6 => exact ⟨ivs_Lo_8_4_6, hpr_Lo_8_4_6⟩
  | 7 => exact ⟨ivs_Lo_8_4_7, hpr_Lo_8_4_7⟩
  | 8 => exact ⟨ivs_Lo_8_4_8, hpr_Lo_8_4_8⟩
  | 9 => exact ⟨ivs_Lo_8_4_9, hpr_Lo_8_4_9⟩
  | 10 => exact ⟨ivs_Lo_8_4_10, hpr_Lo_8_4_10⟩
  | 11 => exact ⟨ivs_Lo_8_4_11, hpr_Lo_8_4_11⟩
  | 12 => exact ⟨ivs_Lo_8_4_12, hpr_Lo_8_4_12⟩
  | 13 => exact ⟨ivs_Lo_8_4_13, hpr_Lo_8_4_13⟩
  | 14 => exact ⟨ivs_Lo_8_4_14, hpr_Lo_8_4_14⟩
  | 15 => exact ⟨ivs_Lo_8_4_15, hpr_Lo_8_4_15⟩
  | 16 => exact ⟨ivs_Lo_8_4_16, hpr_Lo_8_4_16⟩
  | 17 => exact ⟨ivs_Lo_8_4_17, hpr_Lo_8_4_17⟩
  | 18 => exact ⟨ivs_Lo_8_4_18, hpr_Lo_8_4_18⟩
  | 19 => exact ⟨ivs_Lo_8_4_19, hpr_Lo_8_4_19⟩
  | 20 => exact ⟨ivs_Lo_8_4_20, hpr_Lo_8_4_20⟩
  | 21 => exact ⟨ivs_Lo_8_4_21, hpr_Lo_8_4_21⟩
  | 22 => exact ⟨ivs_Lo_8_4_22, hpr_Lo_8_4_22⟩
  | 23 => exact ⟨ivs_Lo_8_4_23, hpr_Lo_8_4_23⟩
  | 24 => exact ⟨ivs_Lo_8_4_24, hpr_Lo_8_4_24⟩
  | 25 => exact ⟨ivs_Lo_8_4_25, hpr_Lo_8_4_25⟩
  | 26 => exact ⟨ivs_Lo_8_4_26, hpr_Lo_8_4_26⟩
  | 27 => exact ⟨ivs_Lo_8_4_27, hpr_Lo_8_4_27⟩
  | 28 => exact ⟨ivs_Lo_8_4_28, hpr_Lo_8_4_28⟩
  | 29 => exact ⟨ivs_Lo_8_4_29, hpr_Lo_8_4_29⟩
  | _ + 30 => omega

private def pTbl_Up_8_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB173, yT173)
  | 1 => (yB184, yT184)
  | 3 => (yB210, yT210)
  | 4 => (yB244, yT244)
  | 6 => (yB134, yT134)
  | 8 => (yB271, yT271)
  | 13 => (yB148, yT148)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_8_1_7_0 : statsWU 223 67 32 = (226314, 28906812, 9826674, 4399038666) := by decide +kernel
private theorem hst_Up_8_1_7_3 : statsWU 209 61 32 = (178064, 21241200, 7047664, 3026621760) := by decide +kernel
private theorem hst_Up_8_1_7_4 : statsWU 203 55 28 = (143318, 16462488, 5121284, 2272709642) := by decide +kernel
private def ivs_Up_8_1_7 : List AQInterval := [⟨0,195,4,899489,1264147,6947206323,6630277650,0⟩,⟨4,175,3,1264148,1540723,892117331,739961523,0⟩,⟨4,180,3,1540724,1756505,0,0,0⟩,⟨3,188,3,1756506,2004677,4451526818,4262495268,0⟩,⟨3,192,3,2004678,2204735,0,0,0⟩,⟨0,205,3,2204736,2497894,11738428082,11508269714,0⟩,⟨0,210,3,2497895,2778281,6044419535,5812375020,0⟩,⟨0,168,0,2778282,4770000,0,0,0⟩]
private def mask_Up_8_1_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226314, 28906812, 9826674, 4399038666)
  | 3 => (178064, 21241200, 7047664, 3026621760)
  | 4 => (143318, 16462488, 5121284, 2272709642)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_7 : checkProfileFor 3301 true 7 8 1 ivs_Up_8_1_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_7) (mask := mask_Up_8_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_244.symm)
    (by intro i hi; unfold mask_Up_8_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_7_3.symm | inr hi => subst hi; exact hst_Up_8_1_7_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_8_0 : statsWU 222 67 32 = (225126, 28641888, 9773852, 4339960614) := by decide +kernel
private theorem hst_Up_8_1_8_3 : statsWU 208 61 32 = (177072, 21033872, 7007488, 2983290208) := by decide +kernel
private theorem hst_Up_8_1_8_4 : statsWU 202 55 28 = (142506, 16297652, 5091646, 2239247934) := by decide +kernel
private def ivs_Up_8_1_8 : List AQInterval := [⟨4,174,3,1030560,1394458,11623101811,11461944425,0⟩,⟨4,177,3,1394459,1623171,1280611095,1125876772,0⟩,⟨3,185,3,1623172,1855850,3239537905,3055228670,0⟩,⟨3,189,3,1855851,2067856,0,0,0⟩,⟨0,203,3,2067857,2335584,19557923801,19323996315,0⟩,⟨0,207,3,2335585,2631446,3924932377,3698547097,0⟩,⟨0,212,3,2631447,2894897,0,0,0⟩,⟨0,168,0,2894898,4770000,0,0,0⟩]
private def mask_Up_8_1_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (225126, 28641888, 9773852, 4339960614)
  | 3 => (177072, 21033872, 7007488, 2983290208)
  | 4 => (142506, 16297652, 5091646, 2239247934)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_8 : checkProfileFor 3301 true 8 8 1 ivs_Up_8_1_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_8) (mask := mask_Up_8_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_244.symm)
    (by intro i hi; unfold mask_Up_8_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_8_3.symm | inr hi => subst hi; exact hst_Up_8_1_8_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_9_0 : statsWU 221 67 32 = (223938, 28378152, 9721030, 4281411222) := by decide +kernel
private theorem hst_Up_8_1_9_3 : statsWU 207 61 32 = (176080, 20827536, 6967312, 2940372320) := by decide +kernel
private theorem hst_Up_8_1_9_4 : statsWU 201 55 28 = (141694, 16133628, 5062008, 2206115086) := by decide +kernel
private def ivs_Up_8_1_9 : List AQInterval := [⟨4,176,3,1161631,1525634,6541104895,6382516893,0⟩,⟨4,179,3,1525635,1704718,0,0,0⟩,⟨3,187,3,1704719,1944388,4007530501,3820078614,0⟩,⟨3,191,3,1944389,2146105,0,0,0⟩,⟨0,204,3,2146106,2372860,20244919535,20009116621,0⟩,⟨0,208,3,2372861,2671974,4608928082,4380656655,0⟩,⟨0,213,3,2671975,2932219,0,0,0⟩,⟨0,200,2,2932220,3587603,58379620150,58213368460,0⟩,⟨0,170,0,3587604,4770000,0,0,0⟩]
private def mask_Up_8_1_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (223938, 28378152, 9721030, 4281411222)
  | 3 => (176080, 20827536, 6967312, 2940372320)
  | 4 => (141694, 16133628, 5062008, 2206115086)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_9 : checkProfileFor 3301 true 9 8 1 ivs_Up_8_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_9) (mask := mask_Up_8_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_244.symm)
    (by intro i hi; unfold mask_Up_8_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_9_3.symm | inr hi => subst hi; exact hst_Up_8_1_9_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_10_0 : statsWU 220 67 32 = (222750, 28115604, 9668208, 4223388114) := by decide +kernel
private theorem hst_Up_8_1_10_3 : statsWU 206 61 32 = (175088, 20622192, 6927136, 2897866112) := by decide +kernel
private theorem hst_Up_8_1_10_4 : statsWU 200 55 28 = (140882, 15970416, 5032370, 2173309474) := by decide +kernel
private def ivs_Up_8_1_10 : List AQInterval := [⟨4,179,3,1292702,1685718,1669104895,1511806349,0⟩,⟨3,186,3,1685719,1887771,3599534197,3413657606,0⟩,⟨3,190,3,1887772,2094555,0,0,0⟩,⟨0,203,3,2094556,2314187,19515923801,19282007431,0⟩,⟨0,207,3,2314188,2563241,13116919535,12883003165,0⟩,⟨0,211,3,2563242,2830356,0,0,0⟩,⟨0,216,3,2830357,3045453,0,0,0⟩,⟨3,191,2,3045454,3473736,30080688230,29948954102,0⟩,⟨0,169,0,3473737,4770000,0,0,0⟩]
private def mask_Up_8_1_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222750, 28115604, 9668208, 4223388114)
  | 3 => (175088, 20622192, 6927136, 2897866112)
  | 4 => (140882, 15970416, 5032370, 2173309474)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_10 : checkProfileFor 3301 true 10 8 1 ivs_Up_8_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_10) (mask := mask_Up_8_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_244.symm)
    (by intro i hi; unfold mask_Up_8_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_10_3.symm | inr hi => subst hi; exact hst_Up_8_1_10_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_11_0 : statsWU 219 67 32 = (221562, 27854244, 9615386, 4165888914) := by decide +kernel
private theorem hst_Up_8_1_11_3 : statsWU 205 61 32 = (174096, 20417840, 6886960, 2855769600) := by decide +kernel
private theorem hst_Up_8_1_11_4 : statsWU 199 55 28 = (140070, 15808016, 5002732, 2140829474) := by decide +kernel
private def ivs_Up_8_1_11 : List AQInterval := [⟨4,181,3,1423773,1739527,2029098739,1869260981,0⟩,⟨3,187,3,1739528,1925896,3946030501,3758594891,0⟩,⟨3,191,3,1925897,2127757,0,0,0⟩,⟨0,204,3,2127758,2351721,20159419535,19923639250,0⟩,⟨0,207,3,2351722,2602958,3918932377,3692548685,0⟩,⟨0,212,3,2602959,2868710,0,0,0⟩,⟨0,216,3,2868711,3036307,0,0,0⟩,⟨4,187,2,3036308,3393220,16415741766,16308878100,0⟩,⟨0,206,2,3393221,4078727,49817614442,49651362752,0⟩,⟨0,171,0,4078728,4770000,0,0,0⟩]
private def mask_Up_8_1_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (221562, 27854244, 9615386, 4165888914)
  | 3 => (174096, 20417840, 6886960, 2855769600)
  | 4 => (140070, 15808016, 5002732, 2140829474)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_11 : checkProfileFor 3301 true 11 8 1 ivs_Up_8_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_11) (mask := mask_Up_8_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_244.symm)
    (by intro i hi; unfold mask_Up_8_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_11_3.symm | inr hi => subst hi; exact hst_Up_8_1_11_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_12_0 : statsWU 218 67 32 = (220374, 27594072, 9562564, 4108911246) := by decide +kernel
private theorem hst_Up_8_1_12_3 : statsWU 204 61 32 = (173104, 20214480, 6846784, 2814080800) := by decide +kernel
private theorem hst_Up_8_1_12_4 : statsWU 198 55 28 = (139258, 15646428, 4973094, 2108673462) := by decide +kernel
private def ivs_Up_8_1_12 : List AQInterval := [⟨4,183,3,1554844,1803268,0,0,0⟩,⟨3,188,3,1803269,1983135,0,0,0⟩,⟨3,191,3,1983136,2117400,0,0,0⟩,⟨0,203,3,2117401,2290091,19430423801,19196530060,0⟩,⟨0,206,3,2290092,2497685,12351923801,12119903503,0⟩,⟨0,210,3,2497686,2734364,5952919535,5720899237,0⟩,⟨0,214,3,2734365,2949072,0,0,0⟩,⟨0,218,3,2949073,3091512,0,0,0⟩,⟨4,187,2,3091513,3448371,11698245929,11594283539,0⟩,⟨0,206,2,3448372,4099005,42341620150,42179613184,0⟩,⟨0,170,0,4099006,4770000,0,0,0⟩]
private def mask_Up_8_1_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220374, 27594072, 9562564, 4108911246)
  | 3 => (173104, 20214480, 6846784, 2814080800)
  | 4 => (139258, 15646428, 4973094, 2108673462)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_12 : checkProfileFor 3301 true 12 8 1 ivs_Up_8_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_12) (mask := mask_Up_8_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_244.symm)
    (by intro i hi; unfold mask_Up_8_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_12_3.symm | inr hi => subst hi; exact hst_Up_8_1_12_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_13_0 : statsWU 217 67 32 = (219186, 27335088, 9509742, 4052452734) := by decide +kernel
private theorem hst_Up_8_1_13_1 : statsWU 187 65 32 = (174471, 19043332, 7321611, 2446351204) := by decide +kernel
private theorem hst_Up_8_1_13_3 : statsWU 203 61 32 = (172112, 20012112, 6806608, 2772797728) := by decide +kernel
private theorem hst_Up_8_1_13_4 : statsWU 197 55 28 = (138446, 15485652, 4943456, 2076839814) := by decide +kernel
private def ivs_Up_8_1_13 : List AQInterval := [⟨3,190,3,1685915,2025405,4876019495,4683968363,0⟩,⟨3,192,3,2025406,2144859,0,0,0⟩,⟨0,204,3,2144860,2328012,20013919535,19778177759,0⟩,⟨0,207,3,2328013,2533684,12966919535,12733042865,0⟩,⟨0,211,3,2533685,2803248,0,0,0⟩,⟨0,215,3,2803249,2981790,0,0,0⟩,⟨0,218,3,2981791,3080897,0,0,0⟩,⟨4,187,2,3080898,3436286,11698245929,11594283539,0⟩,⟨1,184,2,3436287,3921025,17441696927,17316760630,0⟩,⟨0,168,0,3921026,4770000,0,0,0⟩]
private def mask_Up_8_1_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_8_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (219186, 27335088, 9509742, 4052452734)
  | 1 => (174471, 19043332, 7321611, 2446351204)
  | 3 => (172112, 20012112, 6806608, 2772797728)
  | 4 => (138446, 15485652, 4943456, 2076839814)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_13 : checkProfileFor 3301 true 13 8 1 ivs_Up_8_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_13) (mask := mask_Up_8_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_244.symm)
    (by intro i hi; unfold mask_Up_8_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_13_3.symm | inr hi => subst hi; exact hst_Up_8_1_13_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_14_0 : statsWU 216 67 32 = (217998, 27077292, 9456920, 3996511002) := by decide +kernel
private theorem hst_Up_8_1_14_1 : statsWU 186 65 32 = (173349, 18833518, 7273178, 2407115986) := by decide +kernel
private theorem hst_Up_8_1_14_3 : statsWU 202 61 32 = (171120, 19810736, 6766432, 2731918400) := by decide +kernel
private theorem hst_Up_8_1_14_4 : statsWU 196 55 28 = (137634, 15325688, 4913818, 2045326906) := by decide +kernel
private theorem hst_Up_8_1_14_8 : statsWU 181 50 24 = (105975, 10877400, 3436825, 1340098200) := by decide +kernel
private def ivs_Up_8_1_14 : List AQInterval := [⟨3,192,3,1816986,2133538,0,0,0⟩,⟨0,204,3,2133539,2315702,19913419535,19677704358,0⟩,⟨0,207,3,2315703,2523787,12885919535,12652064303,0⟩,⟨0,210,3,2523788,2743436,0,0,0⟩,⟨0,214,3,2743437,2930040,0,0,0⟩,⟨0,217,3,2930041,3039658,0,0,0⟩,⟨8,176,2,3039659,3302435,6238297609,6156297259,0⟩,⟨4,190,2,3302436,3693823,8572243845,8468281455,0⟩,⟨1,187,2,3693824,4189003,13436694272,13311763930,0⟩,⟨0,169,0,4189004,4770000,0,0,0⟩]
private def mask_Up_8_1_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Up_8_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217998, 27077292, 9456920, 3996511002)
  | 1 => (173349, 18833518, 7273178, 2407115986)
  | 3 => (171120, 19810736, 6766432, 2731918400)
  | 4 => (137634, 15325688, 4913818, 2045326906)
  | 8 => (105975, 10877400, 3436825, 1340098200)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_14 : checkProfileFor 3301 true 14 8 1 ivs_Up_8_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_14) (mask := mask_Up_8_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Up_8_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_14_4.symm | inr hi => subst hi; exact hst_Up_8_1_14_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_15_0 : statsWU 215 67 32 = (216810, 26820684, 9404098, 3941083674) := by decide +kernel
private theorem hst_Up_8_1_15_1 : statsWU 185 65 32 = (172227, 18624826, 7224745, 2368299274) := by decide +kernel
private theorem hst_Up_8_1_15_3 : statsWU 201 61 32 = (170128, 19610352, 6726256, 2691440832) := by decide +kernel
private theorem hst_Up_8_1_15_4 : statsWU 195 55 28 = (136822, 15166536, 4884180, 2014133114) := by decide +kernel
private theorem hst_Up_8_1_15_8 : statsWU 180 50 24 = (105300, 10755225, 3414450, 1317984525) := by decide +kernel
private def ivs_Up_8_1_15 : List AQInterval := [⟨3,195,3,1948057,2189857,0,0,0⟩,⟨0,205,3,2189858,2413562,11531428082,11301324500,0⟩,⟨0,209,3,2413563,2661882,5109923801,4879820219,0⟩,⟨0,213,3,2661883,2876230,0,0,0⟩,⟨0,216,3,2876231,2996514,0,0,0⟩,⟨8,176,2,2996515,3291048,6238297609,6156297259,0⟩,⟨4,190,2,3291049,3682193,8572243845,8468281455,0⟩,⟨1,187,2,3682194,4178203,13405194272,13280272267,0⟩,⟨0,168,0,4178204,4770000,0,0,0⟩]
private def mask_Up_8_1_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Up_8_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216810, 26820684, 9404098, 3941083674)
  | 1 => (172227, 18624826, 7224745, 2368299274)
  | 3 => (170128, 19610352, 6726256, 2691440832)
  | 4 => (136822, 15166536, 4884180, 2014133114)
  | 8 => (105300, 10755225, 3414450, 1317984525)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_15 : checkProfileFor 3301 true 15 8 1 ivs_Up_8_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_15) (mask := mask_Up_8_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Up_8_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_15_4.symm | inr hi => subst hi; exact hst_Up_8_1_15_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_16_0 : statsWU 214 67 32 = (215622, 26565264, 9351276, 3886168374) := by decide +kernel
private theorem hst_Up_8_1_16_1 : statsWU 184 65 32 = (171105, 18417256, 7176312, 2329898824) := by decide +kernel
private theorem hst_Up_8_1_16_3 : statsWU 200 61 32 = (169136, 19410960, 6686080, 2651363040) := by decide +kernel
private theorem hst_Up_8_1_16_4 : statsWU 194 55 28 = (136010, 15008196, 4854542, 1983256814) := by decide +kernel
private theorem hst_Up_8_1_16_8 : statsWU 179 50 24 = (104625, 10633725, 3392075, 1296114525) := by decide +kernel
private def ivs_Up_8_1_16 : List AQInterval := [⟨3,198,3,2079128,2188863,0,0,0⟩,⟨0,205,3,2188864,2401373,11450428082,11220345938,0⟩,⟨0,208,3,2401374,2603655,4403428082,4175211044,0⟩,⟨0,212,3,2603656,2820549,0,0,0⟩,⟨0,216,3,2820550,2985653,0,0,0⟩,⟨8,175,2,2985654,3217599,5828799361,5747602936,0⟩,⟨4,189,2,3217600,3531158,12761741766,12655845192,0⟩,⟨1,185,2,3531159,3948772,18358194272,18231961373,0⟩,⟨1,190,2,3948773,4509391,2294696927,2173769536,0⟩,⟨0,168,0,4509392,4770000,0,0,0⟩]
private def mask_Up_8_1_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Up_8_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215622, 26565264, 9351276, 3886168374)
  | 1 => (171105, 18417256, 7176312, 2329898824)
  | 3 => (169136, 19410960, 6686080, 2651363040)
  | 4 => (136010, 15008196, 4854542, 1983256814)
  | 8 => (104625, 10633725, 3392075, 1296114525)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_16 : checkProfileFor 3301 true 16 8 1 ivs_Up_8_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_16) (mask := mask_Up_8_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Up_8_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_16_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_16_4.symm | inr hi => subst hi; exact hst_Up_8_1_16_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_17_0 : statsWU 213 67 32 = (214434, 26311032, 9298454, 3831762726) := by decide +kernel
private theorem hst_Up_8_1_17_1 : statsWU 183 65 32 = (169983, 18210808, 7127879, 2291912392) := by decide +kernel
private theorem hst_Up_8_1_17_4 : statsWU 193 55 28 = (135198, 14850668, 4824904, 1952696382) := by decide +kernel
private theorem hst_Up_8_1_17_8 : statsWU 178 50 24 = (103950, 10512900, 3369700, 1274486850) := by decide +kernel
private def ivs_Up_8_1_17 : List AQInterval := [⟨0,208,3,2210199,2533392,13103415285,12867815238,0⟩,⟨0,211,3,2533393,2762639,0,0,0⟩,⟨0,215,3,2762640,2937784,0,0,0⟩,⟨0,218,3,2937785,3027573,0,0,0⟩,⟨8,176,2,3027574,3265565,6238297609,6156297259,0⟩,⟨4,189,2,3265566,3592628,8044245929,7941250631,0⟩,⟨1,186,2,3592629,4088563,12296696927,12173122340,0⟩,⟨1,192,2,4088564,4619910,4352691631,4229117044,0⟩,⟨0,168,0,4619911,4770000,0,0,0⟩]
private def mask_Up_8_1_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214434, 26311032, 9298454, 3831762726)
  | 1 => (169983, 18210808, 7127879, 2291912392)
  | 4 => (135198, 14850668, 4824904, 1952696382)
  | 8 => (103950, 10512900, 3369700, 1274486850)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_17 : checkProfileFor 3301 true 17 8 1 ivs_Up_8_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_17) (mask := mask_Up_8_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Up_8_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_17_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_17_4.symm | inr hi => subst hi; exact hst_Up_8_1_17_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_18_0 : statsWU 212 67 32 = (213246, 26057988, 9245632, 3777864354) := by decide +kernel
private theorem hst_Up_8_1_18_1 : statsWU 182 65 32 = (168861, 18005482, 7079446, 2254337734) := by decide +kernel
private theorem hst_Up_8_1_18_4 : statsWU 192 55 28 = (134386, 14693952, 4795266, 1922450194) := by decide +kernel
private theorem hst_Up_8_1_18_8 : statsWU 177 50 24 = (103275, 10392750, 3347325, 1253100150) := by decide +kernel
private def ivs_Up_8_1_18 : List AQInterval := [⟨0,211,3,2341270,2715494,5975415285,5741701782,0⟩,⟨0,214,3,2715495,2885196,0,0,0⟩,⟨0,217,3,2885197,2989120,0,0,0⟩,⟨8,176,2,2989121,3252744,6238297609,6156297259,0⟩,⟨4,189,2,3252745,3579689,8044245929,7941250631,0⟩,⟨1,186,2,3579690,3992828,19196691631,19069188332,0⟩,⟨1,191,2,3992829,4552615,3265194272,3142955987,0⟩,⟨0,218,2,4552616,4770000,10265620150,10112102632,0⟩]
private def mask_Up_8_1_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213246, 26057988, 9245632, 3777864354)
  | 1 => (168861, 18005482, 7079446, 2254337734)
  | 4 => (134386, 14693952, 4795266, 1922450194)
  | 8 => (103275, 10392750, 3347325, 1253100150)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_18 : checkProfileFor 3301 true 18 8 1 ivs_Up_8_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_18) (mask := mask_Up_8_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Up_8_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_18_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_18_4.symm | inr hi => subst hi; exact hst_Up_8_1_18_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_19_0 : statsWU 211 67 32 = (212058, 25806132, 9192810, 3724470882) := by decide +kernel
private theorem hst_Up_8_1_19_1 : statsWU 181 65 32 = (167739, 17801278, 7031013, 2217172606) := by decide +kernel
private theorem hst_Up_8_1_19_3 : statsWU 197 61 32 = (166160, 18818736, 6565552, 2533508480) := by decide +kernel
private theorem hst_Up_8_1_19_4 : statsWU 191 55 28 = (133574, 14538048, 4765628, 1892516626) := by decide +kernel
private theorem hst_Up_8_1_19_8 : statsWU 176 50 24 = (102600, 10273275, 3324950, 1231953075) := by decide +kernel
private def ivs_Up_8_1_19 : List AQInterval := [⟨0,213,3,2472341,2770837,6881406837,6644099690,0⟩,⟨0,215,3,2770838,2911160,0,0,0⟩,⟨0,217,3,2911161,2973627,0,0,0⟩,⟨8,175,2,2973628,3177912,5828799361,5747602936,0⟩,⟨4,188,2,3177913,3427339,12226243845,12121314363,0⟩,⟨3,195,2,3427340,3792401,15175193174,15049366803,0⟩,⟨1,188,2,3792402,4279630,7193696927,7071472934,0⟩,⟨1,194,2,4279631,4770000,0,0,0⟩]
private def mask_Up_8_1_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Up_8_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212058, 25806132, 9192810, 3724470882)
  | 1 => (167739, 17801278, 7031013, 2217172606)
  | 3 => (166160, 18818736, 6565552, 2533508480)
  | 4 => (133574, 14538048, 4765628, 1892516626)
  | 8 => (102600, 10273275, 3324950, 1231953075)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_19 : checkProfileFor 3301 true 19 8 1 ivs_Up_8_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_19) (mask := mask_Up_8_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Up_8_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_19_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_19_4.symm | inr hi => subst hi; exact hst_Up_8_1_19_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_20_0 : statsWU 210 67 32 = (210870, 25555464, 9139988, 3671579934) := by decide +kernel
private theorem hst_Up_8_1_20_1 : statsWU 180 65 32 = (166617, 17598196, 6982580, 2180414764) := by decide +kernel
private theorem hst_Up_8_1_20_4 : statsWU 190 55 28 = (132762, 14382956, 4735990, 1862894054) := by decide +kernel
private theorem hst_Up_8_1_20_8 : statsWU 175 50 24 = (101925, 10154475, 3302575, 1211044275) := by decide +kernel
private def ivs_Up_8_1_20 : List AQInterval := [⟨0,216,3,2603412,2928401,0,0,0⟩,⟨8,175,2,2928402,3162046,5827299361,5746103333,0⟩,⟨4,188,2,3162047,3412542,12224743845,12119814760,0⟩,⟨4,191,2,3412543,3753781,4390245929,4288217723,0⟩,⟨1,188,2,3753782,4190006,14030691631,13904555600,0⟩,⟨1,193,2,4190007,4703568,0,0,0⟩,⟨0,220,2,4703569,4770000,4919620150,4767517540,0⟩]
private def mask_Up_8_1_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210870, 25555464, 9139988, 3671579934)
  | 1 => (166617, 17598196, 6982580, 2180414764)
  | 4 => (132762, 14382956, 4735990, 1862894054)
  | 8 => (101925, 10154475, 3302575, 1211044275)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_20 : checkProfileFor 3301 true 20 8 1 ivs_Up_8_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_20) (mask := mask_Up_8_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Up_8_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_20_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_20_4.symm | inr hi => subst hi; exact hst_Up_8_1_20_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_21_0 : statsWU 209 67 32 = (209682, 25305984, 9087166, 3619189134) := by decide +kernel
private theorem hst_Up_8_1_21_1 : statsWU 179 65 32 = (165495, 17396236, 6934147, 2144061964) := by decide +kernel
private theorem hst_Up_8_1_21_4 : statsWU 189 55 28 = (131950, 14228676, 4706352, 1833580854) := by decide +kernel
private theorem hst_Up_8_1_21_8 : statsWU 174 50 24 = (101250, 10036350, 3280200, 1190372400) := by decide +kernel
private def ivs_Up_8_1_21 : List AQInterval := [⟨0,218,3,2734483,2936901,0,0,0⟩,⟨8,175,2,2936902,3146497,5822799361,5741604524,0⟩,⟨4,188,2,3146498,3398012,12220243845,12115315951,0⟩,⟨4,191,2,3398013,3672067,9101741766,8996813872,0⟩,⟨1,187,2,3672068,4113741,12943194272,12818394543,0⟩,⟨1,192,2,4113742,4583605,4049691631,3926197238,0⟩,⟨0,218,2,4583606,4770000,10265620150,10112102632,0⟩]
private def mask_Up_8_1_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209682, 25305984, 9087166, 3619189134)
  | 1 => (165495, 17396236, 6934147, 2144061964)
  | 4 => (131950, 14228676, 4706352, 1833580854)
  | 8 => (101250, 10036350, 3280200, 1190372400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_21 : checkProfileFor 3301 true 21 8 1 ivs_Up_8_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_21) (mask := mask_Up_8_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Up_8_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_21_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_21_4.symm | inr hi => subst hi; exact hst_Up_8_1_21_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_22_0 : statsWU 208 67 32 = (208494, 25057692, 9034344, 3567296106) := by decide +kernel
private theorem hst_Up_8_1_22_1 : statsWU 178 65 32 = (164373, 17195398, 6885714, 2108111962) := by decide +kernel
private theorem hst_Up_8_1_22_4 : statsWU 188 55 28 = (131138, 14075208, 4676714, 1804575402) := by decide +kernel
private theorem hst_Up_8_1_22_8 : statsWU 173 50 24 = (100575, 9918900, 3257825, 1169936100) := by decide +kernel
private def ivs_Up_8_1_22 : List AQInterval := [⟨0,220,3,2865554,2937732,0,0,0⟩,⟨8,175,2,2937733,3131266,5813799361,5732606906,0⟩,⟨8,177,2,3131267,3330061,2785299361,2704908449,0⟩,⟨4,190,2,3330062,3598079,8566243845,8462283043,0⟩,⟨1,186,2,3598080,4029991,11876696927,11753233500,0⟩,⟨1,191,2,4029992,4515514,2962194272,2840036181,0⟩,⟨0,217,2,4515515,4770000,9221623018,9069520408,0⟩]
private def mask_Up_8_1_22 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208494, 25057692, 9034344, 3567296106)
  | 1 => (164373, 17195398, 6885714, 2108111962)
  | 4 => (131138, 14075208, 4676714, 1804575402)
  | 8 => (100575, 9918900, 3257825, 1169936100)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_22 : checkProfileFor 3301 true 22 8 1 ivs_Up_8_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_22) (mask := mask_Up_8_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Up_8_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_22_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_22_4.symm | inr hi => subst hi; exact hst_Up_8_1_22_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_23_1 : statsWU 177 65 32 = (163251, 16995682, 6837281, 2072562514) := by decide +kernel
private theorem hst_Up_8_1_23_3 : statsWU 193 61 32 = (162192, 18042992, 6404848, 2381845568) := by decide +kernel
private theorem hst_Up_8_1_23_6 : statsWU 232 74 37 = (283024, 37893087, 13569306, 6013329703) := by decide +kernel
private theorem hst_Up_8_1_23_13 : statsWU 207 72 33 = (233920, 28265220, 10842940, 4018776540) := by decide +kernel
private def ivs_Up_8_1_23 : List AQInterval := [⟨6,239,3,2996625,3343235,5859716484,5547109553,0⟩,⟨6,242,3,3343236,3496109,0,0,0⟩,⟨6,245,3,3496110,3595918,0,0,0⟩,⟨3,197,2,3595919,3960117,10682693174,10558055818,0⟩,⟨1,190,2,3960118,4441464,1895696927,1774875138,0⟩,⟨13,217,2,4441465,4770000,27793078054,27618209479,0⟩]
private def mask_Up_8_1_23 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 6) || ((i == 13))))
private def pSt_Up_8_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163251, 16995682, 6837281, 2072562514)
  | 3 => (162192, 18042992, 6404848, 2381845568)
  | 6 => (283024, 37893087, 13569306, 6013329703)
  | 13 => (233920, 28265220, 10842940, 4018776540)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_23 : checkProfileFor 3301 true 23 8 1 ivs_Up_8_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_23) (mask := mask_Up_8_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_134.symm | inr hi => subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Up_8_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_23_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_23_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_23_6.symm | inr hi => subst hi; exact hst_Up_8_1_23_13.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_24_1 : statsWU 176 65 32 = (162129, 16797088, 6788848, 2037411376) := by decide +kernel
private theorem hst_Up_8_1_24_3 : statsWU 192 61 32 = (161200, 17851536, 6364672, 2344894560) := by decide +kernel
private theorem hst_Up_8_1_24_6 : statsWU 231 74 37 = (281580, 37558079, 13498303, 5935607847) := by decide +kernel
private theorem hst_Up_8_1_24_13 : statsWU 206 72 33 = (232560, 27983700, 10778085, 3960501900) := by decide +kernel
private def ivs_Up_8_1_24 : List AQInterval := [⟨6,242,3,3127696,3483323,0,0,0⟩,⟨6,245,3,3483324,3579042,0,0,0⟩,⟨3,197,2,3579043,3872186,16508688230,16380546158,0⟩,⟨1,189,2,3872187,4294590,7600194272,7476808657,0⟩,⟨1,194,2,4294591,4730973,0,0,0⟩,⟨13,220,2,4730974,4770000,14309581224,14139539772,0⟩]
private def mask_Up_8_1_24 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 6) || ((i == 13))))
private def pSt_Up_8_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162129, 16797088, 6788848, 2037411376)
  | 3 => (161200, 17851536, 6364672, 2344894560)
  | 6 => (281580, 37558079, 13498303, 5935607847)
  | 13 => (232560, 27983700, 10778085, 3960501900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_24 : checkProfileFor 3301 true 24 8 1 ivs_Up_8_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_24) (mask := mask_Up_8_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_134.symm | inr hi => subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Up_8_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_24_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_24_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_24_6.symm | inr hi => subst hi; exact hst_Up_8_1_24_13.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_25_1 : statsWU 175 65 32 = (161007, 16599616, 6740415, 2002656304) := by decide +kernel
private theorem hst_Up_8_1_25_3 : statsWU 191 61 32 = (160208, 17661072, 6324496, 2308325472) := by decide +kernel
private theorem hst_Up_8_1_25_6 : statsWU 230 74 37 = (280136, 37224515, 13427300, 5858554563) := by decide +kernel
private theorem hst_Up_8_1_25_13 : statsWU 205 72 33 = (231200, 27703540, 10713230, 3902788940) := by decide +kernel
private def ivs_Up_8_1_25 : List AQInterval := [⟨6,245,3,3258767,3559909,0,0,0⟩,⟨3,197,2,3559910,3859264,16441188230,16313064023,0⟩,⟨1,189,2,3859265,4283605,7420194272,7296856297,0⟩,⟨1,194,2,4283606,4719245,0,0,0⟩,⟨13,220,2,4719246,4770000,14255581224,14085554064,0⟩]
private def mask_Up_8_1_25 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 6) || ((i == 13))))
private def pSt_Up_8_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161007, 16599616, 6740415, 2002656304)
  | 3 => (160208, 17661072, 6324496, 2308325472)
  | 6 => (280136, 37224515, 13427300, 5858554563)
  | 13 => (231200, 27703540, 10713230, 3902788940)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_25 : checkProfileFor 3301 true 25 8 1 ivs_Up_8_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_25) (mask := mask_Up_8_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_134.symm | inr hi => subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Up_8_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_25_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_25_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_25_6.symm | inr hi => subst hi; exact hst_Up_8_1_25_13.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_26_1 : statsWU 174 65 32 = (159885, 16403266, 6691982, 1968295054) := by decide +kernel
private theorem hst_Up_8_1_26_3 : statsWU 190 61 32 = (159216, 17471600, 6284320, 2272136320) := by decide +kernel
private theorem hst_Up_8_1_26_6 : statsWU 229 74 37 = (278692, 36892395, 13356297, 5782166963) := by decide +kernel
private theorem hst_Up_8_1_26_13 : statsWU 204 72 33 = (229840, 27424740, 10648375, 3845634940) := by decide +kernel
private def ivs_Up_8_1_26 : List AQInterval := [⟨6,247,3,3389838,3554060,0,0,0⟩,⟨3,197,2,3554061,3846172,16358688230,16230585858,0⟩,⟨1,189,2,3846173,4272547,7216194272,7092910289,0⟩,⟨1,194,2,4272548,4707242,0,0,0⟩,⟨13,220,2,4707243,4770000,14188081224,14018071929,0⟩]
private def mask_Up_8_1_26 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 6) || ((i == 13))))
private def pSt_Up_8_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (159885, 16403266, 6691982, 1968295054)
  | 3 => (159216, 17471600, 6284320, 2272136320)
  | 6 => (278692, 36892395, 13356297, 5782166963)
  | 13 => (229840, 27424740, 10648375, 3845634940)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_26 : checkProfileFor 3301 true 26 8 1 ivs_Up_8_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_26) (mask := mask_Up_8_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_134.symm | inr hi => subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Up_8_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_26_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_26_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_26_6.symm | inr hi => subst hi; exact hst_Up_8_1_26_13.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_27_1 : statsWU 173 65 32 = (158763, 16208038, 6643549, 1934325382) := by decide +kernel
private theorem hst_Up_8_1_27_4 : statsWU 183 55 28 = (127078, 13320048, 4528524, 1664107522) := by decide +kernel
private theorem hst_Up_8_1_27_13 : statsWU 203 72 33 = (228480, 27147300, 10583520, 3789037180) := by decide +kernel
private def ivs_Up_8_1_27 : List AQInterval := [⟨4,193,2,3520909,3789760,5327741766,5223812724,0⟩,⟨1,188,2,3789761,4190044,6149696927,6027749246,0⟩,⟨1,193,2,4190045,4627639,0,0,0⟩,⟨13,219,2,4627640,4770000,21374578054,21201408242,0⟩]
private def mask_Up_8_1_27 (i : Nat) : Bool := (i == 1) || ((i == 4) || ((i == 13)))
private def pSt_Up_8_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (158763, 16208038, 6643549, 1934325382)
  | 4 => (127078, 13320048, 4528524, 1664107522)
  | 13 => (228480, 27147300, 10583520, 3789037180)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_27 : checkProfileFor 3301 true 27 8 1 ivs_Up_8_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_27) (mask := mask_Up_8_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Up_8_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_27_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_27_4.symm | inr hi => subst hi; exact hst_Up_8_1_27_13.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_28_0 : statsWU 202 67 32 = (201366, 23592888, 8717412, 3266258094) := by decide +kernel
private theorem hst_Up_8_1_28_1 : statsWU 172 65 32 = (157641, 16013932, 6595116, 1900745044) := by decide +kernel
private theorem hst_Up_8_1_28_3 : statsWU 188 61 32 = (157232, 17095632, 6203968, 2200889888) := by decide +kernel
private def ivs_Up_8_1_28 : List AQInterval := [⟨3,199,2,3651980,4039956,11795688230,11668793532,0⟩,⟨1,191,2,4039957,4455523,1937694272,1815807332,0⟩,⟨0,217,2,4455524,4770000,16421617291,16265335462,0⟩]
private def mask_Up_8_1_28 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Up_8_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201366, 23592888, 8717412, 3266258094)
  | 1 => (157641, 16013932, 6595116, 1900745044)
  | 3 => (157232, 17095632, 6203968, 2200889888)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_28 : checkProfileFor 3301 true 28 8 1 ivs_Up_8_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_28) (mask := mask_Up_8_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => subst hi; exact hyWU_210.symm)
    (by intro i hi; unfold mask_Up_8_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_28_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_1_28_1.symm | inr hi => subst hi; exact hst_Up_8_1_28_3.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_29_0 : statsWU 201 67 32 = (200178, 23352912, 8664590, 3217782942) := by decide +kernel
private theorem hst_Up_8_1_29_1 : statsWU 171 65 32 = (156519, 15820948, 6546683, 1867551796) := by decide +kernel
private def ivs_Up_8_1_29 : List AQInterval := [⟨1,189,2,3783051,4236290,6445194272,6322114347,0⟩,⟨1,194,2,4236291,4667349,0,0,0⟩,⟨0,219,2,4667350,4770000,3791623018,3640957548,0⟩]
private def mask_Up_8_1_29 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_8_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200178, 23352912, 8664590, 3217782942)
  | 1 => (156519, 15820948, 6546683, 1867551796)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_29 : checkProfileFor 3301 true 29 8 1 ivs_Up_8_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_29) (mask := mask_Up_8_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_184.symm)
    (by intro i hi; unfold mask_Up_8_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_29_0.symm | inr hi => subst hi; exact hst_Up_8_1_29_1.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_30_0 : statsWU 200 67 32 = (198990, 23114124, 8611768, 3169786554) := by decide +kernel
private theorem hst_Up_8_1_30_1 : statsWU 170 65 32 = (155397, 15629086, 6498250, 1834743394) := by decide +kernel
private def ivs_Up_8_1_30 : List AQInterval := [⟨1,191,2,3914122,4349274,7600189004,7474711993,0⟩,⟨1,195,2,4349275,4715792,0,0,0⟩,⟨0,220,2,4715793,4770000,4739620150,4587565180,0⟩]
private def mask_Up_8_1_30 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_8_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198990, 23114124, 8611768, 3169786554)
  | 1 => (155397, 15629086, 6498250, 1834743394)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_30 : checkProfileFor 3301 true 30 8 1 ivs_Up_8_1_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_30) (mask := mask_Up_8_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_184.symm)
    (by intro i hi; unfold mask_Up_8_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_30_0.symm | inr hi => subst hi; exact hst_Up_8_1_30_1.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_31_0 : statsWU 199 67 32 = (197802, 22876524, 8558946, 3122266554) := by decide +kernel
private theorem hst_Up_8_1_31_1 : statsWU 169 65 32 = (154275, 15438346, 6449817, 1802317594) := by decide +kernel
private def ivs_Up_8_1_31 : List AQInterval := [⟨1,193,2,4045193,4540285,2551189004,2427048295,0⟩,⟨0,218,2,4540286,4770000,9935620150,9782189972,0⟩]
private def mask_Up_8_1_31 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_8_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (197802, 22876524, 8558946, 3122266554)
  | 1 => (154275, 15438346, 6449817, 1802317594)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_31 : checkProfileFor 3301 true 31 8 1 ivs_Up_8_1_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_31) (mask := mask_Up_8_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_184.symm)
    (by intro i hi; unfold mask_Up_8_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_31_0.symm | inr hi => subst hi; exact hst_Up_8_1_31_1.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_32_0 : statsWU 198 67 32 = (196614, 22640112, 8506124, 3075220566) := by decide +kernel
private theorem hst_Up_8_1_32_1 : statsWU 168 65 32 = (153153, 15248728, 6401384, 1770272152) := by decide +kernel
private def ivs_Up_8_1_32 : List AQInterval := [⟨1,195,2,4176264,4679746,0,0,0⟩,⟨0,219,2,4679747,4770000,3628123018,3477500821,0⟩]
private def mask_Up_8_1_32 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_8_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (196614, 22640112, 8506124, 3075220566)
  | 1 => (153153, 15248728, 6401384, 1770272152)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_32 : checkProfileFor 3301 true 32 8 1 ivs_Up_8_1_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_32) (mask := mask_Up_8_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_184.symm)
    (by intro i hi; unfold mask_Up_8_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_1_32_0.symm | inr hi => subst hi; exact hst_Up_8_1_32_1.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_33_1 : statsWU 167 65 32 = (152031, 15060232, 6352951, 1738604824) := by decide +kernel
private def ivs_Up_8_1_33 : List AQInterval := [⟨1,197,2,4307335,4770000,0,0,0⟩]
private def mask_Up_8_1_33 (i : Nat) : Bool := (i == 1)
private def pSt_Up_8_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (152031, 15060232, 6352951, 1738604824)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_33 : checkProfileFor 3301 true 33 8 1 ivs_Up_8_1_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_33) (mask := mask_Up_8_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_184.symm)
    (by intro i hi; unfold mask_Up_8_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_8_1_33_1.symm)
    (by decide +kernel)

private theorem hst_Up_8_1_34_0 : statsWU 196 67 32 = (194238, 22170852, 8400480, 2982541122) := by decide +kernel
private def ivs_Up_8_1_34 : List AQInterval := [⟨0,217,2,4438406,4770000,15649117291,15493039917,0⟩]
private def mask_Up_8_1_34 (i : Nat) : Bool := (i == 0)
private def pSt_Up_8_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (194238, 22170852, 8400480, 2982541122)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_1_34 : checkProfileFor 3301 true 34 8 1 ivs_Up_8_1_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_1) (ySt := yStLit) (pSt := pSt_Up_8_1_34) (mask := mask_Up_8_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Up_8_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_8_1_34_0.symm)
    (by decide +kernel)

theorem groupUp_8_1_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 8 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_Up_8_1_7, hpr_Up_8_1_7⟩
  | 8 => exact ⟨ivs_Up_8_1_8, hpr_Up_8_1_8⟩
  | 9 => exact ⟨ivs_Up_8_1_9, hpr_Up_8_1_9⟩
  | 10 => exact ⟨ivs_Up_8_1_10, hpr_Up_8_1_10⟩
  | 11 => exact ⟨ivs_Up_8_1_11, hpr_Up_8_1_11⟩
  | 12 => exact ⟨ivs_Up_8_1_12, hpr_Up_8_1_12⟩
  | 13 => exact ⟨ivs_Up_8_1_13, hpr_Up_8_1_13⟩
  | 14 => exact ⟨ivs_Up_8_1_14, hpr_Up_8_1_14⟩
  | 15 => exact ⟨ivs_Up_8_1_15, hpr_Up_8_1_15⟩
  | 16 => exact ⟨ivs_Up_8_1_16, hpr_Up_8_1_16⟩
  | 17 => exact ⟨ivs_Up_8_1_17, hpr_Up_8_1_17⟩
  | 18 => exact ⟨ivs_Up_8_1_18, hpr_Up_8_1_18⟩
  | 19 => exact ⟨ivs_Up_8_1_19, hpr_Up_8_1_19⟩
  | 20 => exact ⟨ivs_Up_8_1_20, hpr_Up_8_1_20⟩
  | 21 => exact ⟨ivs_Up_8_1_21, hpr_Up_8_1_21⟩
  | 22 => exact ⟨ivs_Up_8_1_22, hpr_Up_8_1_22⟩
  | 23 => exact ⟨ivs_Up_8_1_23, hpr_Up_8_1_23⟩
  | 24 => exact ⟨ivs_Up_8_1_24, hpr_Up_8_1_24⟩
  | 25 => exact ⟨ivs_Up_8_1_25, hpr_Up_8_1_25⟩
  | 26 => exact ⟨ivs_Up_8_1_26, hpr_Up_8_1_26⟩
  | 27 => exact ⟨ivs_Up_8_1_27, hpr_Up_8_1_27⟩
  | 28 => exact ⟨ivs_Up_8_1_28, hpr_Up_8_1_28⟩
  | 29 => exact ⟨ivs_Up_8_1_29, hpr_Up_8_1_29⟩
  | 30 => exact ⟨ivs_Up_8_1_30, hpr_Up_8_1_30⟩
  | 31 => exact ⟨ivs_Up_8_1_31, hpr_Up_8_1_31⟩
  | 32 => exact ⟨ivs_Up_8_1_32, hpr_Up_8_1_32⟩
  | 33 => exact ⟨ivs_Up_8_1_33, hpr_Up_8_1_33⟩
  | 34 => exact ⟨ivs_Up_8_1_34, hpr_Up_8_1_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
