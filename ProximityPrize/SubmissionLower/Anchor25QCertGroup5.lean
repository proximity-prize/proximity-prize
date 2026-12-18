import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Lo_8_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (yB172, yT172)
  | 5 => (yB244, yT244)
  | 7 => (yB198, yT198)
  | 9 => (yB271, yT271)
  | 11 => (yB271, yT271)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo_8_1_7_2 : statsWU 210 67 33 = (211225, 25598685, 9163595, 3677774135) := by decide +kernel
private theorem hst_Lo_8_1_7_5 : statsWU 203 55 28 = (143318, 16462488, 5121284, 2272709642) := by decide +kernel
private theorem hst_Lo_8_1_7_7 : statsWU 203 63 30 = (181815, 21224925, 7413030, 2944583515) := by decide +kernel
private def ivs_Lo_8_1_7 : List AQInterval := [⟨5,172,3,904739,1307263,29935607990,29777008872,0⟩,⟨5,176,3,1307264,1562084,2883614209,2730168945,0⟩,⟨5,180,3,1562085,1732770,0,0,0⟩,⟨5,183,3,1732771,1829597,0,0,0⟩,⟨7,185,3,1829598,1988655,25739534264,25552082377,0⟩,⟨7,188,3,1988656,2187959,8919534264,8733751762,0⟩,⟨2,196,3,2187960,2375900,12051465154,11837935131,0⟩,⟨2,199,3,2375901,2549266,0,0,0⟩,⟨2,202,3,2549267,2691160,0,0,0⟩,⟨2,160,0,2691161,3970000,0,0,0⟩]
private def mask_Lo_8_1_7 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_8_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (211225, 25598685, 9163595, 3677774135)
  | 5 => (143318, 16462488, 5121284, 2272709642)
  | 7 => (181815, 21224925, 7413030, 2944583515)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_7 : checkProfileFor 2550 false 7 8 1 ivs_Lo_8_1_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_7) (mask := mask_Lo_8_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_198.symm)
    (by intro i hi; unfold mask_Lo_8_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_7_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_7_5.symm | inr hi => subst hi; exact hst_Lo_8_1_7_7.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_8_2 : statsWU 209 67 33 = (210035, 25348785, 9110640, 3625295135) := by decide +kernel
private theorem hst_Lo_8_1_8_5 : statsWU 202 55 28 = (142506, 16297652, 5091646, 2239247934) := by decide +kernel
private theorem hst_Lo_8_1_8_7 : statsWU 202 63 30 = (180761, 21010963, 7368979, 2901149229) := by decide +kernel
private def ivs_Lo_8_1_8 : List AQInterval := [⟨5,174,3,1035810,1386681,30995601811,30834444425,0⟩,⟨5,177,3,1386682,1603453,3415611095,3260876772,0⟩,⟨5,181,3,1603454,1766260,0,0,0⟩,⟨5,184,3,1766261,1850902,0,0,0⟩,⟨7,185,3,1850903,1984163,25671534264,25484089126,0⟩,⟨7,188,3,1984164,2184303,8875534264,8689756129,0⟩,⟨2,196,3,2184304,2371513,11983465154,11769941880,0⟩,⟨2,199,3,2371514,2545309,0,0,0⟩,⟨2,202,3,2545310,2687343,0,0,0⟩,⟨2,205,3,2687344,2793440,0,0,0⟩,⟨5,185,2,2793441,3188039,53519741766,53411911008,0⟩,⟨2,161,0,3188040,3970000,0,0,0⟩]
private def mask_Lo_8_1_8 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_8_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (210035, 25348785, 9110640, 3625295135)
  | 5 => (142506, 16297652, 5091646, 2239247934)
  | 7 => (180761, 21010963, 7368979, 2901149229)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_8 : checkProfileFor 2550 false 8 8 1 ivs_Lo_8_1_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_8) (mask := mask_Lo_8_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_198.symm)
    (by intro i hi; unfold mask_Lo_8_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_8_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_8_5.symm | inr hi => subst hi; exact hst_Lo_8_1_8_7.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_9_2 : statsWU 208 67 33 = (208845, 25100075, 9057685, 3573314745) := by decide +kernel
private theorem hst_Lo_8_1_9_5 : statsWU 201 55 28 = (141694, 16133628, 5062008, 2206115086) := by decide +kernel
private theorem hst_Lo_8_1_9_7 : statsWU 201 63 30 = (179707, 20798055, 7324928, 2858141813) := by decide +kernel
private def ivs_Lo_8_1_9 : List AQInterval := [⟨5,176,3,1166881,1517042,17443604895,17285016893,0⟩,⟨5,180,3,1517043,1728843,0,0,0⟩,⟨5,183,3,1728844,1824861,0,0,0⟩,⟨7,185,3,1824862,1978458,25575534264,25388098654,0⟩,⟨7,188,3,1978459,2179898,8807534264,8621762878,0⟩,⟨2,196,3,2179899,2367167,11887465154,11673951408,0⟩,⟨2,199,3,2367168,2541043,0,0,0⟩,⟨2,202,3,2541044,2683428,0,0,0⟩,⟨2,205,3,2683429,2788930,0,0,0⟩,⟨5,185,2,2788931,3126376,53519741766,53411911008,0⟩,⟨2,160,0,3126377,3970000,0,0,0⟩]
private def mask_Lo_8_1_9 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_8_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (208845, 25100075, 9057685, 3573314745)
  | 5 => (141694, 16133628, 5062008, 2206115086)
  | 7 => (179707, 20798055, 7324928, 2858141813)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_9 : checkProfileFor 2550 false 9 8 1 ivs_Lo_8_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_9) (mask := mask_Lo_8_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_198.symm)
    (by intro i hi; unfold mask_Lo_8_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_9_5.symm | inr hi => subst hi; exact hst_Lo_8_1_9_7.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_10_2 : statsWU 207 67 33 = (207655, 24852555, 9004730, 3521830585) := by decide +kernel
private theorem hst_Lo_8_1_10_5 : statsWU 200 55 28 = (140882, 15970416, 5032370, 2173309474) := by decide +kernel
private theorem hst_Lo_8_1_10_7 : statsWU 200 63 30 = (178653, 20586201, 7280877, 2815559159) := by decide +kernel
private theorem hst_Lo_8_1_10_11 : statsWU 170 50 24 = (98550, 9570600, 3190700, 1110027150) := by decide +kernel
private def ivs_Lo_8_1_10 : List AQInterval := [⟨5,179,3,1297952,1677973,4451604895,4294306349,0⟩,⟨5,182,3,1677974,1793532,0,0,0⟩,⟨5,185,3,1793533,1861630,0,0,0⟩,⟨7,186,3,1861631,2028989,26935530464,26746451274,0⟩,⟨7,188,3,2028990,2175461,8711534264,8525772406,0⟩,⟨7,191,3,2175462,2338222,0,0,0⟩,⟨2,199,3,2338223,2536728,0,0,0⟩,⟨2,202,3,2536729,2678933,0,0,0⟩,⟨2,205,3,2678934,2784302,0,0,0⟩,⟨11,163,2,2784303,3014806,13911817178,13837856078,0⟩,⟨5,187,2,3014807,3299188,43775741766,43668878100,0⟩,⟨2,160,0,3299189,3970000,0,0,0⟩]
private def mask_Lo_8_1_10 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 11))))
private def pSt_Lo_8_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (207655, 24852555, 9004730, 3521830585)
  | 5 => (140882, 15970416, 5032370, 2173309474)
  | 7 => (178653, 20586201, 7280877, 2815559159)
  | 11 => (98550, 9570600, 3190700, 1110027150)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_10 : checkProfileFor 2550 false 10 8 1 ivs_Lo_8_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_10) (mask := mask_Lo_8_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Lo_8_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_10_7.symm | inr hi => subst hi; exact hst_Lo_8_1_10_11.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_11_2 : statsWU 206 67 33 = (206465, 24606225, 8951775, 3470840275) := by decide +kernel
private theorem hst_Lo_8_1_11_5 : statsWU 199 55 28 = (140070, 15808016, 5002732, 2140829474) := by decide +kernel
private theorem hst_Lo_8_1_11_7 : statsWU 199 63 30 = (177599, 20375401, 7236826, 2773399159) := by decide +kernel
private theorem hst_Lo_8_1_11_11 : statsWU 169 50 24 = (97875, 9455850, 3168325, 1090519650) := by decide +kernel
private def ivs_Lo_8_1_11 : List AQInterval := [⟨5,181,3,1429023,1740749,5411598739,5251760981,0⟩,⟨5,184,3,1740750,1842215,0,0,0⟩,⟨7,185,3,1842216,1966661,25271534264,25084128826,0⟩,⟨7,187,3,1966662,2072771,28183526681,27992821776,0⟩,⟨7,189,3,2072772,2220854,10071530464,9884125026,0⟩,⟨2,197,3,2220855,2409797,13451460915,13236109059,0⟩,⟨2,200,3,2409798,2582156,0,0,0⟩,⟨2,203,3,2582157,2714941,0,0,0⟩,⟨2,205,3,2714942,2778684,0,0,0⟩,⟨11,163,2,2778685,3010203,13911817178,13837856078,0⟩,⟨11,166,2,3010204,3253152,7031815458,6957854358,0⟩,⟨2,195,2,3253153,3738228,100219644851,100068703863,0⟩,⟨2,161,0,3738229,3970000,0,0,0⟩]
private def mask_Lo_8_1_11 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 11))))
private def pSt_Lo_8_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (206465, 24606225, 8951775, 3470840275)
  | 5 => (140070, 15808016, 5002732, 2140829474)
  | 7 => (177599, 20375401, 7236826, 2773399159)
  | 11 => (97875, 9455850, 3168325, 1090519650)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_11 : checkProfileFor 2550 false 11 8 1 ivs_Lo_8_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_11) (mask := mask_Lo_8_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Lo_8_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_11_7.symm | inr hi => subst hi; exact hst_Lo_8_1_11_11.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_12_2 : statsWU 205 67 33 = (205275, 24361085, 8898820, 3420341435) := by decide +kernel
private theorem hst_Lo_8_1_12_5 : statsWU 198 55 28 = (139258, 15646428, 4973094, 2108673462) := by decide +kernel
private theorem hst_Lo_8_1_12_7 : statsWU 198 63 30 = (176545, 20165655, 7192775, 2731659705) := by decide +kernel
private theorem hst_Lo_8_1_12_9 : statsWU 183 50 24 = (107325, 11123775, 3481575, 1385061975) := by decide +kernel
private def ivs_Lo_8_1_12 : List AQInterval := [⟨5,183,3,1560094,1816316,0,0,0⟩,⟨5,185,3,1816317,1853640,0,0,0⟩,⟨7,185,3,1853641,1960683,25055534264,24868150264,0⟩,⟨7,187,3,1960684,2067596,27859526681,27668853933,0⟩,⟨7,189,3,2067597,2216578,9855530464,9668146464,0⟩,⟨2,197,3,2216579,2405605,13183460915,12968135658,0⟩,⟨2,200,3,2405606,2577430,0,0,0⟩,⟨2,203,3,2577431,2710252,0,0,0⟩,⟨2,205,3,2710253,2772444,0,0,0⟩,⟨9,174,2,2772445,3036121,24735797609,24652993334,0⟩,⟨9,177,2,3036122,3280170,17747795862,17664991587,0⟩,⟨5,190,2,3280171,3588777,22859743845,22755781455,0⟩,⟨2,159,0,3588778,3970000,0,0,0⟩]
private def mask_Lo_8_1_12 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_8_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (205275, 24361085, 8898820, 3420341435)
  | 5 => (139258, 15646428, 4973094, 2108673462)
  | 7 => (176545, 20165655, 7192775, 2731659705)
  | 9 => (107325, 11123775, 3481575, 1385061975)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_12 : checkProfileFor 2550 false 12 8 1 ivs_Lo_8_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_12) (mask := mask_Lo_8_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Lo_8_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_12_7.symm | inr hi => subst hi; exact hst_Lo_8_1_12_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_13_2 : statsWU 204 67 33 = (204085, 24117135, 8845865, 3370331685) := by decide +kernel
private theorem hst_Lo_8_1_13_5 : statsWU 197 55 28 = (138446, 15485652, 4943456, 2076839814) := by decide +kernel
private theorem hst_Lo_8_1_13_7 : statsWU 197 63 30 = (175491, 19956963, 7148724, 2690338689) := by decide +kernel
private theorem hst_Lo_8_1_13_9 : statsWU 182 50 24 = (106650, 11000250, 3459200, 1362456900) := by decide +kernel
private theorem hst_Lo_8_1_13_11 : statsWU 167 50 24 = (96525, 9228375, 3123575, 1052189775) := by decide +kernel
private def ivs_Lo_8_1_13 : List AQInterval := [⟨5,185,3,1691165,1849187,0,0,0⟩,⟨7,185,3,1849188,1954576,24787534264,24600176863,0⟩,⟨7,187,3,1954577,2062172,27475526681,27284892045,0⟩,⟨7,189,3,2062173,2212247,9587530464,9400173063,0⟩,⟨2,197,3,2212248,2401344,12859460915,12644167815,0⟩,⟨2,200,3,2401345,2572505,0,0,0⟩,⟨2,203,3,2572506,2704270,0,0,0⟩,⟨2,205,3,2704271,2765892,0,0,0⟩,⟨11,163,2,2765893,3001238,13911817178,13837856078,0⟩,⟨9,176,2,3001239,3222171,16635797609,16553797259,0⟩,⟨5,189,2,3222172,3452634,34031741766,33925845192,0⟩,⟨5,192,2,3452635,3771137,13115743845,13012748547,0⟩,⟨2,159,0,3771138,3970000,0,0,0⟩]
private def mask_Lo_8_1_13 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9) || ((i == 11)))))
private def pSt_Lo_8_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (204085, 24117135, 8845865, 3370331685)
  | 5 => (138446, 15485652, 4943456, 2076839814)
  | 7 => (175491, 19956963, 7148724, 2690338689)
  | 9 => (106650, 11000250, 3459200, 1362456900)
  | 11 => (96525, 9228375, 3123575, 1052189775)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_13 : checkProfileFor 2550 false 13 8 1 ivs_Lo_8_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_13) (mask := mask_Lo_8_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_271.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Lo_8_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_13_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_13_9.symm | inr hi => subst hi; exact hst_Lo_8_1_13_11.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_14_2 : statsWU 203 67 33 = (202895, 23874375, 8792910, 3320808645) := by decide +kernel
private theorem hst_Lo_8_1_14_5 : statsWU 196 55 28 = (137634, 15325688, 4913818, 2045326906) := by decide +kernel
private theorem hst_Lo_8_1_14_7 : statsWU 196 63 30 = (174437, 19749325, 7104673, 2649434003) := by decide +kernel
private theorem hst_Lo_8_1_14_9 : statsWU 181 50 24 = (105975, 10877400, 3436825, 1340098200) := by decide +kernel
private theorem hst_Lo_8_1_14_11 : statsWU 166 50 24 = (95850, 9115650, 3101200, 1033364700) := by decide +kernel
private def ivs_Lo_8_1_14 : List AQInterval := [⟨7,188,3,1822236,2099351,28303522916,28111311396,0⟩,⟨7,190,3,2099352,2252443,10611526681,10422565797,0⟩,⟨2,197,3,2252444,2396971,12475460915,12260205927,0⟩,⟨2,200,3,2396972,2567334,0,0,0⟩,⟨2,203,3,2567335,2697880,0,0,0⟩,⟨2,205,3,2697881,2758969,0,0,0⟩,⟨11,163,2,2758970,2996889,13907817178,13833856475,0⟩,⟨9,176,2,2996890,3218050,16635797609,16553797259,0⟩,⟨5,189,2,3218051,3448085,34031741766,33925845192,0⟩,⟨5,192,2,3448086,3767508,13115743845,13012748547,0⟩,⟨2,201,2,3767509,3970000,57379644851,57232955733,0⟩]
private def mask_Lo_8_1_14 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9) || ((i == 11)))))
private def pSt_Lo_8_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (202895, 23874375, 8792910, 3320808645)
  | 5 => (137634, 15325688, 4913818, 2045326906)
  | 7 => (174437, 19749325, 7104673, 2649434003)
  | 9 => (105975, 10877400, 3436825, 1340098200)
  | 11 => (95850, 9115650, 3101200, 1033364700)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_14 : checkProfileFor 2550 false 14 8 1 ivs_Lo_8_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_14) (mask := mask_Lo_8_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_271.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Lo_8_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_14_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_14_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_14_9.symm | inr hi => subst hi; exact hst_Lo_8_1_14_11.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_15_2 : statsWU 202 67 33 = (201705, 23632805, 8739955, 3271769935) := by decide +kernel
private theorem hst_Lo_8_1_15_5 : statsWU 195 55 28 = (136822, 15166536, 4884180, 2014133114) := by decide +kernel
private theorem hst_Lo_8_1_15_7 : statsWU 195 63 30 = (173383, 19542741, 7060622, 2608943539) := by decide +kernel
private theorem hst_Lo_8_1_15_11 : statsWU 165 50 24 = (95175, 9003600, 3078825, 1014764400) := by decide +kernel
private def ivs_Lo_8_1_15 : List AQInterval := [⟨7,191,3,1953307,2156291,31267511739,31070568773,0⟩,⟨7,191,3,2156292,2314663,0,0,0⟩,⟨2,198,3,2314664,2439236,13659456695,13442408855,0⟩,⟨2,201,3,2439237,2607736,0,0,0⟩,⟨2,204,3,2607737,2725942,0,0,0⟩,⟨11,162,2,2725943,2922886,12719818906,12646662128,0⟩,⟨11,165,2,2922887,3180856,5807817178,5734660400,0⟩,⟨5,189,2,3180857,3443409,34031741766,33925845192,0⟩,⟨5,192,2,3443410,3763933,13115743845,13012748547,0⟩,⟨2,201,2,3763934,3970000,57367644851,57220956924,0⟩]
private def mask_Lo_8_1_15 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 11))))
private def pSt_Lo_8_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (201705, 23632805, 8739955, 3271769935)
  | 5 => (136822, 15166536, 4884180, 2014133114)
  | 7 => (173383, 19542741, 7060622, 2608943539)
  | 11 => (95175, 9003600, 3078825, 1014764400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_15 : checkProfileFor 2550 false 15 8 1 ivs_Lo_8_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_15) (mask := mask_Lo_8_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Lo_8_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_15_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_15_7.symm | inr hi => subst hi; exact hst_Lo_8_1_15_11.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_16_2 : statsWU 201 67 33 = (200515, 23392425, 8687000, 3223213175) := by decide +kernel
private theorem hst_Lo_8_1_16_5 : statsWU 194 55 28 = (136010, 15008196, 4854542, 1983256814) := by decide +kernel
private theorem hst_Lo_8_1_16_7 : statsWU 194 63 30 = (172329, 19337211, 7016571, 2568865189) := by decide +kernel
private theorem hst_Lo_8_1_16_11 : statsWU 164 50 24 = (94500, 8892225, 3056450, 996387525) := by decide +kernel
private def ivs_Lo_8_1_16 : List AQInterval := [⟨7,193,3,2084378,2339132,13223515444,13029834230,0⟩,⟨2,199,3,2339133,2506481,0,0,0⟩,⟨2,202,3,2506482,2643193,0,0,0⟩,⟨2,204,3,2643194,2716141,0,0,0⟩,⟨11,162,2,2716142,2917342,12707818906,12634663319,0⟩,⟨11,165,2,2917343,3176619,5795817178,5722661591,0⟩,⟨5,189,2,3176620,3438807,34031741766,33925845192,0⟩,⟨5,192,2,3438808,3760134,13115743845,13012748547,0⟩,⟨7,196,2,3760135,3970000,51831685711,51701768652,0⟩]
private def mask_Lo_8_1_16 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 11))))
private def pSt_Lo_8_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (200515, 23392425, 8687000, 3223213175)
  | 5 => (136010, 15008196, 4854542, 1983256814)
  | 7 => (172329, 19337211, 7016571, 2568865189)
  | 11 => (94500, 8892225, 3056450, 996387525)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_16 : checkProfileFor 2550 false 16 8 1 ivs_Lo_8_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_16) (mask := mask_Lo_8_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Lo_8_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_16_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_16_7.symm | inr hi => subst hi; exact hst_Lo_8_1_16_11.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_17_2 : statsWU 200 67 33 = (199325, 23153235, 8634045, 3175135985) := by decide +kernel
private theorem hst_Lo_8_1_17_5 : statsWU 193 55 28 = (135198, 14850668, 4824904, 1952696382) := by decide +kernel
private theorem hst_Lo_8_1_17_7 : statsWU 193 63 30 = (171275, 19132735, 6972520, 2529196845) := by decide +kernel
private theorem hst_Lo_8_1_17_9 : statsWU 178 50 24 = (103950, 10512900, 3369700, 1274486850) := by decide +kernel
private theorem hst_Lo_8_1_17_11 : statsWU 163 50 24 = (93825, 8781525, 3034075, 978232725) := by decide +kernel
private def ivs_Lo_8_1_17 : List AQInterval := [⟨2,200,3,2215449,2505804,15303448316,15082910846,0⟩,⟨2,202,3,2505805,2633968,0,0,0⟩,⟨2,204,3,2633969,2705151,0,0,0⟩,⟨11,162,2,2705152,2911920,12683818906,12610665701,0⟩,⟨9,175,2,2911921,3142947,15543799361,15462602936,0⟩,⟨5,189,2,3142948,3434279,34031741766,33925845192,0⟩,⟨5,192,2,3434280,3756109,13115743845,13012748547,0⟩,⟨7,196,2,3756110,3970000,51771685711,51641774607,0⟩]
private def mask_Lo_8_1_17 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9) || ((i == 11)))))
private def pSt_Lo_8_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (199325, 23153235, 8634045, 3175135985)
  | 5 => (135198, 14850668, 4824904, 1952696382)
  | 7 => (171275, 19132735, 6972520, 2529196845)
  | 9 => (103950, 10512900, 3369700, 1274486850)
  | 11 => (93825, 8781525, 3034075, 978232725)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_17 : checkProfileFor 2550 false 17 8 1 ivs_Lo_8_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_17) (mask := mask_Lo_8_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_271.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Lo_8_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_17_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_17_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_17_9.symm | inr hi => subst hi; exact hst_Lo_8_1_17_11.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_18_2 : statsWU 199 67 33 = (198135, 22915235, 8581090, 3127535985) := by decide +kernel
private theorem hst_Lo_8_1_18_5 : statsWU 192 55 28 = (134386, 14693952, 4795266, 1922450194) := by decide +kernel
private theorem hst_Lo_8_1_18_9 : statsWU 177 50 24 = (103275, 10392750, 3347325, 1253100150) := by decide +kernel
private theorem hst_Lo_8_1_18_11 : statsWU 162 50 24 = (93150, 8671500, 3011700, 960298650) := by decide +kernel
private def ivs_Lo_8_1_18 : List AQInterval := [⟨2,203,3,2346520,2660486,0,0,0⟩,⟨11,162,2,2660487,2834629,22895815458,22820279856,0⟩,⟨11,164,2,2834630,3038857,14907815458,14833072665,0⟩,⟨9,177,2,3038858,3256804,17743795862,17660991984,0⟩,⟨5,190,2,3256805,3564436,22859743845,22755781455,0⟩,⟨5,193,2,3564437,3809845,14543741766,14439779376,0⟩,⟨2,201,2,3809846,3970000,57243644851,57096969231,0⟩]
private def mask_Lo_8_1_18 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9) || ((i == 11))))
private def pSt_Lo_8_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198135, 22915235, 8581090, 3127535985)
  | 5 => (134386, 14693952, 4795266, 1922450194)
  | 9 => (103275, 10392750, 3347325, 1253100150)
  | 11 => (93150, 8671500, 3011700, 960298650)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_18 : checkProfileFor 2550 false 18 8 1 ivs_Lo_8_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_18) (mask := mask_Lo_8_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_271.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Lo_8_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_18_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_18_9.symm | inr hi => subst hi; exact hst_Lo_8_1_18_11.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_19_2 : statsWU 198 67 33 = (196945, 22678425, 8528135, 3080410795) := by decide +kernel
private theorem hst_Lo_8_1_19_5 : statsWU 191 55 28 = (133574, 14538048, 4765628, 1892516626) := by decide +kernel
private theorem hst_Lo_8_1_19_9 : statsWU 176 50 24 = (102600, 10273275, 3324950, 1231953075) := by decide +kernel
private theorem hst_Lo_8_1_19_11 : statsWU 161 50 24 = (92475, 8562150, 2989325, 942583950) := by decide +kernel
private def ivs_Lo_8_1_19 : List AQInterval := [⟨2,205,3,2477591,2681405,0,0,0⟩,⟨11,162,2,2681406,2828480,22751815458,22676294148,0⟩,⟨9,174,2,2828481,3003145,24719797609,24636994922,0⟩,⟨9,176,2,3003146,3198553,16631797609,16549797656,0⟩,⟨5,189,2,3198554,3425465,34027741766,33921845589,0⟩,⟨5,192,2,3425466,3748248,13115743845,13012748547,0⟩,⟨2,200,2,3748249,3970000,74135642019,73986165564,0⟩]
private def mask_Lo_8_1_19 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9) || ((i == 11))))
private def pSt_Lo_8_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (196945, 22678425, 8528135, 3080410795)
  | 5 => (133574, 14538048, 4765628, 1892516626)
  | 9 => (102600, 10273275, 3324950, 1231953075)
  | 11 => (92475, 8562150, 2989325, 942583950)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_19 : checkProfileFor 2550 false 19 8 1 ivs_Lo_8_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_19) (mask := mask_Lo_8_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_271.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Lo_8_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_19_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_19_9.symm | inr hi => subst hi; exact hst_Lo_8_1_19_11.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_20_2 : statsWU 197 67 33 = (195755, 22442805, 8475180, 3033758035) := by decide +kernel
private theorem hst_Lo_8_1_20_5 : statsWU 190 55 28 = (132762, 14382956, 4735990, 1862894054) := by decide +kernel
private theorem hst_Lo_8_1_20_9 : statsWU 175 50 24 = (101925, 10154475, 3302575, 1211044275) := by decide +kernel
private def ivs_Lo_8_1_20 : List AQInterval := [⟨2,208,3,2608662,2698520,0,0,0⟩,⟨9,173,2,2698521,2928963,23627799361,23545800599,0⟩,⟨9,175,2,2928964,3130564,15539799361,15458603333,0⟩,⟨9,178,2,3130565,3374240,8531797609,8450601581,0⟩,⟨5,191,2,3374241,3619782,24283741766,24178812681,0⟩,⟨5,194,2,3619783,3920049,3371743845,3269715639,0⟩,⟨2,202,2,3920050,3970000,59855642019,59707582854,0⟩]
private def mask_Lo_8_1_20 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_8_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (195755, 22442805, 8475180, 3033758035)
  | 5 => (132762, 14382956, 4735990, 1862894054)
  | 9 => (101925, 10154475, 3302575, 1211044275)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_20 : checkProfileFor 2550 false 20 8 1 ivs_Lo_8_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_20) (mask := mask_Lo_8_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Lo_8_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_20_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_20_5.symm | inr hi => subst hi; exact hst_Lo_8_1_20_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_21_2 : statsWU 196 67 33 = (194565, 22208375, 8422225, 2987575325) := by decide +kernel
private theorem hst_Lo_8_1_21_5 : statsWU 189 55 28 = (131950, 14228676, 4706352, 1833580854) := by decide +kernel
private theorem hst_Lo_8_1_21_9 : statsWU 174 50 24 = (101250, 10036350, 3280200, 1190372400) := by decide +kernel
private def ivs_Lo_8_1_21 : List AQInterval := [⟨9,173,2,2739733,2923770,23603799361,23521802981,0⟩,⟨9,175,2,2923771,3125976,15527799361,15446604524,0⟩,⟨9,178,2,3125977,3370603,8519797609,8438602772,0⟩,⟨5,191,2,3370604,3616215,24271741766,24166813872,0⟩,⟨5,194,2,3616216,3916216,3371743845,3269715639,0⟩,⟨2,202,2,3916217,3970000,59675642019,59527600719,0⟩]
private def mask_Lo_8_1_21 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_8_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (194565, 22208375, 8422225, 2987575325)
  | 5 => (131950, 14228676, 4706352, 1833580854)
  | 9 => (101250, 10036350, 3280200, 1190372400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_21 : checkProfileFor 2550 false 21 8 1 ivs_Lo_8_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_21) (mask := mask_Lo_8_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Lo_8_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_21_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_21_5.symm | inr hi => subst hi; exact hst_Lo_8_1_21_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_22_2 : statsWU 195 67 33 = (193375, 21975135, 8369270, 2941860285) := by decide +kernel
private theorem hst_Lo_8_1_22_5 : statsWU 188 55 28 = (131138, 14075208, 4676714, 1804575402) := by decide +kernel
private theorem hst_Lo_8_1_22_9 : statsWU 173 50 24 = (100575, 9918900, 3257825, 1169936100) := by decide +kernel
private def ivs_Lo_8_1_22 : List AQInterval := [⟨9,175,2,2870804,3121510,15503799361,15422606906,0⟩,⟨9,178,2,3121511,3367079,8495797609,8414605154,0⟩,⟨5,191,2,3367080,3612753,24247741766,24142816254,0⟩,⟨5,194,2,3612754,3912447,3371743845,3269715639,0⟩,⟨2,202,2,3912448,3970000,59455642019,59307622554,0⟩]
private def mask_Lo_8_1_22 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_8_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (193375, 21975135, 8369270, 2941860285)
  | 5 => (131138, 14075208, 4676714, 1804575402)
  | 9 => (100575, 9918900, 3257825, 1169936100)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_22 : checkProfileFor 2550 false 22 8 1 ivs_Lo_8_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_22) (mask := mask_Lo_8_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Lo_8_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_22_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_8_1_22_5.symm | inr hi => subst hi; exact hst_Lo_8_1_22_9.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_23_2 : statsWU 194 67 33 = (192185, 21743085, 8316315, 2896610535) := by decide +kernel
private theorem hst_Lo_8_1_23_5 : statsWU 187 55 28 = (130326, 13922552, 4647076, 1775876074) := by decide +kernel
private def ivs_Lo_8_1_23 : List AQInterval := [⟨5,187,2,3001875,3185029,43551741766,43444900332,0⟩,⟨5,189,2,3185030,3409173,33891741766,33785859087,0⟩,⟨5,192,2,3409174,3733327,13099743845,12996750135,0⟩,⟨2,200,2,3733328,3970000,73159642019,73010262432,0⟩]
private def mask_Lo_8_1_23 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (192185, 21743085, 8316315, 2896610535)
  | 5 => (130326, 13922552, 4647076, 1775876074)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_23 : checkProfileFor 2550 false 23 8 1 ivs_Lo_8_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_23) (mask := mask_Lo_8_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => subst hi; exact hyWU_244.symm)
    (by intro i hi; unfold mask_Lo_8_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_23_2.symm | inr hi => subst hi; exact hst_Lo_8_1_23_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_24_2 : statsWU 193 67 33 = (190995, 21512225, 8263360, 2851823695) := by decide +kernel
private theorem hst_Lo_8_1_24_5 : statsWU 186 55 28 = (129514, 13770708, 4617438, 1747481246) := by decide +kernel
private def ivs_Lo_8_1_24 : List AQInterval := [⟨5,189,2,3132946,3405390,33807741766,33701867424,0⟩,⟨5,192,2,3405391,3729807,13075743845,12972752517,0⟩,⟨2,200,2,3729808,3970000,72795642019,72646298559,0⟩]
private def mask_Lo_8_1_24 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (190995, 21512225, 8263360, 2851823695)
  | 5 => (129514, 13770708, 4617438, 1747481246)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_24 : checkProfileFor 2550 false 24 8 1 ivs_Lo_8_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_24) (mask := mask_Lo_8_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => subst hi; exact hyWU_244.symm)
    (by intro i hi; unfold mask_Lo_8_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_24_2.symm | inr hi => subst hi; exact hst_Lo_8_1_24_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_25_2 : statsWU 192 67 33 = (189805, 21282555, 8210405, 2807497385) := by decide +kernel
private theorem hst_Lo_8_1_25_5 : statsWU 185 55 28 = (128702, 13619676, 4587800, 1719389294) := by decide +kernel
private def ivs_Lo_8_1_25 : List AQInterval := [⟨5,190,2,3264017,3536574,22719743845,22615795350,0⟩,⟨5,193,2,3536575,3785008,14403741766,14299793271,0⟩,⟨2,201,2,3785009,3970000,55927644851,55781099844,0⟩]
private def mask_Lo_8_1_25 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (189805, 21282555, 8210405, 2807497385)
  | 5 => (128702, 13619676, 4587800, 1719389294)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_25 : checkProfileFor 2550 false 25 8 1 ivs_Lo_8_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_25) (mask := mask_Lo_8_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => subst hi; exact hyWU_244.symm)
    (by intro i hi; unfold mask_Lo_8_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_25_2.symm | inr hi => subst hi; exact hst_Lo_8_1_25_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_26_2 : statsWU 191 67 33 = (188615, 21054075, 8157450, 2763629225) := by decide +kernel
private theorem hst_Lo_8_1_26_5 : statsWU 184 55 28 = (127890, 13469456, 4558162, 1691598594) := by decide +kernel
private def ivs_Lo_8_1_26 : List AQInterval := [⟨5,191,2,3395088,3597625,23951741766,23846845632,0⟩,⟨5,194,2,3597626,3898179,3291743845,3189723579,0⟩,⟨2,202,2,3898180,3970000,58095642019,57947757534,0⟩]
private def mask_Lo_8_1_26 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (188615, 21054075, 8157450, 2763629225)
  | 5 => (127890, 13469456, 4558162, 1691598594)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_26 : checkProfileFor 2550 false 26 8 1 ivs_Lo_8_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_26) (mask := mask_Lo_8_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => subst hi; exact hyWU_244.symm)
    (by intro i hi; unfold mask_Lo_8_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_26_2.symm | inr hi => subst hi; exact hst_Lo_8_1_26_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_27_2 : statsWU 190 67 33 = (187425, 20826785, 8104495, 2720216835) := by decide +kernel
private theorem hst_Lo_8_1_27_5 : statsWU 183 55 28 = (127078, 13320048, 4528524, 1664107522) := by decide +kernel
private def ivs_Lo_8_1_27 : List AQInterval := [⟨5,193,2,3526159,3778775,14207741766,14103812724,0⟩,⟨2,201,2,3778776,3970000,55143644851,54997177656,0⟩]
private def mask_Lo_8_1_27 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (187425, 20826785, 8104495, 2720216835)
  | 5 => (127078, 13320048, 4528524, 1664107522)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_27 : checkProfileFor 2550 false 27 8 1 ivs_Lo_8_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_27) (mask := mask_Lo_8_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => subst hi; exact hyWU_244.symm)
    (by intro i hi; unfold mask_Lo_8_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_27_2.symm | inr hi => subst hi; exact hst_Lo_8_1_27_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_28_2 : statsWU 189 67 33 = (186235, 20600685, 8051540, 2677257835) := by decide +kernel
private theorem hst_Lo_8_1_28_5 : statsWU 182 55 28 = (126266, 13171452, 4498886, 1636914454) := by decide +kernel
private def ivs_Lo_8_1_28 : List AQInterval := [⟨5,194,2,3657230,3891489,3147743845,3045737871,0⟩,⟨2,202,2,3891490,3970000,57071642019,56923859166,0⟩]
private def mask_Lo_8_1_28 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_8_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (186235, 20600685, 8051540, 2677257835)
  | 5 => (126266, 13171452, 4498886, 1636914454)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_28 : checkProfileFor 2550 false 28 8 1 ivs_Lo_8_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_28) (mask := mask_Lo_8_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_172.symm | inr hi => subst hi; exact hyWU_244.symm)
    (by intro i hi; unfold mask_Lo_8_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_8_1_28_2.symm | inr hi => subst hi; exact hst_Lo_8_1_28_5.symm)
    (by decide +kernel)

private theorem hst_Lo_8_1_29_2 : statsWU 188 67 33 = (185045, 20375775, 7998585, 2634749845) := by decide +kernel
private def ivs_Lo_8_1_29 : List AQInterval := [⟨2,201,2,3788301,3970000,54119644851,53973279288,0⟩]
private def mask_Lo_8_1_29 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_8_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (185045, 20375775, 7998585, 2634749845)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_8_1_29 : checkProfileFor 2550 false 29 8 1 ivs_Lo_8_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_8_1) (ySt := yStLit) (pSt := pSt_Lo_8_1_29) (mask := mask_Lo_8_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_8_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_172.symm)
    (by intro i hi; unfold mask_Lo_8_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_8_1_29_2.symm)
    (by decide +kernel)

theorem groupLo_8_1_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 29) :
    ∃ ivs : List AQInterval, checkProfileFor 2550 false d 8 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_Lo_8_1_7, hpr_Lo_8_1_7⟩
  | 8 => exact ⟨ivs_Lo_8_1_8, hpr_Lo_8_1_8⟩
  | 9 => exact ⟨ivs_Lo_8_1_9, hpr_Lo_8_1_9⟩
  | 10 => exact ⟨ivs_Lo_8_1_10, hpr_Lo_8_1_10⟩
  | 11 => exact ⟨ivs_Lo_8_1_11, hpr_Lo_8_1_11⟩
  | 12 => exact ⟨ivs_Lo_8_1_12, hpr_Lo_8_1_12⟩
  | 13 => exact ⟨ivs_Lo_8_1_13, hpr_Lo_8_1_13⟩
  | 14 => exact ⟨ivs_Lo_8_1_14, hpr_Lo_8_1_14⟩
  | 15 => exact ⟨ivs_Lo_8_1_15, hpr_Lo_8_1_15⟩
  | 16 => exact ⟨ivs_Lo_8_1_16, hpr_Lo_8_1_16⟩
  | 17 => exact ⟨ivs_Lo_8_1_17, hpr_Lo_8_1_17⟩
  | 18 => exact ⟨ivs_Lo_8_1_18, hpr_Lo_8_1_18⟩
  | 19 => exact ⟨ivs_Lo_8_1_19, hpr_Lo_8_1_19⟩
  | 20 => exact ⟨ivs_Lo_8_1_20, hpr_Lo_8_1_20⟩
  | 21 => exact ⟨ivs_Lo_8_1_21, hpr_Lo_8_1_21⟩
  | 22 => exact ⟨ivs_Lo_8_1_22, hpr_Lo_8_1_22⟩
  | 23 => exact ⟨ivs_Lo_8_1_23, hpr_Lo_8_1_23⟩
  | 24 => exact ⟨ivs_Lo_8_1_24, hpr_Lo_8_1_24⟩
  | 25 => exact ⟨ivs_Lo_8_1_25, hpr_Lo_8_1_25⟩
  | 26 => exact ⟨ivs_Lo_8_1_26, hpr_Lo_8_1_26⟩
  | 27 => exact ⟨ivs_Lo_8_1_27, hpr_Lo_8_1_27⟩
  | 28 => exact ⟨ivs_Lo_8_1_28, hpr_Lo_8_1_28⟩
  | 29 => exact ⟨ivs_Lo_8_1_29, hpr_Lo_8_1_29⟩
  | _ + 30 => omega

private def pTbl_Hi_11_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB192, yT192)
  | 3 => (yB231, yT231)
  | 4 => (yB263, yT263)
  | 6 => (yB154, yT154)
  | 10 => (yB211, yT211)
  | 14 => (yB286, yT286)
  | 15 => (yB191, yT191)
  | 16 => (yB204, yT204)
  | 17 => (yB185, yT185)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_11_3_8_0 : statsWU 222 64 30 = (207235, 26220110, 8595215, 3966267410) := by decide +kernel
private theorem hst_Hi_11_3_8_3 : statsWU 208 58 30 = (162000, 19129575, 6103050, 2708387775) := by decide +kernel
private theorem hst_Hi_11_3_8_4 : statsWU 202 52 26 = (129033, 14665536, 4363983, 2011519494) := by decide +kernel
private def ivs_Hi_11_3_8 : List AQInterval := [⟨0,192,3,1022157,1270281,0,0,0⟩,⟨4,168,2,1270282,1733500,9427243845,9323055165,0⟩,⟨4,173,2,1733501,2143904,3028241766,2924921325,0⟩,⟨3,182,2,2143905,2507481,10604685770,10477129670,0⟩,⟨3,186,2,2507482,2862551,2504685770,2379273470,0⟩,⟨0,200,2,2862552,3258441,17327614442,17169961772,0⟩,⟨0,205,2,3258442,3757933,2071117291,1918633561,0⟩,⟨0,170,0,3757934,4770000,0,0,0⟩]
private def mask_Hi_11_3_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207235, 26220110, 8595215, 3966267410)
  | 3 => (162000, 19129575, 6103050, 2708387775)
  | 4 => (129033, 14665536, 4363983, 2011519494)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_8 : checkProfileFor 0 true 8 11 3 ivs_Hi_11_3_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_8) (mask := mask_Hi_11_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_231.symm | inr hi => subst hi; exact hyWU_263.symm)
    (by intro i hi; unfold mask_Hi_11_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_3_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_3_8_3.symm | inr hi => subst hi; exact hst_Hi_11_3_8_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_9_0 : statsWU 221 64 30 = (206150, 25979240, 8549180, 3912794270) := by decide +kernel
private theorem hst_Hi_11_3_9_3 : statsWU 207 58 30 = (161100, 18942375, 6068395, 2669450175) := by decide +kernel
private theorem hst_Hi_11_3_9_4 : statsWU 201 52 26 = (128304, 14518278, 4338828, 1981773378) := by decide +kernel
private def ivs_Hi_11_3_9 : List AQInterval := [⟨4,170,2,1153228,1789003,13405235566,13296707279,0⟩,⟨4,174,2,1789004,2195478,3199239693,3095051013,0⟩,⟨3,183,2,2195479,2620502,6194688230,6069275930,0⟩,⟨3,188,2,2620503,2999995,0,0,0⟩,⟨0,202,2,2999996,3445008,12445114442,12288754007,0⟩,⟨0,207,2,3445009,3893458,0,0,0⟩,⟨0,170,0,3893459,4770000,0,0,0⟩]
private def mask_Hi_11_3_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (206150, 25979240, 8549180, 3912794270)
  | 3 => (161100, 18942375, 6068395, 2669450175)
  | 4 => (128304, 14518278, 4338828, 1981773378)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_9 : checkProfileFor 0 true 9 11 3 ivs_Hi_11_3_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_9) (mask := mask_Hi_11_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_231.symm | inr hi => subst hi; exact hyWU_263.symm)
    (by intro i hi; unfold mask_Hi_11_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_3_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_3_9_3.symm | inr hi => subst hi; exact hst_Hi_11_3_9_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_10_0 : statsWU 220 64 30 = (205065, 25739455, 8503145, 3859801785) := by decide +kernel
private theorem hst_Hi_11_3_10_3 : statsWU 206 58 30 = (160200, 18756075, 6033740, 2630886075) := by decide +kernel
private theorem hst_Hi_11_3_10_4 : statsWU 200 52 26 = (127575, 14371749, 4313673, 1952321049) := by decide +kernel
private def ivs_Hi_11_3_10 : List AQInterval := [⟨4,171,2,1284299,1907163,9938737626,9831944626,0⟩,⟨4,176,2,1907164,2347162,0,0,0⟩,⟨3,185,2,2347163,2790062,2144688230,2020347830,0⟩,⟨0,200,2,2790063,3242053,17327614442,17169961772,0⟩,⟨0,205,2,3242054,3742386,2071117291,1918633561,0⟩,⟨0,189,1,3742387,4770000,91105307932,91004944347,0⟩]
private def mask_Hi_11_3_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205065, 25739455, 8503145, 3859801785)
  | 3 => (160200, 18756075, 6033740, 2630886075)
  | 4 => (127575, 14371749, 4313673, 1952321049)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_10 : checkProfileFor 0 true 10 11 3 ivs_Hi_11_3_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_10) (mask := mask_Hi_11_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_231.symm | inr hi => subst hi; exact hyWU_263.symm)
    (by intro i hi; unfold mask_Hi_11_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_3_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_3_10_3.symm | inr hi => subst hi; exact hst_Hi_11_3_10_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_11_0 : statsWU 219 64 30 = (203980, 25500755, 8457110, 3807287785) := by decide +kernel
private theorem hst_Hi_11_3_11_3 : statsWU 205 58 30 = (159300, 18570675, 5999085, 2592693675) := by decide +kernel
private theorem hst_Hi_11_3_11_4 : statsWU 199 52 26 = (126846, 14225949, 4288518, 1923161049) := by decide +kernel
private def ivs_Hi_11_3_11 : List AQInterval := [⟨4,173,2,1415370,2001571,10303233514,10194711579,0⟩,⟨4,177,2,2001572,2394323,0,0,0⟩,⟨3,185,2,2394324,2783229,2144688230,2020347830,0⟩,⟨0,200,2,2783230,3233790,17327614442,17169961772,0⟩,⟨0,205,2,3233791,3734749,2071117291,1918633561,0⟩,⟨0,211,2,3734750,4102314,0,0,0⟩,⟨0,169,0,4102315,4770000,0,0,0⟩]
private def mask_Hi_11_3_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203980, 25500755, 8457110, 3807287785)
  | 3 => (159300, 18570675, 5999085, 2592693675)
  | 4 => (126846, 14225949, 4288518, 1923161049)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_11 : checkProfileFor 0 true 11 11 3 ivs_Hi_11_3_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_11) (mask := mask_Hi_11_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_231.symm | inr hi => subst hi; exact hyWU_263.symm)
    (by intro i hi; unfold mask_Hi_11_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_3_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_3_11_3.symm | inr hi => subst hi; exact hst_Hi_11_3_11_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_12_0 : statsWU 218 64 30 = (202895, 25263140, 8411075, 3755250100) := by decide +kernel
private theorem hst_Hi_11_3_12_3 : statsWU 204 58 30 = (158400, 18386175, 5964430, 2554871175) := by decide +kernel
private theorem hst_Hi_11_3_12_4 : statsWU 198 52 26 = (126117, 14080878, 4263363, 1894291920) := by decide +kernel
private def ivs_Hi_11_3_12 : List AQInterval := [⟨4,174,2,1546441,2117381,6835235566,6728446139,0⟩,⟨4,178,2,2117382,2436194,0,0,0⟩,⟨3,186,2,2436195,2835301,2504685770,2379273470,0⟩,⟨0,200,2,2835302,3224888,17327614442,17169961772,0⟩,⟨0,205,2,3224889,3662369,8186611603,8030251168,0⟩,⟨0,210,2,3662370,4043059,0,0,0⟩,⟨0,191,1,4043060,4770000,84595307932,84496667327,0⟩]
private def mask_Hi_11_3_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202895, 25263140, 8411075, 3755250100)
  | 3 => (158400, 18386175, 5964430, 2554871175)
  | 4 => (126117, 14080878, 4263363, 1894291920)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_12 : checkProfileFor 0 true 12 11 3 ivs_Hi_11_3_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_12) (mask := mask_Hi_11_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_231.symm | inr hi => subst hi; exact hyWU_263.symm)
    (by intro i hi; unfold mask_Hi_11_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_3_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_3_12_3.symm | inr hi => subst hi; exact hst_Hi_11_3_12_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_13_0 : statsWU 217 64 30 = (201810, 25026610, 8365040, 3703686560) := by decide +kernel
private theorem hst_Hi_11_3_13_3 : statsWU 203 58 30 = (157500, 18202575, 5929775, 2517416775) := by decide +kernel
private theorem hst_Hi_11_3_13_4 : statsWU 197 52 26 = (125388, 13936536, 4238208, 1865712204) := by decide +kernel
private def ivs_Hi_11_3_13 : List AQInterval := [⟨4,175,2,1677512,2226730,3373237626,3268182295,0⟩,⟨3,183,2,2226731,2592659,6193188230,6067776327,0⟩,⟨3,188,2,2592660,2972000,0,0,0⟩,⟨0,202,2,2972001,3412638,12445114442,12288754007,0⟩,⟨0,207,2,3412639,3863471,0,0,0⟩,⟨0,212,2,3863472,4133726,0,0,0⟩,⟨0,191,1,4133727,4770000,80225809359,80128891734,0⟩]
private def mask_Hi_11_3_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201810, 25026610, 8365040, 3703686560)
  | 3 => (157500, 18202575, 5929775, 2517416775)
  | 4 => (125388, 13936536, 4238208, 1865712204)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_13 : checkProfileFor 0 true 13 11 3 ivs_Hi_11_3_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_13) (mask := mask_Hi_11_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_231.symm | inr hi => subst hi; exact hyWU_263.symm)
    (by intro i hi; unfold mask_Hi_11_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_3_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_3_13_3.symm | inr hi => subst hi; exact hst_Hi_11_3_13_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_14_0 : statsWU 216 64 30 = (200725, 24791165, 8319005, 3652594995) := by decide +kernel
private theorem hst_Hi_11_3_14_3 : statsWU 202 58 30 = (156600, 18019875, 5895120, 2480328675) := by decide +kernel
private theorem hst_Hi_11_3_14_4 : statsWU 196 52 26 = (124659, 13792923, 4213053, 1837420443) := by decide +kernel
private def ivs_Hi_11_3_14 : List AQInterval := [⟨4,177,2,1808583,2378767,92737626,0,0⟩,⟨3,185,2,2378768,2763059,2143188230,2018848227,0⟩,⟨3,190,2,2763060,3069551,0,0,0⟩,⟨0,203,2,3069552,3530365,6953617291,6799841326,0⟩,⟨0,208,2,3530366,3916052,0,0,0⟩,⟨0,213,2,3916053,4164987,0,0,0⟩,⟨0,216,2,4164988,4250976,0,0,0⟩,⟨3,181,1,4250977,4770000,51946344731,51870954431,0⟩]
private def mask_Hi_11_3_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200725, 24791165, 8319005, 3652594995)
  | 3 => (156600, 18019875, 5895120, 2480328675)
  | 4 => (124659, 13792923, 4213053, 1837420443)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_14 : checkProfileFor 0 true 14 11 3 ivs_Hi_11_3_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_14) (mask := mask_Hi_11_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_231.symm | inr hi => subst hi; exact hyWU_263.symm)
    (by intro i hi; unfold mask_Hi_11_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_3_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_3_14_3.symm | inr hi => subst hi; exact hst_Hi_11_3_14_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_15_0 : statsWU 215 64 30 = (199640, 24556805, 8272970, 3601973235) := by decide +kernel
private theorem hst_Hi_11_3_15_3 : statsWU 201 58 30 = (155700, 17838075, 5860465, 2443605075) := by decide +kernel
private theorem hst_Hi_11_3_15_4 : statsWU 195 52 26 = (123930, 13650039, 4187898, 1809415179) := by decide +kernel
private theorem hst_Hi_11_3_15_14 : statsWU 165 47 22 = (85215, 8001539, 2591548, 899783989) := by decide +kernel
private def ivs_Hi_11_3_15 : List AQInterval := [⟨4,178,2,1939654,2417936,259235566,154186587,0⟩,⟨3,186,2,2417937,2814944,2489685770,2364277440,0⟩,⟨0,200,2,2814945,3199014,17312614442,17154965742,0⟩,⟨0,204,2,3199015,3583296,7561114442,7406046639,0⟩,⟨0,209,2,3583297,3965712,0,0,0⟩,⟨0,213,2,3965713,4156530,0,0,0⟩,⟨0,216,2,4156531,4239789,0,0,0⟩,⟨14,155,1,4239790,4770000,16019909020,15979550000,0⟩]
private def mask_Hi_11_3_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Hi_11_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199640, 24556805, 8272970, 3601973235)
  | 3 => (155700, 17838075, 5860465, 2443605075)
  | 4 => (123930, 13650039, 4187898, 1809415179)
  | 14 => (85215, 8001539, 2591548, 899783989)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_15 : checkProfileFor 0 true 15 11 3 ivs_Hi_11_3_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_15) (mask := mask_Hi_11_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_192.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_231.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_263.symm | inr hi => subst hi; exact hyWU_286.symm)
    (by intro i hi; unfold mask_Hi_11_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_3_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_3_15_4.symm | inr hi => subst hi; exact hst_Hi_11_3_15_14.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_16_6 : statsWU 239 71 35 = (272394, 37238280, 12552324, 6070169310) := by decide +kernel
private theorem hst_Hi_11_3_16_10 : statsWU 230 61 31 = (198896, 25824240, 7891360, 4035654400) := by decide +kernel
private theorem hst_Hi_11_3_16_16 : statsWU 230 62 31 = (204800, 26639104, 8257408, 4165119744) := by decide +kernel
private def ivs_Hi_11_3_16 : List AQInterval := [⟨10,205,2,2070725,2638586,27407600148,27241604920,0⟩,⟨10,209,2,2638587,3083090,13211605560,13051516104,0⟩,⟨16,214,2,3083091,3549380,3115099645,2955334141,0⟩,⟨6,226,2,3549381,4038348,23496986195,23286786605,0⟩,⟨6,231,2,4038349,4541403,4673489630,4469635688,0⟩,⟨6,237,2,4541404,4770000,0,0,0⟩]
private def mask_Hi_11_3_16 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Hi_11_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (272394, 37238280, 12552324, 6070169310)
  | 10 => (198896, 25824240, 7891360, 4035654400)
  | 16 => (204800, 26639104, 8257408, 4165119744)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_16 : checkProfileFor 0 true 16 11 3 ivs_Hi_11_3_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_16) (mask := mask_Hi_11_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_204.symm)
    (by intro i hi; unfold mask_Hi_11_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_3_16_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_3_16_10.symm | inr hi => subst hi; exact hst_Hi_11_3_16_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_17_6 : statsWU 238 71 35 = (271062, 36919932, 12489498, 5994084138) := by decide +kernel
private theorem hst_Hi_11_3_17_10 : statsWU 229 61 31 = (197904, 25596080, 7851184, 3983177600) := by decide +kernel
private theorem hst_Hi_11_3_17_16 : statsWU 229 62 31 = (203776, 26403584, 8215248, 4110950144) := by decide +kernel
private def ivs_Hi_11_3_17 : List AQInterval := [⟨10,206,2,2201796,2767059,22538602851,22374969376,0⟩,⟨10,211,2,2767060,3253378,8747605560,8588697576,0⟩,⟨16,216,2,3253379,3693269,0,0,0⟩,⟨6,228,2,3693270,4224267,17502986195,17294373017,0⟩,⟨6,234,2,4224268,4762435,0,0,0⟩,⟨6,240,2,4762436,4770000,0,0,0⟩]
private def mask_Hi_11_3_17 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Hi_11_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (271062, 36919932, 12489498, 5994084138)
  | 10 => (197904, 25596080, 7851184, 3983177600)
  | 16 => (203776, 26403584, 8215248, 4110950144)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_17 : checkProfileFor 0 true 17 11 3 ivs_Hi_11_3_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_17) (mask := mask_Hi_11_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_204.symm)
    (by intro i hi; unfold mask_Hi_11_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_3_17_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_3_17_10.symm | inr hi => subst hi; exact hst_Hi_11_3_17_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_18_6 : statsWU 237 71 35 = (269730, 36602916, 12426672, 5918634330) := by decide +kernel
private theorem hst_Hi_11_3_18_10 : statsWU 228 61 31 = (196912, 25368912, 7811008, 3931156128) := by decide +kernel
private theorem hst_Hi_11_3_18_15 : statsWU 228 64 31 = (214336, 27764944, 8908656, 4309220656) := by decide +kernel
private def ivs_Hi_11_3_18 : List AQInterval := [⟨10,208,2,2332867,2948867,18074602851,17912150848,0⟩,⟨10,213,2,2948868,3417952,4283605560,4125879048,0⟩,⟨15,218,2,3417953,3895014,607082613,441219189,0⟩,⟨6,230,2,3895015,4403571,11508986195,11301959429,0⟩,⟨6,236,2,4403572,4770000,0,0,0⟩]
private def mask_Hi_11_3_18 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_11_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (269730, 36602916, 12426672, 5918634330)
  | 10 => (196912, 25368912, 7811008, 3931156128)
  | 15 => (214336, 27764944, 8908656, 4309220656)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_18 : checkProfileFor 0 true 18 11 3 ivs_Hi_11_3_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_18) (mask := mask_Hi_11_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_191.symm)
    (by intro i hi; unfold mask_Hi_11_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_3_18_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_3_18_10.symm | inr hi => subst hi; exact hst_Hi_11_3_18_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_19_6 : statsWU 236 71 35 = (268398, 36287232, 12363846, 5843817222) := by decide +kernel
private theorem hst_Hi_11_3_19_10 : statsWU 227 61 31 = (195920, 25142736, 7770832, 3879588000) := by decide +kernel
private theorem hst_Hi_11_3_19_15 : statsWU 227 64 31 = (213248, 27516880, 8862432, 4252662064) := by decide +kernel
private def ivs_Hi_11_3_19 : List AQInterval := [⟨10,209,2,2463938,2999160,18470600148,18306970246,0⟩,⟨10,213,2,2999161,3412005,4283605560,4125879048,0⟩,⟨15,218,2,3412006,3888348,607082613,441219189,0⟩,⟨6,230,2,3888349,4396293,11507486195,11300459826,0⟩,⟨6,236,2,4396294,4770000,0,0,0⟩]
private def mask_Hi_11_3_19 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_11_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (268398, 36287232, 12363846, 5843817222)
  | 10 => (195920, 25142736, 7770832, 3879588000)
  | 15 => (213248, 27516880, 8862432, 4252662064)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_19 : checkProfileFor 0 true 19 11 3 ivs_Hi_11_3_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_19) (mask := mask_Hi_11_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_191.symm)
    (by intro i hi; unfold mask_Hi_11_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_3_19_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_3_19_10.symm | inr hi => subst hi; exact hst_Hi_11_3_19_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_20_6 : statsWU 235 71 35 = (267066, 35972880, 12301020, 5769630150) := by decide +kernel
private theorem hst_Hi_11_3_20_10 : statsWU 226 61 31 = (194928, 24917552, 7730656, 3828471232) := by decide +kernel
private theorem hst_Hi_11_3_20_16 : statsWU 226 62 31 = (200704, 25703168, 8088768, 3951253248) := by decide +kernel
private def ivs_Hi_11_3_20 : List AQInterval := [⟨10,211,2,2595009,3172308,14006600148,13844151718,0⟩,⟨16,215,2,3172309,3582911,3554596866,3393611778,0⟩,⟨6,226,2,3582912,4007137,23466986195,23256794545,0⟩,⟨6,231,2,4007138,4512321,4673489630,4469635688,0⟩,⟨6,237,2,4512322,4770000,0,0,0⟩]
private def mask_Hi_11_3_20 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Hi_11_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (267066, 35972880, 12301020, 5769630150)
  | 10 => (194928, 24917552, 7730656, 3828471232)
  | 16 => (200704, 25703168, 8088768, 3951253248)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_20 : checkProfileFor 0 true 20 11 3 ivs_Hi_11_3_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_20) (mask := mask_Hi_11_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_204.symm)
    (by intro i hi; unfold mask_Hi_11_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_3_20_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_3_20_10.symm | inr hi => subst hi; exact hst_Hi_11_3_20_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_21_6 : statsWU 234 71 35 = (265734, 35659860, 12238194, 5696070450) := by decide +kernel
private theorem hst_Hi_11_3_21_10 : statsWU 225 61 31 = (193936, 24693360, 7690480, 3777803840) := by decide +kernel
private theorem hst_Hi_11_3_21_16 : statsWU 225 62 31 = (199680, 25471744, 8046608, 3898951424) := by decide +kernel
private def ivs_Hi_11_3_21 : List AQInterval := [⟨10,212,2,2726080,3287051,9142102851,8982014983,0⟩,⟨16,217,2,3287052,3728314,0,0,0⟩,⟨6,228,2,3728315,4193814,17472986195,17264380957,0⟩,⟨6,233,2,4193815,4669891,0,0,0⟩,⟨6,239,2,4669892,4770000,0,0,0⟩]
private def mask_Hi_11_3_21 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Hi_11_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (265734, 35659860, 12238194, 5696070450)
  | 10 => (193936, 24693360, 7690480, 3777803840)
  | 16 => (199680, 25471744, 8046608, 3898951424)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_21 : checkProfileFor 0 true 21 11 3 ivs_Hi_11_3_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_21) (mask := mask_Hi_11_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_204.symm)
    (by intro i hi; unfold mask_Hi_11_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_3_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_3_21_10.symm | inr hi => subst hi; exact hst_Hi_11_3_21_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_22_6 : statsWU 233 71 35 = (264402, 35348172, 12175368, 5623135458) := by decide +kernel
private theorem hst_Hi_11_3_22_10 : statsWU 224 61 31 = (192944, 24470160, 7650304, 3727583840) := by decide +kernel
private theorem hst_Hi_11_3_22_15 : statsWU 224 64 31 = (209984, 26779216, 8723760, 4085947824) := by decide +kernel
private def ivs_Hi_11_3_22 : List AQInterval := [⟨10,214,2,2857151,3380874,9923597451,9761158946,0⟩,⟨15,218,2,3380875,3811276,6569576806,6399829928,0⟩,⟨6,229,2,3811277,4314312,10652489630,10447053246,0⟩,⟨6,235,2,4314313,4770000,0,0,0⟩]
private def mask_Hi_11_3_22 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_11_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (264402, 35348172, 12175368, 5623135458)
  | 10 => (192944, 24470160, 7650304, 3727583840)
  | 15 => (209984, 26779216, 8723760, 4085947824)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_22 : checkProfileFor 0 true 22 11 3 ivs_Hi_11_3_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_22) (mask := mask_Hi_11_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_191.symm)
    (by intro i hi; unfold mask_Hi_11_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_3_22_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_3_22_10.symm | inr hi => subst hi; exact hst_Hi_11_3_22_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_23_6 : statsWU 232 71 35 = (263070, 35037816, 12112542, 5550822510) := by decide +kernel
private theorem hst_Hi_11_3_23_10 : statsWU 223 61 31 = (191952, 24247952, 7610128, 3677809248) := by decide +kernel
private theorem hst_Hi_11_3_23_15 : statsWU 223 64 31 = (208896, 26535504, 8677536, 4031356336) := by decide +kernel
private def ivs_Hi_11_3_23 : List AQInterval := [⟨10,215,2,2988222,3493773,5063600148,4903518632,0⟩,⟨15,219,2,3493774,3920068,1136579706,969422062,0⟩,⟨6,230,2,3920069,4367394,11456486195,11249473324,0⟩,⟨6,235,2,4367395,4770000,0,0,0⟩]
private def mask_Hi_11_3_23 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_11_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (263070, 35037816, 12112542, 5550822510)
  | 10 => (191952, 24247952, 7610128, 3677809248)
  | 15 => (208896, 26535504, 8677536, 4031356336)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_23 : checkProfileFor 0 true 23 11 3 ivs_Hi_11_3_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_23) (mask := mask_Hi_11_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_191.symm)
    (by intro i hi; unfold mask_Hi_11_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_3_23_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_3_23_10.symm | inr hi => subst hi; exact hst_Hi_11_3_23_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_24_6 : statsWU 231 71 35 = (261738, 34728792, 12049716, 5479128942) := by decide +kernel
private theorem hst_Hi_11_3_24_16 : statsWU 222 62 31 = (196608, 24783616, 7920128, 3744808704) := by decide +kernel
private def ivs_Hi_11_3_24 : List AQInterval := [⟨16,217,2,3119293,3663374,4408091326,4244680965,0⟩,⟨6,227,2,3663375,4108766,16577489630,16370485096,0⟩,⟨6,232,2,4108767,4542823,5462486195,5257059736,0⟩,⟨6,238,2,4542824,4770000,0,0,0⟩]
private def mask_Hi_11_3_24 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Hi_11_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (261738, 34728792, 12049716, 5479128942)
  | 16 => (196608, 24783616, 7920128, 3744808704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_24 : checkProfileFor 0 true 24 11 3 ivs_Hi_11_3_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_24) (mask := mask_Hi_11_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => subst hi; exact hyWU_204.symm)
    (by intro i hi; unfold mask_Hi_11_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_3_24_6.symm | inr hi => subst hi; exact hst_Hi_11_3_24_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_25_6 : statsWU 230 71 35 = (260406, 34421100, 11986890, 5408052090) := by decide +kernel
private theorem hst_Hi_11_3_25_16 : statsWU 221 62 31 = (195584, 24556288, 7877968, 3694341888) := by decide +kernel
private def ivs_Hi_11_3_25 : List AQInterval := [⟨16,218,2,3250364,3759758,0,0,0⟩,⟨6,228,2,3759759,4164552,17322986195,17114420657,0⟩,⟨6,233,2,4164553,4641576,0,0,0⟩,⟨6,239,2,4641577,4770000,0,0,0⟩]
private def mask_Hi_11_3_25 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Hi_11_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (260406, 34421100, 11986890, 5408052090)
  | 16 => (195584, 24556288, 7877968, 3694341888)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_25 : checkProfileFor 0 true 25 11 3 ivs_Hi_11_3_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_25) (mask := mask_Hi_11_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => subst hi; exact hyWU_204.symm)
    (by intro i hi; unfold mask_Hi_11_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_3_25_6.symm | inr hi => subst hi; exact hst_Hi_11_3_25_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_26_6 : statsWU 229 71 35 = (259074, 34114740, 11924064, 5337589290) := by decide +kernel
private theorem hst_Hi_11_3_26_15 : statsWU 220 64 31 = (205632, 25810896, 8538864, 3870491184) := by decide +kernel
private def ivs_Hi_11_3_26 : List AQInterval := [⟨15,220,2,3381435,3883178,7465071030,7292794071,0⟩,⟨6,230,2,3883179,4345820,11328986195,11122007069,0⟩,⟨6,235,2,4345821,4759593,0,0,0⟩,⟨6,240,2,4759594,4770000,0,0,0⟩]
private def mask_Hi_11_3_26 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Hi_11_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (259074, 34114740, 11924064, 5337589290)
  | 15 => (205632, 25810896, 8538864, 3870491184)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_26 : checkProfileFor 0 true 26 11 3 ivs_Hi_11_3_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_26) (mask := mask_Hi_11_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => subst hi; exact hyWU_191.symm)
    (by intro i hi; unfold mask_Hi_11_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_3_26_6.symm | inr hi => subst hi; exact hst_Hi_11_3_26_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_27_6 : statsWU 228 71 35 = (257742, 33809712, 11861238, 5267737878) := by decide +kernel
private theorem hst_Hi_11_3_27_15 : statsWU 219 64 31 = (204544, 25571536, 8492640, 3817831984) := by decide +kernel
private def ivs_Hi_11_3_27 : List AQInterval := [⟨15,221,2,3512506,3997517,2066573914,1896870706,0⟩,⟨6,231,2,3997518,4461972,4547489630,4343669036,0⟩,⟨6,236,2,4461973,4770000,0,0,0⟩]
private def mask_Hi_11_3_27 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Hi_11_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (257742, 33809712, 11861238, 5267737878)
  | 15 => (204544, 25571536, 8492640, 3817831984)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_27 : checkProfileFor 0 true 27 11 3 ivs_Hi_11_3_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_27) (mask := mask_Hi_11_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => subst hi; exact hyWU_191.symm)
    (by intro i hi; unfold mask_Hi_11_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_3_27_6.symm | inr hi => subst hi; exact hst_Hi_11_3_27_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_28_6 : statsWU 227 71 35 = (256410, 33506016, 11798412, 5198495190) := by decide +kernel
private theorem hst_Hi_11_3_28_17 : statsWU 218 65 31 = (208880, 26057360, 8798976, 3875532640) := by decide +kernel
private def ivs_Hi_11_3_28 : List AQInterval := [⟨17,223,2,3643577,4168623,419565325,246888190,0⟩,⟨6,233,2,4168624,4618962,0,0,0⟩,⟨6,238,2,4618963,4770000,0,0,0⟩]
private def mask_Hi_11_3_28 (i : Nat) : Bool := (i == 6) || ((i == 17))
private def pSt_Hi_11_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (256410, 33506016, 11798412, 5198495190)
  | 17 => (208880, 26057360, 8798976, 3875532640)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_28 : checkProfileFor 0 true 28 11 3 ivs_Hi_11_3_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_28) (mask := mask_Hi_11_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_154.symm | inr hi => subst hi; exact hyWU_185.symm)
    (by intro i hi; unfold mask_Hi_11_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_3_28_6.symm | inr hi => subst hi; exact hst_Hi_11_3_28_17.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_29_6 : statsWU 226 71 35 = (255078, 33203652, 11735586, 5129858562) := by decide +kernel
private def ivs_Hi_11_3_29 : List AQInterval := [⟨6,231,2,3774648,4382316,11819482770,11611014100,0⟩,⟨6,236,2,4382317,4770000,0,0,0⟩]
private def mask_Hi_11_3_29 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (255078, 33203652, 11735586, 5129858562)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_29 : checkProfileFor 0 true 29 11 3 ivs_Hi_11_3_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_29) (mask := mask_Hi_11_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_154.symm)
    (by intro i hi; unfold mask_Hi_11_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_3_29_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_30_6 : statsWU 225 71 35 = (253746, 32902620, 11672760, 5061825330) := by decide +kernel
private def ivs_Hi_11_3_30 : List AQInterval := [⟨6,232,2,3905719,4427910,12398479356,12188502086,0⟩,⟨6,236,2,4427911,4770000,0,0,0⟩]
private def mask_Hi_11_3_30 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (253746, 32902620, 11672760, 5061825330)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_30 : checkProfileFor 0 true 30 11 3 ivs_Hi_11_3_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_30) (mask := mask_Hi_11_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_154.symm)
    (by intro i hi; unfold mask_Hi_11_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_3_30_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_31_6 : statsWU 224 71 35 = (252414, 32602920, 11609934, 4994392830) := by decide +kernel
private def ivs_Hi_11_3_31 : List AQInterval := [⟨6,234,2,4036790,4600700,6404479356,6196088498,0⟩,⟨6,238,2,4600701,4770000,0,0,0⟩]
private def mask_Hi_11_3_31 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (252414, 32602920, 11609934, 4994392830)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_31 : checkProfileFor 0 true 31 11 3 ivs_Hi_11_3_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_31) (mask := mask_Hi_11_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_154.symm)
    (by intro i hi; unfold mask_Hi_11_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_3_31_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_32_6 : statsWU 223 71 35 = (251082, 32304552, 11547108, 4927558398) := by decide +kernel
private def ivs_Hi_11_3_32 : List AQInterval := [⟨6,235,2,4167861,4712399,0,0,0⟩,⟨6,240,2,4712400,4770000,0,0,0⟩]
private def mask_Hi_11_3_32 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (251082, 32304552, 11547108, 4927558398)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_32 : checkProfileFor 0 true 32 11 3 ivs_Hi_11_3_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_32) (mask := mask_Hi_11_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_154.symm)
    (by intro i hi; unfold mask_Hi_11_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_3_32_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_33_6 : statsWU 222 71 35 = (249750, 32007516, 11484282, 4861319370) := by decide +kernel
private def ivs_Hi_11_3_33 : List AQInterval := [⟨6,237,2,4298932,4770000,917475954,709186728,0⟩]
private def mask_Hi_11_3_33 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (249750, 32007516, 11484282, 4861319370)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_33 : checkProfileFor 0 true 33 11 3 ivs_Hi_11_3_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_33) (mask := mask_Hi_11_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_154.symm)
    (by intro i hi; unfold mask_Hi_11_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_3_33_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_3_34_6 : statsWU 221 71 35 = (248418, 31711812, 11421456, 4795673082) := by decide +kernel
private def ivs_Hi_11_3_34 : List AQInterval := [⟨6,239,2,4430003,4770000,0,0,0⟩]
private def mask_Hi_11_3_34 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (248418, 31711812, 11421456, 4795673082)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_3_34 : checkProfileFor 0 true 34 11 3 ivs_Hi_11_3_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_3) (ySt := yStLit) (pSt := pSt_Hi_11_3_34) (mask := mask_Hi_11_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_154.symm)
    (by intro i hi; unfold mask_Hi_11_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_3_34_6.symm)
    (by decide +kernel)

theorem groupHi_11_3_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 11 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_Hi_11_3_8, hpr_Hi_11_3_8⟩
  | 9 => exact ⟨ivs_Hi_11_3_9, hpr_Hi_11_3_9⟩
  | 10 => exact ⟨ivs_Hi_11_3_10, hpr_Hi_11_3_10⟩
  | 11 => exact ⟨ivs_Hi_11_3_11, hpr_Hi_11_3_11⟩
  | 12 => exact ⟨ivs_Hi_11_3_12, hpr_Hi_11_3_12⟩
  | 13 => exact ⟨ivs_Hi_11_3_13, hpr_Hi_11_3_13⟩
  | 14 => exact ⟨ivs_Hi_11_3_14, hpr_Hi_11_3_14⟩
  | 15 => exact ⟨ivs_Hi_11_3_15, hpr_Hi_11_3_15⟩
  | 16 => exact ⟨ivs_Hi_11_3_16, hpr_Hi_11_3_16⟩
  | 17 => exact ⟨ivs_Hi_11_3_17, hpr_Hi_11_3_17⟩
  | 18 => exact ⟨ivs_Hi_11_3_18, hpr_Hi_11_3_18⟩
  | 19 => exact ⟨ivs_Hi_11_3_19, hpr_Hi_11_3_19⟩
  | 20 => exact ⟨ivs_Hi_11_3_20, hpr_Hi_11_3_20⟩
  | 21 => exact ⟨ivs_Hi_11_3_21, hpr_Hi_11_3_21⟩
  | 22 => exact ⟨ivs_Hi_11_3_22, hpr_Hi_11_3_22⟩
  | 23 => exact ⟨ivs_Hi_11_3_23, hpr_Hi_11_3_23⟩
  | 24 => exact ⟨ivs_Hi_11_3_24, hpr_Hi_11_3_24⟩
  | 25 => exact ⟨ivs_Hi_11_3_25, hpr_Hi_11_3_25⟩
  | 26 => exact ⟨ivs_Hi_11_3_26, hpr_Hi_11_3_26⟩
  | 27 => exact ⟨ivs_Hi_11_3_27, hpr_Hi_11_3_27⟩
  | 28 => exact ⟨ivs_Hi_11_3_28, hpr_Hi_11_3_28⟩
  | 29 => exact ⟨ivs_Hi_11_3_29, hpr_Hi_11_3_29⟩
  | 30 => exact ⟨ivs_Hi_11_3_30, hpr_Hi_11_3_30⟩
  | 31 => exact ⟨ivs_Hi_11_3_31, hpr_Hi_11_3_31⟩
  | 32 => exact ⟨ivs_Hi_11_3_32, hpr_Hi_11_3_32⟩
  | 33 => exact ⟨ivs_Hi_11_3_33, hpr_Hi_11_3_33⟩
  | 34 => exact ⟨ivs_Hi_11_3_34, hpr_Hi_11_3_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
