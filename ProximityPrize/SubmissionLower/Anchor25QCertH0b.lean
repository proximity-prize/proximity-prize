import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Hi_2_1_b (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB143, yT143)
  | 1 => (yB157, yT157)
  | 19 => (yB92, yT92)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_2_1_b_8_19 : statsWU 247 94 43 = (459888, 67161380, 27765826, 11444888884) := by decide +kernel
private def ivs_Hi_2_1_b_8 : List AQInterval := [⟨19,265,13,1051117,1078896,2077507980,293625004,0⟩,⟨19,258,12,1078897,1102477,0,0,0⟩,⟨19,260,12,1102478,1139697,0,0,0⟩,⟨19,255,11,1139698,1178356,21906943210,20489098601,0⟩,⟨19,258,11,1178357,1232142,27054868718,25606088281,0⟩,⟨19,261,11,1232143,1279474,32099295183,30619986240,0⟩,⟨19,264,11,1279475,1336803,0,0,0⟩,⟨19,260,10,1336804,1415039,27520232511,26215754825,0⟩,⟨19,264,10,1415040,1484041,35479142970,34137011025,0⟩,⟨19,269,10,1484042,1586001,0,0,0⟩,⟨19,274,10,1586002,1675670,145142970,0,0⟩,⟨19,270,9,1675671,1809685,2925069366,1760832724,0⟩,⟨19,186,0,1809686,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_8 (i : Nat) : Bool := (i == 19)
private def pSt_Hi_2_1_b_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (459888, 67161380, 27765826, 11444888884)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_8 : checkProfileFor 0 true 8 2 1 ivs_Hi_2_1_b_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_8) (mask := mask_Hi_2_1_b_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_92.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_2_1_b_8_19.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_9_0 : statsWU 221 73 32 = (257103, 32937366, 12058585, 4987256274) := by decide +kernel
private theorem hst_Hi_2_1_b_9_1 : statsWU 191 71 32 = (206580, 23247400, 9406804, 3060776620) := by decide +kernel
private def ivs_Hi_2_1_b_9 : List AQInterval := [⟨1,208,9,1182188,1270503,417083145,0,0⟩,⟨1,202,8,1270504,1328603,0,0,0⟩,⟨1,205,8,1328604,1402210,2919287838,2437286565,0⟩,⟨1,208,8,1402211,1463737,5991256166,5495868053,0⟩,⟨1,211,8,1463738,1527543,0,0,0⟩,⟨1,205,7,1527544,1626104,13320434680,12893976883,0⟩,⟨1,209,7,1626105,1739337,0,0,0⟩,⟨1,214,7,1739338,1866757,711416201,280959423,0⟩,⟨1,208,6,1866758,2031637,12845090833,12480751626,0⟩,⟨0,168,0,2031638,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_9 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_2_1_b_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (257103, 32937366, 12058585, 4987256274)
  | 1 => (206580, 23247400, 9406804, 3060776620)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_9 : checkProfileFor 0 true 9 2 1 ivs_Hi_2_1_b_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_9) (mask := mask_Hi_2_1_b_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_143.symm | inr hi => subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_2_1_b_9_0.symm | inr hi => subst hi; exact hst_Hi_2_1_b_9_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_10_0 : statsWU 220 73 32 = (255717, 32631060, 11991804, 4919562648) := by decide +kernel
private theorem hst_Hi_2_1_b_10_1 : statsWU 190 71 32 = (205260, 22995280, 9344808, 3012621700) := by decide +kernel
private def ivs_Hi_2_1_b_10 : List AQInterval := [⟨1,204,8,1313259,1372658,1096798503,619513590,0⟩,⟨1,207,8,1372659,1437952,3922766667,3432094914,0⟩,⟨1,210,8,1437953,1499810,0,0,0⟩,⟨1,204,7,1499811,1595456,11446943991,11024678514,0⟩,⟨1,208,7,1595457,1690612,15969407037,15531273867,0⟩,⟨1,212,7,1690613,1811210,0,0,0⟩,⟨1,216,7,1811211,1905098,0,0,0⟩,⟨1,209,6,1905099,2054345,13739082871,13371346138,0⟩,⟨1,215,6,2054346,2246832,420582871,56371101,0⟩,⟨0,168,0,2246833,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_10 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_2_1_b_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (255717, 32631060, 11991804, 4919562648)
  | 1 => (205260, 22995280, 9344808, 3012621700)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_10 : checkProfileFor 0 true 10 2 1 ivs_Hi_2_1_b_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_10) (mask := mask_Hi_2_1_b_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_143.symm | inr hi => subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_2_1_b_10_0.symm | inr hi => subst hi; exact hst_Hi_2_1_b_10_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_11_0 : statsWU 219 73 32 = (254331, 32326140, 11925023, 4852480248) := by decide +kernel
private theorem hst_Hi_2_1_b_11_1 : statsWU 189 71 32 = (203940, 22744480, 9282812, 2964969700) := by decide +kernel
private def ivs_Hi_2_1_b_11 : List AQInterval := [⟨1,210,8,1444330,1491199,0,0,0⟩,⟨1,204,7,1491200,1588589,10716443991,10294371853,0⟩,⟨1,208,7,1588590,1685438,14902907037,14465056134,0⟩,⟨1,212,7,1685439,1804240,0,0,0⟩,⟨1,216,7,1804241,1899956,0,0,0⟩,⟨1,209,6,1899957,2050207,13134582871,12767006129,0⟩,⟨1,214,6,2050208,2212683,0,0,0⟩,⟨1,207,5,2212684,2441531,18966745676,18662258983,0⟩,⟨0,168,0,2441532,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_11 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_2_1_b_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (254331, 32326140, 11925023, 4852480248)
  | 1 => (203940, 22744480, 9282812, 2964969700)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_11 : checkProfileFor 0 true 11 2 1 ivs_Hi_2_1_b_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_11) (mask := mask_Hi_2_1_b_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_143.symm | inr hi => subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_2_1_b_11_0.symm | inr hi => subst hi; exact hst_Hi_2_1_b_11_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_12_0 : statsWU 218 73 32 = (252945, 32022606, 11858242, 4786006302) := by decide +kernel
private theorem hst_Hi_2_1_b_12_1 : statsWU 188 71 32 = (202620, 22495000, 9220816, 2917817980) := by decide +kernel
private def ivs_Hi_2_1_b_12 : List AQInterval := [⟨1,207,7,1575401,1656230,12808916201,12375257618,0⟩,⟨1,210,7,1656231,1745966,0,0,0⟩,⟨1,214,7,1745967,1845474,0,0,0⟩,⟨1,207,6,1845475,1989909,9963598834,9603198661,0⟩,⟨1,212,6,1989910,2147880,0,0,0⟩,⟨1,217,6,2147881,2287561,1884567072,1513695627,0⟩,⟨1,209,5,2287562,2498665,21507732405,21197304607,0⟩,⟨1,215,5,2498666,2718534,11631725821,11321298023,0⟩,⟨0,168,0,2718535,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_12 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_2_1_b_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (252945, 32022606, 11858242, 4786006302)
  | 1 => (202620, 22495000, 9220816, 2917817980)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_12 : checkProfileFor 0 true 12 2 1 ivs_Hi_2_1_b_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_12) (mask := mask_Hi_2_1_b_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_143.symm | inr hi => subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_2_1_b_12_0.symm | inr hi => subst hi; exact hst_Hi_2_1_b_12_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_13_1 : statsWU 187 71 32 = (201300, 22246840, 9158820, 2871163900) := by decide +kernel
private def ivs_Hi_2_1_b_13 : List AQInterval := [⟨1,212,7,1706472,1787808,0,0,0⟩,⟨1,216,7,1787809,1882656,0,0,0⟩,⟨1,208,6,1882657,2013224,10547090833,10183359830,0⟩,⟨1,213,6,2013225,2171725,0,0,0⟩,⟨1,218,6,2171726,2309367,0,0,0⟩,⟨1,209,5,2309368,2494636,20963232405,20652948718,0⟩,⟨1,215,5,2494637,2714931,11087225821,10776942134,0⟩,⟨1,145,0,2714932,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_13 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_2_1_b_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (201300, 22246840, 9158820, 2871163900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_13 : checkProfileFor 0 true 13 2 1 ivs_Hi_2_1_b_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_13) (mask := mask_Hi_2_1_b_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_2_1_b_13_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_14_1 : statsWU 186 71 32 = (199980, 22000000, 9096824, 2825004820) := by decide +kernel
private def ivs_Hi_2_1_b_14 : List AQInterval := [⟨1,207,6,1837543,1979145,8688598834,8328536111,0⟩,⟨1,212,6,1979146,2135727,0,0,0⟩,⟨1,217,6,2135728,2278818,179067072,0,0⟩,⟨1,209,5,2278819,2490561,20360232405,20050108312,0⟩,⟨1,215,5,2490562,2711284,10484225821,10174101728,0⟩,⟨1,221,5,2711285,2926402,0,0,0⟩,⟨1,145,0,2926403,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_14 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_2_1_b_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (199980, 22000000, 9096824, 2825004820)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_14 : checkProfileFor 0 true 14 2 1 ivs_Hi_2_1_b_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_14) (mask := mask_Hi_2_1_b_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_2_1_b_14_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_15_0 : statsWU 215 73 32 = (248787, 31120320, 11657899, 4590207468) := by decide +kernel
private theorem hst_Hi_2_1_b_15_1 : statsWU 185 71 32 = (198660, 21754480, 9034828, 2779338100) := by decide +kernel
private def ivs_Hi_2_1_b_15 : List AQInterval := [⟨1,211,6,1968614,2082456,12011067072,11637515480,0⟩,⟨1,215,6,2082457,2215379,0,0,0⟩,⟨1,207,5,2215380,2423223,17109745676,16805750469,0⟩,⟨1,213,5,2423224,2649314,7131739024,6827743817,0⟩,⟨1,220,5,2649315,2889124,0,0,0⟩,⟨1,209,4,2889125,3221740,11531404562,11291963540,0⟩,⟨0,168,0,3221741,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_15 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_2_1_b_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (248787, 31120320, 11657899, 4590207468)
  | 1 => (198660, 21754480, 9034828, 2779338100)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_15 : checkProfileFor 0 true 15 2 1 ivs_Hi_2_1_b_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_15) (mask := mask_Hi_2_1_b_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_143.symm | inr hi => subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_2_1_b_15_0.symm | inr hi => subst hi; exact hst_Hi_2_1_b_15_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_16_0 : statsWU 214 73 32 = (247401, 30822330, 11591118, 4526139618) := by decide +kernel
private theorem hst_Hi_2_1_b_16_1 : statsWU 184 71 32 = (197340, 21510280, 8972832, 2734161100) := by decide +kernel
private def ivs_Hi_2_1_b_16 : List AQInterval := [⟨1,216,6,2099685,2234427,0,0,0⟩,⟨1,207,5,2234428,2418344,16506745676,16202910063,0⟩,⟨1,213,5,2418345,2645249,6528739024,6224903411,0⟩,⟨1,219,5,2645250,2850929,0,0,0⟩,⟨1,208,4,2850930,3132054,25404888558,25155422095,0⟩,⟨1,215,4,3132055,3483079,4823393867,4581482314,0⟩,⟨0,168,0,3483080,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_16 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_2_1_b_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (247401, 30822330, 11591118, 4526139618)
  | 1 => (197340, 21510280, 8972832, 2734161100)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_16 : checkProfileFor 0 true 16 2 1 ivs_Hi_2_1_b_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_16) (mask := mask_Hi_2_1_b_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_143.symm | inr hi => subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_2_1_b_16_0.symm | inr hi => subst hi; exact hst_Hi_2_1_b_16_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_17_1 : statsWU 183 71 32 = (196020, 21267400, 8910836, 2689471180) := by decide +kernel
private def ivs_Hi_2_1_b_17 : List AQInterval := [⟨1,207,5,2230756,2412902,15842245676,15538585934,0⟩,⟨1,212,5,2412903,2610208,4626745676,4326054303,0⟩,⟨1,218,5,2610209,2812843,0,0,0⟩,⟨1,207,4,2812844,3091486,23468393867,23221547604,0⟩,⟨1,214,4,3091487,3444137,2925899202,2686607849,0⟩,⟨1,145,0,3444138,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_17 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_2_1_b_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (196020, 21267400, 8910836, 2689471180)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_17 : checkProfileFor 0 true 17 2 1 ivs_Hi_2_1_b_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_17) (mask := mask_Hi_2_1_b_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_2_1_b_17_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_18_0 : statsWU 212 73 32 = (244629, 30230508, 11457556, 4399784928) := by decide +kernel
private theorem hst_Hi_2_1_b_18_1 : statsWU 182 71 32 = (194700, 21025840, 8848840, 2645265700) := by decide +kernel
private def ivs_Hi_2_1_b_18 : List AQInterval := [⟨1,211,5,2361827,2572996,2772752360,2475205227,0⟩,⟨1,217,5,2572997,2774101,0,0,0⟩,⟨1,207,4,2774102,3087395,22991393867,22744673850,0⟩,⟨1,214,4,3087396,3440216,2583899202,2344698365,0⟩,⟨1,222,4,3440217,3755656,0,0,0⟩,⟨0,167,0,3755657,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_18 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_2_1_b_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (244629, 30230508, 11457556, 4399784928)
  | 1 => (194700, 21025840, 8848840, 2645265700)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_18 : checkProfileFor 0 true 18 2 1 ivs_Hi_2_1_b_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_18) (mask := mask_Hi_2_1_b_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_143.symm | inr hi => subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_2_1_b_18_0.symm | inr hi => subst hi; exact hst_Hi_2_1_b_18_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_19_1 : statsWU 181 71 32 = (193380, 20785600, 8786844, 2601542020) := by decide +kernel
private def ivs_Hi_2_1_b_19 : List AQInterval := [⟨1,215,5,2492898,2690644,6486725821,6177659733,0⟩,⟨1,221,5,2690645,2890707,0,0,0⟩,⟨1,209,4,2890708,3204705,10239904562,10000805357,0⟩,⟨1,216,4,3204706,3506388,5127888558,4883788741,0⟩,⟨1,224,4,3506389,3821230,0,0,0⟩,⟨1,145,0,3821231,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_19 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_2_1_b_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (193380, 20785600, 8786844, 2601542020)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_19 : checkProfileFor 0 true 19 2 1 ivs_Hi_2_1_b_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_19) (mask := mask_Hi_2_1_b_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_2_1_b_19_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_20_0 : statsWU 210 73 32 = (241857, 29644230, 11323994, 4275786438) := by decide +kernel
private theorem hst_Hi_2_1_b_20_1 : statsWU 180 71 32 = (192060, 20546680, 8724848, 2558297500) := by decide +kernel
private def ivs_Hi_2_1_b_20 : List AQInterval := [⟨1,219,5,2623969,2821463,0,0,0⟩,⟨1,208,4,2821464,3115865,23187888558,22939008861,0⟩,⟨1,214,4,3115866,3432244,1770899202,1531913539,0⟩,⟨1,222,4,3432245,3743112,0,0,0⟩,⟨1,207,3,3743113,4229883,26110043401,25921863019,0⟩,⟨0,168,0,4229884,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_20 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_2_1_b_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (241857, 29644230, 11323994, 4275786438)
  | 1 => (192060, 20546680, 8724848, 2558297500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_20 : checkProfileFor 0 true 20 2 1 ivs_Hi_2_1_b_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_20) (mask := mask_Hi_2_1_b_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_143.symm | inr hi => subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_2_1_b_20_0.symm | inr hi => subst hi; exact hst_Hi_2_1_b_20_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_21_1 : statsWU 179 71 32 = (190740, 20309080, 8662852, 2515529500) := by decide +kernel
private def ivs_Hi_2_1_b_21 : List AQInterval := [⟨1,206,4,2755040,3034426,19988399202,19744591974,0⟩,⟨1,213,4,3034427,3344595,14573383276,14324686596,0⟩,⟨1,220,4,3344596,3661801,0,0,0⟩,⟨1,206,3,3661802,4181658,24178047393,23991963171,0⟩,⟨1,145,0,4181659,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_21 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_2_1_b_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (190740, 20309080, 8662852, 2515529500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_21 : checkProfileFor 0 true 21 2 1 ivs_Hi_2_1_b_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_21) (mask := mask_Hi_2_1_b_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_2_1_b_21_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_22_1 : statsWU 178 71 32 = (189420, 20072800, 8600856, 2473235380) := by decide +kernel
private def ivs_Hi_2_1_b_22 : List AQInterval := [⟨1,209,4,2886111,3190446,8807404562,8568684492,0⟩,⟨1,216,4,3190447,3495010,3387888558,3144249261,0⟩,⟨1,224,4,3495011,3801990,0,0,0⟩,⟨1,208,3,3801991,4328780,14644051404,14462082881,0⟩,⟨1,145,0,4328781,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_22 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_2_1_b_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (189420, 20072800, 8600856, 2473235380)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_22 : checkProfileFor 0 true 22 2 1 ivs_Hi_2_1_b_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_22) (mask := mask_Hi_2_1_b_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_2_1_b_22_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_23_0 : statsWU 207 73 32 = (237699, 28775208, 11123651, 4094158068) := by decide +kernel
private theorem hst_Hi_2_1_b_23_1 : statsWU 177 71 32 = (188100, 19837840, 8538860, 2431412500) := by decide +kernel
private def ivs_Hi_2_1_b_23 : List AQInterval := [⟨1,212,4,3017182,3300296,11844888558,11599010975,0⟩,⟨1,219,4,3300297,3611009,0,0,0⟩,⟨1,205,3,3611010,4126979,21950551404,21766649094,0⟩,⟨1,214,3,4126980,4700169,0,0,0⟩,⟨0,167,0,4700170,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_23 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_2_1_b_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (237699, 28775208, 11123651, 4094158068)
  | 1 => (188100, 19837840, 8538860, 2431412500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_23 : checkProfileFor 0 true 23 2 1 ivs_Hi_2_1_b_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_23) (mask := mask_Hi_2_1_b_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_143.symm | inr hi => subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_2_1_b_23_0.symm | inr hi => subst hi; exact hst_Hi_2_1_b_23_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_24_1 : statsWU 176 71 32 = (186780, 19604200, 8476864, 2390058220) := by decide +kernel
private def ivs_Hi_2_1_b_24 : List AQInterval := [⟨1,215,4,3148253,3451699,759893867,519057787,0⟩,⟨1,222,4,3451700,3712955,0,0,0⟩,⟨1,206,3,3712956,4169641,23092047393,22906250599,0⟩,⟨1,214,3,4169642,4694766,0,0,0⟩,⟨1,145,0,4694767,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_24 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_2_1_b_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (186780, 19604200, 8476864, 2390058220)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_24 : checkProfileFor 0 true 24 2 1 ivs_Hi_2_1_b_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_24) (mask := mask_Hi_2_1_b_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_2_1_b_24_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_25_1 : statsWU 175 71 32 = (185460, 19371880, 8414868, 2349169900) := by decide +kernel
private def ivs_Hi_2_1_b_25 : List AQInterval := [⟨1,218,4,3279324,3559580,0,0,0⟩,⟨1,204,3,3559581,4008565,31489043401,31299439377,0⟩,⟨1,212,3,4008566,4553093,7652547393,7470836920,0⟩,⟨1,222,3,4553094,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_25 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_2_1_b_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (185460, 19371880, 8414868, 2349169900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_25 : checkProfileFor 0 true 25 2 1 ivs_Hi_2_1_b_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_25) (mask := mask_Hi_2_1_b_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_2_1_b_25_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_26_1 : statsWU 174 71 32 = (184140, 19140880, 8352872, 2308744900) := by decide +kernel
private def ivs_Hi_2_1_b_26 : List AQInterval := [⟨1,221,4,3410395,3659273,0,0,0⟩,⟨1,205,3,3659274,4113878,20747551404,20563967488,0⟩,⟨1,213,3,4113879,4592454,8743043401,8559459485,0⟩,⟨1,223,3,4592455,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_26 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_2_1_b_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (184140, 19140880, 8352872, 2308744900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_26 : checkProfileFor 0 true 26 2 1 ivs_Hi_2_1_b_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_26) (mask := mask_Hi_2_1_b_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_2_1_b_26_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_27_1 : statsWU 173 71 32 = (182820, 18911200, 8290876, 2268780580) := by decide +kernel
private def ivs_Hi_2_1_b_27 : List AQInterval := [⟨1,203,3,3541466,3952989,28981047393,28793691977,0⟩,⟨1,210,3,3952990,4454713,3872555433,3695037280,0⟩,⟨1,220,3,4454714,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_27 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_2_1_b_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (182820, 18911200, 8290876, 2268780580)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_27 : checkProfileFor 0 true 27 2 1 ivs_Hi_2_1_b_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_27) (mask := mask_Hi_2_1_b_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_2_1_b_27_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_28_1 : statsWU 172 71 32 = (181500, 18682840, 8228880, 2229274300) := by decide +kernel
private def ivs_Hi_2_1_b_28 : List AQInterval := [⟨1,206,3,3672537,4152837,21061047393,20875788137,0⟩,⟨1,214,3,4152838,4671338,0,0,0⟩,⟨1,224,3,4671339,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_28 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_2_1_b_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (181500, 18682840, 8228880, 2229274300)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_28 : checkProfileFor 0 true 28 2 1 ivs_Hi_2_1_b_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_28) (mask := mask_Hi_2_1_b_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_2_1_b_28_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_29_1 : statsWU 171 71 32 = (180180, 18455800, 8166884, 2190223420) := by decide +kernel
private def ivs_Hi_2_1_b_29 : List AQInterval := [⟨1,208,3,3803608,4300498,11813551404,11632332020,0⟩,⟨1,217,3,4300499,4770000,1195039429,1011876333,0⟩]
private def mask_Hi_2_1_b_29 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_2_1_b_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (180180, 18455800, 8166884, 2190223420)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_29 : checkProfileFor 0 true 29 2 1 ivs_Hi_2_1_b_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_29) (mask := mask_Hi_2_1_b_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_2_1_b_29_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_30_1 : statsWU 170 71 32 = (178860, 18230080, 8104888, 2151625300) := by decide +kernel
private def ivs_Hi_2_1_b_30 : List AQInterval := [⟨1,210,3,3934679,4386857,13771043401,13586128741,0⟩,⟨1,218,3,4386858,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_30 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_2_1_b_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (178860, 18230080, 8104888, 2151625300)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_30 : checkProfileFor 0 true 30 2 1 ivs_Hi_2_1_b_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_30) (mask := mask_Hi_2_1_b_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_2_1_b_30_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_31_1 : statsWU 169 71 32 = (177540, 18005680, 8042892, 2113477300) := by decide +kernel
private def ivs_Hi_2_1_b_31 : List AQInterval := [⟨1,212,3,4065750,4529110,4595547393,4414646006,0⟩,⟨1,221,3,4529111,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_31 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_2_1_b_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (177540, 18005680, 8042892, 2113477300)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_31 : checkProfileFor 0 true 31 2 1 ivs_Hi_2_1_b_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_31) (mask := mask_Hi_2_1_b_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_2_1_b_31_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_32_1 : statsWU 168 71 32 = (176220, 17782600, 7980896, 2075776780) := by decide +kernel
private def ivs_Hi_2_1_b_32 : List AQInterval := [⟨1,215,3,4196821,4692417,0,0,0⟩,⟨1,224,3,4692418,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_32 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_2_1_b_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (176220, 17782600, 7980896, 2075776780)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_32 : checkProfileFor 0 true 32 2 1 ivs_Hi_2_1_b_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_32) (mask := mask_Hi_2_1_b_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_2_1_b_32_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_33_1 : statsWU 167 71 32 = (174900, 17560840, 7918900, 2038521100) := by decide +kernel
private def ivs_Hi_2_1_b_33 : List AQInterval := [⟨1,217,3,4327892,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_33 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_2_1_b_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (174900, 17560840, 7918900, 2038521100)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_33 : checkProfileFor 0 true 33 2 1 ivs_Hi_2_1_b_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_33) (mask := mask_Hi_2_1_b_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_2_1_b_33_1.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_b_34_1 : statsWU 166 71 32 = (173580, 17340400, 7856904, 2001707620) := by decide +kernel
private def ivs_Hi_2_1_b_34 : List AQInterval := [⟨1,219,3,4458963,4770000,0,0,0⟩]
private def mask_Hi_2_1_b_34 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_2_1_b_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (173580, 17340400, 7856904, 2001707620)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_b_34 : checkProfileFor 0 true 34 2 1 ivs_Hi_2_1_b_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_b) (ySt := yStLit) (pSt := pSt_Hi_2_1_b_34) (mask := mask_Hi_2_1_b_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_b_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Hi_2_1_b_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_2_1_b_34_1.symm)
    (by decide +kernel)

theorem groupHi_2_1_b_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 2 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_Hi_2_1_b_8, hpr_Hi_2_1_b_8⟩
  | 9 => exact ⟨ivs_Hi_2_1_b_9, hpr_Hi_2_1_b_9⟩
  | 10 => exact ⟨ivs_Hi_2_1_b_10, hpr_Hi_2_1_b_10⟩
  | 11 => exact ⟨ivs_Hi_2_1_b_11, hpr_Hi_2_1_b_11⟩
  | 12 => exact ⟨ivs_Hi_2_1_b_12, hpr_Hi_2_1_b_12⟩
  | 13 => exact ⟨ivs_Hi_2_1_b_13, hpr_Hi_2_1_b_13⟩
  | 14 => exact ⟨ivs_Hi_2_1_b_14, hpr_Hi_2_1_b_14⟩
  | 15 => exact ⟨ivs_Hi_2_1_b_15, hpr_Hi_2_1_b_15⟩
  | 16 => exact ⟨ivs_Hi_2_1_b_16, hpr_Hi_2_1_b_16⟩
  | 17 => exact ⟨ivs_Hi_2_1_b_17, hpr_Hi_2_1_b_17⟩
  | 18 => exact ⟨ivs_Hi_2_1_b_18, hpr_Hi_2_1_b_18⟩
  | 19 => exact ⟨ivs_Hi_2_1_b_19, hpr_Hi_2_1_b_19⟩
  | 20 => exact ⟨ivs_Hi_2_1_b_20, hpr_Hi_2_1_b_20⟩
  | 21 => exact ⟨ivs_Hi_2_1_b_21, hpr_Hi_2_1_b_21⟩
  | 22 => exact ⟨ivs_Hi_2_1_b_22, hpr_Hi_2_1_b_22⟩
  | 23 => exact ⟨ivs_Hi_2_1_b_23, hpr_Hi_2_1_b_23⟩
  | 24 => exact ⟨ivs_Hi_2_1_b_24, hpr_Hi_2_1_b_24⟩
  | 25 => exact ⟨ivs_Hi_2_1_b_25, hpr_Hi_2_1_b_25⟩
  | 26 => exact ⟨ivs_Hi_2_1_b_26, hpr_Hi_2_1_b_26⟩
  | 27 => exact ⟨ivs_Hi_2_1_b_27, hpr_Hi_2_1_b_27⟩
  | 28 => exact ⟨ivs_Hi_2_1_b_28, hpr_Hi_2_1_b_28⟩
  | 29 => exact ⟨ivs_Hi_2_1_b_29, hpr_Hi_2_1_b_29⟩
  | 30 => exact ⟨ivs_Hi_2_1_b_30, hpr_Hi_2_1_b_30⟩
  | 31 => exact ⟨ivs_Hi_2_1_b_31, hpr_Hi_2_1_b_31⟩
  | 32 => exact ⟨ivs_Hi_2_1_b_32, hpr_Hi_2_1_b_32⟩
  | 33 => exact ⟨ivs_Hi_2_1_b_33, hpr_Hi_2_1_b_33⟩
  | 34 => exact ⟨ivs_Hi_2_1_b_34, hpr_Hi_2_1_b_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
