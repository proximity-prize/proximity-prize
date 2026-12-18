import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Lo_9_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (yB178, yT178)
  | 5 => (yB250, yT250)
  | 7 => (yB206, yT206)
  | 9 => (yB276, yT276)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo_9_2_7_2 : statsWU 210 66 32 = (205590, 24867920, 8786228, 3570547750) := by decide +kernel
private theorem hst_Lo_9_2_7_5 : statsWU 203 54 27 = (138768, 15907164, 4871034, 2194772524) := by decide +kernel
private theorem hst_Lo_9_2_7_7 : statsWU 203 62 29 = (176460, 20558525, 7076705, 2850327185) := by decide +kernel
private theorem hst_Lo_9_2_7_9 : statsWU 188 49 23 = (106596, 11290644, 3388744, 1442047536) := by decide +kernel
private def ivs_Lo_9_2_7 : List AQInterval := [⟨5,173,3,902188,1236354,0,0,0⟩,⟨5,175,3,1236355,1275035,0,0,0⟩,⟨7,176,3,1275036,1415505,21767534264,21580476598,0⟩,⟨7,179,3,1415506,1563955,24815522916,24623657580,0⟩,⟨7,181,3,1563956,1706663,7623526681,7434862356,0⟩,⟨7,184,3,1706664,1845167,0,0,0⟩,⟨2,191,3,1845168,1998369,0,0,0⟩,⟨9,165,2,1998370,2304493,25587799361,25505606069,0⟩,⟨9,169,2,2304494,2615507,19367795862,19284830802,0⟩,⟨5,183,2,2615508,2963759,30167741766,30062228694,0⟩,⟨2,160,0,2963760,3970000,0,0,0⟩]
private def mask_Lo_9_2_7 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (205590, 24867920, 8786228, 3570547750)
  | 5 => (138768, 15907164, 4871034, 2194772524)
  | 7 => (176460, 20558525, 7076705, 2850327185)
  | 9 => (106596, 11290644, 3388744, 1442047536)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_7 : checkProfileFor 2550 false 7 9 2 ivs_Lo_9_2_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_7) (mask := mask_Lo_9_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_206.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Lo_9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_2_7_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_7_7.symm | inr hi => subst hi; exact hst_Lo_9_2_7_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_8_2 : statsWU 209 66 32 = (204435, 24625370, 8735617, 3519612250) := by decide +kernel
private theorem hst_Lo_9_2_8_5 : statsWU 202 54 27 = (137984, 15748012, 4842936, 2162464668) := by decide +kernel
private theorem hst_Lo_9_2_8_7 : statsWU 202 62 29 = (175440, 20351465, 7034790, 2808294005) := by decide +kernel
private theorem hst_Lo_9_2_8_9 : statsWU 187 49 23 = (105948, 11168820, 3367716, 1419144624) := by decide +kernel
private def ivs_Lo_9_2_8 : List AQInterval := [⟨5,175,3,1033259,1271750,0,0,0⟩,⟨7,176,3,1271751,1409571,21635534264,21448489699,0⟩,⟨7,178,3,1409572,1516423,23555526681,23365281105,0⟩,⟨7,180,3,1516424,1657867,6435530464,6248485899,0⟩,⟨7,183,3,1657868,1801759,0,0,0⟩,⟨2,190,3,1801760,1941513,0,0,0⟩,⟨9,165,2,1941514,2237808,34919795862,34835287266,0⟩,⟨9,168,2,2237809,2555586,18579797609,18497604317,0⟩,⟨5,182,2,2555587,2885315,29075743845,28971164517,0⟩,⟨5,186,2,2885316,3250375,10259743845,10157032005,0⟩,⟨2,161,0,3250376,3970000,0,0,0⟩]
private def mask_Lo_9_2_8 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (204435, 24625370, 8735617, 3519612250)
  | 5 => (137984, 15748012, 4842936, 2162464668)
  | 7 => (175440, 20351465, 7034790, 2808294005)
  | 9 => (105948, 11168820, 3367716, 1419144624)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_8 : checkProfileFor 2550 false 8 9 2 ivs_Lo_9_2_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_8) (mask := mask_Lo_9_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_206.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Lo_9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_2_8_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_8_7.symm | inr hi => subst hi; exact hst_Lo_9_2_8_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_9_2 : statsWU 208 66 32 = (203280, 24383975, 8685006, 3469160695) := by decide +kernel
private theorem hst_Lo_9_2_9_5 : statsWU 201 54 27 = (137200, 15589644, 4814838, 2130474332) := by decide +kernel
private theorem hst_Lo_9_2_9_7 : statsWU 201 62 29 = (174420, 20145425, 6992875, 2766673925) := by decide +kernel
private theorem hst_Lo_9_2_9_9 : statsWU 186 49 23 = (105300, 11047644, 3346688, 1396484712) := by decide +kernel
private def ivs_Lo_9_2_9 : List AQInterval := [⟨5,177,3,1164330,1275908,0,0,0⟩,⟨7,179,3,1275909,1556116,24223522916,24031716336,0⟩,⟨7,181,3,1556117,1698645,7235526681,7046900865,0⟩,⟨7,183,3,1698646,1797461,0,0,0⟩,⟨2,190,3,1797462,1935593,0,0,0⟩,⟨9,165,2,1935594,2234578,34919795862,34835287266,0⟩,⟨9,168,2,2234579,2552629,18579797609,18497604317,0⟩,⟨5,182,2,2552630,2881722,29075743845,28971164517,0⟩,⟨5,186,2,2881723,3247128,10259743845,10157032005,0⟩,⟨2,160,0,3247129,3970000,0,0,0⟩]
private def mask_Lo_9_2_9 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (203280, 24383975, 8685006, 3469160695)
  | 5 => (137200, 15589644, 4814838, 2130474332)
  | 7 => (174420, 20145425, 6992875, 2766673925)
  | 9 => (105300, 11047644, 3346688, 1396484712)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_9 : checkProfileFor 2550 false 9 9 2 ivs_Lo_9_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_9) (mask := mask_Lo_9_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_206.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Lo_9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_2_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_9_7.symm | inr hi => subst hi; exact hst_Lo_9_2_9_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_10_2 : statsWU 207 66 32 = (202125, 24143735, 8634395, 3419190775) := by decide +kernel
private theorem hst_Lo_9_2_10_5 : statsWU 200 54 27 = (136416, 15432060, 4786740, 2098799948) := by decide +kernel
private theorem hst_Lo_9_2_10_7 : statsWU 200 62 29 = (173400, 19940405, 6950960, 2725464905) := by decide +kernel
private theorem hst_Lo_9_2_10_9 : statsWU 185 49 23 = (104652, 10927116, 3325660, 1374066504) := by decide +kernel
private def ivs_Lo_9_2_10 : List AQInterval := [⟨7,181,3,1295401,1618384,25615515444,25420604324,0⟩,⟨7,182,3,1618385,1750681,0,0,0⟩,⟨2,189,3,1750682,1852959,15299456695,15082246085,0⟩,⟨2,191,3,1852960,1982001,0,0,0⟩,⟨9,165,2,1982002,2294275,25587799361,25505606069,0⟩,⟨9,169,2,2294276,2606765,19367795862,19284830802,0⟩,⟨5,183,2,2606766,2943708,30167741766,30062228694,0⟩,⟨5,187,2,2943709,3303591,11351741766,11248096182,0⟩,⟨2,196,2,3303592,3732956,64955642019,64807076679,0⟩,⟨2,161,0,3732957,3970000,0,0,0⟩]
private def mask_Lo_9_2_10 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (202125, 24143735, 8634395, 3419190775)
  | 5 => (136416, 15432060, 4786740, 2098799948)
  | 7 => (173400, 19940405, 6950960, 2725464905)
  | 9 => (104652, 10927116, 3325660, 1374066504)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_10 : checkProfileFor 2550 false 10 9 2 ivs_Lo_9_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_10) (mask := mask_Lo_9_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_206.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Lo_9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_2_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_10_7.symm | inr hi => subst hi; exact hst_Lo_9_2_10_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_11_2 : statsWU 206 66 32 = (200970, 23904650, 8583784, 3369700180) := by decide +kernel
private theorem hst_Lo_9_2_11_5 : statsWU 199 54 27 = (135632, 15275260, 4758642, 2067439948) := by decide +kernel
private theorem hst_Lo_9_2_11_7 : statsWU 199 62 29 = (172380, 19736405, 6909045, 2684664905) := by decide +kernel
private theorem hst_Lo_9_2_11_9 : statsWU 184 49 23 = (104004, 10807236, 3304632, 1351888704) := by decide +kernel
private def ivs_Lo_9_2_11 : List AQInterval := [⟨7,183,3,1426472,1629680,26647508056,26449561474,0⟩,⟨7,183,3,1629681,1786690,0,0,0⟩,⟨2,190,3,1786691,1891074,16143452495,15924490718,0⟩,⟨9,164,2,1891075,2161289,34131797609,34048060781,0⟩,⟨9,167,2,2161290,2482110,17811799361,17730377837,0⟩,⟨9,171,2,2482111,2774523,11591795862,11509602570,0⟩,⟨5,185,2,2774524,3125359,20759741766,20655162438,0⟩,⟨5,189,2,3125360,3466508,1943741766,1841029926,0⟩,⟨2,198,2,3466509,3912846,51095642019,50948452284,0⟩,⟨2,161,0,3912847,3970000,0,0,0⟩]
private def mask_Lo_9_2_11 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (200970, 23904650, 8583784, 3369700180)
  | 5 => (135632, 15275260, 4758642, 2067439948)
  | 7 => (172380, 19736405, 6909045, 2684664905)
  | 9 => (104004, 10807236, 3304632, 1351888704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_11 : checkProfileFor 2550 false 11 9 2 ivs_Lo_9_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_11) (mask := mask_Lo_9_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_206.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Lo_9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_2_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_11_7.symm | inr hi => subst hi; exact hst_Lo_9_2_11_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_12_2 : statsWU 205 66 32 = (199815, 23666720, 8533173, 3320686600) := by decide +kernel
private theorem hst_Lo_9_2_12_5 : statsWU 198 54 27 = (134848, 15119244, 4730544, 2036392764) := by decide +kernel
private theorem hst_Lo_9_2_12_9 : statsWU 183 49 23 = (103356, 10688004, 3283604, 1329950016) := by decide +kernel
private def ivs_Lo_9_2_12 : List AQInterval := [⟨2,191,3,1557543,1731965,37815435915,37587740932,0⟩,⟨2,190,3,1731966,1885077,15619452495,15400542725,0⟩,⟨9,164,2,1885078,2157609,34131797609,34048060781,0⟩,⟨9,167,2,2157610,2478829,17811799361,17730377837,0⟩,⟨9,171,2,2478830,2771714,11591795862,11509602570,0⟩,⟨5,185,2,2771715,3121999,20759741766,20655162438,0⟩,⟨5,189,2,3122000,3463406,1943741766,1841029926,0⟩,⟨2,198,2,3463407,3881261,51091642019,50944452681,0⟩,⟨2,160,0,3881262,3970000,0,0,0⟩]
private def mask_Lo_9_2_12 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_9_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (199815, 23666720, 8533173, 3320686600)
  | 5 => (134848, 15119244, 4730544, 2036392764)
  | 9 => (103356, 10688004, 3283604, 1329950016)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_12 : checkProfileFor 2550 false 12 9 2 ivs_Lo_9_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_12) (mask := mask_Lo_9_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Lo_9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_2_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_12_5.symm | inr hi => subst hi; exact hst_Lo_9_2_12_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_13_2 : statsWU 204 66 32 = (198660, 23429945, 8482562, 3272147725) := by decide +kernel
private theorem hst_Lo_9_2_13_5 : statsWU 197 54 27 = (134064, 14964012, 4702446, 2005656828) := by decide +kernel
private theorem hst_Lo_9_2_13_7 : statsWU 197 62 29 = (170340, 19331465, 6825215, 2604283805) := by decide +kernel
private theorem hst_Lo_9_2_13_9 : statsWU 182 49 23 = (102708, 10569420, 3262576, 1308249144) := by decide +kernel
private def ivs_Lo_9_2_13 : List AQInterval := [⟨7,188,3,1688614,1861916,0,0,0⟩,⟨9,164,2,1861917,2154003,34131797609,34048060781,0⟩,⟨9,167,2,2154004,2475609,17811799361,17730377837,0⟩,⟨9,171,2,2475610,2768956,11591795862,11509602570,0⟩,⟨5,185,2,2768957,3118637,20759741766,20655162438,0⟩,⟨5,189,2,3118638,3460352,1943741766,1841029926,0⟩,⟨7,193,2,3460353,3853437,25915688239,25789346959,0⟩,⟨2,202,2,3853438,3970000,23375642019,23231203494,0⟩]
private def mask_Lo_9_2_13 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198660, 23429945, 8482562, 3272147725)
  | 5 => (134064, 14964012, 4702446, 2005656828)
  | 7 => (170340, 19331465, 6825215, 2604283805)
  | 9 => (102708, 10569420, 3262576, 1308249144)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_13 : checkProfileFor 2550 false 13 9 2 ivs_Lo_9_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_13) (mask := mask_Lo_9_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_206.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Lo_9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_2_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_13_7.symm | inr hi => subst hi; exact hst_Lo_9_2_13_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_14_2 : statsWU 203 66 32 = (197505, 23194325, 8431951, 3224081245) := by decide +kernel
private theorem hst_Lo_9_2_14_5 : statsWU 196 54 27 = (133280, 14809564, 4674348, 1975230572) := by decide +kernel
private theorem hst_Lo_9_2_14_9 : statsWU 181 49 23 = (102060, 10451484, 3241548, 1286784792) := by decide +kernel
private def ivs_Lo_9_2_14 : List AQInterval := [⟨2,195,3,1819685,2087522,0,0,0⟩,⟨9,166,2,2087523,2350905,26355797609,26272832549,0⟩,⟨9,169,2,2350906,2651136,10035799361,9955149605,0⟩,⟨5,183,2,2651137,2930357,30167741766,30062228694,0⟩,⟨5,187,2,2930358,3291468,11351741766,11248096182,0⟩,⟨5,191,2,3291469,3573028,0,0,0⟩,⟨2,199,2,3573029,3926454,53595639199,53447081799,0⟩,⟨2,203,2,3926455,3970000,25939639199,25793826657,0⟩]
private def mask_Lo_9_2_14 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_9_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (197505, 23194325, 8431951, 3224081245)
  | 5 => (133280, 14809564, 4674348, 1975230572)
  | 9 => (102060, 10451484, 3241548, 1286784792)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_14 : checkProfileFor 2550 false 14 9 2 ivs_Lo_9_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_14) (mask := mask_Lo_9_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Lo_9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_2_14_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_14_5.symm | inr hi => subst hi; exact hst_Lo_9_2_14_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_15_2 : statsWU 202 66 32 = (196350, 22959860, 8381340, 3176484850) := by decide +kernel
private theorem hst_Lo_9_2_15_5 : statsWU 195 54 27 = (132496, 14655900, 4646250, 1945112428) := by decide +kernel
private theorem hst_Lo_9_2_15_7 : statsWU 195 62 29 = (168300, 18930605, 6741385, 2525514305) := by decide +kernel
private theorem hst_Lo_9_2_15_9 : statsWU 180 49 23 = (101412, 10334196, 3220520, 1265555664) := by decide +kernel
private def ivs_Lo_9_2_15 : List AQInterval := [⟨2,197,3,1950756,2102979,0,0,0⟩,⟨9,167,2,2102980,2409695,27127795862,27044060622,0⟩,⟨9,170,2,2409696,2709193,10803797609,10722376085,0⟩,⟨5,184,2,2709194,3049307,19667743845,19564098261,0⟩,⟨5,188,2,3049308,3398031,851743845,749965749,0⟩,⟨7,192,2,3398032,3705160,40203685711,40074922731,0⟩,⟨2,200,2,3705161,3970000,37195642019,37049831859,0⟩]
private def mask_Lo_9_2_15 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (196350, 22959860, 8381340, 3176484850)
  | 5 => (132496, 14655900, 4646250, 1945112428)
  | 7 => (168300, 18930605, 6741385, 2525514305)
  | 9 => (101412, 10334196, 3220520, 1265555664)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_15 : checkProfileFor 2550 false 15 9 2 ivs_Lo_9_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_15) (mask := mask_Lo_9_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_206.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Lo_9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_2_15_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_15_7.symm | inr hi => subst hi; exact hst_Lo_9_2_15_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_16_2 : statsWU 201 66 32 = (195195, 22726550, 8330729, 3129356230) := by decide +kernel
private theorem hst_Lo_9_2_16_5 : statsWU 194 54 27 = (131712, 14503020, 4618152, 1915300828) := by decide +kernel
private theorem hst_Lo_9_2_16_9 : statsWU 179 49 23 = (100764, 10217556, 3199492, 1244560464) := by decide +kernel
private def ivs_Lo_9_2_16 : List AQInterval := [⟨9,167,2,2081827,2406959,27103795862,27020063004,0⟩,⟨9,170,2,2406960,2706550,10803797609,10722376085,0⟩,⟨5,184,2,2706551,3046047,19667743845,19564098261,0⟩,⟨5,188,2,3046048,3337935,12467739693,12363160365,0⟩,⟨5,191,2,3337936,3566560,0,0,0⟩,⟨2,199,2,3566561,3918484,53451639199,53303096091,0⟩,⟨2,203,2,3918485,3970000,25875639199,25729833009,0⟩]
private def mask_Lo_9_2_16 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_9_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (195195, 22726550, 8330729, 3129356230)
  | 5 => (131712, 14503020, 4618152, 1915300828)
  | 9 => (100764, 10217556, 3199492, 1244560464)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_16 : checkProfileFor 2550 false 16 9 2 ivs_Lo_9_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_16) (mask := mask_Lo_9_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Lo_9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_2_16_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_16_5.symm | inr hi => subst hi; exact hst_Lo_9_2_16_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_17_2 : statsWU 200 66 32 = (194040, 22494395, 8280118, 3082693075) := by decide +kernel
private theorem hst_Lo_9_2_17_5 : statsWU 193 54 27 = (130928, 14350924, 4590054, 1885794204) := by decide +kernel
private theorem hst_Lo_9_2_17_7 : statsWU 193 62 29 = (166260, 18533825, 6657555, 2448340085) := by decide +kernel
private def ivs_Lo_9_2_17 : List AQInterval := [⟨5,179,2,2212898,2509151,48943741766,48836365176,0⟩,⟨5,182,2,2509152,2854865,29075743845,28971164517,0⟩,⟨5,186,2,2854866,3161930,21871739693,21766227018,0⟩,⟨5,189,2,3161931,3448405,1943741766,1841029926,0⟩,⟨7,192,2,3448406,3771340,23791690778,23666568288,0⟩,⟨2,201,2,3771341,3970000,20803644851,20660585901,0⟩]
private def mask_Lo_9_2_17 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (194040, 22494395, 8280118, 3082693075)
  | 5 => (130928, 14350924, 4590054, 1885794204)
  | 7 => (166260, 18533825, 6657555, 2448340085)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_17 : checkProfileFor 2550 false 17 9 2 ivs_Lo_9_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_17) (mask := mask_Lo_9_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_206.symm)
    (by intro i hi; unfold mask_Lo_9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_2_17_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_17_5.symm | inr hi => subst hi; exact hst_Lo_9_2_17_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_18_2 : statsWU 199 66 32 = (192885, 22263395, 8229507, 3036493075) := by decide +kernel
private theorem hst_Lo_9_2_18_5 : statsWU 192 54 27 = (130144, 14199612, 4561956, 1856590988) := by decide +kernel
private theorem hst_Lo_9_2_18_7 : statsWU 192 62 29 = (165240, 18336965, 6615640, 2410346105) := by decide +kernel
private def ivs_Lo_9_2_18 : List AQInterval := [⟨5,181,2,2343969,2720236,39535741766,39429298920,0⟩,⟨5,184,2,2720237,3039693,19667743845,19564098261,0⟩,⟨5,188,2,3039694,3331724,12463739693,12359160762,0⟩,⟨5,191,2,3331725,3559907,0,0,0⟩,⟨7,194,2,3559908,3894728,27819685711,27692151843,0⟩,⟨2,203,2,3894729,3970000,25731639199,25585847301,0⟩]
private def mask_Lo_9_2_18 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (192885, 22263395, 8229507, 3036493075)
  | 5 => (130144, 14199612, 4561956, 1856590988)
  | 7 => (165240, 18336965, 6615640, 2410346105)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_18 : checkProfileFor 2550 false 18 9 2 ivs_Lo_9_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_18) (mask := mask_Lo_9_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_206.symm)
    (by intro i hi; unfold mask_Lo_9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_2_18_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_18_5.symm | inr hi => subst hi; exact hst_Lo_9_2_18_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_19_2 : statsWU 198 66 32 = (191730, 22033550, 8178896, 2990753920) := by decide +kernel
private theorem hst_Lo_9_2_19_5 : statsWU 191 54 27 = (129360, 14049084, 4533858, 1827689612) := by decide +kernel
private theorem hst_Lo_9_2_19_7 : statsWU 191 62 29 = (164220, 18141125, 6573725, 2372744825) := by decide +kernel
private def ivs_Lo_9_2_19 : List AQInterval := [⟨5,182,2,2475040,2780214,40551739693,40444373028,0⟩,⟨5,185,2,2780215,3099667,20743741766,20639164026,0⟩,⟨5,188,2,3099668,3386014,851743845,749965749,0⟩,⟨7,192,2,3386015,3689473,39803685711,39674962431,0⟩,⟨2,200,2,3689474,3970000,36899642019,36753861237,0⟩]
private def mask_Lo_9_2_19 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (191730, 22033550, 8178896, 2990753920)
  | 5 => (129360, 14049084, 4533858, 1827689612)
  | 7 => (164220, 18141125, 6573725, 2372744825)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_19 : checkProfileFor 2550 false 19 9 2 ivs_Lo_9_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_19) (mask := mask_Lo_9_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_206.symm)
    (by intro i hi; unfold mask_Lo_9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_2_19_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_19_5.symm | inr hi => subst hi; exact hst_Lo_9_2_19_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_20_2 : statsWU 197 66 32 = (190575, 21804860, 8128285, 2945473300) := by decide +kernel
private theorem hst_Lo_9_2_20_5 : statsWU 190 54 27 = (128576, 13899340, 4505760, 1799088508) := by decide +kernel
private theorem hst_Lo_9_2_20_7 : statsWU 190 62 29 = (163200, 17946305, 6531810, 2335534205) := by decide +kernel
private def ivs_Lo_9_2_20 : List AQInterval := [⟨5,184,2,2606111,2971454,31143739693,31037306772,0⟩,⟨5,187,2,2971455,3273116,11335741766,11232097770,0⟩,⟨5,190,2,3273117,3501797,0,0,0⟩,⟨7,193,2,3501798,3827477,25579688239,25453380307,0⟩,⟨2,202,2,3827478,3970000,23039642019,22895236842,0⟩]
private def mask_Lo_9_2_20 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (190575, 21804860, 8128285, 2945473300)
  | 5 => (128576, 13899340, 4505760, 1799088508)
  | 7 => (163200, 17946305, 6531810, 2335534205)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_20 : checkProfileFor 2550 false 20 9 2 ivs_Lo_9_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_20) (mask := mask_Lo_9_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_206.symm)
    (by intro i hi; unfold mask_Lo_9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_2_20_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_20_5.symm | inr hi => subst hi; exact hst_Lo_9_2_20_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_21_2 : statsWU 196 66 32 = (189420, 21577325, 8077674, 2900648905) := by decide +kernel
private theorem hst_Lo_9_2_21_5 : statsWU 189 54 27 = (127792, 13750380, 4477662, 1770786108) := by decide +kernel
private theorem hst_Lo_9_2_21_7 : statsWU 189 62 29 = (162180, 17752505, 6489895, 2298712205) := by decide +kernel
private def ivs_Lo_9_2_21 : List AQInterval := [⟨5,185,2,2737182,3093983,20679741766,20575170378,0⟩,⟨5,188,2,3093984,3379787,847743845,745966146,0⟩,⟨5,192,2,3379788,3597504,0,0,0⟩,⟨7,194,2,3597505,3952656,11367690778,11243801370,0⟩,⟨2,203,2,3952657,3970000,6759644851,6617979768,0⟩]
private def mask_Lo_9_2_21 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (189420, 21577325, 8077674, 2900648905)
  | 5 => (127792, 13750380, 4477662, 1770786108)
  | 7 => (162180, 17752505, 6489895, 2298712205)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_21 : checkProfileFor 2550 false 21 9 2 ivs_Lo_9_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_21) (mask := mask_Lo_9_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_206.symm)
    (by intro i hi; unfold mask_Lo_9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_2_21_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_21_5.symm | inr hi => subst hi; exact hst_Lo_9_2_21_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_22_2 : statsWU 195 66 32 = (188265, 21350945, 8027063, 2856278425) := by decide +kernel
private theorem hst_Lo_9_2_22_5 : statsWU 188 54 27 = (127008, 13602204, 4449564, 1742780844) := by decide +kernel
private theorem hst_Lo_9_2_22_7 : statsWU 188 62 29 = (161160, 17559725, 6447980, 2262276785) := by decide +kernel
private def ivs_Lo_9_2_22 : List AQInterval := [⟨5,187,2,2868253,3267422,11271741766,11168104122,0⟩,⟨5,190,2,3267423,3495575,0,0,0⟩,⟨7,193,2,3495576,3820561,25255688239,25129412464,0⟩,⟨2,202,2,3820562,3970000,22715642019,22571268999,0⟩]
private def mask_Lo_9_2_22 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (188265, 21350945, 8027063, 2856278425)
  | 5 => (127008, 13602204, 4449564, 1742780844)
  | 7 => (161160, 17559725, 6447980, 2262276785)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_22 : checkProfileFor 2550 false 22 9 2 ivs_Lo_9_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_22) (mask := mask_Lo_9_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_206.symm)
    (by intro i hi; unfold mask_Lo_9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_2_22_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_22_5.symm | inr hi => subst hi; exact hst_Lo_9_2_22_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_23_2 : statsWU 194 66 32 = (187110, 21125720, 7976452, 2812359550) := by decide +kernel
private theorem hst_Lo_9_2_23_5 : statsWU 187 54 27 = (126224, 13454812, 4421466, 1715071148) := by decide +kernel
private theorem hst_Lo_9_2_23_7 : statsWU 187 62 29 = (160140, 17367965, 6406065, 2226225905) := by decide +kernel
private def ivs_Lo_9_2_23 : List AQInterval := [⟨5,188,2,2999324,3317930,12243739693,12139182597,0⟩,⟨5,191,2,3317931,3544078,0,0,0⟩,⟨7,194,2,3544079,3878462,26899685711,26772243153,0⟩,⟨2,202,2,3878463,3970000,22495642019,22351290834,0⟩]
private def mask_Lo_9_2_23 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (187110, 21125720, 7976452, 2812359550)
  | 5 => (126224, 13454812, 4421466, 1715071148)
  | 7 => (160140, 17367965, 6406065, 2226225905)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_23 : checkProfileFor 2550 false 23 9 2 ivs_Lo_9_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_23) (mask := mask_Lo_9_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_206.symm)
    (by intro i hi; unfold mask_Lo_9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_2_23_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_2_23_5.symm | inr hi => subst hi; exact hst_Lo_9_2_23_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_24_2 : statsWU 193 66 32 = (185955, 20901650, 7925841, 2768889970) := by decide +kernel
private theorem hst_Lo_9_2_24_7 : statsWU 186 62 29 = (159120, 17177225, 6364150, 2190557525) := by decide +kernel
private def ivs_Lo_9_2_24 : List AQInterval := [⟨7,190,2,3130395,3444306,50283685711,50153922291,0⟩,⟨7,192,2,3444307,3743132,22951690778,22826651658,0⟩,⟨2,201,2,3743133,3970000,37995639199,37848630099,0⟩]
private def mask_Lo_9_2_24 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_9_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (185955, 20901650, 7925841, 2768889970)
  | 7 => (159120, 17177225, 6364150, 2190557525)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_24 : checkProfileFor 2550 false 24 9 2 ivs_Lo_9_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_24) (mask := mask_Lo_9_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_206.symm)
    (by intro i hi; unfold mask_Lo_9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_2_24_2.symm | inr hi => subst hi; exact hst_Lo_9_2_24_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_25_2 : statsWU 192 66 32 = (184800, 20678735, 7875230, 2725867375) := by decide +kernel
private theorem hst_Lo_9_2_25_7 : statsWU 185 62 29 = (158100, 16987505, 6322235, 2155269605) := by decide +kernel
private def ivs_Lo_9_2_25 : List AQInterval := [⟨7,191,2,3261466,3599483,36335688239,36208312774,0⟩,⟨7,194,2,3599484,3938304,10711690778,10587866478,0⟩,⟨2,203,2,3938305,3970000,24135639199,23990005704,0⟩]
private def mask_Lo_9_2_25 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_9_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (184800, 20678735, 7875230, 2725867375)
  | 7 => (158100, 16987505, 6322235, 2155269605)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_25 : checkProfileFor 2550 false 25 9 2 ivs_Lo_9_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_25) (mask := mask_Lo_9_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_206.symm)
    (by intro i hi; unfold mask_Lo_9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_2_25_2.symm | inr hi => subst hi; exact hst_Lo_9_2_25_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_26_2 : statsWU 191 66 32 = (183645, 20456975, 7824619, 2683289455) := by decide +kernel
private theorem hst_Lo_9_2_26_7 : statsWU 184 62 29 = (157080, 16798805, 6280320, 2120360105) := by decide +kernel
private def ivs_Lo_9_2_26 : List AQInterval := [⟨7,193,2,3392537,3721543,39195683195,39066021407,0⟩,⟨2,201,2,3721544,3970000,37095639199,36948719424,0⟩]
private def mask_Lo_9_2_26 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_9_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (183645, 20456975, 7824619, 2683289455)
  | 7 => (157080, 16798805, 6280320, 2120360105)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_26 : checkProfileFor 2550 false 26 9 2 ivs_Lo_9_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_26) (mask := mask_Lo_9_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_206.symm)
    (by intro i hi; unfold mask_Lo_9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_2_26_2.symm | inr hi => subst hi; exact hst_Lo_9_2_26_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_27_2 : statsWU 190 66 32 = (182490, 20236370, 7774008, 2641153900) := by decide +kernel
private theorem hst_Lo_9_2_27_7 : statsWU 183 62 29 = (156060, 16611125, 6238405, 2085826985) := by decide +kernel
private def ivs_Lo_9_2_27 : List AQInterval := [⟨7,195,2,3523608,3919840,26955683195,26827236227,0⟩,⟨2,203,2,3919841,3970000,23235639199,23090095029,0⟩]
private def mask_Lo_9_2_27 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_9_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (182490, 20236370, 7774008, 2641153900)
  | 7 => (156060, 16611125, 6238405, 2085826985)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_27 : checkProfileFor 2550 false 27 9 2 ivs_Lo_9_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_27) (mask := mask_Lo_9_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_206.symm)
    (by intro i hi; unfold mask_Lo_9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_2_27_2.symm | inr hi => subst hi; exact hst_Lo_9_2_27_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_28_7 : statsWU 182 62 29 = (155040, 16424465, 6196490, 2051668205) := by decide +kernel
private def ivs_Lo_9_2_28 : List AQInterval := [⟨7,196,2,3654679,3970000,13083685711,12957614391,0⟩]
private def mask_Lo_9_2_28 (i : Nat) : Bool := (i == 7)
private def pSt_Lo_9_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (155040, 16424465, 6196490, 2051668205)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_28 : checkProfileFor 2550 false 28 9 2 ivs_Lo_9_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_28) (mask := mask_Lo_9_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_206.symm)
    (by intro i hi; unfold mask_Lo_9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_9_2_28_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_2_29_2 : statsWU 188 66 32 = (180180, 19798625, 7672786, 2558200645) := by decide +kernel
private def ivs_Lo_9_2_29 : List AQInterval := [⟨2,202,2,3785750,3970000,20111642019,19967527446,0⟩]
private def mask_Lo_9_2_29 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_9_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (180180, 19798625, 7672786, 2558200645)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_2_29 : checkProfileFor 2550 false 29 9 2 ivs_Lo_9_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_2) (ySt := yStLit) (pSt := pSt_Lo_9_2_29) (mask := mask_Lo_9_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Lo_9_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_9_2_29_2.symm)
    (by decide +kernel)

theorem groupLo_9_2_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 29) :
    ∃ ivs : List AQInterval, checkProfileFor 2550 false d 9 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_Lo_9_2_7, hpr_Lo_9_2_7⟩
  | 8 => exact ⟨ivs_Lo_9_2_8, hpr_Lo_9_2_8⟩
  | 9 => exact ⟨ivs_Lo_9_2_9, hpr_Lo_9_2_9⟩
  | 10 => exact ⟨ivs_Lo_9_2_10, hpr_Lo_9_2_10⟩
  | 11 => exact ⟨ivs_Lo_9_2_11, hpr_Lo_9_2_11⟩
  | 12 => exact ⟨ivs_Lo_9_2_12, hpr_Lo_9_2_12⟩
  | 13 => exact ⟨ivs_Lo_9_2_13, hpr_Lo_9_2_13⟩
  | 14 => exact ⟨ivs_Lo_9_2_14, hpr_Lo_9_2_14⟩
  | 15 => exact ⟨ivs_Lo_9_2_15, hpr_Lo_9_2_15⟩
  | 16 => exact ⟨ivs_Lo_9_2_16, hpr_Lo_9_2_16⟩
  | 17 => exact ⟨ivs_Lo_9_2_17, hpr_Lo_9_2_17⟩
  | 18 => exact ⟨ivs_Lo_9_2_18, hpr_Lo_9_2_18⟩
  | 19 => exact ⟨ivs_Lo_9_2_19, hpr_Lo_9_2_19⟩
  | 20 => exact ⟨ivs_Lo_9_2_20, hpr_Lo_9_2_20⟩
  | 21 => exact ⟨ivs_Lo_9_2_21, hpr_Lo_9_2_21⟩
  | 22 => exact ⟨ivs_Lo_9_2_22, hpr_Lo_9_2_22⟩
  | 23 => exact ⟨ivs_Lo_9_2_23, hpr_Lo_9_2_23⟩
  | 24 => exact ⟨ivs_Lo_9_2_24, hpr_Lo_9_2_24⟩
  | 25 => exact ⟨ivs_Lo_9_2_25, hpr_Lo_9_2_25⟩
  | 26 => exact ⟨ivs_Lo_9_2_26, hpr_Lo_9_2_26⟩
  | 27 => exact ⟨ivs_Lo_9_2_27, hpr_Lo_9_2_27⟩
  | 28 => exact ⟨ivs_Lo_9_2_28, hpr_Lo_9_2_28⟩
  | 29 => exact ⟨ivs_Lo_9_2_29, hpr_Lo_9_2_29⟩
  | _ + 30 => omega

private def pTbl_Up_3_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB149, yT149)
  | 1 => (yB160, yT160)
  | 3 => (yB178, yT178)
  | 4 => (yB220, yT220)
  | 6 => (yB117, yT117)
  | 10 => (yB164, yT164)
  | 13 => (yB123, yT123)
  | 16 => (yB159, yT159)
  | 17 => (yB142, yT142)
  | 19 => (yB94, yT94)
  | 24 => (yB242, yT242)
  | 41 => (yB72, yT72)
  | 44 => (yB102, yT102)
  | 60 => (yB94, yT94)
  | 63 => (yB173, yT173)
  | 71 => (yB117, yT117)
  | 74 => (yB72, yT72)
  | 90 => (yB105, yT105)
  | 93 => (yB72, yT72)
  | 97 => (yB113, yT113)
  | 109 => (yB76, yT76)
  | 113 => (yB198, yT198)
  | 114 => (yB80, yT80)
  | 122 => (yB94, yT94)
  | 123 => (yB105, yT105)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_3_1_2_0 : statsWU 228 72 32 = (261129, 34312982, 12111704, 5349376846) := by decide +kernel
private theorem hst_Up_3_1_2_4 : statsWU 208 60 28 = (171303, 20308178, 6656834, 2878664932) := by decide +kernel
private theorem hst_Up_3_1_2_24 : statsWU 228 56 25 = (167232, 21346832, 6067243, 3299705968) := by decide +kernel
private def ivs_Up_3_1_2 : List AQInterval := [⟨24,183,9,262139,356040,12228339193,11764262073,0⟩,⟨24,186,9,356041,405806,12526814442,12052832172,0⟩,⟨24,188,9,405807,457850,0,0,0⟩,⟨24,191,9,457851,510337,0,0,0⟩,⟨24,193,9,510338,541942,0,0,0⟩,⟨24,195,9,541943,569139,0,0,0⟩,⟨24,193,8,569140,615733,6911001216,6512654592,0⟩,⟨24,195,8,615734,660844,7342986528,6938694432,0⟩,⟨24,197,8,660845,700629,7776471841,7366234273,0⟩,⟨24,199,8,700630,735109,8221957162,7805774122,0⟩,⟨4,186,8,735110,781968,0,0,0⟩,⟨4,188,8,781969,831050,123483759,0,0⟩,⟨4,190,8,831051,872242,961967121,551659284,0⟩,⟨0,211,9,872243,896902,16031746008,15331167651,0⟩,⟨0,168,0,896903,4770000,0,0,0⟩]
private def mask_Up_3_1_2 (i : Nat) : Bool := (i == 0) || ((i == 4) || ((i == 24)))
private def pSt_Up_3_1_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (261129, 34312982, 12111704, 5349376846)
  | 4 => (171303, 20308178, 6656834, 2878664932)
  | 24 => (167232, 21346832, 6067243, 3299705968)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_2 : checkProfileFor 3301 true 2 3 1 ivs_Up_3_1_2 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_2) (mask := mask_Up_3_1_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_220.symm | inr hi => subst hi; exact hyWU_242.symm)
    (by intro i hi; unfold mask_Up_3_1_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_3_1_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_3_1_2_4.symm | inr hi => subst hi; exact hst_Up_3_1_2_24.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_3_0 : statsWU 227 72 32 = (259776, 34004498, 12047332, 5279042494) := by decide +kernel
private theorem hst_Up_3_1_3_3 : statsWU 213 66 32 = (209055, 25602500, 8938061, 3726281020) := by decide +kernel
private theorem hst_Up_3_1_3_4 : statsWU 207 60 28 = (170346, 20109122, 6618786, 2837261284) := by decide +kernel
private theorem hst_Up_3_1_3_24 : statsWU 227 56 25 = (166400, 21157136, 6036472, 3256455280) := by decide +kernel
private def ivs_Up_3_1_3 : List AQInterval := [⟨24,190,9,393210,488973,0,0,0⟩,⟨24,192,9,488974,521266,0,0,0⟩,⟨24,194,9,521267,550069,0,0,0⟩,⟨24,195,9,550070,562528,0,0,0⟩,⟨24,193,8,562529,606437,6911001216,6512654592,0⟩,⟨24,195,8,606438,653077,7342986528,6938694432,0⟩,⟨24,197,8,653078,692974,7776471841,7366234273,0⟩,⟨24,199,8,692975,726331,8221957162,7805774122,0⟩,⟨24,200,8,726332,750797,0,0,0⟩,⟨4,187,8,750798,797459,0,0,0⟩,⟨4,189,8,797460,845300,505975430,99086954,0⟩,⟨4,191,8,845301,882059,1353458835,939757839,0⟩,⟨4,192,8,882060,897773,1800450574,1383351655,0⟩,⟨4,193,8,897774,912835,0,0,0⟩,⟨3,198,8,912836,951351,0,0,0⟩,⟨3,200,8,951352,1003151,0,0,0⟩,⟨3,202,8,1003152,1050287,256753003,0,0⟩,⟨0,214,8,1050288,1089543,24892446522,24269127144,0⟩,⟨0,168,0,1089544,4770000,0,0,0⟩]
private def mask_Up_3_1_3 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 24))))
private def pSt_Up_3_1_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (259776, 34004498, 12047332, 5279042494)
  | 3 => (209055, 25602500, 8938061, 3726281020)
  | 4 => (170346, 20109122, 6618786, 2837261284)
  | 24 => (166400, 21157136, 6036472, 3256455280)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_3 : checkProfileFor 3301 true 3 3 1 ivs_Up_3_1_3 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_3) (mask := mask_Up_3_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_220.symm | inr hi => subst hi; exact hyWU_242.symm)
    (by intro i hi; unfold mask_Up_3_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_3_1_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_3_1_3_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_3_1_3_4.symm | inr hi => subst hi; exact hst_Up_3_1_3_24.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_4_6 : statsWU 251 79 37 = (347225, 50210369, 17748888, 8614710257) := by decide +kernel
private theorem hst_Up_3_1_4_10 : statsWU 242 69 33 = (262293, 36129760, 11747816, 5954413404) := by decide +kernel
private theorem hst_Up_3_1_4_16 : statsWU 242 70 33 = (268736, 37080077, 12198826, 6114171329) := by decide +kernel
private theorem hst_Up_3_1_4_17 : statsWU 242 73 33 = (287861, 39919978, 13575758, 6592826814) := by decide +kernel
private def ivs_Up_3_1_4 : List AQInterval := [⟨10,213,10,524281,552291,22767920631,21936384678,0⟩,⟨10,212,10,552292,614723,0,0,0⟩,⟨10,214,10,614724,650597,0,0,0⟩,⟨10,216,10,650598,683341,0,0,0⟩,⟨10,218,10,683342,713291,566487395,0,0⟩,⟨10,219,10,713292,724738,945973959,141384778,0⟩,⟨10,220,10,724739,732999,0,0,0⟩,⟨10,216,9,733000,762626,5390780139,4706568107,0⟩,⟨10,217,9,762627,787579,5864767881,5175563971,0⟩,⟨10,219,9,787580,831167,6845743404,6146562487,0⟩,⟨10,221,9,831168,868234,7879218999,7170075764,0⟩,⟨10,223,9,868235,901041,8966694690,8247612957,0⟩,⟨16,224,9,901042,921652,0,0,0⟩,⟨17,226,9,921653,977193,0,0,0⟩,⟨17,228,9,977194,1021093,539590740,0,0⟩,⟨6,237,9,1021094,1067549,23930180319,23002932827,0⟩,⟨6,239,9,1067550,1103294,26073649614,25133644924,0⟩,⟨6,241,9,1103295,1159149,0,0,0⟩,⟨6,244,9,1159150,1220871,0,0,0⟩,⟨6,247,9,1220872,1278644,863164941,0,0⟩,⟨6,186,0,1278645,4770000,0,0,0⟩]
private def mask_Up_3_1_4 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16) || ((i == 17))))
private def pSt_Up_3_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (347225, 50210369, 17748888, 8614710257)
  | 10 => (262293, 36129760, 11747816, 5954413404)
  | 16 => (268736, 37080077, 12198826, 6114171329)
  | 17 => (287861, 39919978, 13575758, 6592826814)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_4 : checkProfileFor 3301 true 4 3 1 ivs_Up_3_1_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_4) (mask := mask_Up_3_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_117.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Up_3_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_3_1_4_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_3_1_4_10.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_3_1_4_16.symm | inr hi => subst hi; exact hst_Up_3_1_4_17.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_5_6 : statsWU 250 79 37 = (345591, 49800235, 17663255, 8511766623) := by decide +kernel
private theorem hst_Up_3_1_5_10 : statsWU 241 69 33 = (261035, 35825324, 11690203, 5880739892) := by decide +kernel
private theorem hst_Up_3_1_5_16 : statsWU 241 70 33 = (267444, 36767413, 12138833, 6038506641) := by decide +kernel
private theorem hst_Up_3_1_5_17 : statsWU 241 73 33 = (286467, 39582630, 13508421, 6511188598) := by decide +kernel
private theorem hst_Up_3_1_5_63 : statsWU 250 67 32 = (258390, 36508824, 11252868, 6202661454) := by decide +kernel
private theorem hst_Up_3_1_5_113 : statsWU 250 63 30 = (231353, 32470051, 9483427, 5506342109) := by decide +kernel
private def ivs_Up_3_1_5 : List AQInterval := [⟨10,219,10,655352,704393,672973959,0,0⟩,⟨113,221,9,704394,716871,8900872245,8252297315,0⟩,⟨113,222,9,716872,731865,0,0,0⟩,⟨63,223,9,731866,773978,2483779057,1799906857,0⟩,⟨63,225,9,773979,816576,3251755810,2558451287,0⟩,⟨63,227,9,816577,852890,4037732583,3334998913,0⟩,⟨63,229,9,852891,883267,4849209393,4137054516,0⟩,⟨63,230,9,883268,896330,5267697819,4550837301,0⟩,⟨63,231,9,896331,907054,0,0,0⟩,⟨16,225,9,907055,925578,0,0,0⟩,⟨17,226,9,925579,966456,0,0,0⟩,⟨17,228,9,966457,1012029,431590740,0,0⟩,⟨17,230,9,1012030,1048773,1868564031,1099489279,0⟩,⟨6,238,9,1048774,1076022,24554164941,23620647231,0⟩,⟨6,240,9,1076023,1127957,0,0,0⟩,⟨6,242,9,1127958,1172091,0,0,0⟩,⟨6,245,9,1172092,1233290,0,0,0⟩,⟨6,248,9,1233291,1288019,1563649614,630131904,0⟩,⟨6,243,8,1288020,1364931,10874500041,10077637671,0⟩,⟨6,246,8,1364932,1432130,14492458617,13678193355,0⟩,⟨6,249,8,1432131,1490575,18267917541,17436345858,0⟩,⟨6,186,0,1490576,4770000,0,0,0⟩]
private def mask_Up_3_1_5 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16) || ((i == 17) || ((i == 63) || ((i == 113))))))
private def pSt_Up_3_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (345591, 49800235, 17663255, 8511766623)
  | 10 => (261035, 35825324, 11690203, 5880739892)
  | 16 => (267444, 36767413, 12138833, 6038506641)
  | 17 => (286467, 39582630, 13508421, 6511188598)
  | 63 => (258390, 36508824, 11252868, 6202661454)
  | 113 => (231353, 32470051, 9483427, 5506342109)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_5 : checkProfileFor 3301 true 5 3 1 ivs_Up_3_1_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_5) (mask := mask_Up_3_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_117.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_142.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_198.symm)
    (by intro i hi; unfold mask_Up_3_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_3_1_5_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_3_1_5_10.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_3_1_5_16.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_3_1_5_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_3_1_5_63.symm | inr hi => subst hi; exact hst_Up_3_1_5_113.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_6_19 : statsWU 249 93 43 = (456654, 67046606, 27316762, 11505659704) := by decide +kernel
private theorem hst_Up_3_1_6_44 : statsWU 290 89 43 = (509762, 84900706, 29432480, 16809082444) := by decide +kernel
private theorem hst_Up_3_1_6_60 : statsWU 290 93 43 = (548658, 91887686, 32991244, 18225631864) := by decide +kernel
private theorem hst_Up_3_1_6_97 : statsWU 290 81 38 = (429858, 70787002, 22607546, 13966383860) := by decide +kernel
private def ivs_Up_3_1_6 : List AQInterval := [⟨97,268,11,786423,877678,968417965,0,0⟩,⟨97,269,11,877679,890301,1539897874,109445339,0⟩,⟨97,270,11,890302,900648,2115877816,677309807,0⟩,⟨97,271,11,900649,908004,0,0,0⟩,⟨44,271,11,908005,920439,0,0,0⟩,⟨44,272,11,920440,943270,0,0,0⟩,⟨44,273,11,943271,962124,0,0,0⟩,⟨44,275,11,962125,997639,0,0,0⟩,⟨44,277,11,997640,1029387,0,0,0⟩,⟨60,279,11,1029388,1064487,18078019034,16294289697,0⟩,⟨60,281,11,1064488,1091441,20512468215,18707919404,0⟩,⟨44,276,10,1091442,1135338,3092351169,1642945854,0⟩,⟨44,279,10,1135339,1193618,6614285559,5137900918,0⟩,⟨44,282,10,1193619,1244230,10257720294,8754461135,0⟩,⟨60,285,10,1244231,1294376,33543391656,31903500183,0⟩,⟨19,251,9,1294377,1382900,1779089769,623256426,0⟩,⟨19,255,9,1382901,1460745,9139508655,7949524975,0⟩,⟨19,259,9,1460746,1536859,0,0,0⟩,⟨19,254,8,1536860,1649218,26044867870,24993018355,0⟩,⟨60,215,0,1649219,4770000,0,0,0⟩]
private def mask_Up_3_1_6 (i : Nat) : Bool := (i == 19) || ((i == 44) || ((i == 60) || ((i == 97))))
private def pSt_Up_3_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (456654, 67046606, 27316762, 11505659704)
  | 44 => (509762, 84900706, 29432480, 16809082444)
  | 60 => (548658, 91887686, 32991244, 18225631864)
  | 97 => (429858, 70787002, 22607546, 13966383860)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_6 : checkProfileFor 3301 true 6 3 1 ivs_Up_3_1_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_6) (mask := mask_Up_3_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_94.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_102.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_94.symm | inr hi => subst hi; exact hyWU_113.symm)
    (by intro i hi; unfold mask_Up_3_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_3_1_6_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_3_1_6_44.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_3_1_6_60.symm | inr hi => subst hi; exact hst_Up_3_1_6_97.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_7_41 : statsWU 303 109 49 = (760975, 135233950, 53340525, 28176494750) := by decide +kernel
private theorem hst_Up_3_1_7_44 : statsWU 289 89 43 = (507694, 84300986, 29310182, 16635163644) := by decide +kernel
private theorem hst_Up_3_1_7_74 : statsWU 346 109 49 = (892125, 177857700, 62805900, 42049410600) := by decide +kernel
private theorem hst_Up_3_1_7_93 : statsWU 333 109 49 = (852475, 164376700, 59944275, 37465315500) := by decide +kernel
private theorem hst_Up_3_1_7_122 : statsWU 313 93 43 = (600270, 107474510, 36174490, 22935123640) := by decide +kernel
private def ivs_Up_3_1_7 : List AQInterval := [⟨122,299,12,917494,923124,0,0,0⟩,⟨44,276,11,923125,999158,0,0,0⟩,⟨74,329,13,999159,1021981,26841567381,23486711338,0⟩,⟨74,331,13,1021982,1048954,29814485465,26426321916,0⟩,⟨74,333,13,1048955,1073420,32790403896,29369069806,0⟩,⟨74,335,13,1073421,1095530,35763322708,32308970128,0⟩,⟨74,336,13,1095531,1113379,0,0,0⟩,⟨93,322,12,1113380,1157819,13588736149,10701388894,0⟩,⟨93,325,12,1157820,1206158,19077122717,16143290335,0⟩,⟨93,328,12,1206159,1249320,24619510023,21639471208,0⟩,⟨93,331,12,1249321,1288357,30202398175,27176478070,0⟩,⟨41,305,11,1288358,1356523,0,0,0⟩,⟨41,309,11,1356524,1426787,0,0,0⟩,⟨41,313,11,1426788,1487461,8054839555,5607009412,0⟩,⟨41,308,10,1487462,1576231,10178128884,8043100599,0⟩,⟨41,313,10,1576232,1662063,23050975320,20851575073,0⟩,⟨41,309,9,1662064,1791334,39346152015,37411087072,0⟩,⟨41,315,9,1791335,1903973,56702486691,54697194433,0⟩,⟨74,257,0,1903974,4770000,0,0,0⟩]
private def mask_Up_3_1_7 (i : Nat) : Bool := (i == 41) || ((i == 44) || ((i == 74) || ((i == 93) || ((i == 122)))))
private def pSt_Up_3_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 41 => (760975, 135233950, 53340525, 28176494750)
  | 44 => (507694, 84300986, 29310182, 16635163644)
  | 74 => (892125, 177857700, 62805900, 42049410600)
  | 93 => (852475, 164376700, 59944275, 37465315500)
  | 122 => (600270, 107474510, 36174490, 22935123640)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_7 : checkProfileFor 3301 true 7 3 1 ivs_Up_3_1_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_7) (mask := mask_Up_3_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_72.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_102.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_72.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_72.symm | inr hi => subst hi; exact hyWU_94.symm)
    (by intro i hi; unfold mask_Up_3_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_3_1_7_41.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_3_1_7_44.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_3_1_7_74.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_3_1_7_93.symm | inr hi => subst hi; exact hst_Up_3_1_7_122.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_8_41 : statsWU 302 109 49 = (757925, 134309800, 53120400, 27896477300) := by decide +kernel
private theorem hst_Up_3_1_8_74 : statsWU 345 109 49 = (889075, 176802400, 62585775, 41684276800) := by decide +kernel
private theorem hst_Up_3_1_8_93 : statsWU 332 109 49 = (849425, 163361050, 59724150, 37127104050) := by decide +kernel
private theorem hst_Up_3_1_8_109 : statsWU 345 106 48 = (847063, 167857242, 58064461, 39530059590) := by decide +kernel
private theorem hst_Up_3_1_8_114 : statsWU 345 104 46 = (815262, 161172306, 54745224, 37927729684) := by decide +kernel
private def ivs_Up_3_1_8 : List AQInterval := [⟨109,336,13,1048565,1079659,17048161985,13733455743,0⟩,⟨114,329,12,1079660,1103334,927543397,0,0⟩,⟨114,331,12,1103335,1142415,3750473395,959916725,0⟩,⟨109,333,12,1142416,1175486,14950644975,12026741166,0⟩,⟨109,335,12,1175487,1206165,18037572549,15084098592,0⟩,⟨93,328,12,1206166,1241522,23074510023,20094880118,0⟩,⟨74,340,12,1241523,1275448,42691046271,39522114856,0⟩,⟨74,342,12,1275449,1310491,0,0,0⟩,⟨41,306,11,1310492,1365087,0,0,0⟩,⟨41,309,11,1365088,1417776,0,0,0⟩,⟨41,312,11,1417777,1467160,3058372824,625072881,0⟩,⟨41,307,10,1467161,1551236,6339659875,4217950940,0⟩,⟨41,312,10,1551237,1640362,18500005836,16313924939,0⟩,⟨41,317,10,1640363,1727870,0,0,0⟩,⟨41,312,9,1727871,1844507,46387068948,44417162888,0⟩,⟨41,318,9,1844508,1977605,0,0,0⟩,⟨41,225,0,1977606,4770000,0,0,0⟩]
private def mask_Up_3_1_8 (i : Nat) : Bool := (i == 41) || ((i == 74) || ((i == 93) || ((i == 109) || ((i == 114)))))
private def pSt_Up_3_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 41 => (757925, 134309800, 53120400, 27896477300)
  | 74 => (889075, 176802400, 62585775, 41684276800)
  | 93 => (849425, 163361050, 59724150, 37127104050)
  | 109 => (847063, 167857242, 58064461, 39530059590)
  | 114 => (815262, 161172306, 54745224, 37927729684)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_8 : checkProfileFor 3301 true 8 3 1 ivs_Up_3_1_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_8) (mask := mask_Up_3_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_72.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_72.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_72.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_76.symm | inr hi => subst hi; exact hyWU_80.symm)
    (by intro i hi; unfold mask_Up_3_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_3_1_8_41.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_3_1_8_74.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_3_1_8_93.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_3_1_8_109.symm | inr hi => subst hi; exact hst_Up_3_1_8_114.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_9_19 : statsWU 246 93 43 = (449922, 65377070, 26901556, 11091610288) := by decide +kernel
private theorem hst_Up_3_1_9_44 : statsWU 287 89 43 = (503558, 83107750, 29065586, 16290914024) := by decide +kernel
private theorem hst_Up_3_1_9_60 : statsWU 287 93 43 = (541926, 89942138, 32576038, 17663364004) := by decide +kernel
private theorem hst_Up_3_1_9_90 : statsWU 265 87 41 = (439215, 67422299, 24710658, 12234135109) := by decide +kernel
private def ivs_Up_3_1_9 : List AQInterval := [⟨44,283,10,1179636,1231436,9912698631,8400930571,0⟩,⟨44,284,10,1231437,1245332,10932677020,9412059433,0⟩,⟨60,285,10,1245333,1260353,30325891656,28686851748,0⟩,⟨60,286,10,1260354,1291327,0,0,0⟩,⟨90,264,9,1291328,1333062,0,0,0⟩,⟨90,266,9,1333063,1378278,2296581882,1137480435,0⟩,⟨19,255,9,1378279,1435076,3612008655,2423487920,0⟩,⟨19,258,9,1435077,1490458,0,0,0⟩,⟨19,252,8,1490459,1581851,18397904001,17362422399,0⟩,⟨19,256,8,1581852,1671442,25489832043,24423906099,0⟩,⟨19,260,8,1671443,1774694,0,0,0⟩,⟨19,265,8,1774695,1884921,0,0,0⟩,⟨19,259,7,1884922,2042880,21945704725,21028671646,0⟩,⟨19,265,7,2042881,2206715,0,0,0⟩,⟨19,186,0,2206716,4770000,0,0,0⟩]
private def mask_Up_3_1_9 (i : Nat) : Bool := (i == 19) || ((i == 44) || ((i == 60) || ((i == 90))))
private def pSt_Up_3_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (449922, 65377070, 26901556, 11091610288)
  | 44 => (503558, 83107750, 29065586, 16290914024)
  | 60 => (541926, 89942138, 32576038, 17663364004)
  | 90 => (439215, 67422299, 24710658, 12234135109)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_9 : checkProfileFor 3301 true 9 3 1 ivs_Up_3_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_9) (mask := mask_Up_3_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_94.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_102.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_94.symm | inr hi => subst hi; exact hyWU_105.symm)
    (by intro i hi; unfold mask_Up_3_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_3_1_9_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_3_1_9_44.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_3_1_9_60.symm | inr hi => subst hi; exact hst_Up_3_1_9_90.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_10_6 : statsWU 245 79 37 = (337421, 47774075, 17235090, 8009262603) := by decide +kernel
private theorem hst_Up_3_1_10_13 : statsWU 220 77 33 = (279225, 35887170, 13757590, 5424179970) := by decide +kernel
private theorem hst_Up_3_1_10_71 : statsWU 227 79 37 = (308009, 40818137, 15693696, 6363391593) := by decide +kernel
private def ivs_Up_3_1_10 : List AQInterval := [⟨71,234,8,1310707,1413657,673129605,0,0⟩,⟨71,236,8,1413658,1450471,2527102770,1773233118,0⟩,⟨6,250,8,1450472,1474478,0,0,0⟩,⟨13,225,7,1474479,1540524,8844051080,8266488731,0⟩,⟨71,232,7,1540525,1600279,18947881114,18300168071,0⟩,⟨71,235,7,1600280,1673652,22519345743,21856645156,0⟩,⟨71,238,7,1673653,1777235,0,0,0⟩,⟨71,242,7,1777236,1870400,3719845743,3062120757,0⟩,⟨71,235,6,1870401,2015295,25860117451,25304400821,0⟩,⟨71,240,6,2015296,2184927,7549627655,7002808192,0⟩,⟨71,245,6,2184928,2331190,0,0,0⟩,⟨71,172,0,2331191,4770000,0,0,0⟩]
private def mask_Up_3_1_10 (i : Nat) : Bool := (i == 6) || ((i == 13) || ((i == 71)))
private def pSt_Up_3_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (337421, 47774075, 17235090, 8009262603)
  | 13 => (279225, 35887170, 13757590, 5424179970)
  | 71 => (308009, 40818137, 15693696, 6363391593)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_10 : checkProfileFor 3301 true 10 3 1 ivs_Up_3_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_10) (mask := mask_Up_3_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_117.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_123.symm | inr hi => subst hi; exact hyWU_117.symm)
    (by intro i hi; unfold mask_Up_3_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_3_1_10_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_3_1_10_13.symm | inr hi => subst hi; exact hst_Up_3_1_10_71.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_11_19 : statsWU 244 93 43 = (445434, 64275266, 26624752, 10821116284) := by decide +kernel
private theorem hst_Up_3_1_11_60 : statsWU 285 93 43 = (537438, 88656326, 32299234, 17294977744) := by decide +kernel
private theorem hst_Up_3_1_11_123 : statsWU 243 87 41 = (395787, 56369873, 22202768, 9419544715) := by decide +kernel
private def ivs_Up_3_1_11 : List AQInterval := [⟨123,250,8,1441778,1524190,864685706,0,0⟩,⟨19,253,8,1524191,1585335,17106385899,16064059620,0⟩,⟨19,256,8,1585336,1654228,21678332043,20613414876,0⟩,⟨19,259,8,1654229,1733337,0,0,0⟩,⟨19,263,8,1733338,1822928,0,0,0⟩,⟨19,256,7,1822929,1954339,13649252339,12753317825,0⟩,⟨19,262,7,1954340,2100554,25367157699,24430549741,0⟩,⟨19,268,7,2100555,2268017,0,0,0⟩,⟨19,261,6,2268018,2480190,34717025836,33924093766,0⟩,⟨19,268,6,2480191,2698761,14516512369,13723580299,0⟩,⟨60,216,0,2698762,4770000,0,0,0⟩]
private def mask_Up_3_1_11 (i : Nat) : Bool := (i == 19) || ((i == 60) || ((i == 123)))
private def pSt_Up_3_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (445434, 64275266, 26624752, 10821116284)
  | 60 => (537438, 88656326, 32299234, 17294977744)
  | 123 => (395787, 56369873, 22202768, 9419544715)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_11 : checkProfileFor 3301 true 11 3 1 ivs_Up_3_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_11) (mask := mask_Up_3_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_94.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_94.symm | inr hi => subst hi; exact hyWU_105.symm)
    (by intro i hi; unfold mask_Up_3_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_3_1_11_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_3_1_11_60.symm | inr hi => subst hi; exact hst_Up_3_1_11_123.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_12_0 : statsWU 218 72 32 = (247599, 31289027, 11467984, 4673411281) := by decide +kernel
private theorem hst_Up_3_1_12_1 : statsWU 188 70 32 = (198198, 21959223, 8906854, 2846085957) := by decide +kernel
private def ivs_Up_3_1_12 : List AQInterval := [⟨1,199,6,1572849,1644790,12306567072,11932937271,0⟩,⟨1,201,6,1644791,1733794,0,0,0⟩,⟨1,204,6,1733795,1826636,0,0,0⟩,⟨1,207,6,1826637,1906144,0,0,0⟩,⟨1,198,5,1906145,2032285,19407739024,19100494769,0⟩,⟨1,202,5,2032286,2205582,7145245676,6843887740,0⟩,⟨1,207,5,2205583,2389235,0,0,0⟩,⟨1,212,5,2389236,2548953,0,0,0⟩,⟨1,202,4,2548954,2851436,14858399202,14615949714,0⟩,⟨0,168,0,2851437,4770000,0,0,0⟩]
private def mask_Up_3_1_12 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_3_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (247599, 31289027, 11467984, 4673411281)
  | 1 => (198198, 21959223, 8906854, 2846085957)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_12 : checkProfileFor 3301 true 12 3 1 ivs_Up_3_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_12) (mask := mask_Up_3_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_3_1_12_0.symm | inr hi => subst hi; exact hst_Up_3_1_12_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_13_0 : statsWU 217 72 32 = (246246, 30994073, 11403612, 4609111309) := by decide +kernel
private theorem hst_Up_3_1_13_1 : statsWU 187 70 32 = (196911, 21717267, 8847201, 2800598229) := by decide +kernel
private def ivs_Up_3_1_13 : List AQInterval := [⟨1,206,6,1703920,1866767,0,0,0⟩,⟨1,197,5,1866768,1986708,17802745676,17498567055,0⟩,⟨1,201,5,1986709,2163535,5588252360,5289960058,0⟩,⟨1,206,5,2163536,2347113,0,0,0⟩,⟨1,211,5,2347114,2513128,0,0,0⟩,⟨1,201,4,2513129,2804513,13245904562,13006009769,0⟩,⟨1,208,4,2804514,3114019,8051388558,7806514988,0⟩,⟨0,168,0,3114020,4770000,0,0,0⟩]
private def mask_Up_3_1_13 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_3_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (246246, 30994073, 11403612, 4609111309)
  | 1 => (196911, 21717267, 8847201, 2800598229)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_13 : checkProfileFor 3301 true 13 3 1 ivs_Up_3_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_13) (mask := mask_Up_3_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_3_1_13_0.symm | inr hi => subst hi; exact hst_Up_3_1_13_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_14_0 : statsWU 216 72 32 = (244893, 30700472, 11339240, 4545399892) := by decide +kernel
private theorem hst_Up_3_1_14_1 : statsWU 186 70 32 = (195624, 21476598, 8787548, 2755593126) := by decide +kernel
private def ivs_Up_3_1_14 : List AQInterval := [⟨1,209,6,1834991,1911262,0,0,0⟩,⟨1,198,5,1911263,2012564,18260239024,17953298474,0⟩,⟨1,201,5,2012565,2155248,5151752360,4853575585,0⟩,⟨1,205,5,2155249,2303966,0,0,0⟩,⟨1,210,5,2303967,2472188,0,0,0⟩,⟨1,200,4,2472189,2709944,26328888558,26079177543,0⟩,⟨1,205,4,2709945,2997288,3593404562,3356064464,0⟩,⟨1,213,4,2997289,3330033,0,0,0⟩,⟨0,168,0,3330034,4770000,0,0,0⟩]
private def mask_Up_3_1_14 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_3_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (244893, 30700472, 11339240, 4545399892)
  | 1 => (195624, 21476598, 8787548, 2755593126)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_14 : checkProfileFor 3301 true 14 3 1 ivs_Up_3_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_14) (mask := mask_Up_3_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_3_1_14_0.symm | inr hi => subst hi; exact hst_Up_3_1_14_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_15_0 : statsWU 215 72 32 = (243540, 30408224, 11274868, 4482274324) := by decide +kernel
private theorem hst_Up_3_1_15_1 : statsWU 185 70 32 = (194337, 21237216, 8727895, 2711068074) := by decide +kernel
private def ivs_Up_3_1_15 : List AQInterval := [⟨1,200,5,1966062,2069417,19431725821,19119233623,0⟩,⟨1,203,5,2069418,2215752,6677239024,6373364108,0⟩,⟨1,207,5,2215753,2363791,0,0,0⟩,⟨1,212,5,2363792,2524475,0,0,0⟩,⟨1,201,4,2524476,2790617,12752404562,12512640382,0⟩,⟨1,207,4,2790618,3067272,6060893867,5818654789,0⟩,⟨1,214,4,3067273,3360684,0,0,0⟩,⟨0,167,0,3360685,4770000,0,0,0⟩]
private def mask_Up_3_1_15 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_3_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (243540, 30408224, 11274868, 4482274324)
  | 1 => (194337, 21237216, 8727895, 2711068074)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_15 : checkProfileFor 3301 true 15 3 1 ivs_Up_3_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_15) (mask := mask_Up_3_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_3_1_15_0.symm | inr hi => subst hi; exact hst_Up_3_1_15_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_16_0 : statsWU 214 72 32 = (242187, 30117329, 11210496, 4419731899) := by decide +kernel
private theorem hst_Up_3_1_16_1 : statsWU 184 70 32 = (193050, 20999121, 8668242, 2667020499) := by decide +kernel
private def ivs_Up_3_1_16 : List AQInterval := [⟨1,204,5,2097133,2238793,6938232405,6631660668,0⟩,⟨1,208,5,2238794,2387000,0,0,0⟩,⟨1,212,5,2387001,2512496,0,0,0⟩,⟨1,201,4,2512497,2783605,12450904562,12211220179,0⟩,⟨1,207,4,2783606,3061405,5718893867,5476745305,0⟩,⟨1,214,4,3061406,3354528,0,0,0⟩,⟨1,201,3,3354529,3836845,28366043401,28177265931,0⟩,⟨0,169,0,3836846,4770000,0,0,0⟩]
private def mask_Up_3_1_16 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_3_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (242187, 30117329, 11210496, 4419731899)
  | 1 => (193050, 20999121, 8668242, 2667020499)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_16 : checkProfileFor 3301 true 16 3 1 ivs_Up_3_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_16) (mask := mask_Up_3_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_3_1_16_0.symm | inr hi => subst hi; exact hst_Up_3_1_16_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_17_0 : statsWU 213 72 32 = (240834, 29827787, 11146124, 4357769911) := by decide +kernel
private theorem hst_Up_3_1_17_1 : statsWU 183 70 32 = (191763, 20762313, 8608589, 2623447827) := by decide +kernel
private def ivs_Up_3_1_17 : List AQInterval := [⟨1,208,5,2228204,2375049,0,0,0⟩,⟨1,212,5,2375050,2498580,0,0,0⟩,⟨1,201,4,2498581,2727141,26046883276,25795149943,0⟩,⟨1,206,4,2727142,3017851,4068899202,3829305335,0⟩,⟨1,213,4,3017852,3308571,0,0,0⟩,⟨1,200,3,3308572,3768999,26632047393,26445313679,0⟩,⟨0,168,0,3769000,4770000,0,0,0⟩]
private def mask_Up_3_1_17 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_3_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (240834, 29827787, 11146124, 4357769911)
  | 1 => (191763, 20762313, 8608589, 2623447827)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_17 : checkProfileFor 3301 true 17 3 1 ivs_Up_3_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_17) (mask := mask_Up_3_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_3_1_17_0.symm | inr hi => subst hi; exact hst_Up_3_1_17_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_18_0 : statsWU 212 72 32 = (239481, 29539598, 11081752, 4296385654) := by decide +kernel
private theorem hst_Up_3_1_18_1 : statsWU 182 70 32 = (190476, 20526792, 8548936, 2580347484) := by decide +kernel
private def ivs_Up_3_1_18 : List AQInterval := [⟨1,214,5,2359275,2537133,0,0,0⟩,⟨1,202,4,2537134,2811658,12908399202,12666465814,0⟩,⟨1,208,4,2811659,3085873,6117888558,5873526721,0⟩,⟨1,214,4,3085874,3338858,0,0,0⟩,⟨1,200,3,3338859,3760925,26407047393,26220373229,0⟩,⟨1,208,3,3760926,4246676,14461039429,14274365265,0⟩,⟨0,169,0,4246677,4770000,0,0,0⟩]
private def mask_Up_3_1_18 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_3_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (239481, 29539598, 11081752, 4296385654)
  | 1 => (190476, 20526792, 8548936, 2580347484)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_18 : checkProfileFor 3301 true 18 3 1 ivs_Up_3_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_18) (mask := mask_Up_3_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_3_1_18_0.symm | inr hi => subst hi; exact hst_Up_3_1_18_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_19_0 : statsWU 211 72 32 = (238128, 29252762, 11017380, 4235576422) := by decide +kernel
private theorem hst_Up_3_1_19_1 : statsWU 181 70 32 = (189189, 20292558, 8489283, 2537716896) := by decide +kernel
private def ivs_Up_3_1_19 : List AQInterval := [⟨1,200,4,2490346,2671618,23682888558,23433877851,0⟩,⟨1,204,4,2671619,2883573,14664888558,14418264615,0⟩,⟨1,209,4,2883574,3134543,0,0,0⟩,⟨1,215,4,3134544,3367617,0,0,0⟩,⟨1,201,3,3367618,3800491,27595043401,27406469989,0⟩,⟨1,208,3,3800492,4301836,2126551404,1947895846,0⟩,⟨0,168,0,4301837,4770000,0,0,0⟩]
private def mask_Up_3_1_19 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_3_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (238128, 29252762, 11017380, 4235576422)
  | 1 => (189189, 20292558, 8489283, 2537716896)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_19 : checkProfileFor 3301 true 19 3 1 ivs_Up_3_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_19) (mask := mask_Up_3_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_3_1_19_0.symm | inr hi => subst hi; exact hst_Up_3_1_19_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_20_1 : statsWU 180 70 32 = (187902, 20059611, 8429630, 2495553489) := by decide +kernel
private def ivs_Up_3_1_20 : List AQInterval := [⟨1,203,4,2621417,2836953,12975893867,12731824619,0⟩,⟨1,208,4,2836954,3073379,5012388558,4768319310,0⟩,⟨1,214,4,3073380,3320871,0,0,0⟩,⟨1,200,3,3320872,3748052,25861047393,25674517737,0⟩,⟨1,207,3,3748053,4193188,12440543401,12255980880,0⟩,⟨1,145,0,4193189,4770000,0,0,0⟩]
private def mask_Up_3_1_20 (i : Nat) : Bool := (i == 1)
private def pSt_Up_3_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (187902, 20059611, 8429630, 2495553489)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_20 : checkProfileFor 3301 true 20 3 1 ivs_Up_3_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_20) (mask := mask_Up_3_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_3_1_20_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_21_0 : statsWU 209 72 32 = (235422, 28683149, 10888636, 4115672209) := by decide +kernel
private theorem hst_Up_3_1_21_1 : statsWU 179 70 32 = (186615, 19827951, 8369977, 2453854689) := by decide +kernel
private def ivs_Up_3_1_21 : List AQInterval := [⟨1,206,4,2752488,2990859,2252399202,2013286102,0⟩,⟨1,212,4,2990860,3235126,0,0,0⟩,⟨1,198,3,3235127,3640434,22766555433,22584036668,0⟩,⟨1,205,3,3640435,4097069,9257551404,9077008508,0⟩,⟨1,214,3,4097070,4596378,0,0,0⟩,⟨0,168,0,4596379,4770000,0,0,0⟩]
private def mask_Up_3_1_21 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_3_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (235422, 28683149, 10888636, 4115672209)
  | 1 => (186615, 19827951, 8369977, 2453854689)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_21 : checkProfileFor 3301 true 21 3 1 ivs_Up_3_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_21) (mask := mask_Up_3_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_3_1_21_0.symm | inr hi => subst hi; exact hst_Up_3_1_21_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_22_0 : statsWU 208 72 32 = (234069, 28400372, 10824264, 4056571816) := by decide +kernel
private theorem hst_Up_3_1_22_1 : statsWU 178 70 32 = (185328, 19597578, 8310324, 2412617922) := by decide +kernel
private def ivs_Up_3_1_22 : List AQInterval := [⟨1,209,4,2883559,3108769,0,0,0⟩,⟨1,215,4,3108770,3335341,0,0,0⟩,⟨1,200,3,3335342,3735238,25175547393,24989199166,0⟩,⟨1,207,3,3735239,4182552,11827043401,11642643253,0⟩,⟨1,215,3,4182553,4637913,0,0,0⟩,⟨0,167,0,4637914,4770000,0,0,0⟩]
private def mask_Up_3_1_22 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_3_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (234069, 28400372, 10824264, 4056571816)
  | 1 => (185328, 19597578, 8310324, 2412617922)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_22 : checkProfileFor 3301 true 22 3 1 ivs_Up_3_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_22) (mask := mask_Up_3_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_3_1_22_0.symm | inr hi => subst hi; exact hst_Up_3_1_22_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_23_1 : statsWU 177 70 32 = (184041, 19368492, 8250671, 2371840614) := by decide +kernel
private def ivs_Up_3_1_23 : List AQInterval := [⟨1,213,4,3014630,3250910,0,0,0⟩,⟨1,199,3,3250911,3679397,23470051404,23285746933,0⟩,⟨1,206,3,3679398,4132144,10093047393,9910691001,0⟩,⟨1,215,3,4132145,4630590,0,0,0⟩,⟨1,196,2,4630591,4770000,36985196927,36855088117,0⟩]
private def mask_Up_3_1_23 (i : Nat) : Bool := (i == 1)
private def pSt_Up_3_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (184041, 19368492, 8250671, 2371840614)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_23 : checkProfileFor 3301 true 23 3 1 ivs_Up_3_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_23) (mask := mask_Up_3_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_3_1_23_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_24_1 : statsWU 176 70 32 = (182754, 19140693, 8191018, 2331520191) := by decide +kernel
private def ivs_Up_3_1_24 : List AQInterval := [⟨1,216,4,3145701,3341864,0,0,0⟩,⟨1,200,3,3341865,3722360,24334047393,24147921883,0⟩,⟨1,207,3,3722361,4171696,11065043401,10880844929,0⟩,⟨1,215,3,4171697,4622577,0,0,0⟩,⟨1,196,2,4622578,4770000,36827696927,36697629802,0⟩]
private def mask_Up_3_1_24 (i : Nat) : Bool := (i == 1)
private def pSt_Up_3_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (182754, 19140693, 8191018, 2331520191)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_24 : checkProfileFor 3301 true 24 3 1 ivs_Up_3_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_24) (mask := mask_Up_3_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_3_1_24_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_25_1 : statsWU 175 70 32 = (181467, 18914181, 8131365, 2291654079) := by decide +kernel
private def ivs_Up_3_1_25 : List AQInterval := [⟨1,199,3,3276772,3664297,22628551404,22444469650,0⟩,⟨1,206,3,3664298,4120501,9331047393,9148892677,0⟩,⟨1,214,3,4120502,4566444,0,0,0⟩,⟨1,195,2,4566445,4770000,35038199595,34909665287,0⟩]
private def mask_Up_3_1_25 (i : Nat) : Bool := (i == 1)
private def pSt_Up_3_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (181467, 18914181, 8131365, 2291654079)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_25 : checkProfileFor 3301 true 25 3 1 ivs_Up_3_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_25) (mask := mask_Up_3_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_3_1_25_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_26_1 : statsWU 174 70 32 = (180180, 18688956, 8071712, 2252239704) := by decide +kernel
private def ivs_Up_3_1_26 : List AQInterval := [⟨1,201,3,3407843,3814149,13669055433,13488944473,0⟩,⟨1,208,3,3814150,4262210,304051404,125878201,0⟩,⟨1,217,3,4262211,4697245,0,0,0⟩,⟨1,196,2,4697246,4770000,27632702275,27507191916,0⟩]
private def mask_Up_3_1_26 (i : Nat) : Bool := (i == 1)
private def pSt_Up_3_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (180180, 18688956, 8071712, 2252239704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_26 : checkProfileFor 3301 true 26 3 1 ivs_Up_3_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_26) (mask := mask_Up_3_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_3_1_26_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_27_1 : statsWU 173 70 32 = (178893, 18465018, 8012059, 2213274492) := by decide +kernel
private def ivs_Up_3_1_27 : List AQInterval := [⟨1,204,3,3538914,3955171,16756043401,16570338711,0⟩,⟨1,211,3,3955172,4404890,0,0,0⟩,⟨1,219,3,4404891,4770000,0,0,0⟩]
private def mask_Up_3_1_27 (i : Nat) : Bool := (i == 1)
private def pSt_Up_3_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (178893, 18465018, 8012059, 2213274492)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_27 : checkProfileFor 3301 true 27 3 1 ivs_Up_3_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_27) (mask := mask_Up_3_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_3_1_27_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_28_1 : statsWU 172 70 32 = (177606, 18242367, 7952406, 2174755869) := by decide +kernel
private def ivs_Up_3_1_28 : List AQInterval := [⟨1,206,3,3669985,4101478,7876047393,7694277767,0⟩,⟨1,214,3,4101479,4540071,0,0,0⟩,⟨1,194,2,4540072,4770000,32882702275,32755802416,0⟩]
private def mask_Up_3_1_28 (i : Nat) : Bool := (i == 1)
private def pSt_Up_3_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (177606, 18242367, 7952406, 2174755869)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_28 : checkProfileFor 3301 true 28 3 1 ivs_Up_3_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_28) (mask := mask_Up_3_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_3_1_28_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_29_1 : statsWU 171 70 32 = (176319, 18021003, 7892753, 2136681261) := by decide +kernel
private def ivs_Up_3_1_29 : List AQInterval := [⟨1,208,3,3801056,4235943,0,0,0⟩,⟨1,216,3,4235944,4621861,0,0,0⟩,⟨1,195,2,4621862,4770000,34168199595,34039895547,0⟩]
private def mask_Up_3_1_29 (i : Nat) : Bool := (i == 1)
private def pSt_Up_3_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (176319, 18021003, 7892753, 2136681261)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_29 : checkProfileFor 3301 true 29 3 1 ivs_Up_3_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_29) (mask := mask_Up_3_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_3_1_29_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_30_1 : statsWU 170 70 32 = (175032, 17800926, 7833100, 2099048094) := by decide +kernel
private def ivs_Up_3_1_30 : List AQInterval := [⟨1,210,3,3932127,4327910,686543401,505091772,0⟩,⟨1,218,3,4327911,4698273,0,0,0⟩,⟨1,196,2,4698274,4770000,26861702275,26736395974,0⟩]
private def mask_Up_3_1_30 (i : Nat) : Bool := (i == 1)
private def pSt_Up_3_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (175032, 17800926, 7833100, 2099048094)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_30 : checkProfileFor 3301 true 30 3 1 ivs_Up_3_1_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_30) (mask := mask_Up_3_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_3_1_30_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_31_1 : statsWU 169 70 32 = (173745, 17582136, 7773447, 2061853794) := by decide +kernel
private def ivs_Up_3_1_31 : List AQInterval := [⟨1,213,3,4063198,4462547,0,0,0⟩,⟨1,193,2,4462548,4770000,39013199595,38883613237,0⟩]
private def mask_Up_3_1_31 (i : Nat) : Bool := (i == 1)
private def pSt_Up_3_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (173745, 17582136, 7773447, 2061853794)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_31 : checkProfileFor 3301 true 31 3 1 ivs_Up_3_1_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_31) (mask := mask_Up_3_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_3_1_31_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_32_1 : statsWU 168 70 32 = (172458, 17364633, 7713794, 2025095787) := by decide +kernel
private def ivs_Up_3_1_32 : List AQInterval := [⟨1,215,3,4194269,4540355,0,0,0⟩,⟨1,194,2,4540356,4770000,31796702275,31670089844,0⟩]
private def mask_Up_3_1_32 (i : Nat) : Bool := (i == 1)
private def pSt_Up_3_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (172458, 17364633, 7713794, 2025095787)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_32 : checkProfileFor 3301 true 32 3 1 ivs_Up_3_1_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_32) (mask := mask_Up_3_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_3_1_32_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_33_1 : statsWU 167 70 32 = (171171, 17148417, 7654141, 1988771499) := by decide +kernel
private def ivs_Up_3_1_33 : List AQInterval := [⟨1,218,3,4325340,4652042,0,0,0⟩,⟨1,195,2,4652043,4770000,32842199595,32714246495,0⟩]
private def mask_Up_3_1_33 (i : Nat) : Bool := (i == 1)
private def pSt_Up_3_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (171171, 17148417, 7654141, 1988771499)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_33 : checkProfileFor 3301 true 33 3 1 ivs_Up_3_1_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_33) (mask := mask_Up_3_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_3_1_33_1.symm)
    (by decide +kernel)

private theorem hst_Up_3_1_34_1 : statsWU 166 70 32 = (169884, 16933488, 7594488, 1952878356) := by decide +kernel
private def ivs_Up_3_1_34 : List AQInterval := [⟨1,193,2,4456411,4770000,37769699595,37640442350,0⟩]
private def mask_Up_3_1_34 (i : Nat) : Bool := (i == 1)
private def pSt_Up_3_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (169884, 16933488, 7594488, 1952878356)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_3_1_34 : checkProfileFor 3301 true 34 3 1 ivs_Up_3_1_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_3_1) (ySt := yStLit) (pSt := pSt_Up_3_1_34) (mask := mask_Up_3_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_3_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Up_3_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_3_1_34_1.symm)
    (by decide +kernel)

theorem groupUp_3_1_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 3 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact ⟨ivs_Up_3_1_2, hpr_Up_3_1_2⟩
  | 3 => exact ⟨ivs_Up_3_1_3, hpr_Up_3_1_3⟩
  | 4 => exact ⟨ivs_Up_3_1_4, hpr_Up_3_1_4⟩
  | 5 => exact ⟨ivs_Up_3_1_5, hpr_Up_3_1_5⟩
  | 6 => exact ⟨ivs_Up_3_1_6, hpr_Up_3_1_6⟩
  | 7 => exact ⟨ivs_Up_3_1_7, hpr_Up_3_1_7⟩
  | 8 => exact ⟨ivs_Up_3_1_8, hpr_Up_3_1_8⟩
  | 9 => exact ⟨ivs_Up_3_1_9, hpr_Up_3_1_9⟩
  | 10 => exact ⟨ivs_Up_3_1_10, hpr_Up_3_1_10⟩
  | 11 => exact ⟨ivs_Up_3_1_11, hpr_Up_3_1_11⟩
  | 12 => exact ⟨ivs_Up_3_1_12, hpr_Up_3_1_12⟩
  | 13 => exact ⟨ivs_Up_3_1_13, hpr_Up_3_1_13⟩
  | 14 => exact ⟨ivs_Up_3_1_14, hpr_Up_3_1_14⟩
  | 15 => exact ⟨ivs_Up_3_1_15, hpr_Up_3_1_15⟩
  | 16 => exact ⟨ivs_Up_3_1_16, hpr_Up_3_1_16⟩
  | 17 => exact ⟨ivs_Up_3_1_17, hpr_Up_3_1_17⟩
  | 18 => exact ⟨ivs_Up_3_1_18, hpr_Up_3_1_18⟩
  | 19 => exact ⟨ivs_Up_3_1_19, hpr_Up_3_1_19⟩
  | 20 => exact ⟨ivs_Up_3_1_20, hpr_Up_3_1_20⟩
  | 21 => exact ⟨ivs_Up_3_1_21, hpr_Up_3_1_21⟩
  | 22 => exact ⟨ivs_Up_3_1_22, hpr_Up_3_1_22⟩
  | 23 => exact ⟨ivs_Up_3_1_23, hpr_Up_3_1_23⟩
  | 24 => exact ⟨ivs_Up_3_1_24, hpr_Up_3_1_24⟩
  | 25 => exact ⟨ivs_Up_3_1_25, hpr_Up_3_1_25⟩
  | 26 => exact ⟨ivs_Up_3_1_26, hpr_Up_3_1_26⟩
  | 27 => exact ⟨ivs_Up_3_1_27, hpr_Up_3_1_27⟩
  | 28 => exact ⟨ivs_Up_3_1_28, hpr_Up_3_1_28⟩
  | 29 => exact ⟨ivs_Up_3_1_29, hpr_Up_3_1_29⟩
  | 30 => exact ⟨ivs_Up_3_1_30, hpr_Up_3_1_30⟩
  | 31 => exact ⟨ivs_Up_3_1_31, hpr_Up_3_1_31⟩
  | 32 => exact ⟨ivs_Up_3_1_32, hpr_Up_3_1_32⟩
  | 33 => exact ⟨ivs_Up_3_1_33, hpr_Up_3_1_33⟩
  | 34 => exact ⟨ivs_Up_3_1_34, hpr_Up_3_1_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
