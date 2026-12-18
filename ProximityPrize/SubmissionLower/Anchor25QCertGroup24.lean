import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Hi_8_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB173, yT173)
  | 1 => (yB184, yT184)
  | 3 => (yB210, yT210)
  | 4 => (yB244, yT244)
  | 6 => (yB134, yT134)
  | 8 => (yB271, yT271)
  | 13 => (yB148, yT148)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_8_1_7_0 : statsWU 223 67 32 = (226314, 28906812, 9826674, 4399038666) := by decide +kernel
private theorem hst_Hi_8_1_7_3 : statsWU 209 61 32 = (178064, 21241200, 7047664, 3026621760) := by decide +kernel
private theorem hst_Hi_8_1_7_4 : statsWU 203 55 28 = (143318, 16462488, 5121284, 2272709642) := by decide +kernel
private def ivs_Hi_8_1_7 : List AQInterval := [⟨0,195,4,900989,1263651,6947206323,6630277650,0⟩,⟨4,175,3,1263652,1531505,892117331,739961523,0⟩,⟨4,180,3,1531506,1747496,0,0,0⟩,⟨3,188,3,1747497,1988723,4451526818,4262495268,0⟩,⟨3,192,3,1988724,2186915,0,0,0⟩,⟨0,205,3,2186916,2468818,11738428082,11508269714,0⟩,⟨0,210,3,2468819,2749667,6044419535,5812375020,0⟩,⟨0,168,0,2749668,4770000,0,0,0⟩]
private def mask_Hi_8_1_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226314, 28906812, 9826674, 4399038666)
  | 3 => (178064, 21241200, 7047664, 3026621760)
  | 4 => (143318, 16462488, 5121284, 2272709642)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_7 : checkProfileFor 0 true 7 8 1 ivs_Hi_8_1_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_7) (mask := mask_Hi_8_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_244.symm)
    (by intro i hi; unfold mask_Hi_8_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_7_3.symm | inr hi => subst hi; exact hst_Hi_8_1_7_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_8_0 : statsWU 222 67 32 = (225126, 28641888, 9773852, 4339960614) := by decide +kernel
private theorem hst_Hi_8_1_8_3 : statsWU 208 61 32 = (177072, 21033872, 7007488, 2983290208) := by decide +kernel
private theorem hst_Hi_8_1_8_4 : statsWU 202 55 28 = (142506, 16297652, 5091646, 2239247934) := by decide +kernel
private def ivs_Hi_8_1_8 : List AQInterval := [⟨0,198,4,1032060,1307754,7550189663,7226487376,0⟩,⟨4,176,3,1307755,1572634,1081114209,927668945,0⟩,⟨4,180,3,1572635,1741805,0,0,0⟩,⟨3,187,3,1741806,1938970,4024030501,3836574247,0⟩,⟨3,191,3,1938971,2139706,0,0,0⟩,⟨0,204,3,2139707,2358120,20270419535,20034609872,0⟩,⟨0,208,3,2358121,2652917,4610428082,4382156258,0⟩,⟨0,213,3,2652918,2912497,0,0,0⟩,⟨0,168,0,2912498,4770000,0,0,0⟩]
private def mask_Hi_8_1_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (225126, 28641888, 9773852, 4339960614)
  | 3 => (177072, 21033872, 7007488, 2983290208)
  | 4 => (142506, 16297652, 5091646, 2239247934)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_8 : checkProfileFor 0 true 8 8 1 ivs_Hi_8_1_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_8) (mask := mask_Hi_8_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_244.symm)
    (by intro i hi; unfold mask_Hi_8_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_8_3.symm | inr hi => subst hi; exact hst_Hi_8_1_8_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_9_0 : statsWU 221 67 32 = (223938, 28378152, 9721030, 4281411222) := by decide +kernel
private theorem hst_Hi_8_1_9_3 : statsWU 207 61 32 = (176080, 20827536, 6967312, 2940372320) := by decide +kernel
private theorem hst_Hi_8_1_9_4 : statsWU 201 55 28 = (141694, 16133628, 5062008, 2206115086) := by decide +kernel
private def ivs_Hi_8_1_9 : List AQInterval := [⟨4,176,3,1163131,1521989,6541104895,6382516893,0⟩,⟨4,179,3,1521990,1699177,0,0,0⟩,⟨3,187,3,1699178,1932312,4007530501,3820078614,0⟩,⟨3,191,3,1932313,2132592,0,0,0⟩,⟨0,204,3,2132593,2350055,20244919535,20009116621,0⟩,⟨0,208,3,2350056,2645450,4608928082,4380656655,0⟩,⟨0,213,3,2645451,2905316,0,0,0⟩,⟨0,217,3,2905317,3062015,0,0,0⟩,⟨0,168,0,3062016,4770000,0,0,0⟩]
private def mask_Hi_8_1_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (223938, 28378152, 9721030, 4281411222)
  | 3 => (176080, 20827536, 6967312, 2940372320)
  | 4 => (141694, 16133628, 5062008, 2206115086)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_9 : checkProfileFor 0 true 9 8 1 ivs_Hi_8_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_9) (mask := mask_Hi_8_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_244.symm)
    (by intro i hi; unfold mask_Hi_8_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_9_3.symm | inr hi => subst hi; exact hst_Hi_8_1_9_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_10_0 : statsWU 220 67 32 = (222750, 28115604, 9668208, 4223388114) := by decide +kernel
private theorem hst_Hi_8_1_10_3 : statsWU 206 61 32 = (175088, 20622192, 6927136, 2897866112) := by decide +kernel
private theorem hst_Hi_8_1_10_4 : statsWU 200 55 28 = (140882, 15970416, 5032370, 2173309474) := by decide +kernel
private def ivs_Hi_8_1_10 : List AQInterval := [⟨4,179,3,1294202,1682041,1669104895,1511806349,0⟩,⟨3,186,3,1682042,1877782,3599534197,3413657606,0⟩,⟨3,190,3,1877783,2083149,0,0,0⟩,⟨0,203,3,2083150,2292870,19515923801,19282007431,0⟩,⟨0,207,3,2292871,2541426,13116919535,12883003165,0⟩,⟨0,211,3,2541427,2804996,0,0,0⟩,⟨0,215,3,2804997,2983538,0,0,0⟩,⟨0,219,3,2983539,3114913,0,0,0⟩,⟨0,203,2,3114914,3784605,54091117291,53924865601,0⟩,⟨0,171,0,3784606,4770000,0,0,0⟩]
private def mask_Hi_8_1_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222750, 28115604, 9668208, 4223388114)
  | 3 => (175088, 20622192, 6927136, 2897866112)
  | 4 => (140882, 15970416, 5032370, 2173309474)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_10 : checkProfileFor 0 true 10 8 1 ivs_Hi_8_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_10) (mask := mask_Hi_8_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_244.symm)
    (by intro i hi; unfold mask_Hi_8_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_10_3.symm | inr hi => subst hi; exact hst_Hi_8_1_10_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_11_0 : statsWU 219 67 32 = (221562, 27854244, 9615386, 4165888914) := by decide +kernel
private theorem hst_Hi_8_1_11_3 : statsWU 205 61 32 = (174096, 20417840, 6886960, 2855769600) := by decide +kernel
private theorem hst_Hi_8_1_11_4 : statsWU 199 55 28 = (140070, 15808016, 5002732, 2140829474) := by decide +kernel
private def ivs_Hi_8_1_11 : List AQInterval := [⟨4,181,3,1425273,1738956,2029098739,1869260981,0⟩,⟨3,187,3,1738957,1918185,3946030501,3758594891,0⟩,⟨3,191,3,1918186,2118428,0,0,0⟩,⟨0,204,3,2118429,2333050,20159419535,19923639250,0⟩,⟨0,207,3,2333051,2580318,3918932377,3692548685,0⟩,⟨0,212,3,2580319,2845471,0,0,0⟩,⟨0,216,3,2845472,3013068,0,0,0⟩,⟨0,219,3,3013069,3105449,0,0,0⟩,⟨3,192,2,3105450,3527616,24854690698,24725319514,0⟩,⟨0,169,0,3527617,4770000,0,0,0⟩]
private def mask_Hi_8_1_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (221562, 27854244, 9615386, 4165888914)
  | 3 => (174096, 20417840, 6886960, 2855769600)
  | 4 => (140070, 15808016, 5002732, 2140829474)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_11 : checkProfileFor 0 true 11 8 1 ivs_Hi_8_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_11) (mask := mask_Hi_8_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_244.symm)
    (by intro i hi; unfold mask_Hi_8_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_11_3.symm | inr hi => subst hi; exact hst_Hi_8_1_11_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_12_0 : statsWU 218 67 32 = (220374, 27594072, 9562564, 4108911246) := by decide +kernel
private theorem hst_Hi_8_1_12_3 : statsWU 204 61 32 = (173104, 20214480, 6846784, 2814080800) := by decide +kernel
private theorem hst_Hi_8_1_12_4 : statsWU 198 55 28 = (139258, 15646428, 4973094, 2108673462) := by decide +kernel
private def ivs_Hi_8_1_12 : List AQInterval := [⟨4,183,3,1556344,1807136,0,0,0⟩,⟨3,189,3,1807137,2024438,0,0,0⟩,⟨3,192,3,2024439,2149644,0,0,0⟩,⟨0,204,3,2149645,2323938,20094919535,19859156321,0⟩,⟨0,207,3,2323939,2525724,13031419535,12797525794,0⟩,⟨0,211,3,2525725,2791058,0,0,0⟩,⟨0,215,3,2791059,2969600,0,0,0⟩,⟨0,218,3,2969601,3069368,0,0,0⟩,⟨4,187,2,3069369,3405027,11698245929,11594283539,0⟩,⟨3,196,2,3405028,3849550,21926685770,21796133114,0⟩,⟨0,169,0,3849551,4770000,0,0,0⟩]
private def mask_Hi_8_1_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220374, 27594072, 9562564, 4108911246)
  | 3 => (173104, 20214480, 6846784, 2814080800)
  | 4 => (139258, 15646428, 4973094, 2108673462)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_12 : checkProfileFor 0 true 12 8 1 ivs_Hi_8_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_12) (mask := mask_Hi_8_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_244.symm)
    (by intro i hi; unfold mask_Hi_8_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_12_3.symm | inr hi => subst hi; exact hst_Hi_8_1_12_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_13_0 : statsWU 217 67 32 = (219186, 27335088, 9509742, 4052452734) := by decide +kernel
private theorem hst_Hi_8_1_13_3 : statsWU 203 61 32 = (172112, 20012112, 6806608, 2772797728) := by decide +kernel
private theorem hst_Hi_8_1_13_4 : statsWU 197 55 28 = (138446, 15485652, 4943456, 2076839814) := by decide +kernel
private def ivs_Hi_8_1_13 : List AQInterval := [⟨3,190,3,1687415,2023837,4876019495,4683968363,0⟩,⟨3,192,3,2023838,2140978,0,0,0⟩,⟨0,204,3,2140979,2314946,20013919535,19778177759,0⟩,⟨0,207,3,2314947,2518065,12966919535,12733042865,0⟩,⟨0,211,3,2518066,2783781,0,0,0⟩,⟨0,215,3,2783782,2962213,0,0,0⟩,⟨0,218,3,2962214,3060128,0,0,0⟩,⟨4,187,2,3060129,3394221,11698245929,11594283539,0⟩,⟨3,195,2,3394222,3751263,21152688230,21023317046,0⟩,⟨0,210,2,3751264,4360837,39125614442,38962192568,0⟩,⟨0,171,0,4360838,4770000,0,0,0⟩]
private def mask_Hi_8_1_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (219186, 27335088, 9509742, 4052452734)
  | 3 => (172112, 20012112, 6806608, 2772797728)
  | 4 => (138446, 15485652, 4943456, 2076839814)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_13 : checkProfileFor 0 true 13 8 1 ivs_Hi_8_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_13) (mask := mask_Hi_8_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_244.symm)
    (by intro i hi; unfold mask_Hi_8_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_13_3.symm | inr hi => subst hi; exact hst_Hi_8_1_13_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_14_0 : statsWU 216 67 32 = (217998, 27077292, 9456920, 3996511002) := by decide +kernel
private theorem hst_Hi_8_1_14_1 : statsWU 186 65 32 = (173349, 18833518, 7273178, 2407115986) := by decide +kernel
private theorem hst_Hi_8_1_14_3 : statsWU 202 61 32 = (171120, 19810736, 6766432, 2731918400) := by decide +kernel
private theorem hst_Hi_8_1_14_4 : statsWU 196 55 28 = (137634, 15325688, 4913818, 2045326906) := by decide +kernel
private theorem hst_Hi_8_1_14_8 : statsWU 181 50 24 = (105975, 10877400, 3436825, 1340098200) := by decide +kernel
private def ivs_Hi_8_1_14 : List AQInterval := [⟨3,192,3,1818486,2132152,0,0,0⟩,⟨0,204,3,2132153,2306060,19913419535,19677704358,0⟩,⟨0,207,3,2306061,2510514,12885919535,12652064303,0⟩,⟨0,210,3,2510515,2726011,0,0,0⟩,⟨0,214,3,2726012,2912615,0,0,0⟩,⟨0,217,3,2912616,3022233,0,0,0⟩,⟨8,176,2,3022234,3274079,6238297609,6156297259,0⟩,⟨4,190,2,3274080,3655499,8572243845,8468281455,0⟩,⟨1,187,2,3655500,4140047,13436694272,13311763930,0⟩,⟨0,169,0,4140048,4770000,0,0,0⟩]
private def mask_Hi_8_1_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Hi_8_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217998, 27077292, 9456920, 3996511002)
  | 1 => (173349, 18833518, 7273178, 2407115986)
  | 3 => (171120, 19810736, 6766432, 2731918400)
  | 4 => (137634, 15325688, 4913818, 2045326906)
  | 8 => (105975, 10877400, 3436825, 1340098200)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_14 : checkProfileFor 0 true 14 8 1 ivs_Hi_8_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_14) (mask := mask_Hi_8_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Hi_8_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_14_4.symm | inr hi => subst hi; exact hst_Hi_8_1_14_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_15_0 : statsWU 215 67 32 = (216810, 26820684, 9404098, 3941083674) := by decide +kernel
private theorem hst_Hi_8_1_15_1 : statsWU 185 65 32 = (172227, 18624826, 7224745, 2368299274) := by decide +kernel
private theorem hst_Hi_8_1_15_3 : statsWU 201 61 32 = (170128, 19610352, 6726256, 2691440832) := by decide +kernel
private theorem hst_Hi_8_1_15_4 : statsWU 195 55 28 = (136822, 15166536, 4884180, 2014133114) := by decide +kernel
private theorem hst_Hi_8_1_15_8 : statsWU 180 50 24 = (105300, 10755225, 3414450, 1317984525) := by decide +kernel
private def ivs_Hi_8_1_15 : List AQInterval := [⟨3,195,3,1949557,2202085,0,0,0⟩,⟨0,205,3,2202086,2402818,11531428082,11301324500,0⟩,⟨0,209,3,2402819,2648399,5109923801,4879820219,0⟩,⟨0,213,3,2648400,2861119,0,0,0⟩,⟨0,216,3,2861120,2981403,0,0,0⟩,⟨0,219,3,2981404,3063531,0,0,0⟩,⟨8,177,2,3063532,3389429,2791299361,2710906861,0⟩,⟨4,191,2,3389430,3707006,9107741766,9002812284,0⟩,⟨1,188,2,3707007,4195161,14450691631,14324444440,0⟩,⟨0,168,0,4195162,4770000,0,0,0⟩]
private def mask_Hi_8_1_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Hi_8_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216810, 26820684, 9404098, 3941083674)
  | 1 => (172227, 18624826, 7224745, 2368299274)
  | 3 => (170128, 19610352, 6726256, 2691440832)
  | 4 => (136822, 15166536, 4884180, 2014133114)
  | 8 => (105300, 10755225, 3414450, 1317984525)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_15 : checkProfileFor 0 true 15 8 1 ivs_Hi_8_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_15) (mask := mask_Hi_8_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Hi_8_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_15_4.symm | inr hi => subst hi; exact hst_Hi_8_1_15_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_16_0 : statsWU 214 67 32 = (215622, 26565264, 9351276, 3886168374) := by decide +kernel
private theorem hst_Hi_8_1_16_1 : statsWU 184 65 32 = (171105, 18417256, 7176312, 2329898824) := by decide +kernel
private theorem hst_Hi_8_1_16_3 : statsWU 200 61 32 = (169136, 19410960, 6686080, 2651363040) := by decide +kernel
private theorem hst_Hi_8_1_16_4 : statsWU 194 55 28 = (136010, 15008196, 4854542, 1983256814) := by decide +kernel
private theorem hst_Hi_8_1_16_8 : statsWU 179 50 24 = (104625, 10633725, 3392075, 1296114525) := by decide +kernel
private def ivs_Hi_8_1_16 : List AQInterval := [⟨3,198,3,2080628,2201194,0,0,0⟩,⟨0,205,3,2201195,2393466,11450428082,11220345938,0⟩,⟨0,208,3,2393467,2592355,4403428082,4175211044,0⟩,⟨0,212,3,2592356,2807721,0,0,0⟩,⟨0,216,3,2807722,2973066,0,0,0⟩,⟨8,176,2,2973067,3254012,6238297609,6156297259,0⟩,⟨4,189,2,3254013,3569818,8044245929,7941250631,0⟩,⟨1,186,2,3569819,3971529,19378191631,19250640295,0⟩,⟨1,191,2,3971530,4525810,3338694272,3216436534,0⟩,⟨0,169,0,4525811,4770000,0,0,0⟩]
private def mask_Hi_8_1_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Hi_8_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215622, 26565264, 9351276, 3886168374)
  | 1 => (171105, 18417256, 7176312, 2329898824)
  | 3 => (169136, 19410960, 6686080, 2651363040)
  | 4 => (136010, 15008196, 4854542, 1983256814)
  | 8 => (104625, 10633725, 3392075, 1296114525)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_16 : checkProfileFor 0 true 16 8 1 ivs_Hi_8_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_16) (mask := mask_Hi_8_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Hi_8_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_16_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_16_4.symm | inr hi => subst hi; exact hst_Hi_8_1_16_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_17_0 : statsWU 213 67 32 = (214434, 26311032, 9298454, 3831762726) := by decide +kernel
private theorem hst_Hi_8_1_17_1 : statsWU 183 65 32 = (169983, 18210808, 7127879, 2291912392) := by decide +kernel
private theorem hst_Hi_8_1_17_4 : statsWU 193 55 28 = (135198, 14850668, 4824904, 1952696382) := by decide +kernel
private theorem hst_Hi_8_1_17_8 : statsWU 178 50 24 = (103950, 10512900, 3369700, 1274486850) := by decide +kernel
private def ivs_Hi_8_1_17 : List AQInterval := [⟨0,208,3,2211699,2528548,13103415285,12867815238,0⟩,⟨0,211,3,2528549,2752368,0,0,0⟩,⟨0,215,3,2752369,2927851,0,0,0⟩,⟨0,218,3,2927852,3018546,0,0,0⟩,⟨8,176,2,3018547,3244035,6238297609,6156297259,0⟩,⟨4,189,2,3244036,3559482,8044245929,7941250631,0⟩,⟨1,186,2,3559483,3961951,19295691631,19168162130,0⟩,⟨1,190,2,3961952,4455194,2272196927,2151275491,0⟩,⟨0,217,2,4455195,4770000,16669117291,16512769957,0⟩]
private def mask_Hi_8_1_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214434, 26311032, 9298454, 3831762726)
  | 1 => (169983, 18210808, 7127879, 2291912392)
  | 4 => (135198, 14850668, 4824904, 1952696382)
  | 8 => (103950, 10512900, 3369700, 1274486850)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_17 : checkProfileFor 0 true 17 8 1 ivs_Hi_8_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_17) (mask := mask_Hi_8_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Hi_8_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_17_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_17_4.symm | inr hi => subst hi; exact hst_Hi_8_1_17_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_18_0 : statsWU 212 67 32 = (213246, 26057988, 9245632, 3777864354) := by decide +kernel
private theorem hst_Hi_8_1_18_1 : statsWU 182 65 32 = (168861, 18005482, 7079446, 2254337734) := by decide +kernel
private theorem hst_Hi_8_1_18_4 : statsWU 192 55 28 = (134386, 14693952, 4795266, 1922450194) := by decide +kernel
private theorem hst_Hi_8_1_18_8 : statsWU 177 50 24 = (103275, 10392750, 3347325, 1253100150) := by decide +kernel
private def ivs_Hi_8_1_18 : List AQInterval := [⟨0,211,3,2342770,2710619,5975415285,5741701782,0⟩,⟨0,214,3,2710620,2877881,0,0,0⟩,⟨0,217,3,2877882,2983298,0,0,0⟩,⟨8,176,2,2983299,3234217,6238297609,6156297259,0⟩,⟨4,189,2,3234218,3549302,8044245929,7941250631,0⟩,⟨1,186,2,3549303,3952509,19196691631,19069188332,0⟩,⟨1,190,2,3952510,4447598,2240696927,2119783828,0⟩,⟨1,196,2,4447599,4770000,0,0,0⟩]
private def mask_Hi_8_1_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213246, 26057988, 9245632, 3777864354)
  | 1 => (168861, 18005482, 7079446, 2254337734)
  | 4 => (134386, 14693952, 4795266, 1922450194)
  | 8 => (103275, 10392750, 3347325, 1253100150)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_18 : checkProfileFor 0 true 18 8 1 ivs_Hi_8_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_18) (mask := mask_Hi_8_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Hi_8_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_18_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_18_4.symm | inr hi => subst hi; exact hst_Hi_8_1_18_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_19_0 : statsWU 211 67 32 = (212058, 25806132, 9192810, 3724470882) := by decide +kernel
private theorem hst_Hi_8_1_19_1 : statsWU 181 65 32 = (167739, 17801278, 7031013, 2217172606) := by decide +kernel
private theorem hst_Hi_8_1_19_3 : statsWU 197 61 32 = (166160, 18818736, 6565552, 2533508480) := by decide +kernel
private theorem hst_Hi_8_1_19_4 : statsWU 191 55 28 = (133574, 14538048, 4765628, 1892516626) := by decide +kernel
private theorem hst_Hi_8_1_19_8 : statsWU 176 50 24 = (102600, 10273275, 3324950, 1231953075) := by decide +kernel
private def ivs_Hi_8_1_19 : List AQInterval := [⟨0,213,3,2473841,2771349,6881406837,6644099690,0⟩,⟨0,215,3,2771350,2906426,0,0,0⟩,⟨0,217,3,2906427,2970964,0,0,0⟩,⟨8,176,2,2970965,3224584,6236797609,6154797656,0⟩,⟨4,189,2,3224585,3468446,12760241766,12654345589,0⟩,⟨3,196,2,3468447,3831717,15920690698,15793684046,0⟩,⟨1,189,2,3831718,4305729,8192694272,8069151842,0⟩,⟨1,195,2,4305730,4770000,0,0,0⟩]
private def mask_Hi_8_1_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Hi_8_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212058, 25806132, 9192810, 3724470882)
  | 1 => (167739, 17801278, 7031013, 2217172606)
  | 3 => (166160, 18818736, 6565552, 2533508480)
  | 4 => (133574, 14538048, 4765628, 1892516626)
  | 8 => (102600, 10273275, 3324950, 1231953075)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_19 : checkProfileFor 0 true 19 8 1 ivs_Hi_8_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_19) (mask := mask_Hi_8_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Hi_8_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_19_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_19_4.symm | inr hi => subst hi; exact hst_Hi_8_1_19_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_20_0 : statsWU 210 67 32 = (210870, 25555464, 9139988, 3671579934) := by decide +kernel
private theorem hst_Hi_8_1_20_1 : statsWU 180 65 32 = (166617, 17598196, 6982580, 2180414764) := by decide +kernel
private theorem hst_Hi_8_1_20_4 : statsWU 190 55 28 = (132762, 14382956, 4735990, 1862894054) := by decide +kernel
private theorem hst_Hi_8_1_20_8 : statsWU 175 50 24 = (101925, 10154475, 3302575, 1211044275) := by decide +kernel
private def ivs_Hi_8_1_20 : List AQInterval := [⟨0,216,3,2604912,2928851,0,0,0⟩,⟨8,175,2,2928852,3149353,5827299361,5746103333,0⟩,⟨4,188,2,3149354,3390853,12224743845,12119814760,0⟩,⟨4,191,2,3390854,3661016,9106241766,9001312681,0⟩,⟨1,187,2,3661017,4088769,13060194272,12935363577,0⟩,⟨1,192,2,4088770,4556075,4148691631,4025171036,0⟩,⟨0,218,2,4556076,4770000,10265620150,10112102632,0⟩]
private def mask_Hi_8_1_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210870, 25555464, 9139988, 3671579934)
  | 1 => (166617, 17598196, 6982580, 2180414764)
  | 4 => (132762, 14382956, 4735990, 1862894054)
  | 8 => (101925, 10154475, 3302575, 1211044275)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_20 : checkProfileFor 0 true 20 8 1 ivs_Hi_8_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_20) (mask := mask_Hi_8_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Hi_8_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_20_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_20_4.symm | inr hi => subst hi; exact hst_Hi_8_1_20_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_21_0 : statsWU 209 67 32 = (209682, 25305984, 9087166, 3619189134) := by decide +kernel
private theorem hst_Hi_8_1_21_1 : statsWU 179 65 32 = (165495, 17396236, 6934147, 2144061964) := by decide +kernel
private theorem hst_Hi_8_1_21_4 : statsWU 189 55 28 = (131950, 14228676, 4706352, 1833580854) := by decide +kernel
private theorem hst_Hi_8_1_21_8 : statsWU 174 50 24 = (101250, 10036350, 3280200, 1190372400) := by decide +kernel
private def ivs_Hi_8_1_21 : List AQInterval := [⟨0,218,3,2735983,2955510,0,0,0⟩,⟨8,175,2,2955511,3137480,5822799361,5741604524,0⟩,⟨8,177,2,3137481,3331357,2789799361,2709407258,0⟩,⟨4,190,2,3331358,3589800,8570743845,8466781852,0⟩,⟨1,186,2,3589801,4006558,11993696927,11870202534,0⟩,⟨1,191,2,4006559,4489447,3061194272,2939009979,0⟩,⟨1,197,2,4489448,4770000,0,0,0⟩]
private def mask_Hi_8_1_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209682, 25305984, 9087166, 3619189134)
  | 1 => (165495, 17396236, 6934147, 2144061964)
  | 4 => (131950, 14228676, 4706352, 1833580854)
  | 8 => (101250, 10036350, 3280200, 1190372400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_21 : checkProfileFor 0 true 21 8 1 ivs_Hi_8_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_21) (mask := mask_Hi_8_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Hi_8_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_21_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_21_4.symm | inr hi => subst hi; exact hst_Hi_8_1_21_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_22_0 : statsWU 208 67 32 = (208494, 25057692, 9034344, 3567296106) := by decide +kernel
private theorem hst_Hi_8_1_22_1 : statsWU 178 65 32 = (164373, 17195398, 6885714, 2108111962) := by decide +kernel
private theorem hst_Hi_8_1_22_3 : statsWU 194 61 32 = (163184, 18235440, 6445024, 2419180480) := by decide +kernel
private theorem hst_Hi_8_1_22_4 : statsWU 188 55 28 = (131138, 14075208, 4676714, 1804575402) := by decide +kernel
private theorem hst_Hi_8_1_22_8 : statsWU 173 50 24 = (100575, 9918900, 3257825, 1169936100) := by decide +kernel
private def ivs_Hi_8_1_22 : List AQInterval := [⟨0,220,3,2867054,2950352,0,0,0⟩,⟨8,175,2,2950353,3125859,5813799361,5732606906,0⟩,⟨8,177,2,3125860,3320995,2785299361,2704908449,0⟩,⟨4,190,2,3320996,3579745,8566243845,8462283043,0⟩,⟨3,197,2,3579746,3871435,16604688230,16476520750,0⟩,⟨1,189,2,3871436,4282840,7894194272,7770730845,0⟩,⟨1,195,2,4282841,4770000,0,0,0⟩]
private def mask_Hi_8_1_22 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Hi_8_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208494, 25057692, 9034344, 3567296106)
  | 1 => (164373, 17195398, 6885714, 2108111962)
  | 3 => (163184, 18235440, 6445024, 2419180480)
  | 4 => (131138, 14075208, 4676714, 1804575402)
  | 8 => (100575, 9918900, 3257825, 1169936100)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_22 : checkProfileFor 0 true 22 8 1 ivs_Hi_8_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_22) (mask := mask_Hi_8_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_244.symm | inr hi => subst hi; exact hyWU_271.symm)
    (by intro i hi; unfold mask_Hi_8_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_22_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_22_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_22_4.symm | inr hi => subst hi; exact hst_Hi_8_1_22_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_23_1 : statsWU 177 65 32 = (163251, 16995682, 6837281, 2072562514) := by decide +kernel
private theorem hst_Hi_8_1_23_3 : statsWU 193 61 32 = (162192, 18042992, 6404848, 2381845568) := by decide +kernel
private theorem hst_Hi_8_1_23_6 : statsWU 232 74 37 = (283024, 37893087, 13569306, 6013329703) := by decide +kernel
private theorem hst_Hi_8_1_23_13 : statsWU 207 72 33 = (233920, 28265220, 10842940, 4018776540) := by decide +kernel
private def ivs_Hi_8_1_23 : List AQInterval := [⟨6,239,3,2998125,3336982,5859716484,5547109553,0⟩,⟨6,243,3,3336983,3525141,0,0,0⟩,⟨6,246,3,3525142,3615676,0,0,0⟩,⟨3,198,2,3615677,4006236,11410190698,11284377825,0⟩,⟨1,191,2,4006237,4474095,2845194272,2723067147,0⟩,⟨13,217,2,4474096,4770000,27793078054,27618209479,0⟩]
private def mask_Hi_8_1_23 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 6) || ((i == 13))))
private def pSt_Hi_8_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163251, 16995682, 6837281, 2072562514)
  | 3 => (162192, 18042992, 6404848, 2381845568)
  | 6 => (283024, 37893087, 13569306, 6013329703)
  | 13 => (233920, 28265220, 10842940, 4018776540)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_23 : checkProfileFor 0 true 23 8 1 ivs_Hi_8_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_23) (mask := mask_Hi_8_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_134.symm | inr hi => subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Hi_8_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_23_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_23_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_23_6.symm | inr hi => subst hi; exact hst_Hi_8_1_23_13.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_24_1 : statsWU 176 65 32 = (162129, 16797088, 6788848, 2037411376) := by decide +kernel
private theorem hst_Hi_8_1_24_3 : statsWU 192 61 32 = (161200, 17851536, 6364672, 2344894560) := by decide +kernel
private theorem hst_Hi_8_1_24_6 : statsWU 231 74 37 = (281580, 37558079, 13498303, 5935607847) := by decide +kernel
private theorem hst_Hi_8_1_24_13 : statsWU 206 72 33 = (232560, 27983700, 10778085, 3960501900) := by decide +kernel
private def ivs_Hi_8_1_24 : List AQInterval := [⟨6,242,3,3129196,3478825,0,0,0⟩,⟨6,245,3,3478826,3576556,0,0,0⟩,⟨3,197,2,3576557,3851279,16508688230,16380546158,0⟩,⟨1,189,2,3851280,4266157,7600194272,7476808657,0⟩,⟨1,194,2,4266158,4700626,0,0,0⟩,⟨13,220,2,4700627,4770000,14309581224,14139539772,0⟩]
private def mask_Hi_8_1_24 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 6) || ((i == 13))))
private def pSt_Hi_8_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162129, 16797088, 6788848, 2037411376)
  | 3 => (161200, 17851536, 6364672, 2344894560)
  | 6 => (281580, 37558079, 13498303, 5935607847)
  | 13 => (232560, 27983700, 10778085, 3960501900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_24 : checkProfileFor 0 true 24 8 1 ivs_Hi_8_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_24) (mask := mask_Hi_8_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_134.symm | inr hi => subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Hi_8_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_24_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_24_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_24_6.symm | inr hi => subst hi; exact hst_Hi_8_1_24_13.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_25_1 : statsWU 175 65 32 = (161007, 16599616, 6740415, 2002656304) := by decide +kernel
private theorem hst_Hi_8_1_25_3 : statsWU 191 61 32 = (160208, 17661072, 6324496, 2308325472) := by decide +kernel
private theorem hst_Hi_8_1_25_6 : statsWU 230 74 37 = (280136, 37224515, 13427300, 5858554563) := by decide +kernel
private theorem hst_Hi_8_1_25_13 : statsWU 205 72 33 = (231200, 27703540, 10713230, 3902788940) := by decide +kernel
private def ivs_Hi_8_1_25 : List AQInterval := [⟨6,245,3,3260267,3561975,0,0,0⟩,⟨3,197,2,3561976,3841443,16441188230,16313064023,0⟩,⟨1,189,2,3841444,4257686,7420194272,7296856297,0⟩,⟨1,194,2,4257687,4691168,0,0,0⟩,⟨13,220,2,4691169,4770000,14255581224,14085554064,0⟩]
private def mask_Hi_8_1_25 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 6) || ((i == 13))))
private def pSt_Hi_8_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161007, 16599616, 6740415, 2002656304)
  | 3 => (160208, 17661072, 6324496, 2308325472)
  | 6 => (280136, 37224515, 13427300, 5858554563)
  | 13 => (231200, 27703540, 10713230, 3902788940)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_25 : checkProfileFor 0 true 25 8 1 ivs_Hi_8_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_25) (mask := mask_Hi_8_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_134.symm | inr hi => subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Hi_8_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_25_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_25_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_25_6.symm | inr hi => subst hi; exact hst_Hi_8_1_25_13.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_26_1 : statsWU 174 65 32 = (159885, 16403266, 6691982, 1968295054) := by decide +kernel
private theorem hst_Hi_8_1_26_3 : statsWU 190 61 32 = (159216, 17471600, 6284320, 2272136320) := by decide +kernel
private theorem hst_Hi_8_1_26_6 : statsWU 229 74 37 = (278692, 36892395, 13356297, 5782166963) := by decide +kernel
private theorem hst_Hi_8_1_26_13 : statsWU 204 72 33 = (229840, 27424740, 10648375, 3845634940) := by decide +kernel
private def ivs_Hi_8_1_26 : List AQInterval := [⟨6,247,3,3391338,3568470,0,0,0⟩,⟨3,197,2,3568471,3831722,16358688230,16230585858,0⟩,⟨1,189,2,3831723,4249117,7216194272,7092910289,0⟩,⟨1,194,2,4249118,4681408,0,0,0⟩,⟨13,220,2,4681409,4770000,14188081224,14018071929,0⟩]
private def mask_Hi_8_1_26 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 6) || ((i == 13))))
private def pSt_Hi_8_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (159885, 16403266, 6691982, 1968295054)
  | 3 => (159216, 17471600, 6284320, 2272136320)
  | 6 => (278692, 36892395, 13356297, 5782166963)
  | 13 => (229840, 27424740, 10648375, 3845634940)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_26 : checkProfileFor 0 true 26 8 1 ivs_Hi_8_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_26) (mask := mask_Hi_8_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_134.symm | inr hi => subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Hi_8_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_26_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_26_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_26_6.symm | inr hi => subst hi; exact hst_Hi_8_1_26_13.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_27_1 : statsWU 173 65 32 = (158763, 16208038, 6643549, 1934325382) := by decide +kernel
private theorem hst_Hi_8_1_27_3 : statsWU 189 61 32 = (158224, 17283120, 6244144, 2236325120) := by decide +kernel
private theorem hst_Hi_8_1_27_13 : statsWU 203 72 33 = (228480, 27147300, 10583520, 3789037180) := by decide +kernel
private def ivs_Hi_8_1_27 : List AQInterval := [⟨3,197,2,3522409,3820270,16259688230,16131612060,0⟩,⟨1,189,2,3820271,4240393,6986694272,6863471030,0⟩,⟨1,194,2,4240394,4671292,0,0,0⟩,⟨13,219,2,4671293,4770000,12841084406,12672694871,0⟩]
private def mask_Hi_8_1_27 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 13)))
private def pSt_Hi_8_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (158763, 16208038, 6643549, 1934325382)
  | 3 => (158224, 17283120, 6244144, 2236325120)
  | 13 => (228480, 27147300, 10583520, 3789037180)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_27 : checkProfileFor 0 true 27 8 1 ivs_Hi_8_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_27) (mask := mask_Hi_8_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Hi_8_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_27_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_1_27_3.symm | inr hi => subst hi; exact hst_Hi_8_1_27_13.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_28_1 : statsWU 172 65 32 = (157641, 16013932, 6595116, 1900745044) := by decide +kernel
private theorem hst_Hi_8_1_28_3 : statsWU 188 61 32 = (157232, 17095632, 6203968, 2200889888) := by decide +kernel
private def ivs_Hi_8_1_28 : List AQInterval := [⟨3,199,2,3653480,4028141,11795688230,11668793532,0⟩,⟨1,191,2,4028142,4434519,1937694272,1815807332,0⟩,⟨1,196,2,4434520,4770000,0,0,0⟩]
private def mask_Hi_8_1_28 (i : Nat) : Bool := (i == 1) || ((i == 3))
private def pSt_Hi_8_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (157641, 16013932, 6595116, 1900745044)
  | 3 => (157232, 17095632, 6203968, 2200889888)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_28 : checkProfileFor 0 true 28 8 1 ivs_Hi_8_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_28) (mask := mask_Hi_8_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => subst hi; exact hyWU_210.symm)
    (by intro i hi; unfold mask_Hi_8_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_28_1.symm | inr hi => subst hi; exact hst_Hi_8_1_28_3.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_29_0 : statsWU 201 67 32 = (200178, 23352912, 8664590, 3217782942) := by decide +kernel
private theorem hst_Hi_8_1_29_1 : statsWU 171 65 32 = (156519, 15820948, 6546683, 1867551796) := by decide +kernel
private def ivs_Hi_8_1_29 : List AQInterval := [⟨1,189,2,3784551,4220575,6445194272,6322114347,0⟩,⟨1,194,2,4220576,4648034,0,0,0⟩,⟨0,219,2,4648035,4770000,11075617291,10920750370,0⟩]
private def mask_Hi_8_1_29 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_8_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200178, 23352912, 8664590, 3217782942)
  | 1 => (156519, 15820948, 6546683, 1867551796)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_29 : checkProfileFor 0 true 29 8 1 ivs_Hi_8_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_29) (mask := mask_Hi_8_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_184.symm)
    (by intro i hi; unfold mask_Hi_8_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_29_0.symm | inr hi => subst hi; exact hst_Hi_8_1_29_1.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_30_0 : statsWU 200 67 32 = (198990, 23114124, 8611768, 3169786554) := by decide +kernel
private theorem hst_Hi_8_1_30_1 : statsWU 170 65 32 = (155397, 15629086, 6498250, 1834743394) := by decide +kernel
private def ivs_Hi_8_1_30 : List AQInterval := [⟨1,191,2,3915622,4336954,7600189004,7474711993,0⟩,⟨1,195,2,4336955,4698846,0,0,0⟩,⟨0,220,2,4698847,4770000,4739620150,4587565180,0⟩]
private def mask_Hi_8_1_30 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_8_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198990, 23114124, 8611768, 3169786554)
  | 1 => (155397, 15629086, 6498250, 1834743394)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_30 : checkProfileFor 0 true 30 8 1 ivs_Hi_8_1_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_30) (mask := mask_Hi_8_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_184.symm)
    (by intro i hi; unfold mask_Hi_8_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_30_0.symm | inr hi => subst hi; exact hst_Hi_8_1_30_1.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_31_0 : statsWU 199 67 32 = (197802, 22876524, 8558946, 3122266554) := by decide +kernel
private theorem hst_Hi_8_1_31_1 : statsWU 169 65 32 = (154275, 15438346, 6449817, 1802317594) := by decide +kernel
private def ivs_Hi_8_1_31 : List AQInterval := [⟨1,193,2,4046693,4527143,2551189004,2427048295,0⟩,⟨0,218,2,4527144,4770000,9935620150,9782189972,0⟩]
private def mask_Hi_8_1_31 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_8_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (197802, 22876524, 8558946, 3122266554)
  | 1 => (154275, 15438346, 6449817, 1802317594)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_31 : checkProfileFor 0 true 31 8 1 ivs_Hi_8_1_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_31) (mask := mask_Hi_8_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_184.symm)
    (by intro i hi; unfold mask_Hi_8_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_31_0.symm | inr hi => subst hi; exact hst_Hi_8_1_31_1.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_32_0 : statsWU 198 67 32 = (196614, 22640112, 8506124, 3075220566) := by decide +kernel
private theorem hst_Hi_8_1_32_1 : statsWU 168 65 32 = (153153, 15248728, 6401384, 1770272152) := by decide +kernel
private def ivs_Hi_8_1_32 : List AQInterval := [⟨1,195,2,4177764,4668281,0,0,0⟩,⟨0,219,2,4668282,4770000,3628123018,3477500821,0⟩]
private def mask_Hi_8_1_32 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_8_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (196614, 22640112, 8506124, 3075220566)
  | 1 => (153153, 15248728, 6401384, 1770272152)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_32 : checkProfileFor 0 true 32 8 1 ivs_Hi_8_1_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_32) (mask := mask_Hi_8_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_184.symm)
    (by intro i hi; unfold mask_Hi_8_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_32_0.symm | inr hi => subst hi; exact hst_Hi_8_1_32_1.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_33_0 : statsWU 197 67 32 = (195426, 22404888, 8453302, 3028646214) := by decide +kernel
private theorem hst_Hi_8_1_33_1 : statsWU 167 65 32 = (152031, 15060232, 6352951, 1738604824) := by decide +kernel
private def ivs_Hi_8_1_33 : List AQInterval := [⟨1,197,2,4308835,4762233,0,0,0⟩,⟨0,221,2,4762234,4770000,5431117291,5277744281,0⟩]
private def mask_Hi_8_1_33 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_8_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (195426, 22404888, 8453302, 3028646214)
  | 1 => (152031, 15060232, 6352951, 1738604824)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_33 : checkProfileFor 0 true 33 8 1 ivs_Hi_8_1_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_33) (mask := mask_Hi_8_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_184.symm)
    (by intro i hi; unfold mask_Hi_8_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_1_33_0.symm | inr hi => subst hi; exact hst_Hi_8_1_33_1.symm)
    (by decide +kernel)

private theorem hst_Hi_8_1_34_0 : statsWU 196 67 32 = (194238, 22170852, 8400480, 2982541122) := by decide +kernel
private def ivs_Hi_8_1_34 : List AQInterval := [⟨0,217,2,4439906,4770000,15649117291,15493039917,0⟩]
private def mask_Hi_8_1_34 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_8_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (194238, 22170852, 8400480, 2982541122)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_1_34 : checkProfileFor 0 true 34 8 1 ivs_Hi_8_1_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_1) (ySt := yStLit) (pSt := pSt_Hi_8_1_34) (mask := mask_Hi_8_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Hi_8_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_8_1_34_0.symm)
    (by decide +kernel)

theorem groupHi_8_1_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 8 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_Hi_8_1_7, hpr_Hi_8_1_7⟩
  | 8 => exact ⟨ivs_Hi_8_1_8, hpr_Hi_8_1_8⟩
  | 9 => exact ⟨ivs_Hi_8_1_9, hpr_Hi_8_1_9⟩
  | 10 => exact ⟨ivs_Hi_8_1_10, hpr_Hi_8_1_10⟩
  | 11 => exact ⟨ivs_Hi_8_1_11, hpr_Hi_8_1_11⟩
  | 12 => exact ⟨ivs_Hi_8_1_12, hpr_Hi_8_1_12⟩
  | 13 => exact ⟨ivs_Hi_8_1_13, hpr_Hi_8_1_13⟩
  | 14 => exact ⟨ivs_Hi_8_1_14, hpr_Hi_8_1_14⟩
  | 15 => exact ⟨ivs_Hi_8_1_15, hpr_Hi_8_1_15⟩
  | 16 => exact ⟨ivs_Hi_8_1_16, hpr_Hi_8_1_16⟩
  | 17 => exact ⟨ivs_Hi_8_1_17, hpr_Hi_8_1_17⟩
  | 18 => exact ⟨ivs_Hi_8_1_18, hpr_Hi_8_1_18⟩
  | 19 => exact ⟨ivs_Hi_8_1_19, hpr_Hi_8_1_19⟩
  | 20 => exact ⟨ivs_Hi_8_1_20, hpr_Hi_8_1_20⟩
  | 21 => exact ⟨ivs_Hi_8_1_21, hpr_Hi_8_1_21⟩
  | 22 => exact ⟨ivs_Hi_8_1_22, hpr_Hi_8_1_22⟩
  | 23 => exact ⟨ivs_Hi_8_1_23, hpr_Hi_8_1_23⟩
  | 24 => exact ⟨ivs_Hi_8_1_24, hpr_Hi_8_1_24⟩
  | 25 => exact ⟨ivs_Hi_8_1_25, hpr_Hi_8_1_25⟩
  | 26 => exact ⟨ivs_Hi_8_1_26, hpr_Hi_8_1_26⟩
  | 27 => exact ⟨ivs_Hi_8_1_27, hpr_Hi_8_1_27⟩
  | 28 => exact ⟨ivs_Hi_8_1_28, hpr_Hi_8_1_28⟩
  | 29 => exact ⟨ivs_Hi_8_1_29, hpr_Hi_8_1_29⟩
  | 30 => exact ⟨ivs_Hi_8_1_30, hpr_Hi_8_1_30⟩
  | 31 => exact ⟨ivs_Hi_8_1_31, hpr_Hi_8_1_31⟩
  | 32 => exact ⟨ivs_Hi_8_1_32, hpr_Hi_8_1_32⟩
  | 33 => exact ⟨ivs_Hi_8_1_33, hpr_Hi_8_1_33⟩
  | 34 => exact ⟨ivs_Hi_8_1_34, hpr_Hi_8_1_34⟩
  | _ + 35 => omega

private def pTbl_Up_7_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB170, yT170)
  | 1 => (yB179, yT179)
  | 3 => (yB204, yT204)
  | 4 => (yB240, yT240)
  | 6 => (yB130, yT130)
  | 8 => (yB269, yT269)
  | 14 => (yB269, yT269)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_7_2_5_0 : statsWU 225 68 31 = (233472, 30109680, 10259424, 4624219088) := by decide +kernel
private theorem hst_Up_7_2_5_3 : statsWU 211 62 31 = (185344, 22339328, 7456368, 3214285568) := by decide +kernel
private theorem hst_Up_7_2_5_4 : statsWU 205 56 27 = (149520, 17360210, 5436928, 2420855150) := by decide +kernel
private def ivs_Up_7_2_5 : List AQInterval := [⟨4,172,4,640948,939480,501967036,290247333,0⟩,⟨3,179,4,939481,1089036,1353881404,1107940301,0⟩,⟨3,182,4,1089037,1202769,0,0,0⟩,⟨3,185,4,1202770,1297244,0,0,0⟩,⟨0,197,4,1297245,1455597,9551240309,9247114886,0⟩,⟨0,201,4,1455598,1649944,447740309,146024279,0⟩,⟨0,205,4,1649945,1796452,0,0,0⟩,⟨4,183,3,1796453,2047420,2729620460,2578220540,0⟩,⟨3,192,3,2047421,2329476,10927034197,10739218261,0⟩,⟨0,169,0,2329477,4770000,0,0,0⟩]
private def mask_Up_7_2_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_7_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (233472, 30109680, 10259424, 4624219088)
  | 3 => (185344, 22339328, 7456368, 3214285568)
  | 4 => (149520, 17360210, 5436928, 2420855150)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_5 : checkProfileFor 3301 true 5 7 2 ivs_Up_7_2_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_5) (mask := mask_Up_7_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_240.symm)
    (by intro i hi; unfold mask_Up_7_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_5_3.symm | inr hi => subst hi; exact hst_Up_7_2_5_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_6_0 : statsWU 224 68 31 = (232256, 29836080, 10204688, 4562659088) := by decide +kernel
private theorem hst_Up_7_2_6_3 : statsWU 210 62 31 = (184320, 22123264, 7414208, 3168696064) := by decide +kernel
private theorem hst_Up_7_2_6_4 : statsWU 204 56 27 = (148680, 17188010, 5405722, 2385554150) := by decide +kernel
private theorem hst_Up_7_2_6_8 : statsWU 189 51 23 = (114492, 12238232, 3775784, 1573071940) := by decide +kernel
private def ivs_Up_7_2_6 : List AQInterval := [⟨4,175,4,772019,1000838,0,0,0⟩,⟨3,181,4,1000839,1155649,1811371549,1561396926,0⟩,⟨3,184,4,1155650,1259036,0,0,0⟩,⟨8,164,3,1259037,1502723,5722200359,5601728327,0⟩,⟨0,202,4,1502724,1679687,948734592,644616315,0⟩,⟨0,206,4,1679688,1820326,0,0,0⟩,⟨4,184,3,1820327,2088634,3076117331,2923383491,0⟩,⟨3,193,3,2088635,2361937,11527030501,11337588453,0⟩,⟨0,168,0,2361938,4770000,0,0,0⟩]
private def mask_Up_7_2_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_7_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (232256, 29836080, 10204688, 4562659088)
  | 3 => (184320, 22123264, 7414208, 3168696064)
  | 4 => (148680, 17188010, 5405722, 2385554150)
  | 8 => (114492, 12238232, 3775784, 1573071940)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_6 : checkProfileFor 3301 true 6 7 2 ivs_Up_7_2_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_6) (mask := mask_Up_7_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_240.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Up_7_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_6_4.symm | inr hi => subst hi; exact hst_Up_7_2_6_8.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_7_0 : statsWU 223 68 31 = (231040, 29563696, 10149952, 4501645072) := by decide +kernel
private theorem hst_Up_7_2_7_3 : statsWU 209 62 31 = (183296, 21908224, 7372048, 3123537664) := by decide +kernel
private theorem hst_Up_7_2_7_4 : statsWU 203 56 27 = (147840, 17016650, 5374516, 2350596710) := by decide +kernel
private theorem hst_Up_7_2_7_8 : statsWU 188 51 23 = (113796, 12106688, 3752332, 1548210124) := by decide +kernel
private def ivs_Up_7_2_7 : List AQInterval := [⟨3,183,4,903090,1210801,2219361766,1965395308,0⟩,⟨8,163,3,1210802,1400474,10366195104,10242407725,0⟩,⟨0,200,4,1400475,1555193,10989723217,10678431547,0⟩,⟨0,203,4,1555194,1706550,1428728894,1122221471,0⟩,⟨4,182,3,1706551,1943930,8473114209,8317712529,0⟩,⟨4,186,3,1943931,2169730,3802111095,3646709415,0⟩,⟨3,194,3,2169731,2448692,4201037905,4016474193,0⟩,⟨0,209,3,2448693,2775113,22163423801,21928806726,0⟩,⟨0,169,0,2775114,4770000,0,0,0⟩]
private def mask_Up_7_2_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_7_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (231040, 29563696, 10149952, 4501645072)
  | 3 => (183296, 21908224, 7372048, 3123537664)
  | 4 => (147840, 17016650, 5374516, 2350596710)
  | 8 => (113796, 12106688, 3752332, 1548210124)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_7 : checkProfileFor 3301 true 7 7 2 ivs_Up_7_2_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_7) (mask := mask_Up_7_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_240.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Up_7_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_7_4.symm | inr hi => subst hi; exact hst_Up_7_2_7_8.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_8_0 : statsWU 222 68 31 = (229824, 29292528, 10095216, 4441174608) := by decide +kernel
private theorem hst_Up_7_2_8_3 : statsWU 208 62 31 = (182272, 21694208, 7329888, 3078808320) := by decide +kernel
private theorem hst_Up_7_2_8_4 : statsWU 202 56 27 = (147000, 16846130, 5343310, 2315981150) := by decide +kernel
private theorem hst_Up_7_2_8_8 : statsWU 187 51 23 = (113100, 11975840, 3728880, 1523610700) := by decide +kernel
private def ivs_Up_7_2_8 : List AQInterval := [⟨3,186,4,1034161,1265714,2753347250,2493476608,0⟩,⟨8,164,3,1265715,1485030,5722200359,5601728327,0⟩,⟨0,201,4,1485031,1622345,365240309,63546114,0⟩,⟨0,204,4,1622346,1735174,0,0,0⟩,⟨4,182,3,1735175,1935104,8473114209,8317712529,0⟩,⟨4,186,3,1935105,2161748,3802111095,3646709415,0⟩,⟨3,194,3,2161749,2439686,4201037905,4016474193,0⟩,⟨3,199,3,2439687,2707386,0,0,0⟩,⟨0,168,0,2707387,4770000,0,0,0⟩]
private def mask_Up_7_2_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_7_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (229824, 29292528, 10095216, 4441174608)
  | 3 => (182272, 21694208, 7329888, 3078808320)
  | 4 => (147000, 16846130, 5343310, 2315981150)
  | 8 => (113100, 11975840, 3728880, 1523610700)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_8 : checkProfileFor 3301 true 8 7 2 ivs_Up_7_2_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_8) (mask := mask_Up_7_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_240.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Up_7_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_8_4.symm | inr hi => subst hi; exact hst_Up_7_2_8_8.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_9_0 : statsWU 221 68 31 = (228608, 29022576, 10040480, 4381245264) := by decide +kernel
private theorem hst_Up_7_2_9_3 : statsWU 207 62 31 = (181248, 21481216, 7287728, 3034505984) := by decide +kernel
private theorem hst_Up_7_2_9_4 : statsWU 201 56 27 = (146160, 16676450, 5312104, 2281705790) := by decide +kernel
private theorem hst_Up_7_2_9_8 : statsWU 186 51 23 = (112404, 11845688, 3705428, 1499272276) := by decide +kernel
private def ivs_Up_7_2_9 : List AQInterval := [⟨3,189,4,1165232,1295732,0,0,0⟩,⟨8,164,3,1295733,1476071,5722200359,5601728327,0⟩,⟨0,201,4,1476072,1612139,311240309,9560406,0⟩,⟨0,204,4,1612140,1721956,1755723217,1446875479,0⟩,⟨4,182,3,1721957,1926416,8473114209,8317712529,0⟩,⟨4,186,3,1926417,2153049,3802111095,3646709415,0⟩,⟨3,194,3,2153050,2430800,4201037905,4016474193,0⟩,⟨3,199,3,2430801,2698804,0,0,0⟩,⟨0,213,3,2698805,3034726,5844932377,5618038937,0⟩,⟨0,168,0,3034727,4770000,0,0,0⟩]
private def mask_Up_7_2_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_7_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (228608, 29022576, 10040480, 4381245264)
  | 3 => (181248, 21481216, 7287728, 3034505984)
  | 4 => (146160, 16676450, 5312104, 2281705790)
  | 8 => (112404, 11845688, 3705428, 1499272276)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_9 : checkProfileFor 3301 true 9 7 2 ivs_Up_7_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_9) (mask := mask_Up_7_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_240.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Up_7_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_9_4.symm | inr hi => subst hi; exact hst_Up_7_2_9_8.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_10_0 : statsWU 220 68 31 = (227392, 28753840, 9985744, 4321854608) := by decide +kernel
private theorem hst_Up_7_2_10_3 : statsWU 206 62 31 = (180224, 21269248, 7245568, 2990628608) := by decide +kernel
private theorem hst_Up_7_2_10_4 : statsWU 200 56 27 = (145320, 16507610, 5280898, 2247768950) := by decide +kernel
private def ivs_Up_7_2_10 : List AQInterval := [⟨0,202,4,1296303,1585692,11453211930,11137316648,0⟩,⟨0,204,4,1585693,1711382,1616223217,1307412400,0⟩,⟨4,182,3,1711383,1917873,8471614209,8316212926,0⟩,⟨4,185,3,1917874,2101578,3433114209,3279046449,0⟩,⟨3,193,3,2101579,2323767,11495530501,11306096790,0⟩,⟨3,197,3,2323768,2558080,5971026818,5781593107,0⟩,⟨0,210,3,2558081,2828394,13139432377,12910608326,0⟩,⟨0,215,3,2828395,3119734,7566923801,7336169933,0⟩,⟨0,168,0,3119735,4770000,0,0,0⟩]
private def mask_Up_7_2_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_7_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (227392, 28753840, 9985744, 4321854608)
  | 3 => (180224, 21269248, 7245568, 2990628608)
  | 4 => (145320, 16507610, 5280898, 2247768950)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_10 : checkProfileFor 3301 true 10 7 2 ivs_Up_7_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_10) (mask := mask_Up_7_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_240.symm)
    (by intro i hi; unfold mask_Up_7_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_10_3.symm | inr hi => subst hi; exact hst_Up_7_2_10_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_11_0 : statsWU 219 68 31 = (226176, 28486320, 9931008, 4263000208) := by decide +kernel
private theorem hst_Up_7_2_11_3 : statsWU 205 62 31 = (179200, 21058304, 7203408, 2947174144) := by decide +kernel
private theorem hst_Up_7_2_11_4 : statsWU 199 56 27 = (144480, 16339610, 5249692, 2214168950) := by decide +kernel
private def ivs_Up_7_2_11 : List AQInterval := [⟨0,205,4,1427374,1606961,12408695188,12085900443,0⟩,⟨0,204,4,1606962,1700827,1449723217,1140956467,0⟩,⟨4,182,3,1700828,1908395,8467114209,8311714117,0⟩,⟨4,185,3,1908396,2093055,3431614209,3277546846,0⟩,⟨3,193,3,2093056,2313814,11470030501,11280603539,0⟩,⟨3,196,3,2313815,2506489,5351530501,5163722902,0⟩,⟨3,200,3,2506490,2726538,0,0,0⟩,⟨0,213,3,2726539,3016618,5843432377,5616539334,0⟩,⟨0,218,3,3016619,3297096,270923801,42100941,0⟩,⟨0,168,0,3297097,4770000,0,0,0⟩]
private def mask_Up_7_2_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_7_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226176, 28486320, 9931008, 4263000208)
  | 3 => (179200, 21058304, 7203408, 2947174144)
  | 4 => (144480, 16339610, 5249692, 2214168950)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_11 : checkProfileFor 3301 true 11 7 2 ivs_Up_7_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_11) (mask := mask_Up_7_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_240.symm)
    (by intro i hi; unfold mask_Up_7_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_11_3.symm | inr hi => subst hi; exact hst_Up_7_2_11_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_12_0 : statsWU 218 68 31 = (224960, 28220016, 9876272, 4204679632) := by decide +kernel
private theorem hst_Up_7_2_12_3 : statsWU 204 62 31 = (178176, 20848384, 7161248, 2904140544) := by decide +kernel
private theorem hst_Up_7_2_12_4 : statsWU 198 56 27 = (143640, 16172450, 5218486, 2180904110) := by decide +kernel
private def ivs_Up_7_2_12 : List AQInterval := [⟨0,208,4,1558445,1765656,2883700742,2565631885,0⟩,⟨4,183,3,1765657,1944783,8810611095,8653883832,0⟩,⟨4,186,3,1944784,2127848,3787111095,3631713385,0⟩,⟨3,193,3,2127849,2302825,11434030501,11244613067,0⟩,⟨3,196,3,2302826,2497058,5326030501,5138229651,0⟩,⟨3,200,3,2497059,2716929,0,0,0⟩,⟨0,213,3,2716930,3007386,5838932377,5612040525,0⟩,⟨0,218,3,3007387,3289032,261923801,33103323,0⟩,⟨0,223,3,3289033,3496861,0,0,0⟩,⟨0,168,0,3496862,4770000,0,0,0⟩]
private def mask_Up_7_2_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_7_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (224960, 28220016, 9876272, 4204679632)
  | 3 => (178176, 20848384, 7161248, 2904140544)
  | 4 => (143640, 16172450, 5218486, 2180904110)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_12 : checkProfileFor 3301 true 12 7 2 ivs_Up_7_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_12) (mask := mask_Up_7_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_240.symm)
    (by intro i hi; unfold mask_Up_7_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_12_3.symm | inr hi => subst hi; exact hst_Up_7_2_12_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_13_0 : statsWU 217 68 31 = (223744, 27954928, 9821536, 4146890448) := by decide +kernel
private theorem hst_Up_7_2_13_1 : statsWU 187 66 31 = (178560, 19530336, 7591952, 2510820960) := by decide +kernel
private theorem hst_Up_7_2_13_3 : statsWU 203 62 31 = (177152, 20639488, 7119088, 2861525760) := by decide +kernel
private theorem hst_Up_7_2_13_4 : statsWU 197 56 27 = (142800, 16006130, 5187280, 2147972750) := by decide +kernel
private def ivs_Up_7_2_13 : List AQInterval := [⟨4,184,3,1689516,1977375,9131607990,8973563084,0⟩,⟨4,187,3,1977376,2187326,0,0,0⟩,⟨3,194,3,2187327,2390794,4169537905,3984982530,0⟩,⟨3,198,3,2390795,2614853,0,0,0⟩,⟨0,211,3,2614854,2849325,13937428082,13706687712,0⟩,⟨0,215,3,2849326,3093264,7515923801,7285183431,0⟩,⟨0,219,3,3093265,3325195,0,0,0⟩,⟨0,224,3,3325196,3524795,0,0,0⟩,⟨1,185,2,3524796,4117008,28619694272,28490745496,0⟩,⟨0,170,0,4117009,4770000,0,0,0⟩]
private def mask_Up_7_2_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_7_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (223744, 27954928, 9821536, 4146890448)
  | 1 => (178560, 19530336, 7591952, 2510820960)
  | 3 => (177152, 20639488, 7119088, 2861525760)
  | 4 => (142800, 16006130, 5187280, 2147972750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_13 : checkProfileFor 3301 true 13 7 2 ivs_Up_7_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_13) (mask := mask_Up_7_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_240.symm)
    (by intro i hi; unfold mask_Up_7_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_13_3.symm | inr hi => subst hi; exact hst_Up_7_2_13_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_14_0 : statsWU 216 68 31 = (222528, 27691056, 9766800, 4089630224) := by decide +kernel
private theorem hst_Up_7_2_14_1 : statsWU 186 66 31 = (177408, 19314912, 7541536, 2470536672) := by decide +kernel
private theorem hst_Up_7_2_14_3 : statsWU 202 62 31 = (176128, 20431616, 7076928, 2819327744) := by decide +kernel
private theorem hst_Up_7_2_14_4 : statsWU 196 56 27 = (141960, 15840650, 5156074, 2115373190) := by decide +kernel
private def ivs_Up_7_2_14 : List AQInterval := [⟨4,186,3,1820587,2109203,3745111095,3589724501,0⟩,⟨4,189,3,2109204,2264408,0,0,0⟩,⟨3,196,3,2264409,2477890,5240530501,5052752280,0⟩,⟨3,199,3,2477891,2652747,0,0,0⟩,⟨0,212,3,2652748,2887989,14726423801,14493775052,0⟩,⟨0,216,3,2887990,3170398,0,0,0⟩,⟨0,221,3,3170399,3400502,0,0,0⟩,⟨0,225,3,3400503,3549370,0,0,0⟩,⟨1,185,2,3549371,4070270,28577694272,28448756612,0⟩,⟨0,169,0,4070271,4770000,0,0,0⟩]
private def mask_Up_7_2_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_7_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222528, 27691056, 9766800, 4089630224)
  | 1 => (177408, 19314912, 7541536, 2470536672)
  | 3 => (176128, 20431616, 7076928, 2819327744)
  | 4 => (141960, 15840650, 5156074, 2115373190)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_14 : checkProfileFor 3301 true 14 7 2 ivs_Up_7_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_14) (mask := mask_Up_7_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_240.symm)
    (by intro i hi; unfold mask_Up_7_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_14_3.symm | inr hi => subst hi; exact hst_Up_7_2_14_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_15_0 : statsWU 215 68 31 = (221312, 27428400, 9712064, 4032896528) := by decide +kernel
private theorem hst_Up_7_2_15_1 : statsWU 185 66 31 = (176256, 19100640, 7491120, 2430682080) := by decide +kernel
private theorem hst_Up_7_2_15_3 : statsWU 201 62 31 = (175104, 20224768, 7034768, 2777544448) := by decide +kernel
private theorem hst_Up_7_2_15_4 : statsWU 195 56 27 = (141120, 15676010, 5124868, 2083103750) := by decide +kernel
private def ivs_Up_7_2_15 : List AQInterval := [⟨4,188,3,1951658,2172846,4375104895,4217090161,0⟩,⟨3,194,3,2172847,2368253,4108037905,3923498807,0⟩,⟨3,198,3,2368254,2594568,0,0,0⟩,⟨0,211,3,2594569,2828736,13851928082,13621210341,0⟩,⟨0,215,3,2828737,3075468,7430423801,7199706060,0⟩,⟨0,219,3,3075469,3307536,0,0,0⟩,⟨0,224,3,3307537,3504872,0,0,0⟩,⟨1,185,2,3504873,4032967,28523694272,28394770904,0⟩,⟨0,168,0,4032968,4770000,0,0,0⟩]
private def mask_Up_7_2_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_7_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (221312, 27428400, 9712064, 4032896528)
  | 1 => (176256, 19100640, 7491120, 2430682080)
  | 3 => (175104, 20224768, 7034768, 2777544448)
  | 4 => (141120, 15676010, 5124868, 2083103750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_15 : checkProfileFor 3301 true 15 7 2 ivs_Up_7_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_15) (mask := mask_Up_7_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_240.symm)
    (by intro i hi; unfold mask_Up_7_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_15_3.symm | inr hi => subst hi; exact hst_Up_7_2_15_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_16_0 : statsWU 214 68 31 = (220096, 27166960, 9657328, 3976686928) := by decide +kernel
private theorem hst_Up_7_2_16_1 : statsWU 184 66 31 = (175104, 18887520, 7440704, 2391254880) := by decide +kernel
private theorem hst_Up_7_2_16_3 : statsWU 200 62 31 = (174080, 20018944, 6992608, 2736173824) := by decide +kernel
private theorem hst_Up_7_2_16_4 : statsWU 194 56 27 = (140280, 15512210, 5093662, 2051162750) := by decide +kernel
private def ivs_Up_7_2_16 : List AQInterval := [⟨4,191,3,2082729,2313314,0,0,0⟩,⟨3,196,3,2313315,2456661,5095030501,4907290789,0⟩,⟨3,199,3,2456662,2631017,0,0,0⟩,⟨0,212,3,2631018,2867352,14580923801,14348313561,0⟩,⟨0,216,3,2867353,3109303,8181919535,7949309295,0⟩,⟨0,220,3,3109304,3341586,0,0,0⟩,⟨0,224,3,3341587,3494450,0,0,0⟩,⟨1,184,2,3494451,3934540,27322196927,27194645591,0⟩,⟨1,190,2,3934541,4517219,19378191631,19250640295,0⟩,⟨0,169,0,4517220,4770000,0,0,0⟩]
private def mask_Up_7_2_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_7_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220096, 27166960, 9657328, 3976686928)
  | 1 => (175104, 18887520, 7440704, 2391254880)
  | 3 => (174080, 20018944, 6992608, 2736173824)
  | 4 => (140280, 15512210, 5093662, 2051162750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_16 : checkProfileFor 3301 true 16 7 2 ivs_Up_7_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_16) (mask := mask_Up_7_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_240.symm)
    (by intro i hi; unfold mask_Up_7_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_16_3.symm | inr hi => subst hi; exact hst_Up_7_2_16_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_17_0 : statsWU 213 68 31 = (218880, 26906736, 9602592, 3920998992) := by decide +kernel
private theorem hst_Up_7_2_17_1 : statsWU 183 66 31 = (173952, 18675552, 7390288, 2352252768) := by decide +kernel
private theorem hst_Up_7_2_17_3 : statsWU 199 62 31 = (173056, 19814144, 6950448, 2695213824) := by decide +kernel
private def ivs_Up_7_2_17 : List AQInterval := [⟨3,197,3,2213800,2489123,5492526818,5303219750,0⟩,⟨3,200,3,2489124,2664272,0,0,0⟩,⟨0,212,3,2664273,2856480,14480423801,14247840160,0⟩,⟨0,216,3,2856481,3100122,8081419535,7848835894,0⟩,⟨0,220,3,3100123,3332309,0,0,0⟩,⟨0,224,3,3332310,3483972,0,0,0⟩,⟨1,184,2,3483973,3921914,27254696927,27127163456,0⟩,⟨1,189,2,3921915,4442415,18155694272,18029514968,0⟩,⟨0,168,0,4442416,4770000,0,0,0⟩]
private def mask_Up_7_2_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Up_7_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218880, 26906736, 9602592, 3920998992)
  | 1 => (173952, 18675552, 7390288, 2352252768)
  | 3 => (173056, 19814144, 6950448, 2695213824)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_17 : checkProfileFor 3301 true 17 7 2 ivs_Up_7_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_17) (mask := mask_Up_7_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_204.symm)
    (by intro i hi; unfold mask_Up_7_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_17_1.symm | inr hi => subst hi; exact hst_Up_7_2_17_3.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_18_0 : statsWU 212 68 31 = (217664, 26647728, 9547856, 3865830288) := by decide +kernel
private theorem hst_Up_7_2_18_1 : statsWU 182 66 31 = (172800, 18464736, 7339872, 2313673440) := by decide +kernel
private theorem hst_Up_7_2_18_3 : statsWU 198 62 31 = (172032, 19610368, 6908288, 2654662400) := by decide +kernel
private theorem hst_Up_7_2_18_14 : statsWU 162 51 23 = (95700, 8930840, 3142580, 989830900) := by decide +kernel
private def ivs_Up_7_2_18 : List AQInterval := [⟨3,200,3,2344871,2651336,0,0,0⟩,⟨0,212,3,2651337,2845697,14358923801,14126372317,0⟩,⟨0,215,3,2845698,3047151,7184423801,6953771168,0⟩,⟨0,219,3,3047152,3280137,0,0,0⟩,⟨0,223,3,3280138,3438341,0,0,0⟩,⟨14,170,2,3438342,3772285,0,0,0⟩,⟨1,187,2,3772286,4298663,15826199595,15702750063,0⟩,⟨1,194,2,4298664,4770000,9010191631,8885384359,0⟩]
private def mask_Up_7_2_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 14))))
private def pSt_Up_7_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217664, 26647728, 9547856, 3865830288)
  | 1 => (172800, 18464736, 7339872, 2313673440)
  | 3 => (172032, 19610368, 6908288, 2654662400)
  | 14 => (95700, 8930840, 3142580, 989830900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_18 : checkProfileFor 3301 true 18 7 2 ivs_Up_7_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_18) (mask := mask_Up_7_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Up_7_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_18_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_18_3.symm | inr hi => subst hi; exact hst_Up_7_2_18_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_19_0 : statsWU 211 68 31 = (216448, 26389936, 9493120, 3811178384) := by decide +kernel
private theorem hst_Up_7_2_19_1 : statsWU 181 66 31 = (171648, 18255072, 7289456, 2275514592) := by decide +kernel
private theorem hst_Up_7_2_19_3 : statsWU 197 62 31 = (171008, 19407616, 6866128, 2614517504) := by decide +kernel
private def ivs_Up_7_2_19 : List AQInterval := [⟨3,202,3,2475942,2713352,142019495,0,0⟩,⟨0,213,3,2713353,2936504,5556932377,5330115161,0⟩,⟨0,217,3,2936505,3174321,0,0,0⟩,⟨0,221,3,3174322,3352817,0,0,0⟩,⟨0,224,3,3352818,3459505,0,0,0⟩,⟨1,184,2,3459506,3893588,27073196927,26945711493,0⟩,⟨1,189,2,3893589,4423196,18005694272,17879554668,0⟩,⟨1,195,2,4423197,4770000,2657694272,2535616772,0⟩]
private def mask_Up_7_2_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Up_7_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216448, 26389936, 9493120, 3811178384)
  | 1 => (171648, 18255072, 7289456, 2275514592)
  | 3 => (171008, 19407616, 6866128, 2614517504)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_19 : checkProfileFor 3301 true 19 7 2 ivs_Up_7_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_19) (mask := mask_Up_7_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_204.symm)
    (by intro i hi; unfold mask_Up_7_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_19_1.symm | inr hi => subst hi; exact hst_Up_7_2_19_3.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_20_0 : statsWU 210 68 31 = (215232, 26133360, 9438384, 3757040848) := by decide +kernel
private theorem hst_Up_7_2_20_1 : statsWU 180 66 31 = (170496, 18046560, 7239040, 2237773920) := by decide +kernel
private theorem hst_Up_7_2_20_14 : statsWU 160 51 23 = (94308, 8706032, 3095676, 953524060) := by decide +kernel
private def ivs_Up_7_2_20 : List AQInterval := [⟨0,213,3,2607013,2868182,14745919535,14511572023,0⟩,⟨0,216,3,2868183,3110762,0,0,0⟩,⟨0,220,3,3110763,3302601,0,0,0⟩,⟨0,223,3,3302602,3414171,0,0,0⟩,⟨14,169,2,3414172,3676783,0,0,0⟩,⟨1,186,2,3676784,4126821,21889196927,21763083525,0⟩,⟨1,192,2,4126822,4762380,6586196927,6464133719,0⟩,⟨1,199,2,4762381,4770000,0,0,0⟩]
private def mask_Up_7_2_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Up_7_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215232, 26133360, 9438384, 3757040848)
  | 1 => (170496, 18046560, 7239040, 2237773920)
  | 14 => (94308, 8706032, 3095676, 953524060)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_20 : checkProfileFor 3301 true 20 7 2 ivs_Up_7_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_20) (mask := mask_Up_7_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Up_7_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_20_1.symm | inr hi => subst hi; exact hst_Up_7_2_20_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_21_0 : statsWU 209 68 31 = (214016, 25878000, 9383648, 3703415248) := by decide +kernel
private theorem hst_Up_7_2_21_1 : statsWU 179 66 31 = (169344, 17839200, 7188624, 2200449120) := by decide +kernel
private theorem hst_Up_7_2_21_14 : statsWU 159 51 23 = (93612, 8594672, 3072224, 935706460) := by decide +kernel
private def ivs_Up_7_2_21 : List AQInterval := [⟨0,216,3,2738084,3059833,7449919535,7217503031,0⟩,⟨0,219,3,3059834,3250081,0,0,0⟩,⟨0,222,3,3250082,3367142,0,0,0⟩,⟨0,225,3,3367143,3458245,0,0,0⟩,⟨14,170,2,3458246,3736338,0,0,0⟩,⟨1,187,2,3736339,4185600,22837194272,22709775931,0⟩,⟨1,192,2,4185601,4754042,6518696927,6396651584,0⟩,⟨1,199,2,4754043,4770000,0,0,0⟩]
private def mask_Up_7_2_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Up_7_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214016, 25878000, 9383648, 3703415248)
  | 1 => (169344, 17839200, 7188624, 2200449120)
  | 14 => (93612, 8594672, 3072224, 935706460)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_21 : checkProfileFor 3301 true 21 7 2 ivs_Up_7_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_21) (mask := mask_Up_7_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Up_7_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_21_1.symm | inr hi => subst hi; exact hst_Up_7_2_21_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_22_0 : statsWU 208 68 31 = (212800, 25623856, 9328912, 3650299152) := by decide +kernel
private theorem hst_Up_7_2_22_1 : statsWU 178 66 31 = (168192, 17632992, 7138208, 2163537888) := by decide +kernel
private theorem hst_Up_7_2_22_14 : statsWU 158 51 23 = (92916, 8484008, 3048772, 918110884) := by decide +kernel
private def ivs_Up_7_2_22 : List AQInterval := [⟨0,218,3,2869155,3190226,0,0,0⟩,⟨0,221,3,3190227,3318357,0,0,0⟩,⟨0,224,3,3318358,3415522,0,0,0⟩,⟨14,169,2,3415523,3651901,0,0,0⟩,⟨1,186,2,3651902,4102906,21635696927,21509650618,0⟩,⟨1,191,2,4102907,4605232,12605694272,12480983868,0⟩,⟨1,197,2,4605233,4770000,0,0,0⟩]
private def mask_Up_7_2_22 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Up_7_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212800, 25623856, 9328912, 3650299152)
  | 1 => (168192, 17632992, 7138208, 2163537888)
  | 14 => (92916, 8484008, 3048772, 918110884)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_22 : checkProfileFor 3301 true 22 7 2 ivs_Up_7_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_22) (mask := mask_Up_7_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Up_7_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_22_1.symm | inr hi => subst hi; exact hst_Up_7_2_22_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_23_0 : statsWU 207 68 31 = (211584, 25370928, 9274176, 3597690128) := by decide +kernel
private theorem hst_Up_7_2_23_1 : statsWU 177 66 31 = (167040, 17427936, 7087792, 2127037920) := by decide +kernel
private theorem hst_Up_7_2_23_14 : statsWU 157 51 23 = (92220, 8374040, 3025320, 900735940) := by decide +kernel
private def ivs_Up_7_2_23 : List AQInterval := [⟨0,220,3,3000226,3265798,593415285,361126218,0⟩,⟨0,223,3,3265799,3370801,0,0,0⟩,⟨14,169,2,3370802,3595748,2768817178,2695503982,0⟩,⟨1,186,2,3595749,4090966,21478196927,21352192303,0⟩,⟨1,191,2,4090967,4596529,12469194272,12344519995,0⟩,⟨1,197,2,4596530,4770000,0,0,0⟩]
private def mask_Up_7_2_23 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Up_7_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211584, 25370928, 9274176, 3597690128)
  | 1 => (167040, 17427936, 7087792, 2127037920)
  | 14 => (92220, 8374040, 3025320, 900735940)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_23 : checkProfileFor 3301 true 23 7 2 ivs_Up_7_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_23) (mask := mask_Up_7_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Up_7_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_23_1.symm | inr hi => subst hi; exact hst_Up_7_2_23_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_24_0 : statsWU 206 68 31 = (210368, 25119216, 9219440, 3545585744) := by decide +kernel
private theorem hst_Up_7_2_24_1 : statsWU 176 66 31 = (165888, 17224032, 7037376, 2090946912) := by decide +kernel
private theorem hst_Up_7_2_24_14 : statsWU 156 51 23 = (91524, 8264768, 3001868, 883580236) := by decide +kernel
private def ivs_Up_7_2_24 : List AQInterval := [⟨0,223,3,3131297,3351877,0,0,0⟩,⟨14,169,2,3351878,3581423,2701317178,2628021847,0⟩,⟨1,185,2,3581424,3900707,27250194272,27121607957,0⟩,⟨1,189,2,3900708,4376035,17315694272,17189737288,0⟩,⟨1,194,2,4376036,4770000,1153196927,1032571653,0⟩]
private def mask_Up_7_2_24 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Up_7_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210368, 25119216, 9219440, 3545585744)
  | 1 => (165888, 17224032, 7037376, 2090946912)
  | 14 => (91524, 8264768, 3001868, 883580236)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_24 : checkProfileFor 3301 true 24 7 2 ivs_Up_7_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_24) (mask := mask_Up_7_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Up_7_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_24_1.symm | inr hi => subst hi; exact hst_Up_7_2_24_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_25_0 : statsWU 205 68 31 = (209152, 24868720, 9164704, 3493983568) := by decide +kernel
private theorem hst_Up_7_2_25_1 : statsWU 175 66 31 = (164736, 17021280, 6986960, 2055262560) := by decide +kernel
private theorem hst_Up_7_2_25_14 : statsWU 155 51 23 = (90828, 8156192, 2978416, 866642380) := by decide +kernel
private def ivs_Up_7_2_25 : List AQInterval := [⟨0,226,3,3262368,3353357,0,0,0⟩,⟨14,169,2,3353358,3567037,2618817178,2545543682,0⟩,⟨1,185,2,3567038,3884612,26993694272,26865175844,0⟩,⟨1,189,2,3884613,4366176,17111694272,16985791280,0⟩,⟨1,194,2,4366177,4770000,1036196927,915602619,0⟩]
private def mask_Up_7_2_25 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Up_7_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209152, 24868720, 9164704, 3493983568)
  | 1 => (164736, 17021280, 6986960, 2055262560)
  | 14 => (90828, 8156192, 2978416, 866642380)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_25 : checkProfileFor 3301 true 25 7 2 ivs_Up_7_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_25) (mask := mask_Up_7_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Up_7_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_25_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_2_25_1.symm | inr hi => subst hi; exact hst_Up_7_2_25_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_26_1 : statsWU 174 66 31 = (163584, 16819680, 6936544, 2019982560) := by decide +kernel
private theorem hst_Up_7_2_26_6 : statsWU 229 75 36 = (284900, 37779960, 13822090, 5924773740) := by decide +kernel
private def ivs_Up_7_2_26 : List AQInterval := [⟨6,244,3,3393439,3696156,11642221596,11330113694,0⟩,⟨6,248,3,3696157,3935918,0,0,0⟩,⟨1,189,2,3935919,4356308,16882194272,16756352021,0⟩,⟨1,194,2,4356309,4770000,899696927,779138746,0⟩]
private def mask_Up_7_2_26 (i : Nat) : Bool := (i == 1) || ((i == 6))
private def pSt_Up_7_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163584, 16819680, 6936544, 2019982560)
  | 6 => (284900, 37779960, 13822090, 5924773740)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_26 : checkProfileFor 3301 true 26 7 2 ivs_Up_7_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_26) (mask := mask_Up_7_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_130.symm)
    (by intro i hi; unfold mask_Up_7_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_26_1.symm | inr hi => subst hi; exact hst_Up_7_2_26_6.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_27_1 : statsWU 173 66 31 = (162432, 16619232, 6886128, 1985104608) := by decide +kernel
private theorem hst_Up_7_2_27_14 : statsWU 153 51 23 = (89436, 7941128, 2931512, 833414644) := by decide +kernel
private def ivs_Up_7_2_27 : List AQInterval := [⟨14,172,2,3524510,3774874,0,0,0⟩,⟨1,187,2,3774875,4198095,14728199595,14605040667,0⟩,⟨1,192,2,4198096,4701760,5746196927,5624356039,0⟩,⟨1,199,2,4701761,4770000,0,0,0⟩]
private def mask_Up_7_2_27 (i : Nat) : Bool := (i == 1) || ((i == 14))
private def pSt_Up_7_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162432, 16619232, 6886128, 1985104608)
  | 14 => (89436, 7941128, 2931512, 833414644)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_27 : checkProfileFor 3301 true 27 7 2 ivs_Up_7_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_27) (mask := mask_Up_7_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Up_7_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_2_27_1.symm | inr hi => subst hi; exact hst_Up_7_2_27_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_28_1 : statsWU 172 66 31 = (161280, 16419936, 6835712, 1950626400) := by decide +kernel
private def ivs_Up_7_2_28 : List AQInterval := [⟨1,186,2,3655581,4021239,20323196927,20197497993,0⟩,⟨1,190,2,4021240,4484268,10496696927,10373598740,0⟩,⟨1,196,2,4484269,4770000,0,0,0⟩]
private def mask_Up_7_2_28 (i : Nat) : Bool := (i == 1)
private def pSt_Up_7_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161280, 16419936, 6835712, 1950626400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_28 : checkProfileFor 3301 true 28 7 2 ivs_Up_7_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_28) (mask := mask_Up_7_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Up_7_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_7_2_28_1.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_29_1 : statsWU 171 66 31 = (160128, 16221792, 6785296, 1916545632) := by decide +kernel
private def ivs_Up_7_2_29 : List AQInterval := [⟨1,188,2,3786652,4251567,15139196927,15014870025,0⟩,⟨1,193,2,4251568,4747703,6257694272,6134663972,0⟩,⟨1,199,2,4747704,4770000,0,0,0⟩]
private def mask_Up_7_2_29 (i : Nat) : Bool := (i == 1)
private def pSt_Up_7_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (160128, 16221792, 6785296, 1916545632)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_29 : checkProfileFor 3301 true 29 7 2 ivs_Up_7_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_29) (mask := mask_Up_7_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Up_7_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_7_2_29_1.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_30_1 : statsWU 170 66 31 = (158976, 16024800, 6734880, 1882860000) := by decide +kernel
private def ivs_Up_7_2_30 : List AQInterval := [⟨1,189,2,3917723,4312241,15679194272,15553670415,0⟩,⟨1,194,2,4312242,4770000,128696927,8342804,0⟩]
private def mask_Up_7_2_30 (i : Nat) : Bool := (i == 1)
private def pSt_Up_7_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (158976, 16024800, 6734880, 1882860000)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_30 : checkProfileFor 3301 true 30 7 2 ivs_Up_7_2_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_30) (mask := mask_Up_7_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Up_7_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_7_2_30_1.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_31_1 : statsWU 169 66 31 = (157824, 15828960, 6684464, 1849567200) := by decide +kernel
private def ivs_Up_7_2_31 : List AQInterval := [⟨1,191,2,4048794,4520806,10495194272,10371042447,0⟩,⟨1,196,2,4520807,4770000,0,0,0⟩]
private def mask_Up_7_2_31 (i : Nat) : Bool := (i == 1)
private def pSt_Up_7_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (157824, 15828960, 6684464, 1849567200)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_31 : checkProfileFor 3301 true 31 7 2 ivs_Up_7_2_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_31) (mask := mask_Up_7_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Up_7_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_7_2_31_1.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_32_1 : statsWU 168 66 31 = (156672, 15634272, 6634048, 1816664928) := by decide +kernel
private def ivs_Up_7_2_32 : List AQInterval := [⟨1,192,2,4179865,4652724,4456196927,4334697459,0⟩,⟨1,198,2,4652725,4770000,0,0,0⟩]
private def mask_Up_7_2_32 (i : Nat) : Bool := (i == 1)
private def pSt_Up_7_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (156672, 15634272, 6634048, 1816664928)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_32 : checkProfileFor 3301 true 32 7 2 ivs_Up_7_2_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_32) (mask := mask_Up_7_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Up_7_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_7_2_32_1.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_33_1 : statsWU 167 66 31 = (155520, 15440736, 6583632, 1784150880) := by decide +kernel
private def ivs_Up_7_2_33 : List AQInterval := [⟨1,194,2,4310936,4770000,0,0,0⟩]
private def mask_Up_7_2_33 (i : Nat) : Bool := (i == 1)
private def pSt_Up_7_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (155520, 15440736, 6583632, 1784150880)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_33 : checkProfileFor 3301 true 33 7 2 ivs_Up_7_2_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_33) (mask := mask_Up_7_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Up_7_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_7_2_33_1.symm)
    (by decide +kernel)

private theorem hst_Up_7_2_34_1 : statsWU 166 66 31 = (154368, 15248352, 6533216, 1752022752) := by decide +kernel
private def ivs_Up_7_2_34 : List AQInterval := [⟨1,196,2,4442007,4770000,556191631,433621851,0⟩]
private def mask_Up_7_2_34 (i : Nat) : Bool := (i == 1)
private def pSt_Up_7_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (154368, 15248352, 6533216, 1752022752)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_2_34 : checkProfileFor 3301 true 34 7 2 ivs_Up_7_2_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_2) (ySt := yStLit) (pSt := pSt_Up_7_2_34) (mask := mask_Up_7_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Up_7_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_7_2_34_1.symm)
    (by decide +kernel)

theorem groupUp_7_2_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 7 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_Up_7_2_5, hpr_Up_7_2_5⟩
  | 6 => exact ⟨ivs_Up_7_2_6, hpr_Up_7_2_6⟩
  | 7 => exact ⟨ivs_Up_7_2_7, hpr_Up_7_2_7⟩
  | 8 => exact ⟨ivs_Up_7_2_8, hpr_Up_7_2_8⟩
  | 9 => exact ⟨ivs_Up_7_2_9, hpr_Up_7_2_9⟩
  | 10 => exact ⟨ivs_Up_7_2_10, hpr_Up_7_2_10⟩
  | 11 => exact ⟨ivs_Up_7_2_11, hpr_Up_7_2_11⟩
  | 12 => exact ⟨ivs_Up_7_2_12, hpr_Up_7_2_12⟩
  | 13 => exact ⟨ivs_Up_7_2_13, hpr_Up_7_2_13⟩
  | 14 => exact ⟨ivs_Up_7_2_14, hpr_Up_7_2_14⟩
  | 15 => exact ⟨ivs_Up_7_2_15, hpr_Up_7_2_15⟩
  | 16 => exact ⟨ivs_Up_7_2_16, hpr_Up_7_2_16⟩
  | 17 => exact ⟨ivs_Up_7_2_17, hpr_Up_7_2_17⟩
  | 18 => exact ⟨ivs_Up_7_2_18, hpr_Up_7_2_18⟩
  | 19 => exact ⟨ivs_Up_7_2_19, hpr_Up_7_2_19⟩
  | 20 => exact ⟨ivs_Up_7_2_20, hpr_Up_7_2_20⟩
  | 21 => exact ⟨ivs_Up_7_2_21, hpr_Up_7_2_21⟩
  | 22 => exact ⟨ivs_Up_7_2_22, hpr_Up_7_2_22⟩
  | 23 => exact ⟨ivs_Up_7_2_23, hpr_Up_7_2_23⟩
  | 24 => exact ⟨ivs_Up_7_2_24, hpr_Up_7_2_24⟩
  | 25 => exact ⟨ivs_Up_7_2_25, hpr_Up_7_2_25⟩
  | 26 => exact ⟨ivs_Up_7_2_26, hpr_Up_7_2_26⟩
  | 27 => exact ⟨ivs_Up_7_2_27, hpr_Up_7_2_27⟩
  | 28 => exact ⟨ivs_Up_7_2_28, hpr_Up_7_2_28⟩
  | 29 => exact ⟨ivs_Up_7_2_29, hpr_Up_7_2_29⟩
  | 30 => exact ⟨ivs_Up_7_2_30, hpr_Up_7_2_30⟩
  | 31 => exact ⟨ivs_Up_7_2_31, hpr_Up_7_2_31⟩
  | 32 => exact ⟨ivs_Up_7_2_32, hpr_Up_7_2_32⟩
  | 33 => exact ⟨ivs_Up_7_2_33, hpr_Up_7_2_33⟩
  | 34 => exact ⟨ivs_Up_7_2_34, hpr_Up_7_2_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
