import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Hi_8_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB174, yT174)
  | 1 => (yB185, yT185)
  | 3 => (yB211, yT211)
  | 4 => (yB245, yT245)
  | 6 => (yB135, yT135)
  | 8 => (yB272, yT272)
  | 13 => (yB149, yT149)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_8_2_6_0 : statsWU 224 67 31 = (226736, 29074304, 9829328, 4443609424) := by decide +kernel
private theorem hst_Hi_8_2_6_3 : statsWU 210 61 31 = (179056, 21449520, 7087840, 3070368960) := by decide +kernel
private theorem hst_Hi_8_2_6_4 : statsWU 204 55 27 = (144130, 16628136, 5150922, 2306501834) := by decide +kernel
private def ivs_Hi_8_2_6 : List AQInterval := [⟨0,192,4,769918,1117200,12071200742,11750700260,0⟩,⟨4,173,3,1117201,1410008,5953114209,5798379489,0⟩,⟨4,177,3,1410009,1625652,1282111095,1127376375,0⟩,⟨3,186,3,1625653,1905217,3631034197,3445149269,0⟩,⟨3,190,3,1905218,2110597,0,0,0⟩,⟨0,204,3,2110598,2378288,17295919535,17060897123,0⟩,⟨0,208,3,2378289,2663830,1706428082,1478924850,0⟩,⟨0,169,0,2663831,4770000,0,0,0⟩]
private def mask_Hi_8_2_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226736, 29074304, 9829328, 4443609424)
  | 3 => (179056, 21449520, 7087840, 3070368960)
  | 4 => (144130, 16628136, 5150922, 2306501834)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_6 : checkProfileFor 0 true 6 8 2 ivs_Hi_8_2_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_6) (mask := mask_Hi_8_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_245.symm)
    (by intro i hi; unfold mask_Hi_8_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_6_3.symm | inr hi => subst hi; exact hst_Hi_8_2_6_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_7_0 : statsWU 223 67 31 = (225552, 28809088, 9776768, 4384201040) := by decide +kernel
private theorem hst_Hi_8_2_7_3 : statsWU 209 61 31 = (178064, 21241200, 7047664, 3026621760) := by decide +kernel
private theorem hst_Hi_8_2_7_4 : statsWU 203 55 27 = (143318, 16462488, 5121284, 2272709642) := by decide +kernel
private def ivs_Hi_8_2_7 : List AQInterval := [⟨0,195,4,900989,1257968,2912206323,2596345580,0⟩,⟨4,175,3,1257969,1531505,892117331,739961523,0⟩,⟨4,180,3,1531506,1747496,0,0,0⟩,⟨3,188,3,1747497,1988723,4451526818,4262495268,0⟩,⟨3,192,3,1988724,2186915,0,0,0⟩,⟨0,205,3,2186916,2470229,8810428082,8581044658,0⟩,⟨0,210,3,2470230,2745188,3092419535,2861156316,0⟩,⟨0,168,0,2745189,4770000,0,0,0⟩]
private def mask_Hi_8_2_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (225552, 28809088, 9776768, 4384201040)
  | 3 => (178064, 21241200, 7047664, 3026621760)
  | 4 => (143318, 16462488, 5121284, 2272709642)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_7 : checkProfileFor 0 true 7 8 2 ivs_Hi_8_2_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_7) (mask := mask_Hi_8_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_245.symm)
    (by intro i hi; unfold mask_Hi_8_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_7_3.symm | inr hi => subst hi; exact hst_Hi_8_2_7_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_8_0 : statsWU 222 67 31 = (224368, 28545056, 9724208, 4325321904) := by decide +kernel
private theorem hst_Hi_8_2_8_3 : statsWU 208 61 31 = (177072, 21033872, 7007488, 2983290208) := by decide +kernel
private theorem hst_Hi_8_2_8_4 : statsWU 202 55 27 = (142506, 16297652, 5091646, 2239247934) := by decide +kernel
private def ivs_Hi_8_2_8 : List AQInterval := [⟨0,198,4,1032060,1289918,3425189663,3102579126,0⟩,⟨4,175,3,1289919,1526574,892117331,739961523,0⟩,⟨4,180,3,1526575,1741805,0,0,0⟩,⟨3,187,3,1741806,1938970,4024030501,3836574247,0⟩,⟨3,191,3,1938971,2139706,0,0,0⟩,⟨0,204,3,2139707,2362477,17270419535,17035403872,0⟩,⟨0,208,3,2362478,2650070,1706428082,1478924850,0⟩,⟨0,213,3,2650071,2882327,0,0,0⟩,⟨0,168,0,2882328,4770000,0,0,0⟩]
private def mask_Hi_8_2_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (224368, 28545056, 9724208, 4325321904)
  | 3 => (177072, 21033872, 7007488, 2983290208)
  | 4 => (142506, 16297652, 5091646, 2239247934)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_8 : checkProfileFor 0 true 8 8 2 ivs_Hi_8_2_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_8) (mask := mask_Hi_8_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_245.symm)
    (by intro i hi; unfold mask_Hi_8_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_8_3.symm | inr hi => subst hi; exact hst_Hi_8_2_8_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_9_0 : statsWU 221 67 31 = (223184, 28282208, 9671648, 4266969648) := by decide +kernel
private theorem hst_Hi_8_2_9_3 : statsWU 207 61 31 = (176080, 20827536, 6967312, 2940372320) := by decide +kernel
private theorem hst_Hi_8_2_9_4 : statsWU 201 55 27 = (141694, 16133628, 5062008, 2206115086) := by decide +kernel
private def ivs_Hi_8_2_9 : List AQInterval := [⟨4,176,3,1163131,1521989,6541104895,6382516893,0⟩,⟨4,179,3,1521990,1699177,0,0,0⟩,⟨3,187,3,1699178,1932312,4007530501,3820078614,0⟩,⟨3,191,3,1932313,2132592,0,0,0⟩,⟨0,204,3,2132593,2354670,17244919535,17009910621,0⟩,⟨0,208,3,2354671,2642814,1704928082,1477425247,0⟩,⟨0,213,3,2642815,2875255,0,0,0⟩,⟨0,217,3,2875256,3023470,0,0,0⟩,⟨0,202,2,3023471,3688217,58358614442,58190102234,0⟩,⟨0,171,0,3688218,4770000,0,0,0⟩]
private def mask_Hi_8_2_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (223184, 28282208, 9671648, 4266969648)
  | 3 => (176080, 20827536, 6967312, 2940372320)
  | 4 => (141694, 16133628, 5062008, 2206115086)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_9 : checkProfileFor 0 true 9 8 2 ivs_Hi_8_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_9) (mask := mask_Hi_8_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_245.symm)
    (by intro i hi; unfold mask_Hi_8_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_9_3.symm | inr hi => subst hi; exact hst_Hi_8_2_9_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_10_0 : statsWU 220 67 31 = (222000, 28020544, 9619088, 4209141904) := by decide +kernel
private theorem hst_Hi_8_2_10_3 : statsWU 206 61 31 = (175088, 20622192, 6927136, 2897866112) := by decide +kernel
private theorem hst_Hi_8_2_10_4 : statsWU 200 55 27 = (140882, 15970416, 5032370, 2173309474) := by decide +kernel
private def ivs_Hi_8_2_10 : List AQInterval := [⟨4,179,3,1294202,1682041,1669104895,1511806349,0⟩,⟨3,186,3,1682042,1877782,3599534197,3413657606,0⟩,⟨3,190,3,1877783,2083149,0,0,0⟩,⟨0,203,3,2083150,2298574,16539923801,16306795079,0⟩,⟨0,207,3,2298575,2541903,10140919535,9907790813,0⟩,⟨0,211,3,2541904,2782459,0,0,0⟩,⟨0,215,3,2782460,2945550,0,0,0⟩,⟨0,218,3,2945551,3044898,0,0,0⟩,⟨3,192,2,3044899,3497279,30854685770,30721770170,0⟩,⟨0,169,0,3497280,4770000,0,0,0⟩]
private def mask_Hi_8_2_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222000, 28020544, 9619088, 4209141904)
  | 3 => (175088, 20622192, 6927136, 2897866112)
  | 4 => (140882, 15970416, 5032370, 2173309474)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_10 : checkProfileFor 0 true 10 8 2 ivs_Hi_8_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_10) (mask := mask_Hi_8_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_245.symm)
    (by intro i hi; unfold mask_Hi_8_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_10_3.symm | inr hi => subst hi; exact hst_Hi_8_2_10_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_11_0 : statsWU 219 67 31 = (220816, 27760064, 9566528, 4151836304) := by decide +kernel
private theorem hst_Hi_8_2_11_3 : statsWU 205 61 31 = (174096, 20417840, 6886960, 2855769600) := by decide +kernel
private theorem hst_Hi_8_2_11_4 : statsWU 199 55 27 = (140070, 15808016, 5002732, 2140829474) := by decide +kernel
private theorem hst_Hi_8_2_11_8 : statsWU 184 50 23 = (107520, 11197816, 3480432, 1401649144) := by decide +kernel
private def ivs_Hi_8_2_11 : List AQInterval := [⟨4,181,3,1425273,1738956,2029098739,1869260981,0⟩,⟨3,187,3,1738957,1918185,3946030501,3758594891,0⟩,⟨3,191,3,1918186,2118428,0,0,0⟩,⟨0,204,3,2118429,2339213,17159419535,16924433250,0⟩,⟨0,207,3,2339214,2579330,1038932377,813310925,0⟩,⟨0,212,3,2579331,2818764,0,0,0⟩,⟨0,216,3,2818765,2973251,0,0,0⟩,⟨8,175,2,2973252,3241081,4465299361,4384463809,0⟩,⟨0,204,2,3241082,3862850,45608620150,45445748518,0⟩,⟨0,170,0,3862851,4770000,0,0,0⟩]
private def mask_Hi_8_2_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220816, 27760064, 9566528, 4151836304)
  | 3 => (174096, 20417840, 6886960, 2855769600)
  | 4 => (140070, 15808016, 5002732, 2140829474)
  | 8 => (107520, 11197816, 3480432, 1401649144)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_11 : checkProfileFor 0 true 11 8 2 ivs_Hi_8_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_11) (mask := mask_Hi_8_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Hi_8_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_11_4.symm | inr hi => subst hi; exact hst_Hi_8_2_11_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_12_0 : statsWU 218 67 31 = (219632, 27500768, 9513968, 4095050480) := by decide +kernel
private theorem hst_Hi_8_2_12_3 : statsWU 204 61 31 = (173104, 20214480, 6846784, 2814080800) := by decide +kernel
private theorem hst_Hi_8_2_12_4 : statsWU 198 55 27 = (139258, 15646428, 4973094, 2108673462) := by decide +kernel
private theorem hst_Hi_8_2_12_8 : statsWU 183 50 23 = (106848, 11074168, 3458204, 1378897912) := by decide +kernel
private def ivs_Hi_8_2_12 : List AQInterval := [⟨4,183,3,1556344,1807136,0,0,0⟩,⟨3,189,3,1807137,2024438,0,0,0⟩,⟨3,192,3,2024439,2149644,0,0,0⟩,⟨0,204,3,2149645,2330452,17094919535,16859950321,0⟩,⟨0,207,3,2330453,2571863,1029932377,804313307,0⟩,⟨0,211,3,2571864,2767891,0,0,0⟩,⟨0,215,3,2767892,2930077,0,0,0⟩,⟨0,218,3,2930078,3024918,0,0,0⟩,⟨8,176,2,3024919,3290714,4861297609,4779661705,0⟩,⟨3,194,2,3290715,3713978,20390690698,20262500986,0⟩,⟨0,168,0,3713979,4770000,0,0,0⟩]
private def mask_Hi_8_2_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (219632, 27500768, 9513968, 4095050480)
  | 3 => (173104, 20214480, 6846784, 2814080800)
  | 4 => (139258, 15646428, 4973094, 2108673462)
  | 8 => (106848, 11074168, 3458204, 1378897912)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_12 : checkProfileFor 0 true 12 8 2 ivs_Hi_8_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_12) (mask := mask_Hi_8_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Hi_8_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_12_4.symm | inr hi => subst hi; exact hst_Hi_8_2_12_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_13_0 : statsWU 217 67 31 = (218448, 27242656, 9461408, 4038782064) := by decide +kernel
private theorem hst_Hi_8_2_13_3 : statsWU 203 61 31 = (172112, 20012112, 6806608, 2772797728) := by decide +kernel
private theorem hst_Hi_8_2_13_4 : statsWU 197 55 27 = (138446, 15485652, 4943456, 2076839814) := by decide +kernel
private theorem hst_Hi_8_2_13_8 : statsWU 182 50 23 = (106176, 10951192, 3435976, 1356393304) := by decide +kernel
private def ivs_Hi_8_2_13 : List AQInterval := [⟨3,190,3,1687415,2023837,4876019495,4683968363,0⟩,⟨3,192,3,2023838,2140978,0,0,0⟩,⟨0,204,3,2140979,2321809,17013919535,16778971759,0⟩,⟨0,207,3,2321810,2519276,9990919535,9757830513,0⟩,⟨0,211,3,2519277,2760695,0,0,0⟩,⟨0,215,3,2760696,2921326,0,0,0⟩,⟨0,218,3,2921327,3013689,0,0,0⟩,⟨8,176,2,3013690,3282016,4861297609,4779661705,0⟩,⟨4,190,2,3282017,3664538,8572243845,8468281455,0⟩,⟨0,209,2,3664539,4283047,35992117291,35830655803,0⟩,⟨0,170,0,4283048,4770000,0,0,0⟩]
private def mask_Hi_8_2_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218448, 27242656, 9461408, 4038782064)
  | 3 => (172112, 20012112, 6806608, 2772797728)
  | 4 => (138446, 15485652, 4943456, 2076839814)
  | 8 => (106176, 10951192, 3435976, 1356393304)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_13 : checkProfileFor 0 true 13 8 2 ivs_Hi_8_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_13) (mask := mask_Hi_8_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Hi_8_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_13_4.symm | inr hi => subst hi; exact hst_Hi_8_2_13_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_14_0 : statsWU 216 67 31 = (217264, 26985728, 9408848, 3983028688) := by decide +kernel
private theorem hst_Hi_8_2_14_1 : statsWU 186 65 31 = (173040, 18799760, 7253248, 2402813280) := by decide +kernel
private theorem hst_Hi_8_2_14_3 : statsWU 202 61 31 = (171120, 19810736, 6766432, 2731918400) := by decide +kernel
private theorem hst_Hi_8_2_14_4 : statsWU 196 55 27 = (137634, 15325688, 4913818, 2045326906) := by decide +kernel
private theorem hst_Hi_8_2_14_8 : statsWU 181 50 23 = (105504, 10828888, 3413748, 1334133976) := by decide +kernel
private def ivs_Hi_8_2_14 : List AQInterval := [⟨3,192,3,1818486,2132152,0,0,0⟩,⟨0,204,3,2132153,2313266,16913419535,16678498358,0⟩,⟨0,207,3,2313267,2511964,9909919535,9676851951,0⟩,⟨0,210,3,2511965,2708056,0,0,0⟩,⟨0,214,3,2708057,2876299,0,0,0⟩,⟨0,217,3,2876300,2976038,0,0,0⟩,⟨8,176,2,2976039,3273457,4861297609,4779661705,0⟩,⟨4,190,2,3273458,3655499,8572243845,8468281455,0⟩,⟨1,187,2,3655500,4137686,12595194272,12470486647,0⟩,⟨0,169,0,4137687,4770000,0,0,0⟩]
private def mask_Hi_8_2_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Hi_8_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217264, 26985728, 9408848, 3983028688)
  | 1 => (173040, 18799760, 7253248, 2402813280)
  | 3 => (171120, 19810736, 6766432, 2731918400)
  | 4 => (137634, 15325688, 4913818, 2045326906)
  | 8 => (105504, 10828888, 3413748, 1334133976)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_14 : checkProfileFor 0 true 14 8 2 ivs_Hi_8_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_14) (mask := mask_Hi_8_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Hi_8_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_14_4.symm | inr hi => subst hi; exact hst_Hi_8_2_14_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_15_0 : statsWU 215 67 31 = (216080, 26729984, 9356288, 3927787984) := by decide +kernel
private theorem hst_Hi_8_2_15_1 : statsWU 185 65 31 = (171920, 18591440, 7204944, 2364065760) := by decide +kernel
private theorem hst_Hi_8_2_15_3 : statsWU 201 61 31 = (170128, 19610352, 6726256, 2691440832) := by decide +kernel
private theorem hst_Hi_8_2_15_4 : statsWU 195 55 27 = (136822, 15166536, 4884180, 2014133114) := by decide +kernel
private theorem hst_Hi_8_2_15_8 : statsWU 180 50 23 = (104832, 10707256, 3391520, 1312118584) := by decide +kernel
private def ivs_Hi_8_2_15 : List AQInterval := [⟨3,195,3,1949557,2202085,0,0,0⟩,⟨0,205,3,2202086,2407579,8603428082,8374099444,0⟩,⟨0,209,3,2407580,2645460,2181923801,1952595163,0⟩,⟨0,213,3,2645461,2829252,0,0,0⟩,⟨0,216,3,2829253,2936174,0,0,0⟩,⟨8,175,2,2936175,3204588,4465299361,4384463809,0⟩,⟨4,189,2,3204589,3509220,12761741766,12655845192,0⟩,⟨1,185,2,3509221,3912912,17561694272,17435672180,0⟩,⟨1,190,2,3912913,4394341,8602191631,8477492343,0⟩,⟨0,169,0,4394342,4770000,0,0,0⟩]
private def mask_Hi_8_2_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Hi_8_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216080, 26729984, 9356288, 3927787984)
  | 1 => (171920, 18591440, 7204944, 2364065760)
  | 3 => (170128, 19610352, 6726256, 2691440832)
  | 4 => (136822, 15166536, 4884180, 2014133114)
  | 8 => (104832, 10707256, 3391520, 1312118584)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_15 : checkProfileFor 0 true 15 8 2 ivs_Hi_8_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_15) (mask := mask_Hi_8_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Hi_8_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_15_4.symm | inr hi => subst hi; exact hst_Hi_8_2_15_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_16_0 : statsWU 214 67 31 = (214896, 26475424, 9303728, 3873057584) := by decide +kernel
private theorem hst_Hi_8_2_16_1 : statsWU 184 65 31 = (170800, 18384240, 7156640, 2325733760) := by decide +kernel
private theorem hst_Hi_8_2_16_4 : statsWU 194 55 27 = (136010, 15008196, 4854542, 1983256814) := by decide +kernel
private theorem hst_Hi_8_2_16_8 : statsWU 179 50 23 = (104160, 10586296, 3369292, 1290345784) := by decide +kernel
private def ivs_Hi_8_2_16 : List AQInterval := [⟨0,206,3,2080628,2381968,17765411052,17526896628,0⟩,⟨0,208,3,2381969,2591026,1499428082,1271979636,0⟩,⟨0,212,3,2591027,2780125,0,0,0⟩,⟨0,215,3,2780126,2894014,0,0,0⟩,⟨8,175,2,2894015,3194564,4465299361,4384463809,0⟩,⟨4,189,2,3194565,3499408,12761741766,12655845192,0⟩,⟨1,185,2,3499409,3902791,17507694272,17381686472,0⟩,⟨1,190,2,3902792,4386773,8560191631,8435503459,0⟩,⟨0,168,0,4386774,4770000,0,0,0⟩]
private def mask_Hi_8_2_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214896, 26475424, 9303728, 3873057584)
  | 1 => (170800, 18384240, 7156640, 2325733760)
  | 4 => (136010, 15008196, 4854542, 1983256814)
  | 8 => (104160, 10586296, 3369292, 1290345784)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_16 : checkProfileFor 0 true 16 8 2 ivs_Hi_8_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_16) (mask := mask_Hi_8_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Hi_8_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_16_4.symm | inr hi => subst hi; exact hst_Hi_8_2_16_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_17_0 : statsWU 213 67 31 = (213712, 26222048, 9251168, 3818835120) := by decide +kernel
private theorem hst_Hi_8_2_17_1 : statsWU 183 65 31 = (169680, 18178160, 7108336, 2287815040) := by decide +kernel
private theorem hst_Hi_8_2_17_4 : statsWU 193 55 27 = (135198, 14850668, 4824904, 1952696382) := by decide +kernel
private theorem hst_Hi_8_2_17_8 : statsWU 178 50 23 = (103488, 10466008, 3347064, 1268814232) := by decide +kernel
private def ivs_Hi_8_2_17 : List AQInterval := [⟨0,208,3,2211699,2529823,10103415285,9868609238,0⟩,⟨0,211,3,2529824,2728863,0,0,0⟩,⟨0,214,3,2728864,2849478,0,0,0⟩,⟨0,217,3,2849479,2938185,0,0,0⟩,⟨8,175,2,2938186,3184712,4465299361,4384463809,0⟩,⟨4,189,2,3184713,3489745,12761741766,12655845192,0⟩,⟨1,185,2,3489746,3892806,17440194272,17314204337,0⟩,⟨1,190,2,3892807,4379070,8506191631,8381517751,0⟩,⟨0,216,2,4379071,4770000,13640620150,13486209382,0⟩]
private def mask_Hi_8_2_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213712, 26222048, 9251168, 3818835120)
  | 1 => (169680, 18178160, 7108336, 2287815040)
  | 4 => (135198, 14850668, 4824904, 1952696382)
  | 8 => (103488, 10466008, 3347064, 1268814232)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_17 : checkProfileFor 0 true 17 8 2 ivs_Hi_8_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_17) (mask := mask_Hi_8_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Hi_8_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_17_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_17_4.symm | inr hi => subst hi; exact hst_Hi_8_2_17_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_18_0 : statsWU 212 67 31 = (212528, 25969856, 9198608, 3765118224) := by decide +kernel
private theorem hst_Hi_8_2_18_1 : statsWU 182 65 31 = (168560, 17973200, 7060032, 2250307360) := by decide +kernel
private theorem hst_Hi_8_2_18_3 : statsWU 198 61 31 = (167152, 19015152, 6605728, 2572398848) := by decide +kernel
private theorem hst_Hi_8_2_18_4 : statsWU 192 55 27 = (134386, 14693952, 4795266, 1922450194) := by decide +kernel
private theorem hst_Hi_8_2_18_8 : statsWU 177 50 23 = (102816, 10346392, 3324836, 1247522584) := by decide +kernel
private def ivs_Hi_8_2_18 : List AQInterval := [⟨0,211,3,2342770,2705219,2999415285,2766489430,0⟩,⟨0,214,3,2705220,2838571,0,0,0⟩,⟨0,216,3,2838572,2900319,0,0,0⟩,⟨8,175,2,2900320,3175032,4465299361,4384463809,0⟩,⟨4,189,2,3175033,3479590,12761741766,12655845192,0⟩,⟨3,196,2,3479591,3841462,15925190698,15798182855,0⟩,⟨1,189,2,3841463,4311243,7427694272,7304354312,0⟩,⟨1,195,2,4311244,4770000,0,0,0⟩]
private def mask_Hi_8_2_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Hi_8_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212528, 25969856, 9198608, 3765118224)
  | 1 => (168560, 17973200, 7060032, 2250307360)
  | 3 => (167152, 19015152, 6605728, 2572398848)
  | 4 => (134386, 14693952, 4795266, 1922450194)
  | 8 => (102816, 10346392, 3324836, 1247522584)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_18 : checkProfileFor 0 true 18 8 2 ivs_Hi_8_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_18) (mask := mask_Hi_8_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Hi_8_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_18_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_18_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_18_4.symm | inr hi => subst hi; exact hst_Hi_8_2_18_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_19_0 : statsWU 211 67 31 = (211344, 25718848, 9146048, 3711904528) := by decide +kernel
private theorem hst_Hi_8_2_19_1 : statsWU 181 65 31 = (167440, 17769360, 7011728, 2213208480) := by decide +kernel
private theorem hst_Hi_8_2_19_3 : statsWU 197 61 31 = (166160, 18818736, 6565552, 2533508480) := by decide +kernel
private theorem hst_Hi_8_2_19_4 : statsWU 191 55 27 = (133574, 14538048, 4765628, 1892516626) := by decide +kernel
private theorem hst_Hi_8_2_19_8 : statsWU 176 50 23 = (102144, 10227448, 3302608, 1226469496) := by decide +kernel
private def ivs_Hi_8_2_19 : List AQInterval := [⟨0,213,3,2473841,2762465,3857406837,3620900042,0⟩,⟨0,215,3,2762466,2859547,0,0,0⟩,⟨8,174,2,2859548,3032680,7879297609,7796862941,0⟩,⟨8,176,2,3032681,3225839,4859797609,4778162102,0⟩,⟨4,189,2,3225840,3468446,12760241766,12654345589,0⟩,⟨3,196,2,3468447,3831717,15920690698,15793684046,0⟩,⟨1,189,2,3831718,4303490,7360194272,7236872177,0⟩,⟨1,195,2,4303491,4770000,0,0,0⟩]
private def mask_Hi_8_2_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Hi_8_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211344, 25718848, 9146048, 3711904528)
  | 1 => (167440, 17769360, 7011728, 2213208480)
  | 3 => (166160, 18818736, 6565552, 2533508480)
  | 4 => (133574, 14538048, 4765628, 1892516626)
  | 8 => (102144, 10227448, 3302608, 1226469496)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_19 : checkProfileFor 0 true 19 8 2 ivs_Hi_8_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_19) (mask := mask_Hi_8_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Hi_8_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_19_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_19_4.symm | inr hi => subst hi; exact hst_Hi_8_2_19_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_20_0 : statsWU 210 67 31 = (210160, 25469024, 9093488, 3659191664) := by decide +kernel
private theorem hst_Hi_8_2_20_1 : statsWU 180 65 31 = (166320, 17566640, 6963424, 2176516160) := by decide +kernel
private theorem hst_Hi_8_2_20_4 : statsWU 190 55 27 = (132762, 14382956, 4735990, 1862894054) := by decide +kernel
private theorem hst_Hi_8_2_20_8 : statsWU 175 50 23 = (101472, 10109176, 3280380, 1205653624) := by decide +kernel
private def ivs_Hi_8_2_20 : List AQInterval := [⟨0,216,3,2604912,2868046,0,0,0⟩,⟨8,174,2,2868047,3082430,4075301117,3995265917,0⟩,⟨8,177,2,3082431,3337384,1441299361,1361264161,0⟩,⟨4,190,2,3337385,3599246,8572243845,8468281455,0⟩,⟨1,186,2,3599247,4015011,11260196927,11136896667,0⟩,⟨1,191,2,4015012,4493147,2320194272,2198206097,0⟩,⟨0,217,2,4493148,4770000,7286623018,7135032538,0⟩]
private def mask_Hi_8_2_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210160, 25469024, 9093488, 3659191664)
  | 1 => (166320, 17566640, 6963424, 2176516160)
  | 4 => (132762, 14382956, 4735990, 1862894054)
  | 8 => (101472, 10109176, 3280380, 1205653624)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_20 : checkProfileFor 0 true 20 8 2 ivs_Hi_8_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_20) (mask := mask_Hi_8_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Hi_8_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_20_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_20_4.symm | inr hi => subst hi; exact hst_Hi_8_2_20_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_21_0 : statsWU 209 67 31 = (208976, 25220384, 9040928, 3606977264) := by decide +kernel
private theorem hst_Hi_8_2_21_1 : statsWU 179 65 31 = (165200, 17365040, 6915120, 2140228160) := by decide +kernel
private theorem hst_Hi_8_2_21_4 : statsWU 189 55 27 = (131950, 14228676, 4706352, 1833580854) := by decide +kernel
private theorem hst_Hi_8_2_21_8 : statsWU 174 50 23 = (100800, 9991576, 3258152, 1185073624) := by decide +kernel
private def ivs_Hi_8_2_21 : List AQInterval := [⟨0,218,3,2735983,2862029,0,0,0⟩,⟨8,174,2,2862030,3010751,7855297609,7772869293,0⟩,⟨8,176,2,3010752,3204604,4846297609,4764665675,0⟩,⟨4,189,2,3204605,3446825,12746741766,12640849162,0⟩,⟨4,192,2,3446826,3783187,4918243845,4815248547,0⟩,⟨1,188,2,3783188,4220088,6220196927,6098230587,0⟩,⟨1,194,2,4220089,4711152,0,0,0⟩,⟨0,220,2,4711153,4770000,2984620150,2833029670,0⟩]
private def mask_Hi_8_2_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208976, 25220384, 9040928, 3606977264)
  | 1 => (165200, 17365040, 6915120, 2140228160)
  | 4 => (131950, 14228676, 4706352, 1833580854)
  | 8 => (100800, 9991576, 3258152, 1185073624)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_21 : checkProfileFor 0 true 21 8 2 ivs_Hi_8_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_21) (mask := mask_Hi_8_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Hi_8_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_21_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_21_4.symm | inr hi => subst hi; exact hst_Hi_8_2_21_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_22_0 : statsWU 208 67 31 = (207792, 24972928, 8988368, 3555258960) := by decide +kernel
private theorem hst_Hi_8_2_22_1 : statsWU 178 65 31 = (164080, 17164560, 6866816, 2104342240) := by decide +kernel
private theorem hst_Hi_8_2_22_3 : statsWU 194 61 31 = (163184, 18235440, 6445024, 2419180480) := by decide +kernel
private theorem hst_Hi_8_2_22_4 : statsWU 188 55 27 = (131138, 14075208, 4676714, 1804575402) := by decide +kernel
private theorem hst_Hi_8_2_22_8 : statsWU 173 50 23 = (100128, 9874648, 3235924, 1164728152) := by decide +kernel
private def ivs_Hi_8_2_22 : List AQInterval := [⟨8,175,2,2867054,3052612,8204795862,8121581486,0⟩,⟨8,176,2,3052613,3249468,1049801117,970566666,0⟩,⟨4,189,2,3249469,3506948,8042745929,7939751028,0⟩,⟨3,197,2,3506949,3871435,16604688230,16476520750,0⟩,⟨1,189,2,3871436,4280702,7061694272,6938451180,0⟩,⟨1,195,2,4280703,4767889,0,0,0⟩,⟨0,221,2,4767890,4770000,4022617291,3869617064,0⟩]
private def mask_Hi_8_2_22 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Hi_8_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207792, 24972928, 8988368, 3555258960)
  | 1 => (164080, 17164560, 6866816, 2104342240)
  | 3 => (163184, 18235440, 6445024, 2419180480)
  | 4 => (131138, 14075208, 4676714, 1804575402)
  | 8 => (100128, 9874648, 3235924, 1164728152)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_22 : checkProfileFor 0 true 22 8 2 ivs_Hi_8_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_22) (mask := mask_Hi_8_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Hi_8_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_22_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_22_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_22_4.symm | inr hi => subst hi; exact hst_Hi_8_2_22_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_23_1 : statsWU 177 65 31 = (162960, 16965200, 6818512, 2068856160) := by decide +kernel
private theorem hst_Hi_8_2_23_3 : statsWU 193 61 31 = (162192, 18042992, 6404848, 2381845568) := by decide +kernel
private theorem hst_Hi_8_2_23_6 : statsWU 232 74 36 = (282828, 37866725, 13554802, 6009156569) := by decide +kernel
private theorem hst_Hi_8_2_23_13 : statsWU 207 72 32 = (232716, 28118948, 10759892, 3998035624) := by decide +kernel
private def ivs_Hi_8_2_23 : List AQInterval := [⟨6,239,3,2998125,3335205,5040716484,4728326315,0⟩,⟨6,243,3,3335206,3514542,0,0,0⟩,⟨3,197,2,3514543,3861270,16562688230,16434531866,0⟩,⟨1,189,2,3861271,4272361,6925194272,6801987307,0⟩,⟨1,194,2,4272362,4693822,0,0,0⟩,⟨13,220,2,4693823,4770000,11044081224,10874904041,0⟩]
private def mask_Hi_8_2_23 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 6) || ((i == 13))))
private def pSt_Hi_8_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162960, 16965200, 6818512, 2068856160)
  | 3 => (162192, 18042992, 6404848, 2381845568)
  | 6 => (282828, 37866725, 13554802, 6009156569)
  | 13 => (232716, 28118948, 10759892, 3998035624)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_23 : checkProfileFor 0 true 23 8 2 ivs_Hi_8_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_23) (mask := mask_Hi_8_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_135.symm | inr hi => subst hi; exact hyWU_149.symm)
    (by intro i hi; unfold mask_Hi_8_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_23_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_23_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_23_6.symm | inr hi => subst hi; exact hst_Hi_8_2_23_13.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_24_1 : statsWU 176 65 31 = (161840, 16766960, 6770208, 2033767680) := by decide +kernel
private theorem hst_Hi_8_2_24_3 : statsWU 192 61 31 = (161200, 17851536, 6364672, 2344894560) := by decide +kernel
private theorem hst_Hi_8_2_24_6 : statsWU 231 74 36 = (281385, 37531949, 13483873, 5931488537) := by decide +kernel
private theorem hst_Hi_8_2_24_13 : statsWU 206 72 32 = (231363, 27838877, 10695520, 3940060927) := by decide +kernel
private def ivs_Hi_8_2_24 : List AQInterval := [⟨6,242,3,3129196,3469279,0,0,0⟩,⟨6,245,3,3469280,3562434,0,0,0⟩,⟨3,197,2,3562435,3851279,16508688230,16380546158,0⟩,⟨1,189,2,3851280,4263846,6767694272,6644528992,0⟩,⟨1,194,2,4263847,4684866,0,0,0⟩,⟨13,220,2,4684867,4770000,11002081224,10832915157,0⟩]
private def mask_Hi_8_2_24 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 6) || ((i == 13))))
private def pSt_Hi_8_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161840, 16766960, 6770208, 2033767680)
  | 3 => (161200, 17851536, 6364672, 2344894560)
  | 6 => (281385, 37531949, 13483873, 5931488537)
  | 13 => (231363, 27838877, 10695520, 3940060927)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_24 : checkProfileFor 0 true 24 8 2 ivs_Hi_8_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_24) (mask := mask_Hi_8_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_135.symm | inr hi => subst hi; exact hyWU_149.symm)
    (by intro i hi; unfold mask_Hi_8_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_24_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_24_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_24_6.symm | inr hi => subst hi; exact hst_Hi_8_2_24_13.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_25_1 : statsWU 175 65 31 = (160720, 16569840, 6721904, 1999074560) := by decide +kernel
private theorem hst_Hi_8_2_25_3 : statsWU 191 61 31 = (160208, 17661072, 6324496, 2308325472) := by decide +kernel
private theorem hst_Hi_8_2_25_6 : statsWU 230 74 36 = (279942, 37198616, 13412944, 5854488614) := by decide +kernel
private theorem hst_Hi_8_2_25_13 : statsWU 205 72 32 = (230010, 27560159, 10631148, 3882645019) := by decide +kernel
private def ivs_Hi_8_2_25 : List AQInterval := [⟨6,245,3,3260267,3546767,0,0,0⟩,⟨3,197,2,3546768,3841443,16441188230,16313064023,0⟩,⟨1,189,2,3841444,4255195,6587694272,6464576632,0⟩,⟨1,194,2,4255196,4675659,0,0,0⟩,⟨13,220,2,4675660,4770000,10948081224,10778929449,0⟩]
private def mask_Hi_8_2_25 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 6) || ((i == 13))))
private def pSt_Hi_8_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (160720, 16569840, 6721904, 1999074560)
  | 3 => (160208, 17661072, 6324496, 2308325472)
  | 6 => (279942, 37198616, 13412944, 5854488614)
  | 13 => (230010, 27560159, 10631148, 3882645019)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_25 : checkProfileFor 0 true 25 8 2 ivs_Hi_8_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_25) (mask := mask_Hi_8_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_135.symm | inr hi => subst hi; exact hyWU_149.symm)
    (by intro i hi; unfold mask_Hi_8_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_25_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_25_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_25_6.symm | inr hi => subst hi; exact hst_Hi_8_2_25_13.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_26_1 : statsWU 174 65 31 = (159600, 16373840, 6673600, 1964774560) := by decide +kernel
private theorem hst_Hi_8_2_26_3 : statsWU 190 61 31 = (159216, 17471600, 6284320, 2272136320) := by decide +kernel
private theorem hst_Hi_8_2_26_6 : statsWU 229 74 36 = (278499, 36866726, 13342015, 5778153914) := by decide +kernel
private theorem hst_Hi_8_2_26_13 : statsWU 204 72 32 = (228657, 27282794, 10566776, 3825785194) := by decide +kernel
private def ivs_Hi_8_2_26 : List AQInterval := [⟨6,248,3,3391338,3545780,0,0,0⟩,⟨3,197,2,3545781,3831722,16358688230,16230585858,0⟩,⟨1,189,2,3831723,4246398,6383694272,6260630624,0⟩,⟨1,194,2,4246399,4666158,0,0,0⟩,⟨13,219,2,4666159,4770000,9632584406,9465044054,0⟩]
private def mask_Hi_8_2_26 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 6) || ((i == 13))))
private def pSt_Hi_8_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (159600, 16373840, 6673600, 1964774560)
  | 3 => (159216, 17471600, 6284320, 2272136320)
  | 6 => (278499, 36866726, 13342015, 5778153914)
  | 13 => (228657, 27282794, 10566776, 3825785194)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_26 : checkProfileFor 0 true 26 8 2 ivs_Hi_8_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_26) (mask := mask_Hi_8_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_135.symm | inr hi => subst hi; exact hyWU_149.symm)
    (by intro i hi; unfold mask_Hi_8_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_26_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_26_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_26_6.symm | inr hi => subst hi; exact hst_Hi_8_2_26_13.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_27_0 : statsWU 203 67 31 = (201872, 23753408, 8725568, 3304026000) := by decide +kernel
private theorem hst_Hi_8_2_27_1 : statsWU 173 65 31 = (158480, 16178960, 6625296, 1930865440) := by decide +kernel
private theorem hst_Hi_8_2_27_3 : statsWU 189 61 31 = (158224, 17283120, 6244144, 2236325120) := by decide +kernel
private def ivs_Hi_8_2_27 : List AQInterval := [⟨3,197,2,3522409,3820270,16259688230,16131612060,0⟩,⟨1,189,2,3820271,4237396,6154194272,6031191365,0⟩,⟨1,194,2,4237397,4655215,0,0,0⟩,⟨0,219,2,4655216,4770000,9226117291,9071739871,0⟩]
private def mask_Hi_8_2_27 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Hi_8_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201872, 23753408, 8725568, 3304026000)
  | 1 => (158480, 16178960, 6625296, 1930865440)
  | 3 => (158224, 17283120, 6244144, 2236325120)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_27 : checkProfileFor 0 true 27 8 2 ivs_Hi_8_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_27) (mask := mask_Hi_8_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => subst hi; exact hyWU_211.symm)
    (by intro i hi; unfold mask_Hi_8_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_27_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_27_1.symm | inr hi => subst hi; exact hst_Hi_8_2_27_3.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_28_0 : statsWU 202 67 31 = (200688, 23513056, 8673008, 3255234544) := by decide +kernel
private theorem hst_Hi_8_2_28_1 : statsWU 172 65 31 = (157360, 15985200, 6576992, 1897344960) := by decide +kernel
private theorem hst_Hi_8_2_28_3 : statsWU 188 61 31 = (157232, 17095632, 6203968, 2200889888) := by decide +kernel
private def ivs_Hi_8_2_28 : List AQInterval := [⟨3,199,2,3653480,4028141,11795688230,11668793532,0⟩,⟨1,191,2,4028142,4430632,1114194272,992525285,0⟩,⟨0,217,2,4430633,4770000,14432617291,14276861884,0⟩]
private def mask_Hi_8_2_28 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Hi_8_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200688, 23513056, 8673008, 3255234544)
  | 1 => (157360, 15985200, 6576992, 1897344960)
  | 3 => (157232, 17095632, 6203968, 2200889888)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_28 : checkProfileFor 0 true 28 8 2 ivs_Hi_8_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_28) (mask := mask_Hi_8_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => subst hi; exact hyWU_211.symm)
    (by intro i hi; unfold mask_Hi_8_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_28_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_2_28_1.symm | inr hi => subst hi; exact hst_Hi_8_2_28_3.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_29_0 : statsWU 201 67 31 = (199504, 23273888, 8620448, 3206922608) := by decide +kernel
private theorem hst_Hi_8_2_29_1 : statsWU 171 65 31 = (156240, 15792560, 6528688, 1864210880) := by decide +kernel
private def ivs_Hi_8_2_29 : List AQInterval := [⟨1,190,2,3784551,4284252,6376191631,6252081491,0⟩,⟨1,194,2,4284253,4631877,0,0,0⟩,⟨0,219,2,4631878,4770000,9104617291,8950272028,0⟩]
private def mask_Hi_8_2_29 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_8_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199504, 23273888, 8620448, 3206922608)
  | 1 => (156240, 15792560, 6528688, 1864210880)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_29 : checkProfileFor 0 true 29 8 2 ivs_Hi_8_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_29) (mask := mask_Hi_8_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => subst hi; exact hyWU_185.symm)
    (by intro i hi; unfold mask_Hi_8_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_29_0.symm | inr hi => subst hi; exact hst_Hi_8_2_29_1.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_30_0 : statsWU 200 67 31 = (198320, 23035904, 8567888, 3159087824) := by decide +kernel
private theorem hst_Hi_8_2_30_1 : statsWU 170 65 31 = (155120, 15601040, 6480384, 1831460960) := by decide +kernel
private def ivs_Hi_8_2_30 : List AQInterval := [⟨1,191,2,3915622,4333957,6749689004,6624437092,0⟩,⟨1,195,2,4333958,4681141,0,0,0⟩,⟨0,220,2,4681142,4770000,2804620150,2653077310,0⟩]
private def mask_Hi_8_2_30 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_8_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198320, 23035904, 8567888, 3159087824)
  | 1 => (155120, 15601040, 6480384, 1831460960)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_30 : checkProfileFor 0 true 30 8 2 ivs_Hi_8_2_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_30) (mask := mask_Hi_8_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => subst hi; exact hyWU_185.symm)
    (by intro i hi; unfold mask_Hi_8_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_30_0.symm | inr hi => subst hi; exact hst_Hi_8_2_30_1.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_31_0 : statsWU 199 67 31 = (197136, 22799104, 8515328, 3111727824) := by decide +kernel
private theorem hst_Hi_8_2_31_1 : statsWU 169 65 31 = (154000, 15410640, 6432080, 1799092960) := by decide +kernel
private def ivs_Hi_8_2_31 : List AQInterval := [⟨1,193,2,4046693,4522599,1709689004,1585771012,0⟩,⟨0,218,2,4522600,4770000,7982620150,7829706866,0⟩]
private def mask_Hi_8_2_31 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_8_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (197136, 22799104, 8515328, 3111727824)
  | 1 => (154000, 15410640, 6432080, 1799092960)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_31 : checkProfileFor 0 true 31 8 2 ivs_Hi_8_2_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_31) (mask := mask_Hi_8_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => subst hi; exact hyWU_185.symm)
    (by intro i hi; unfold mask_Hi_8_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_31_0.symm | inr hi => subst hi; exact hst_Hi_8_2_31_1.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_32_0 : statsWU 198 67 31 = (195952, 22563488, 8462768, 3064840240) := by decide +kernel
private theorem hst_Hi_8_2_32_1 : statsWU 168 65 31 = (152880, 15221360, 6383776, 1767104640) := by decide +kernel
private def ivs_Hi_8_2_32 : List AQInterval := [⟨1,195,2,4177764,4649088,0,0,0⟩,⟨0,219,2,4649089,4770000,8806117291,8651851031,0⟩]
private def mask_Hi_8_2_32 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_8_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (195952, 22563488, 8462768, 3064840240)
  | 1 => (152880, 15221360, 6383776, 1767104640)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_32 : checkProfileFor 0 true 32 8 2 ivs_Hi_8_2_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_32) (mask := mask_Hi_8_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => subst hi; exact hyWU_185.symm)
    (by intro i hi; unfold mask_Hi_8_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_32_0.symm | inr hi => subst hi; exact hst_Hi_8_2_32_1.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_33_0 : statsWU 197 67 31 = (194768, 22329056, 8410208, 3018422704) := by decide +kernel
private theorem hst_Hi_8_2_33_1 : statsWU 167 65 31 = (151760, 15033200, 6335472, 1735493760) := by decide +kernel
private def ivs_Hi_8_2_33 : List AQInterval := [⟨1,197,2,4308835,4737943,0,0,0⟩,⟨0,220,2,4737944,4770000,2555620150,2404143212,0⟩]
private def mask_Hi_8_2_33 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_8_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (194768, 22329056, 8410208, 3018422704)
  | 1 => (151760, 15033200, 6335472, 1735493760)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_33 : checkProfileFor 0 true 33 8 2 ivs_Hi_8_2_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_33) (mask := mask_Hi_8_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => subst hi; exact hyWU_185.symm)
    (by intro i hi; unfold mask_Hi_8_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_2_33_0.symm | inr hi => subst hi; exact hst_Hi_8_2_33_1.symm)
    (by decide +kernel)

private theorem hst_Hi_8_2_34_0 : statsWU 196 67 31 = (193584, 22095808, 8357648, 2972472848) := by decide +kernel
private def ivs_Hi_8_2_34 : List AQInterval := [⟨0,217,2,4439906,4770000,13660117291,13504566339,0⟩]
private def mask_Hi_8_2_34 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_8_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (193584, 22095808, 8357648, 2972472848)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_2_34 : checkProfileFor 0 true 34 8 2 ivs_Hi_8_2_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_2) (ySt := yStLit) (pSt := pSt_Hi_8_2_34) (mask := mask_Hi_8_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Hi_8_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_8_2_34_0.symm)
    (by decide +kernel)

theorem groupHi_8_2_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 8 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_Hi_8_2_6, hpr_Hi_8_2_6⟩
  | 7 => exact ⟨ivs_Hi_8_2_7, hpr_Hi_8_2_7⟩
  | 8 => exact ⟨ivs_Hi_8_2_8, hpr_Hi_8_2_8⟩
  | 9 => exact ⟨ivs_Hi_8_2_9, hpr_Hi_8_2_9⟩
  | 10 => exact ⟨ivs_Hi_8_2_10, hpr_Hi_8_2_10⟩
  | 11 => exact ⟨ivs_Hi_8_2_11, hpr_Hi_8_2_11⟩
  | 12 => exact ⟨ivs_Hi_8_2_12, hpr_Hi_8_2_12⟩
  | 13 => exact ⟨ivs_Hi_8_2_13, hpr_Hi_8_2_13⟩
  | 14 => exact ⟨ivs_Hi_8_2_14, hpr_Hi_8_2_14⟩
  | 15 => exact ⟨ivs_Hi_8_2_15, hpr_Hi_8_2_15⟩
  | 16 => exact ⟨ivs_Hi_8_2_16, hpr_Hi_8_2_16⟩
  | 17 => exact ⟨ivs_Hi_8_2_17, hpr_Hi_8_2_17⟩
  | 18 => exact ⟨ivs_Hi_8_2_18, hpr_Hi_8_2_18⟩
  | 19 => exact ⟨ivs_Hi_8_2_19, hpr_Hi_8_2_19⟩
  | 20 => exact ⟨ivs_Hi_8_2_20, hpr_Hi_8_2_20⟩
  | 21 => exact ⟨ivs_Hi_8_2_21, hpr_Hi_8_2_21⟩
  | 22 => exact ⟨ivs_Hi_8_2_22, hpr_Hi_8_2_22⟩
  | 23 => exact ⟨ivs_Hi_8_2_23, hpr_Hi_8_2_23⟩
  | 24 => exact ⟨ivs_Hi_8_2_24, hpr_Hi_8_2_24⟩
  | 25 => exact ⟨ivs_Hi_8_2_25, hpr_Hi_8_2_25⟩
  | 26 => exact ⟨ivs_Hi_8_2_26, hpr_Hi_8_2_26⟩
  | 27 => exact ⟨ivs_Hi_8_2_27, hpr_Hi_8_2_27⟩
  | 28 => exact ⟨ivs_Hi_8_2_28, hpr_Hi_8_2_28⟩
  | 29 => exact ⟨ivs_Hi_8_2_29, hpr_Hi_8_2_29⟩
  | 30 => exact ⟨ivs_Hi_8_2_30, hpr_Hi_8_2_30⟩
  | 31 => exact ⟨ivs_Hi_8_2_31, hpr_Hi_8_2_31⟩
  | 32 => exact ⟨ivs_Hi_8_2_32, hpr_Hi_8_2_32⟩
  | 33 => exact ⟨ivs_Hi_8_2_33, hpr_Hi_8_2_33⟩
  | 34 => exact ⟨ivs_Hi_8_2_34, hpr_Hi_8_2_34⟩
  | _ + 35 => omega

private def pTbl_Up_9_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB180, yT180)
  | 3 => (yB218, yT218)
  | 4 => (yB251, yT251)
  | 8 => (yB277, yT277)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_9_3_6_0 : statsWU 224 66 30 = (220224, 28187525, 9395914, 4305671685) := by decide +kernel
private theorem hst_Up_9_3_6_3 : statsWU 210 60 30 = (173941, 20796040, 6775825, 2975073410) := by decide +kernel
private theorem hst_Up_9_3_6_4 : statsWU 204 54 26 = (139374, 16046541, 4889520, 2224554939) := by decide +kernel
private theorem hst_Up_9_3_6_8 : statsWU 189 49 22 = (106582, 11342450, 3378332, 1456140028) := by decide +kernel
private def ivs_Up_9_3_6 : List AQInterval := [⟨4,171,3,764817,1170770,0,0,0⟩,⟨3,178,3,1170771,1411710,2071030501,1884091141,0⟩,⟨3,182,3,1411711,1591071,0,0,0⟩,⟨0,195,3,1591072,1823945,13607419535,13373373346,0⟩,⟨0,199,3,1823946,2094609,0,0,0⟩,⟨0,204,3,2094610,2310383,0,0,0⟩,⟨8,168,2,2310384,2645179,5050297609,4968611683,0⟩,⟨0,198,2,2645180,3323509,51365614442,51198953048,0⟩,⟨0,171,0,3323510,4770000,0,0,0⟩]
private def mask_Up_9_3_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220224, 28187525, 9395914, 4305671685)
  | 3 => (173941, 20796040, 6775825, 2975073410)
  | 4 => (139374, 16046541, 4889520, 2224554939)
  | 8 => (106582, 11342450, 3378332, 1456140028)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_6 : checkProfileFor 3301 true 6 9 3 ivs_Up_9_3_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_6) (mask := mask_Up_9_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Up_9_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_6_4.symm | inr hi => subst hi; exact hst_Up_9_3_6_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_7_0 : statsWU 223 66 30 = (219077, 27930597, 9345818, 4248119813) := by decide +kernel
private theorem hst_Up_9_3_7_3 : statsWU 209 60 30 = (172980, 20594230, 6737540, 2932693310) := by decide +kernel
private theorem hst_Up_9_3_7_4 : statsWU 203 54 26 = (138591, 15886809, 4861476, 2191969611) := by decide +kernel
private theorem hst_Up_9_3_7_8 : statsWU 188 49 22 = (105938, 11220734, 3357494, 1433135704) := by decide +kernel
private def ivs_Up_9_3_7 : List AQInterval := [⟨4,173,3,895888,1211631,0,0,0⟩,⟨3,179,3,1211632,1447515,2270526818,2082072506,0⟩,⟨3,183,3,1447516,1617919,0,0,0⟩,⟨0,196,3,1617920,1908995,5807428082,5578839452,0⟩,⟨0,201,3,1908996,2181026,0,0,0⟩,⟨0,205,3,2181027,2336540,0,0,0⟩,⟨8,169,2,2336541,2752087,1882299361,1802147443,0⟩,⟨0,199,2,2752088,3410028,45316117291,45152188051,0⟩,⟨0,170,0,3410029,4770000,0,0,0⟩]
private def mask_Up_9_3_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (219077, 27930597, 9345818, 4248119813)
  | 3 => (172980, 20594230, 6737540, 2932693310)
  | 4 => (138591, 15886809, 4861476, 2191969611)
  | 8 => (105938, 11220734, 3357494, 1433135704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_7 : checkProfileFor 3301 true 7 9 3 ivs_Up_9_3_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_7) (mask := mask_Up_9_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Up_9_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_7_4.symm | inr hi => subst hi; exact hst_Up_9_3_7_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_8_0 : statsWU 222 66 30 = (217930, 27674816, 9295722, 4191080650) := by decide +kernel
private theorem hst_Up_9_3_8_3 : statsWU 208 60 30 = (172019, 20393381, 6699255, 2890715869) := by decide +kernel
private theorem hst_Up_9_3_8_4 : statsWU 202 54 26 = (137808, 15727860, 4833432, 2159702964) := by decide +kernel
private theorem hst_Up_9_3_8_8 : statsWU 187 49 22 = (105294, 11099662, 3336656, 1410374168) := by decide +kernel
private def ivs_Up_9_3_8 : List AQInterval := [⟨3,180,3,1026959,1413313,8774512236,8578547478,0⟩,⟨3,182,3,1413314,1573975,0,0,0⟩,⟨0,195,3,1573976,1804722,13545919535,13311889623,0⟩,⟨0,199,3,1804723,2076902,0,0,0⟩,⟨0,203,3,2076903,2255408,0,0,0⟩,⟨8,168,2,2255409,2626737,5050297609,4968611683,0⟩,⟨4,183,2,2626738,3054242,10804241766,10698863277,0⟩,⟨0,168,0,3054243,4770000,0,0,0⟩]
private def mask_Up_9_3_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217930, 27674816, 9295722, 4191080650)
  | 3 => (172019, 20393381, 6699255, 2890715869)
  | 4 => (137808, 15727860, 4833432, 2159702964)
  | 8 => (105294, 11099662, 3336656, 1410374168)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_8 : checkProfileFor 3301 true 8 9 3 ivs_Up_9_3_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_8) (mask := mask_Up_9_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Up_9_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_8_4.symm | inr hi => subst hi; exact hst_Up_9_3_8_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_9_0 : statsWU 221 66 30 = (216783, 27420182, 9245626, 4134551902) := by decide +kernel
private theorem hst_Up_9_3_9_3 : statsWU 207 60 30 = (171058, 20193493, 6660970, 2849139165) := by decide +kernel
private theorem hst_Up_9_3_9_4 : statsWU 201 54 26 = (137025, 15569694, 4805388, 2127753432) := by decide +kernel
private theorem hst_Up_9_3_9_8 : statsWU 186 49 22 = (104650, 10979234, 3315818, 1387854132) := by decide +kernel
private def ivs_Up_9_3_9 : List AQInterval := [⟨3,182,3,1158030,1542556,2795515857,2602571078,0⟩,⟨0,194,3,1542557,1745910,13062923801,12830715325,0⟩,⟨0,198,3,1745911,1986616,6663919535,6431711059,0⟩,⟨0,202,3,1986617,2207273,0,0,0⟩,⟨0,206,3,2207274,2347257,0,0,0⟩,⟨8,169,2,2347258,2733898,1882299361,1802147443,0⟩,⟨4,184,2,2733899,3171124,6875743845,6772230462,0⟩,⟨0,203,2,3171125,3745223,34993117291,34831920205,0⟩,⟨0,170,0,3745224,4770000,0,0,0⟩]
private def mask_Up_9_3_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216783, 27420182, 9245626, 4134551902)
  | 3 => (171058, 20193493, 6660970, 2849139165)
  | 4 => (137025, 15569694, 4805388, 2127753432)
  | 8 => (104650, 10979234, 3315818, 1387854132)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_9 : checkProfileFor 3301 true 9 9 3 ivs_Up_9_3_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_9) (mask := mask_Up_9_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Up_9_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_9_4.symm | inr hi => subst hi; exact hst_Up_9_3_9_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_10_0 : statsWU 220 66 30 = (215636, 27166695, 9195530, 4078531275) := by decide +kernel
private theorem hst_Up_9_3_10_3 : statsWU 206 60 30 = (170097, 19994566, 6622685, 2807961276) := by decide +kernel
private theorem hst_Up_9_3_10_4 : statsWU 200 54 26 = (136242, 15412311, 4777344, 2096119449) := by decide +kernel
private theorem hst_Up_9_3_10_8 : statsWU 185 49 22 = (104006, 10859450, 3294980, 1365574308) := by decide +kernel
private def ivs_Up_9_3_10 : List AQInterval := [⟨3,185,3,1289101,1644326,0,0,0⟩,⟨0,196,3,1644327,1880500,5756428082,5527852950,0⟩,⟨0,200,3,1880501,2108135,0,0,0⟩,⟨0,204,3,2108136,2273093,0,0,0⟩,⟨8,168,2,2273094,2608005,5050297609,4968611683,0⟩,⟨4,182,2,2608006,2971167,10399243845,10294797909,0⟩,⟨4,186,2,2971168,3342883,3352243845,3249663015,0⟩,⟨0,205,2,3342884,3914707,29831617291,29671786282,0⟩,⟨0,170,0,3914708,4770000,0,0,0⟩]
private def mask_Up_9_3_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215636, 27166695, 9195530, 4078531275)
  | 3 => (170097, 19994566, 6622685, 2807961276)
  | 4 => (136242, 15412311, 4777344, 2096119449)
  | 8 => (104006, 10859450, 3294980, 1365574308)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_10 : checkProfileFor 3301 true 10 9 3 ivs_Up_9_3_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_10) (mask := mask_Up_9_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Up_9_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_10_4.symm | inr hi => subst hi; exact hst_Up_9_3_10_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_11_0 : statsWU 219 66 30 = (214489, 26914355, 9145434, 4023016475) := by decide +kernel
private theorem hst_Up_9_3_11_3 : statsWU 205 60 30 = (169136, 19796600, 6584400, 2767180280) := by decide +kernel
private theorem hst_Up_9_3_11_4 : statsWU 199 54 26 = (135459, 15255711, 4749300, 2064799449) := by decide +kernel
private theorem hst_Up_9_3_11_8 : statsWU 184 49 22 = (103362, 10740310, 3274142, 1343533408) := by decide +kernel
private def ivs_Up_9_3_11 : List AQInterval := [⟨3,187,3,1420172,1645144,0,0,0⟩,⟨0,196,3,1645145,1870669,5720428082,5491862478,0⟩,⟨0,200,3,1870670,2098193,0,0,0⟩,⟨0,204,3,2098194,2263150,0,0,0⟩,⟨8,168,2,2263151,2598872,5050297609,4968611683,0⟩,⟨4,182,2,2598873,2961123,10399243845,10294797909,0⟩,⟨4,186,2,2961124,3333654,3352243845,3249663015,0⟩,⟨3,195,2,3333655,3798038,8039688230,7913787620,0⟩,⟨0,169,0,3798039,4770000,0,0,0⟩]
private def mask_Up_9_3_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214489, 26914355, 9145434, 4023016475)
  | 3 => (169136, 19796600, 6584400, 2767180280)
  | 4 => (135459, 15255711, 4749300, 2064799449)
  | 8 => (103362, 10740310, 3274142, 1343533408)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_11 : checkProfileFor 3301 true 11 9 3 ivs_Up_9_3_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_11) (mask := mask_Up_9_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Up_9_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_11_4.symm | inr hi => subst hi; exact hst_Up_9_3_11_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_12_0 : statsWU 218 66 30 = (213342, 26663162, 9095338, 3968005208) := by decide +kernel
private theorem hst_Up_9_3_12_3 : statsWU 204 60 30 = (168175, 19599595, 6546115, 2726794255) := by decide +kernel
private theorem hst_Up_9_3_12_4 : statsWU 198 54 26 = (134676, 15099894, 4721256, 2033791866) := by decide +kernel
private theorem hst_Up_9_3_12_8 : statsWU 183 49 22 = (102718, 10621814, 3253304, 1321730144) := by decide +kernel
private def ivs_Up_9_3_12 : List AQInterval := [⟨0,199,3,1551243,1922113,14805902641,14564832331,0⟩,⟨0,201,3,1922114,2134658,0,0,0⟩,⟨0,204,3,2134659,2253231,0,0,0⟩,⟨8,168,2,2253232,2589894,5050297609,4968611683,0⟩,⟨4,182,2,2589895,2950956,10399243845,10294797909,0⟩,⟨4,186,2,2950957,3324322,3352243845,3249663015,0⟩,⟨3,195,2,3324323,3788436,8039688230,7913787620,0⟩,⟨0,168,0,3788437,4770000,0,0,0⟩]
private def mask_Up_9_3_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213342, 26663162, 9095338, 3968005208)
  | 3 => (168175, 19599595, 6546115, 2726794255)
  | 4 => (134676, 15099894, 4721256, 2033791866)
  | 8 => (102718, 10621814, 3253304, 1321730144)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_12 : checkProfileFor 3301 true 12 9 3 ivs_Up_9_3_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_12) (mask := mask_Up_9_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Up_9_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_12_4.symm | inr hi => subst hi; exact hst_Up_9_3_12_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_13_0 : statsWU 217 66 30 = (212195, 26413116, 9045242, 3913495180) := by decide +kernel
private theorem hst_Up_9_3_13_3 : statsWU 203 60 30 = (167214, 19403551, 6507830, 2686801279) := by decide +kernel
private theorem hst_Up_9_3_13_4 : statsWU 197 54 26 = (133893, 14944860, 4693212, 2003095134) := by decide +kernel
private theorem hst_Up_9_3_13_8 : statsWU 182 49 22 = (102074, 10503962, 3232466, 1300163228) := by decide +kernel
private def ivs_Up_9_3_13 : List AQInterval := [⟨0,201,3,1682314,2064739,7532406837,7294927392,0⟩,⟨0,203,3,2064740,2207791,0,0,0⟩,⟨8,167,2,2207792,2518186,4780299361,4699380439,0⟩,⟨4,181,2,2518187,2868959,10001745929,9898232546,0⟩,⟨4,185,2,2868960,3250374,2954745929,2853097652,0⟩,⟨3,194,2,3250375,3715762,7417190698,7292434639,0⟩,⟨0,209,2,3715763,4225135,19508617291,19351518436,0⟩,⟨0,169,0,4225136,4770000,0,0,0⟩]
private def mask_Up_9_3_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212195, 26413116, 9045242, 3913495180)
  | 3 => (167214, 19403551, 6507830, 2686801279)
  | 4 => (133893, 14944860, 4693212, 2003095134)
  | 8 => (102074, 10503962, 3232466, 1300163228)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_13 : checkProfileFor 3301 true 13 9 3 ivs_Up_9_3_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_13) (mask := mask_Up_9_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Up_9_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_13_4.symm | inr hi => subst hi; exact hst_Up_9_3_13_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_14_0 : statsWU 216 66 30 = (211048, 26164217, 8995146, 3859484097) := by decide +kernel
private theorem hst_Up_9_3_14_3 : statsWU 202 60 30 = (166253, 19208468, 6469545, 2647199430) := by decide +kernel
private theorem hst_Up_9_3_14_4 : statsWU 196 54 26 = (133110, 14790609, 4665168, 1972707687) := by decide +kernel
private theorem hst_Up_9_3_14_8 : statsWU 181 49 22 = (101430, 10386754, 3211628, 1278831372) := by decide +kernel
private def ivs_Up_9_3_14 : List AQInterval := [⟨0,203,3,1813385,2196208,260411052,26529618,0⟩,⟨8,167,2,2196209,2508104,4780299361,4699380439,0⟩,⟨8,171,2,2508105,2797983,2429795862,2348109936,0⟩,⟨4,184,2,2797984,3121776,6875743845,6772230462,0⟩,⟨3,192,2,3121777,3508222,11741690698,11615790088,0⟩,⟨3,197,2,3508223,3954675,3715188230,3590432171,0⟩,⟨0,212,2,3954676,4540138,8312620150,8159619526,0⟩,⟨0,169,0,4540139,4770000,0,0,0⟩]
private def mask_Up_9_3_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211048, 26164217, 8995146, 3859484097)
  | 3 => (166253, 19208468, 6469545, 2647199430)
  | 4 => (133110, 14790609, 4665168, 1972707687)
  | 8 => (101430, 10386754, 3211628, 1278831372)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_14 : checkProfileFor 3301 true 14 9 3 ivs_Up_9_3_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_14) (mask := mask_Up_9_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Up_9_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_14_4.symm | inr hi => subst hi; exact hst_Up_9_3_14_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_15_0 : statsWU 215 66 30 = (209901, 25916465, 8945050, 3805969665) := by decide +kernel
private theorem hst_Up_9_3_15_3 : statsWU 201 60 30 = (165292, 19014346, 6431260, 2607986786) := by decide +kernel
private theorem hst_Up_9_3_15_4 : statsWU 195 54 26 = (132327, 14637141, 4637124, 1942627959) := by decide +kernel
private theorem hst_Up_9_3_15_8 : statsWU 180 49 22 = (100786, 10270190, 3190790, 1257733288) := by decide +kernel
private def ivs_Up_9_3_15 : List AQInterval := [⟨0,206,3,1944456,2252106,1178398465,939277028,0⟩,⟨8,168,2,2252107,2560584,5050297609,4968611683,0⟩,⟨4,182,2,2560585,2918189,10399243845,10294797909,0⟩,⟨4,186,2,2918190,3294689,3352243845,3249663015,0⟩,⟨3,194,2,3294690,3694774,7417190698,7292434639,0⟩,⟨0,209,2,3694775,4194486,19508617291,19351518436,0⟩,⟨0,214,2,4194487,4717348,3151120150,2999485603,0⟩,⟨0,169,0,4717349,4770000,0,0,0⟩]
private def mask_Up_9_3_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209901, 25916465, 8945050, 3805969665)
  | 3 => (165292, 19014346, 6431260, 2607986786)
  | 4 => (132327, 14637141, 4637124, 1942627959)
  | 8 => (100786, 10270190, 3190790, 1257733288)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_15 : checkProfileFor 3301 true 15 9 3 ivs_Up_9_3_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_15) (mask := mask_Up_9_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Up_9_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_15_4.symm | inr hi => subst hi; exact hst_Up_9_3_15_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_16_0 : statsWU 214 66 30 = (208754, 25669860, 8894954, 3752949590) := by decide +kernel
private theorem hst_Up_9_3_16_3 : statsWU 200 60 30 = (164331, 18821185, 6392975, 2569161425) := by decide +kernel
private theorem hst_Up_9_3_16_4 : statsWU 194 54 26 = (131544, 14484456, 4609080, 1912854384) := by decide +kernel
private theorem hst_Up_9_3_16_8 : statsWU 179 49 22 = (100142, 10154270, 3169952, 1236867688) := by decide +kernel
private def ivs_Up_9_3_16 : List AQInterval := [⟨0,208,3,2075527,2255643,0,0,0⟩,⟨8,168,2,2255644,2551054,5048797609,4967112080,0⟩,⟨4,182,2,2551055,2907610,10399243845,10294797909,0⟩,⟨4,186,2,2907611,3285108,3352243845,3249663015,0⟩,⟨3,194,2,3285109,3684487,7417190698,7292434639,0⟩,⟨0,209,2,3684488,4183140,19508617291,19351518436,0⟩,⟨0,214,2,4183141,4707521,3151120150,2999485603,0⟩,⟨0,168,0,4707522,4770000,0,0,0⟩]
private def mask_Up_9_3_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208754, 25669860, 8894954, 3752949590)
  | 3 => (164331, 18821185, 6392975, 2569161425)
  | 4 => (131544, 14484456, 4609080, 1912854384)
  | 8 => (100142, 10154270, 3169952, 1236867688)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_16 : checkProfileFor 3301 true 16 9 3 ivs_Up_9_3_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_16) (mask := mask_Up_9_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Up_9_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_16_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_16_4.symm | inr hi => subst hi; exact hst_Up_9_3_16_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_17_0 : statsWU 213 66 30 = (207607, 25424402, 8844858, 3700421578) := by decide +kernel
private theorem hst_Up_9_3_17_3 : statsWU 199 60 30 = (163370, 18628985, 6354690, 2530721425) := by decide +kernel
private theorem hst_Up_9_3_17_4 : statsWU 193 54 26 = (130761, 14332554, 4581036, 1883385396) := by decide +kernel
private theorem hst_Up_9_3_17_8 : statsWU 178 49 22 = (99498, 10038994, 3149114, 1216233284) := by decide +kernel
private def ivs_Up_9_3_17 : List AQInterval := [⟨8,169,2,2206598,2597376,5312795862,5230346902,0⟩,⟨4,182,2,2597377,2896192,10399243845,10294797909,0⟩,⟨4,186,2,2896193,3275624,3352243845,3249663015,0⟩,⟨3,194,2,3275625,3673881,7417190698,7292434639,0⟩,⟨0,209,2,3673882,4171942,19507117291,19350018833,0⟩,⟨0,214,2,4171943,4697804,3151120150,2999485603,0⟩,⟨0,168,0,4697805,4770000,0,0,0⟩]
private def mask_Up_9_3_17 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207607, 25424402, 8844858, 3700421578)
  | 3 => (163370, 18628985, 6354690, 2530721425)
  | 4 => (130761, 14332554, 4581036, 1883385396)
  | 8 => (99498, 10038994, 3149114, 1216233284)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_17 : checkProfileFor 3301 true 17 9 3 ivs_Up_9_3_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_17) (mask := mask_Up_9_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Up_9_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_17_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_17_4.symm | inr hi => subst hi; exact hst_Up_9_3_17_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_18_0 : statsWU 212 66 30 = (206460, 25180091, 8794762, 3648383335) := by decide +kernel
private theorem hst_Up_9_3_18_3 : statsWU 198 60 30 = (162409, 18437746, 6316405, 2492664864) := by decide +kernel
private theorem hst_Up_9_3_18_4 : statsWU 192 54 26 = (129978, 14181435, 4552992, 1854219429) := by decide +kernel
private theorem hst_Up_9_3_18_8 : statsWU 177 49 22 = (98854, 9924362, 3128276, 1195828788) := by decide +kernel
private def ivs_Up_9_3_18 : List AQInterval := [⟨8,171,2,2337669,2760233,2414795862,2333113906,0⟩,⟨4,184,2,2760234,3080253,6875743845,6772230462,0⟩,⟨4,188,2,3080254,3437150,0,0,0⟩,⟨3,196,2,3437151,3853586,3092690698,2969079190,0⟩,⟨0,210,2,3853587,4301856,13474120150,13319753449,0⟩,⟨0,216,2,4301857,4770000,0,0,0⟩]
private def mask_Up_9_3_18 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (206460, 25180091, 8794762, 3648383335)
  | 3 => (162409, 18437746, 6316405, 2492664864)
  | 4 => (129978, 14181435, 4552992, 1854219429)
  | 8 => (98854, 9924362, 3128276, 1195828788)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_18 : checkProfileFor 3301 true 18 9 3 ivs_Up_9_3_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_18) (mask := mask_Up_9_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Up_9_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_18_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_18_4.symm | inr hi => subst hi; exact hst_Up_9_3_18_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_19_0 : statsWU 211 66 30 = (205313, 24936927, 8744666, 3596832567) := by decide +kernel
private theorem hst_Up_9_3_19_3 : statsWU 197 60 30 = (161448, 18247468, 6278120, 2454989820) := by decide +kernel
private theorem hst_Up_9_3_19_4 : statsWU 191 54 26 = (129195, 14031099, 4524948, 1825354917) := by decide +kernel
private theorem hst_Up_9_3_19_8 : statsWU 176 49 22 = (98210, 9810374, 3107438, 1175652912) := by decide +kernel
private def ivs_Up_9_3_19 : List AQInterval := [⟨8,172,2,2468740,2793553,2663794121,2581355086,0⟩,⟨4,185,2,2793554,3131885,7274741766,7170297418,0⟩,⟨4,188,2,3131886,3426719,0,0,0⟩,⟨3,196,2,3426720,3843585,3091190698,2967579587,0⟩,⟨0,210,2,3843586,4291294,13472620150,13318253846,0⟩,⟨0,216,2,4291295,4770000,4910614442,4756248138,0⟩]
private def mask_Up_9_3_19 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205313, 24936927, 8744666, 3596832567)
  | 3 => (161448, 18247468, 6278120, 2454989820)
  | 4 => (129195, 14031099, 4524948, 1825354917)
  | 8 => (98210, 9810374, 3107438, 1175652912)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_19 : checkProfileFor 3301 true 19 9 3 ivs_Up_9_3_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_19) (mask := mask_Up_9_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Up_9_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_19_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_19_4.symm | inr hi => subst hi; exact hst_Up_9_3_19_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_20_0 : statsWU 210 66 30 = (204166, 24694910, 8694570, 3545766980) := by decide +kernel
private theorem hst_Up_9_3_20_3 : statsWU 196 60 30 = (160487, 18058151, 6239835, 2417694371) := by decide +kernel
private theorem hst_Up_9_3_20_4 : statsWU 190 54 26 = (128412, 13881546, 4496904, 1796790294) := by decide +kernel
private def ivs_Up_9_3_20 : List AQInterval := [⟨4,184,2,2599811,2986337,11165739693,11059442546,0⟩,⟨4,187,2,2986338,3303579,3751241766,3647729971,0⟩,⟨3,195,2,3303580,3704918,8009688230,7883795560,0⟩,⟨0,209,2,3704919,4138630,19478617291,19321526376,0⟩,⟨0,214,2,4138631,4669308,3151120150,2999485603,0⟩,⟨0,220,2,4669309,4770000,0,0,0⟩]
private def mask_Up_9_3_20 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204166, 24694910, 8694570, 3545766980)
  | 3 => (160487, 18058151, 6239835, 2417694371)
  | 4 => (128412, 13881546, 4496904, 1796790294)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_20 : checkProfileFor 3301 true 20 9 3 ivs_Up_9_3_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_20) (mask := mask_Up_9_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => subst hi; exact hyWU_251.symm)
    (by intro i hi; unfold mask_Up_9_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_20_3.symm | inr hi => subst hi; exact hst_Up_9_3_20_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_21_0 : statsWU 209 66 30 = (203019, 24454040, 8644474, 3495184280) := by decide +kernel
private theorem hst_Up_9_3_21_3 : statsWU 195 60 30 = (159526, 17869795, 6201550, 2380776595) := by decide +kernel
private theorem hst_Up_9_3_21_4 : statsWU 189 54 26 = (127629, 13732776, 4468860, 1768523994) := by decide +kernel
private def ivs_Up_9_3_21 : List AQInterval := [⟨4,185,2,2730882,3110800,7250741766,7146303770,0⟩,⟨4,188,2,3110801,3406346,0,0,0⟩,⟨3,196,2,3406347,3822160,3077690698,2954083160,0⟩,⟨0,210,2,3822161,4269187,13459120150,13304757419,0⟩,⟨0,215,2,4269188,4719273,4018117291,3865118255,0⟩,⟨0,221,2,4719274,4770000,0,0,0⟩]
private def mask_Up_9_3_21 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203019, 24454040, 8644474, 3495184280)
  | 3 => (159526, 17869795, 6201550, 2380776595)
  | 4 => (127629, 13732776, 4468860, 1768523994)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_21 : checkProfileFor 3301 true 21 9 3 ivs_Up_9_3_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_21) (mask := mask_Up_9_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => subst hi; exact hyWU_251.symm)
    (by intro i hi; unfold mask_Up_9_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_21_3.symm | inr hi => subst hi; exact hst_Up_9_3_21_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_22_0 : statsWU 208 66 30 = (201872, 24214317, 8594378, 3445082173) := by decide +kernel
private theorem hst_Up_9_3_22_3 : statsWU 194 60 30 = (158565, 17682400, 6163265, 2344234570) := by decide +kernel
private theorem hst_Up_9_3_22_4 : statsWU 188 54 26 = (126846, 13584789, 4440816, 1740554451) := by decide +kernel
private def ivs_Up_9_3_22 : List AQInterval := [⟨4,187,2,2861953,3203959,7991737626,7885459932,0⟩,⟨3,193,2,3203960,3482230,12238188230,12111176417,0⟩,⟨3,197,2,3482231,3873718,3662688230,3537946066,0⟩,⟨0,211,2,3873719,4323512,14294617291,14138898408,0⟩,⟨0,216,2,4323513,4770000,0,0,0⟩]
private def mask_Up_9_3_22 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201872, 24214317, 8594378, 3445082173)
  | 3 => (158565, 17682400, 6163265, 2344234570)
  | 4 => (126846, 13584789, 4440816, 1740554451)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_22 : checkProfileFor 3301 true 22 9 3 ivs_Up_9_3_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_22) (mask := mask_Up_9_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => subst hi; exact hyWU_251.symm)
    (by intro i hi; unfold mask_Up_9_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_22_3.symm | inr hi => subst hi; exact hst_Up_9_3_22_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_23_0 : statsWU 207 66 30 = (200725, 23975741, 8544282, 3395458365) := by decide +kernel
private theorem hst_Up_9_3_23_3 : statsWU 193 60 30 = (157604, 17495966, 6124980, 2308066374) := by decide +kernel
private theorem hst_Up_9_3_23_4 : statsWU 187 54 26 = (126063, 13437585, 4412772, 1712880099) := by decide +kernel
private def ivs_Up_9_3_23 : List AQInterval := [⟨4,188,2,2993024,3325546,4087239693,3982815989,0⟩,⟨3,195,2,3325547,3672314,7913688230,7787820968,0⟩,⟨3,199,2,3672315,4034643,0,0,0⟩,⟨0,213,2,4034644,4510414,9133117291,8978764485,0⟩,⟨0,218,2,4510415,4770000,0,0,0⟩]
private def mask_Up_9_3_23 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200725, 23975741, 8544282, 3395458365)
  | 3 => (157604, 17495966, 6124980, 2308066374)
  | 4 => (126063, 13437585, 4412772, 1712880099)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_23 : checkProfileFor 3301 true 23 9 3 ivs_Up_9_3_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_23) (mask := mask_Up_9_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => subst hi; exact hyWU_251.symm)
    (by intro i hi; unfold mask_Up_9_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_23_3.symm | inr hi => subst hi; exact hst_Up_9_3_23_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_24_0 : statsWU 206 66 30 = (199578, 23738312, 8494186, 3346310562) := by decide +kernel
private theorem hst_Up_9_3_24_3 : statsWU 192 60 30 = (156643, 17310493, 6086695, 2272270085) := by decide +kernel
private theorem hst_Up_9_3_24_4 : statsWU 186 54 26 = (125280, 13291164, 4384728, 1685499372) := by decide +kernel
private def ivs_Up_9_3_24 : List AQInterval := [⟨4,190,2,3124095,3484138,563739693,460248542,0⟩,⟨3,197,2,3484139,3853378,3589188230,3464465519,0⟩,⟨0,211,2,3853379,4302841,14221117291,14065417861,0⟩,⟨0,216,2,4302842,4770000,0,0,0⟩]
private def mask_Up_9_3_24 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199578, 23738312, 8494186, 3346310562)
  | 3 => (156643, 17310493, 6086695, 2272270085)
  | 4 => (125280, 13291164, 4384728, 1685499372)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_24 : checkProfileFor 3301 true 24 9 3 ivs_Up_9_3_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_24) (mask := mask_Up_9_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_218.symm | inr hi => subst hi; exact hyWU_251.symm)
    (by intro i hi; unfold mask_Up_9_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_3_24_3.symm | inr hi => subst hi; exact hst_Up_9_3_24_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_25_0 : statsWU 205 66 30 = (198431, 23502030, 8444090, 3297636470) := by decide +kernel
private theorem hst_Up_9_3_25_3 : statsWU 191 60 30 = (155682, 17125981, 6048410, 2236843781) := by decide +kernel
private def ivs_Up_9_3_25 : List AQInterval := [⟨3,196,2,3255166,3709845,8344185770,8217227949,0⟩,⟨3,199,2,3709846,4013574,0,0,0⟩,⟨0,212,2,4013575,4426886,8228620150,8075641758,0⟩,⟨0,217,2,4426887,4770000,0,0,0⟩]
private def mask_Up_9_3_25 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_9_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198431, 23502030, 8444090, 3297636470)
  | 3 => (155682, 17125981, 6048410, 2236843781)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_25 : checkProfileFor 3301 true 25 9 3 ivs_Up_9_3_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_25) (mask := mask_Up_9_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_218.symm)
    (by intro i hi; unfold mask_Up_9_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_25_0.symm | inr hi => subst hi; exact hst_Up_9_3_25_3.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_26_0 : statsWU 204 66 30 = (197284, 23266895, 8393994, 3249433795) := by decide +kernel
private theorem hst_Up_9_3_26_3 : statsWU 190 60 30 = (154721, 16942430, 6010125, 2201785540) := by decide +kernel
private def ivs_Up_9_3_26 : List AQInterval := [⟨3,197,2,3386237,3752399,8776183319,8648138115,0⟩,⟨3,200,2,3752400,4064335,0,0,0⟩,⟨0,213,2,4064336,4479992,9005617291,8851298230,0⟩,⟨0,218,2,4479993,4770000,0,0,0⟩]
private def mask_Up_9_3_26 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_9_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (197284, 23266895, 8393994, 3249433795)
  | 3 => (154721, 16942430, 6010125, 2201785540)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_26 : checkProfileFor 3301 true 26 9 3 ivs_Up_9_3_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_26) (mask := mask_Up_9_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_218.symm)
    (by intro i hi; unfold mask_Up_9_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_26_0.symm | inr hi => subst hi; exact hst_Up_9_3_26_3.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_27_0 : statsWU 203 66 30 = (196137, 23032907, 8343898, 3201700243) := by decide +kernel
private theorem hst_Up_9_3_27_3 : statsWU 189 60 30 = (153760, 16759840, 5971840, 2167093440) := by decide +kernel
private def ivs_Up_9_3_27 : List AQInterval := [⟨3,199,2,3517308,3929181,4451683319,4324782666,0⟩,⟨0,211,2,3929182,4269664,14017117291,13861471853,0⟩,⟨0,215,2,4269665,4661390,3844117291,3691164307,0⟩,⟨0,220,2,4661391,4770000,0,0,0⟩]
private def mask_Up_9_3_27 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_9_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (196137, 23032907, 8343898, 3201700243)
  | 3 => (153760, 16759840, 5971840, 2167093440)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_27 : checkProfileFor 3301 true 27 9 3 ivs_Up_9_3_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_27) (mask := mask_Up_9_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_218.symm)
    (by intro i hi; unfold mask_Up_9_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_27_0.symm | inr hi => subst hi; exact hst_Up_9_3_27_3.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_28_0 : statsWU 202 66 30 = (194990, 22800066, 8293802, 3154433520) := by decide +kernel
private theorem hst_Up_9_3_28_3 : statsWU 188 60 30 = (152799, 16578211, 5933555, 2132765559) := by decide +kernel
private def ivs_Up_9_3_28 : List AQInterval := [⟨3,201,2,3648379,4096870,127183319,1427217,0⟩,⟨0,213,2,4096871,4459980,8855617291,8701337930,0⟩,⟨0,218,2,4459981,4770000,0,0,0⟩]
private def mask_Up_9_3_28 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_9_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (194990, 22800066, 8293802, 3154433520)
  | 3 => (152799, 16578211, 5933555, 2132765559)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_28 : checkProfileFor 3301 true 28 9 3 ivs_Up_9_3_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_28) (mask := mask_Up_9_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_218.symm)
    (by intro i hi; unfold mask_Up_9_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_28_0.symm | inr hi => subst hi; exact hst_Up_9_3_28_3.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_29_0 : statsWU 201 66 30 = (193843, 22568372, 8243706, 3107631332) := by decide +kernel
private theorem hst_Up_9_3_29_3 : statsWU 187 60 30 = (151838, 16397543, 5895270, 2098799975) := by decide +kernel
private def ivs_Up_9_3_29 : List AQInterval := [⟨3,202,2,3779450,4131072,0,0,0⟩,⟨0,214,2,4131073,4579589,2903620150,2752051108,0⟩,⟨0,219,2,4579590,4770000,0,0,0⟩]
private def mask_Up_9_3_29 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_9_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (193843, 22568372, 8243706, 3107631332)
  | 3 => (151838, 16397543, 5895270, 2098799975)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_29 : checkProfileFor 3301 true 29 9 3 ivs_Up_9_3_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_29) (mask := mask_Up_9_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_218.symm)
    (by intro i hi; unfold mask_Up_9_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_3_29_0.symm | inr hi => subst hi; exact hst_Up_9_3_29_3.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_30_0 : statsWU 200 66 30 = (192696, 22337825, 8193610, 3061291385) := by decide +kernel
private def ivs_Up_9_3_30 : List AQInterval := [⟨0,212,2,3910521,4298090,14395114442,14238237907,0⟩,⟨0,216,2,4298091,4689516,4366114442,4211892249,0⟩,⟨0,220,2,4689517,4770000,0,0,0⟩]
private def mask_Up_9_3_30 (i : Nat) : Bool := (i == 0)
private def pSt_Up_9_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (192696, 22337825, 8193610, 3061291385)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_30 : checkProfileFor 3301 true 30 9 3 ivs_Up_9_3_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_30) (mask := mask_Up_9_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_9_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_9_3_30_0.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_31_0 : statsWU 199 66 30 = (191549, 22108425, 8143514, 3015411385) := by decide +kernel
private def ivs_Up_9_3_31 : List AQInterval := [⟨0,214,2,4041592,4487968,9233614442,9078103984,0⟩,⟨0,218,2,4487969,4770000,0,0,0⟩]
private def mask_Up_9_3_31 (i : Nat) : Bool := (i == 0)
private def pSt_Up_9_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (191549, 22108425, 8143514, 3015411385)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_31 : checkProfileFor 3301 true 31 9 3 ivs_Up_9_3_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_31) (mask := mask_Up_9_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_9_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_9_3_31_0.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_32_0 : statsWU 198 66 30 = (190402, 21880172, 8093418, 2969989038) := by decide +kernel
private def ivs_Up_9_3_32 : List AQInterval := [⟨0,216,2,4172663,4669123,4072114442,3917970061,0⟩,⟨0,220,2,4669124,4770000,0,0,0⟩]
private def mask_Up_9_3_32 (i : Nat) : Bool := (i == 0)
private def pSt_Up_9_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (190402, 21880172, 8093418, 2969989038)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_32 : checkProfileFor 3301 true 32 9 3 ivs_Up_9_3_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_32) (mask := mask_Up_9_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_9_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_9_3_32_0.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_33_0 : statsWU 197 66 30 = (189255, 21653066, 8043322, 2925022050) := by decide +kernel
private def ivs_Up_9_3_33 : List AQInterval := [⟨0,217,2,4303734,4762837,0,0,0⟩,⟨0,221,2,4762838,4770000,0,0,0⟩]
private def mask_Up_9_3_33 (i : Nat) : Bool := (i == 0)
private def pSt_Up_9_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (189255, 21653066, 8043322, 2925022050)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_33 : checkProfileFor 3301 true 33 9 3 ivs_Up_9_3_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_33) (mask := mask_Up_9_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_9_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_9_3_33_0.symm)
    (by decide +kernel)

private theorem hst_Up_9_3_34_0 : statsWU 196 66 30 = (188108, 21427107, 7993226, 2880508127) := by decide +kernel
private def ivs_Up_9_3_34 : List AQInterval := [⟨0,220,2,4434805,4770000,119608775,0,0⟩]
private def mask_Up_9_3_34 (i : Nat) : Bool := (i == 0)
private def pSt_Up_9_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (188108, 21427107, 7993226, 2880508127)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_3_34 : checkProfileFor 3301 true 34 9 3 ivs_Up_9_3_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_3) (ySt := yStLit) (pSt := pSt_Up_9_3_34) (mask := mask_Up_9_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_9_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_9_3_34_0.symm)
    (by decide +kernel)

theorem groupUp_9_3_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 9 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_Up_9_3_6, hpr_Up_9_3_6⟩
  | 7 => exact ⟨ivs_Up_9_3_7, hpr_Up_9_3_7⟩
  | 8 => exact ⟨ivs_Up_9_3_8, hpr_Up_9_3_8⟩
  | 9 => exact ⟨ivs_Up_9_3_9, hpr_Up_9_3_9⟩
  | 10 => exact ⟨ivs_Up_9_3_10, hpr_Up_9_3_10⟩
  | 11 => exact ⟨ivs_Up_9_3_11, hpr_Up_9_3_11⟩
  | 12 => exact ⟨ivs_Up_9_3_12, hpr_Up_9_3_12⟩
  | 13 => exact ⟨ivs_Up_9_3_13, hpr_Up_9_3_13⟩
  | 14 => exact ⟨ivs_Up_9_3_14, hpr_Up_9_3_14⟩
  | 15 => exact ⟨ivs_Up_9_3_15, hpr_Up_9_3_15⟩
  | 16 => exact ⟨ivs_Up_9_3_16, hpr_Up_9_3_16⟩
  | 17 => exact ⟨ivs_Up_9_3_17, hpr_Up_9_3_17⟩
  | 18 => exact ⟨ivs_Up_9_3_18, hpr_Up_9_3_18⟩
  | 19 => exact ⟨ivs_Up_9_3_19, hpr_Up_9_3_19⟩
  | 20 => exact ⟨ivs_Up_9_3_20, hpr_Up_9_3_20⟩
  | 21 => exact ⟨ivs_Up_9_3_21, hpr_Up_9_3_21⟩
  | 22 => exact ⟨ivs_Up_9_3_22, hpr_Up_9_3_22⟩
  | 23 => exact ⟨ivs_Up_9_3_23, hpr_Up_9_3_23⟩
  | 24 => exact ⟨ivs_Up_9_3_24, hpr_Up_9_3_24⟩
  | 25 => exact ⟨ivs_Up_9_3_25, hpr_Up_9_3_25⟩
  | 26 => exact ⟨ivs_Up_9_3_26, hpr_Up_9_3_26⟩
  | 27 => exact ⟨ivs_Up_9_3_27, hpr_Up_9_3_27⟩
  | 28 => exact ⟨ivs_Up_9_3_28, hpr_Up_9_3_28⟩
  | 29 => exact ⟨ivs_Up_9_3_29, hpr_Up_9_3_29⟩
  | 30 => exact ⟨ivs_Up_9_3_30, hpr_Up_9_3_30⟩
  | 31 => exact ⟨ivs_Up_9_3_31, hpr_Up_9_3_31⟩
  | 32 => exact ⟨ivs_Up_9_3_32, hpr_Up_9_3_32⟩
  | 33 => exact ⟨ivs_Up_9_3_33, hpr_Up_9_3_33⟩
  | 34 => exact ⟨ivs_Up_9_3_34, hpr_Up_9_3_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
