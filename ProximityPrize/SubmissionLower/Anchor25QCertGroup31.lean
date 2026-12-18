import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Hi_7_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB170, yT170)
  | 1 => (yB179, yT179)
  | 3 => (yB204, yT204)
  | 4 => (yB240, yT240)
  | 6 => (yB130, yT130)
  | 8 => (yB269, yT269)
  | 14 => (yB269, yT269)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_7_2_5_0 : statsWU 225 68 31 = (233472, 30109680, 10259424, 4624219088) := by decide +kernel
private theorem hst_Hi_7_2_5_3 : statsWU 211 62 31 = (185344, 22339328, 7456368, 3214285568) := by decide +kernel
private theorem hst_Hi_7_2_5_4 : statsWU 205 56 27 = (149520, 17360210, 5436928, 2420855150) := by decide +kernel
private def ivs_Hi_7_2_5 : List AQInterval := [⟨4,172,4,642148,937753,501967036,290247333,0⟩,⟨3,179,4,937754,1082611,1353881404,1107940301,0⟩,⟨3,183,4,1082612,1229943,0,0,0⟩,⟨0,196,4,1229944,1359698,20201223217,19887493570,0⟩,⟨0,199,4,1359699,1522629,10602728894,10293793419,0⟩,⟨0,202,4,1522630,1672383,975734592,671609169,0⟩,⟨0,206,4,1672384,1813365,0,0,0⟩,⟨4,184,3,1813366,2074961,3076117331,2923383491,0⟩,⟨0,203,3,2074962,2391794,36755423801,36516944710,0⟩,⟨0,169,0,2391795,4770000,0,0,0⟩]
private def mask_Hi_7_2_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_7_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (233472, 30109680, 10259424, 4624219088)
  | 3 => (185344, 22339328, 7456368, 3214285568)
  | 4 => (149520, 17360210, 5436928, 2420855150)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_5 : checkProfileFor 0 true 5 7 2 ivs_Hi_7_2_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_5) (mask := mask_Hi_7_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_240.symm)
    (by intro i hi; unfold mask_Hi_7_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_5_3.symm | inr hi => subst hi; exact hst_Hi_7_2_5_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_6_0 : statsWU 224 68 31 = (232256, 29836080, 10204688, 4562659088) := by decide +kernel
private theorem hst_Hi_7_2_6_3 : statsWU 210 62 31 = (184320, 22123264, 7414208, 3168696064) := by decide +kernel
private theorem hst_Hi_7_2_6_4 : statsWU 204 56 27 = (148680, 17188010, 5405722, 2385554150) := by decide +kernel
private theorem hst_Hi_7_2_6_8 : statsWU 189 51 23 = (114492, 12238232, 3775784, 1573071940) := by decide +kernel
private def ivs_Hi_7_2_6 : List AQInterval := [⟨4,175,4,773219,1004134,0,0,0⟩,⟨3,181,4,1004135,1151497,1811371549,1561396926,0⟩,⟨3,184,4,1151498,1255493,0,0,0⟩,⟨8,164,3,1255494,1491473,5722200359,5601728327,0⟩,⟨0,202,4,1491474,1665501,948734592,644616315,0⟩,⟨0,206,4,1665502,1805947,0,0,0⟩,⟨4,184,3,1805948,2068758,3076117331,2923383491,0⟩,⟨3,193,3,2068759,2335341,11527030501,11337588453,0⟩,⟨0,168,0,2335342,4770000,0,0,0⟩]
private def mask_Hi_7_2_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_7_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (232256, 29836080, 10204688, 4562659088)
  | 3 => (184320, 22123264, 7414208, 3168696064)
  | 4 => (148680, 17188010, 5405722, 2385554150)
  | 8 => (114492, 12238232, 3775784, 1573071940)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_6 : checkProfileFor 0 true 6 7 2 ivs_Hi_7_2_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_6) (mask := mask_Hi_7_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_240.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Hi_7_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_6_4.symm | inr hi => subst hi; exact hst_Hi_7_2_6_8.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_7_0 : statsWU 223 68 31 = (231040, 29563696, 10149952, 4501645072) := by decide +kernel
private theorem hst_Hi_7_2_7_3 : statsWU 209 62 31 = (183296, 21908224, 7372048, 3123537664) := by decide +kernel
private theorem hst_Hi_7_2_7_4 : statsWU 203 56 27 = (147840, 17016650, 5374516, 2350596710) := by decide +kernel
private theorem hst_Hi_7_2_7_8 : statsWU 188 51 23 = (113796, 12106688, 3752332, 1548210124) := by decide +kernel
private def ivs_Hi_7_2_7 : List AQInterval := [⟨3,183,4,904290,1209559,2219361766,1965395308,0⟩,⟨8,163,3,1209560,1393761,10366195104,10242407725,0⟩,⟨0,200,4,1393762,1545664,10989723217,10678431547,0⟩,⟨0,203,4,1545665,1694655,1428728894,1122221471,0⟩,⟨4,182,3,1694656,1927381,8473114209,8317712529,0⟩,⟨4,186,3,1927382,2152089,3802111095,3646709415,0⟩,⟨3,194,3,2152090,2422020,4201037905,4016474193,0⟩,⟨0,209,3,2422021,2742239,22163423801,21928806726,0⟩,⟨0,169,0,2742240,4770000,0,0,0⟩]
private def mask_Hi_7_2_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_7_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (231040, 29563696, 10149952, 4501645072)
  | 3 => (183296, 21908224, 7372048, 3123537664)
  | 4 => (147840, 17016650, 5374516, 2350596710)
  | 8 => (113796, 12106688, 3752332, 1548210124)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_7 : checkProfileFor 0 true 7 7 2 ivs_Hi_7_2_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_7) (mask := mask_Hi_7_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_240.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Hi_7_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_7_4.symm | inr hi => subst hi; exact hst_Hi_7_2_7_8.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_8_0 : statsWU 222 68 31 = (229824, 29292528, 10095216, 4441174608) := by decide +kernel
private theorem hst_Hi_7_2_8_3 : statsWU 208 62 31 = (182272, 21694208, 7329888, 3078808320) := by decide +kernel
private theorem hst_Hi_7_2_8_4 : statsWU 202 56 27 = (147000, 16846130, 5343310, 2315981150) := by decide +kernel
private theorem hst_Hi_7_2_8_8 : statsWU 187 51 23 = (113100, 11975840, 3728880, 1523610700) := by decide +kernel
private def ivs_Hi_7_2_8 : List AQInterval := [⟨3,186,4,1035361,1273668,2753347250,2493476608,0⟩,⟨8,164,3,1273669,1478120,5722200359,5601728327,0⟩,⟨0,201,4,1478121,1612322,365240309,63546114,0⟩,⟨0,204,4,1612323,1721569,1869723217,1560845307,0⟩,⟨4,182,3,1721570,1920625,8473114209,8317712529,0⟩,⟨4,186,3,1920626,2145401,3802111095,3646709415,0⟩,⟨3,194,3,2145402,2364422,12131526818,11940462628,0⟩,⟨3,198,3,2364423,2634828,0,0,0⟩,⟨0,212,3,2634829,2918616,14867423801,14634737734,0⟩,⟨0,169,0,2918617,4770000,0,0,0⟩]
private def mask_Hi_7_2_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_7_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (229824, 29292528, 10095216, 4441174608)
  | 3 => (182272, 21694208, 7329888, 3078808320)
  | 4 => (147000, 16846130, 5343310, 2315981150)
  | 8 => (113100, 11975840, 3728880, 1523610700)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_8 : checkProfileFor 0 true 8 7 2 ivs_Hi_7_2_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_8) (mask := mask_Hi_7_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_240.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Hi_7_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_8_4.symm | inr hi => subst hi; exact hst_Hi_7_2_8_8.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_9_0 : statsWU 221 68 31 = (228608, 29022576, 10040480, 4381245264) := by decide +kernel
private theorem hst_Hi_7_2_9_3 : statsWU 207 62 31 = (181248, 21481216, 7287728, 3034505984) := by decide +kernel
private theorem hst_Hi_7_2_9_4 : statsWU 201 56 27 = (146160, 16676450, 5312104, 2281705790) := by decide +kernel
private theorem hst_Hi_7_2_9_8 : statsWU 186 51 23 = (112404, 11845688, 3705428, 1499272276) := by decide +kernel
private def ivs_Hi_7_2_9 : List AQInterval := [⟨3,189,4,1166432,1308984,0,0,0⟩,⟨8,165,3,1308985,1521833,5950197728,5828620845,0⟩,⟨0,202,4,1521834,1644431,783734592,479659985,0⟩,⟨0,205,4,1644432,1751836,0,0,0⟩,⟨4,183,3,1751837,1959598,8840611095,8683875892,0⟩,⟨4,186,3,1959599,2138742,3802111095,3646709415,0⟩,⟨3,194,3,2138743,2357121,12115026818,11923966995,0⟩,⟨3,197,3,2357122,2578537,0,0,0⟩,⟨0,211,3,2578538,2856796,13992928082,13762173023,0⟩,⟨0,216,3,2856797,3138865,8463919535,8231234659,0⟩,⟨0,169,0,3138866,4770000,0,0,0⟩]
private def mask_Hi_7_2_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_7_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (228608, 29022576, 10040480, 4381245264)
  | 3 => (181248, 21481216, 7287728, 3034505984)
  | 4 => (146160, 16676450, 5312104, 2281705790)
  | 8 => (112404, 11845688, 3705428, 1499272276)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_9 : checkProfileFor 0 true 9 7 2 ivs_Hi_7_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_9) (mask := mask_Hi_7_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_240.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Hi_7_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_9_4.symm | inr hi => subst hi; exact hst_Hi_7_2_9_8.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_10_0 : statsWU 220 68 31 = (227392, 28753840, 9985744, 4321854608) := by decide +kernel
private theorem hst_Hi_7_2_10_3 : statsWU 206 62 31 = (180224, 21269248, 7245568, 2990628608) := by decide +kernel
private theorem hst_Hi_7_2_10_4 : statsWU 200 56 27 = (145320, 16507610, 5280898, 2247768950) := by decide +kernel
private def ivs_Hi_7_2_10 : List AQInterval := [⟨0,202,4,1297503,1586496,11453211930,11137316648,0⟩,⟨0,204,4,1586497,1707034,1616223217,1307412400,0⟩,⟨4,182,3,1707035,1907439,8471614209,8316212926,0⟩,⟨4,185,3,1907440,2089130,3433114209,3279046449,0⟩,⟨3,193,3,2089131,2305149,11495530501,11306096790,0⟩,⟨3,196,3,2305150,2495215,5368030501,5180218535,0⟩,⟨3,200,3,2495216,2713604,0,0,0⟩,⟨0,213,3,2713605,2994178,5844932377,5618038937,0⟩,⟨0,218,3,2994179,3274241,275423801,46599750,0⟩,⟨0,169,0,3274242,4770000,0,0,0⟩]
private def mask_Hi_7_2_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_7_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (227392, 28753840, 9985744, 4321854608)
  | 3 => (180224, 21269248, 7245568, 2990628608)
  | 4 => (145320, 16507610, 5280898, 2247768950)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_10 : checkProfileFor 0 true 10 7 2 ivs_Hi_7_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_10) (mask := mask_Hi_7_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_240.symm)
    (by intro i hi; unfold mask_Hi_7_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_10_3.symm | inr hi => subst hi; exact hst_Hi_7_2_10_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_11_0 : statsWU 219 68 31 = (226176, 28486320, 9931008, 4263000208) := by decide +kernel
private theorem hst_Hi_7_2_11_3 : statsWU 205 62 31 = (179200, 21058304, 7203408, 2947174144) := by decide +kernel
private theorem hst_Hi_7_2_11_4 : statsWU 199 56 27 = (144480, 16339610, 5249692, 2214168950) := by decide +kernel
private def ivs_Hi_7_2_11 : List AQInterval := [⟨0,205,4,1428574,1629697,12408695188,12085900443,0⟩,⟨0,205,4,1629698,1734608,0,0,0⟩,⟨4,183,3,1734609,1946646,8827111095,8670379465,0⟩,⟨4,186,3,1946647,2125771,3796111095,3640711003,0⟩,⟨3,194,3,2125772,2341875,12053526818,11862483272,0⟩,⟨3,197,3,2341876,2563777,0,0,0⟩,⟨0,211,3,2563778,2840800,13979428082,13748676596,0⟩,⟨0,216,3,2840801,3125214,8438419535,8205741408,0⟩,⟨0,220,3,3125215,3355273,0,0,0⟩,⟨0,168,0,3355274,4770000,0,0,0⟩]
private def mask_Hi_7_2_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_7_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226176, 28486320, 9931008, 4263000208)
  | 3 => (179200, 21058304, 7203408, 2947174144)
  | 4 => (144480, 16339610, 5249692, 2214168950)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_11 : checkProfileFor 0 true 11 7 2 ivs_Hi_7_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_11) (mask := mask_Hi_7_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_240.symm)
    (by intro i hi; unfold mask_Hi_7_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_11_3.symm | inr hi => subst hi; exact hst_Hi_7_2_11_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_12_0 : statsWU 218 68 31 = (224960, 28220016, 9876272, 4204679632) := by decide +kernel
private theorem hst_Hi_7_2_12_3 : statsWU 204 62 31 = (178176, 20848384, 7161248, 2904140544) := by decide +kernel
private theorem hst_Hi_7_2_12_4 : statsWU 198 56 27 = (143640, 16172450, 5218486, 2180904110) := by decide +kernel
private def ivs_Hi_7_2_12 : List AQInterval := [⟨0,208,4,1559645,1783265,2883700742,2565631885,0⟩,⟨4,183,3,1783266,1939371,8810611095,8653883832,0⟩,⟨4,186,3,1939372,2119471,3787111095,3631713385,0⟩,⟨3,193,3,2119472,2288446,11434030501,11244613067,0⟩,⟨3,196,3,2288447,2480666,5326030501,5138229651,0⟩,⟨3,200,3,2480667,2698761,0,0,0⟩,⟨0,213,3,2698762,2979921,5838932377,5612040525,0⟩,⟨0,218,3,2979922,3260892,261923801,33103323,0⟩,⟨0,223,3,3260893,3468121,0,0,0⟩,⟨0,168,0,3468122,4770000,0,0,0⟩]
private def mask_Hi_7_2_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_7_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (224960, 28220016, 9876272, 4204679632)
  | 3 => (178176, 20848384, 7161248, 2904140544)
  | 4 => (143640, 16172450, 5218486, 2180904110)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_12 : checkProfileFor 0 true 12 7 2 ivs_Hi_7_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_12) (mask := mask_Hi_7_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_240.symm)
    (by intro i hi; unfold mask_Hi_7_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_12_3.symm | inr hi => subst hi; exact hst_Hi_7_2_12_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_13_0 : statsWU 217 68 31 = (223744, 27954928, 9821536, 4146890448) := by decide +kernel
private theorem hst_Hi_7_2_13_1 : statsWU 187 66 31 = (178560, 19530336, 7591952, 2510820960) := by decide +kernel
private theorem hst_Hi_7_2_13_3 : statsWU 203 62 31 = (177152, 20639488, 7119088, 2861525760) := by decide +kernel
private theorem hst_Hi_7_2_13_4 : statsWU 197 56 27 = (142800, 16006130, 5187280, 2147972750) := by decide +kernel
private def ivs_Hi_7_2_13 : List AQInterval := [⟨0,211,4,1690716,1807069,0,0,0⟩,⟨4,184,3,1807070,2022409,3070117331,2917385079,0⟩,⟨4,187,3,2022410,2179991,0,0,0⟩,⟨3,194,3,2179992,2375871,4169537905,3984982530,0⟩,⟨3,198,3,2375872,2598858,0,0,0⟩,⟨0,211,3,2598859,2825239,13937428082,13706687712,0⟩,⟨0,215,3,2825240,3068698,7515923801,7285183431,0⟩,⟨0,219,3,3068699,3298542,0,0,0⟩,⟨0,224,3,3298543,3497353,0,0,0⟩,⟨1,185,2,3497354,4066816,28619694272,28490745496,0⟩,⟨0,170,0,4066817,4770000,0,0,0⟩]
private def mask_Hi_7_2_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_7_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (223744, 27954928, 9821536, 4146890448)
  | 1 => (178560, 19530336, 7591952, 2510820960)
  | 3 => (177152, 20639488, 7119088, 2861525760)
  | 4 => (142800, 16006130, 5187280, 2147972750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_13 : checkProfileFor 0 true 13 7 2 ivs_Hi_7_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_13) (mask := mask_Hi_7_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_240.symm)
    (by intro i hi; unfold mask_Hi_7_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_13_3.symm | inr hi => subst hi; exact hst_Hi_7_2_13_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_14_0 : statsWU 216 68 31 = (222528, 27691056, 9766800, 4089630224) := by decide +kernel
private theorem hst_Hi_7_2_14_1 : statsWU 186 66 31 = (177408, 19314912, 7541536, 2470536672) := by decide +kernel
private theorem hst_Hi_7_2_14_3 : statsWU 202 62 31 = (176128, 20431616, 7076928, 2819327744) := by decide +kernel
private theorem hst_Hi_7_2_14_4 : statsWU 196 56 27 = (141960, 15840650, 5156074, 2115373190) := by decide +kernel
private def ivs_Hi_7_2_14 : List AQInterval := [⟨4,186,3,1821787,2105983,3745111095,3589724501,0⟩,⟨4,189,3,2105984,2259214,0,0,0⟩,⟨3,196,3,2259215,2466055,5240530501,5052752280,0⟩,⟨3,199,3,2466056,2638894,0,0,0⟩,⟨0,212,3,2638895,2866605,14726423801,14493775052,0⟩,⟨0,216,3,2866606,3104791,8327419535,8094770786,0⟩,⟨0,220,3,3104792,3334578,0,0,0⟩,⟨0,224,3,3334579,3489299,0,0,0⟩,⟨1,185,2,3489300,4019393,28577694272,28448756612,0⟩,⟨0,169,0,4019394,4770000,0,0,0⟩]
private def mask_Hi_7_2_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_7_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222528, 27691056, 9766800, 4089630224)
  | 1 => (177408, 19314912, 7541536, 2470536672)
  | 3 => (176128, 20431616, 7076928, 2819327744)
  | 4 => (141960, 15840650, 5156074, 2115373190)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_14 : checkProfileFor 0 true 14 7 2 ivs_Hi_7_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_14) (mask := mask_Hi_7_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_240.symm)
    (by intro i hi; unfold mask_Hi_7_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_14_3.symm | inr hi => subst hi; exact hst_Hi_7_2_14_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_15_0 : statsWU 215 68 31 = (221312, 27428400, 9712064, 4032896528) := by decide +kernel
private theorem hst_Hi_7_2_15_1 : statsWU 185 66 31 = (176256, 19100640, 7491120, 2430682080) := by decide +kernel
private theorem hst_Hi_7_2_15_3 : statsWU 201 62 31 = (175104, 20224768, 7034768, 2777544448) := by decide +kernel
private theorem hst_Hi_7_2_15_4 : statsWU 195 56 27 = (141120, 15676010, 5124868, 2083103750) := by decide +kernel
private def ivs_Hi_7_2_15 : List AQInterval := [⟨4,188,3,1952858,2173300,4375104895,4217090161,0⟩,⟨3,194,3,2173301,2358596,4108037905,3923498807,0⟩,⟨3,198,3,2358597,2583094,0,0,0⟩,⟨0,211,3,2583095,2808401,13851928082,13621210341,0⟩,⟨0,215,3,2808402,3054098,7430423801,7199706060,0⟩,⟨0,219,3,3054099,3284983,0,0,0⟩,⟨0,223,3,3284984,3445609,0,0,0⟩,⟨1,184,2,3445610,3905379,27376196927,27248631299,0⟩,⟨1,190,2,3905380,4497557,19432191631,19304626003,0⟩,⟨0,170,0,4497558,4770000,0,0,0⟩]
private def mask_Hi_7_2_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_7_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (221312, 27428400, 9712064, 4032896528)
  | 1 => (176256, 19100640, 7491120, 2430682080)
  | 3 => (175104, 20224768, 7034768, 2777544448)
  | 4 => (141120, 15676010, 5124868, 2083103750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_15 : checkProfileFor 0 true 15 7 2 ivs_Hi_7_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_15) (mask := mask_Hi_7_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_240.symm)
    (by intro i hi; unfold mask_Hi_7_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_15_3.symm | inr hi => subst hi; exact hst_Hi_7_2_15_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_16_0 : statsWU 214 68 31 = (220096, 27166960, 9657328, 3976686928) := by decide +kernel
private theorem hst_Hi_7_2_16_1 : statsWU 184 66 31 = (175104, 18887520, 7440704, 2391254880) := by decide +kernel
private theorem hst_Hi_7_2_16_3 : statsWU 200 62 31 = (174080, 20018944, 6992608, 2736173824) := by decide +kernel
private theorem hst_Hi_7_2_16_4 : statsWU 194 56 27 = (140280, 15512210, 5093662, 2051162750) := by decide +kernel
private def ivs_Hi_7_2_16 : List AQInterval := [⟨4,191,3,2083929,2314771,0,0,0⟩,⟨3,197,3,2314772,2493013,5614026818,5424687593,0⟩,⟨3,200,3,2493014,2666685,0,0,0⟩,⟨0,213,3,2666686,2896153,15377419535,15142904886,0⟩,⟨0,217,3,2896154,3183048,0,0,0⟩,⟨0,222,3,3183049,3400453,0,0,0⟩,⟨0,226,3,3400454,3535585,0,0,0⟩,⟨1,185,2,3535586,3958808,28456194272,28327288769,0⟩,⟨1,190,2,3958809,4554424,11897696927,11774227942,0⟩,⟨0,169,0,4554425,4770000,0,0,0⟩]
private def mask_Hi_7_2_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_7_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220096, 27166960, 9657328, 3976686928)
  | 1 => (175104, 18887520, 7440704, 2391254880)
  | 3 => (174080, 20018944, 6992608, 2736173824)
  | 4 => (140280, 15512210, 5093662, 2051162750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_16 : checkProfileFor 0 true 16 7 2 ivs_Hi_7_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_16) (mask := mask_Hi_7_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_240.symm)
    (by intro i hi; unfold mask_Hi_7_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_16_3.symm | inr hi => subst hi; exact hst_Hi_7_2_16_4.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_17_0 : statsWU 213 68 31 = (218880, 26906736, 9602592, 3920998992) := by decide +kernel
private theorem hst_Hi_7_2_17_1 : statsWU 183 66 31 = (173952, 18675552, 7390288, 2352252768) := by decide +kernel
private theorem hst_Hi_7_2_17_3 : statsWU 199 62 31 = (173056, 19814144, 6950448, 2695213824) := by decide +kernel
private def ivs_Hi_7_2_17 : List AQInterval := [⟨3,197,3,2215000,2485198,5492526818,5303219750,0⟩,⟨3,200,3,2485199,2657655,0,0,0⟩,⟨0,212,3,2657656,2841698,14480423801,14247840160,0⟩,⟨0,216,3,2841699,3083486,8081419535,7848835894,0⟩,⟨0,220,3,3083487,3313212,0,0,0⟩,⟨0,224,3,3313213,3464429,0,0,0⟩,⟨1,184,2,3464430,3870075,27254696927,27127163456,0⟩,⟨1,189,2,3870076,4396903,18155694272,18029514968,0⟩,⟨0,168,0,4396904,4770000,0,0,0⟩]
private def mask_Hi_7_2_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Hi_7_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218880, 26906736, 9602592, 3920998992)
  | 1 => (173952, 18675552, 7390288, 2352252768)
  | 3 => (173056, 19814144, 6950448, 2695213824)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_17 : checkProfileFor 0 true 17 7 2 ivs_Hi_7_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_17) (mask := mask_Hi_7_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_204.symm)
    (by intro i hi; unfold mask_Hi_7_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_17_1.symm | inr hi => subst hi; exact hst_Hi_7_2_17_3.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_18_0 : statsWU 212 68 31 = (217664, 26647728, 9547856, 3865830288) := by decide +kernel
private theorem hst_Hi_7_2_18_1 : statsWU 182 66 31 = (172800, 18464736, 7339872, 2313673440) := by decide +kernel
private theorem hst_Hi_7_2_18_3 : statsWU 198 62 31 = (172032, 19610368, 6908288, 2654662400) := by decide +kernel
private def ivs_Hi_7_2_18 : List AQInterval := [⟨3,200,3,2346071,2648427,0,0,0⟩,⟨0,212,3,2648428,2833443,14358923801,14126372317,0⟩,⟨0,215,3,2833444,3032422,7184423801,6953771168,0⟩,⟨0,219,3,3032423,3260780,785419535,554766902,0⟩,⟨0,223,3,3260781,3421402,0,0,0⟩,⟨0,226,3,3421403,3513377,0,0,0⟩,⟨1,185,2,3513378,3937881,28274694272,28145836806,0⟩,⟨1,190,2,3937882,4450440,19228191631,19100679995,0⟩,⟨1,196,2,4450441,4770000,3880191631,3756742099,0⟩]
private def mask_Hi_7_2_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Hi_7_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217664, 26647728, 9547856, 3865830288)
  | 1 => (172800, 18464736, 7339872, 2313673440)
  | 3 => (172032, 19610368, 6908288, 2654662400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_18 : checkProfileFor 0 true 18 7 2 ivs_Hi_7_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_18) (mask := mask_Hi_7_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_204.symm)
    (by intro i hi; unfold mask_Hi_7_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_18_1.symm | inr hi => subst hi; exact hst_Hi_7_2_18_3.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_19_0 : statsWU 211 68 31 = (216448, 26389936, 9493120, 3811178384) := by decide +kernel
private theorem hst_Hi_7_2_19_1 : statsWU 181 66 31 = (171648, 18255072, 7289456, 2275514592) := by decide +kernel
private theorem hst_Hi_7_2_19_3 : statsWU 197 62 31 = (171008, 19407616, 6866128, 2614517504) := by decide +kernel
private theorem hst_Hi_7_2_19_14 : statsWU 161 51 23 = (95004, 8818088, 3119128, 971565076) := by decide +kernel
private def ivs_Hi_7_2_19 : List AQInterval := [⟨3,202,3,2477142,2713923,142019495,0,0⟩,⟨0,213,3,2713924,2923763,5556932377,5330115161,0⟩,⟨0,217,3,2923764,3159664,0,0,0⟩,⟨0,221,3,3159665,3338159,0,0,0⟩,⟨0,224,3,3338160,3444807,0,0,0⟩,⟨14,170,2,3444808,3734117,0,0,0⟩,⟨1,187,2,3734118,4165241,23090694272,22963208838,0⟩,⟨1,192,2,4165242,4728237,6640196927,6518119427,0⟩,⟨0,168,0,4728238,4770000,0,0,0⟩]
private def mask_Hi_7_2_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 14))))
private def pSt_Hi_7_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216448, 26389936, 9493120, 3811178384)
  | 1 => (171648, 18255072, 7289456, 2275514592)
  | 3 => (171008, 19407616, 6866128, 2614517504)
  | 14 => (95004, 8818088, 3119128, 971565076)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_19 : checkProfileFor 0 true 19 7 2 ivs_Hi_7_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_19) (mask := mask_Hi_7_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Hi_7_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_19_3.symm | inr hi => subst hi; exact hst_Hi_7_2_19_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_20_0 : statsWU 210 68 31 = (215232, 26133360, 9438384, 3757040848) := by decide +kernel
private theorem hst_Hi_7_2_20_1 : statsWU 180 66 31 = (170496, 18046560, 7239040, 2237773920) := by decide +kernel
private theorem hst_Hi_7_2_20_14 : statsWU 160 51 23 = (94308, 8706032, 3095676, 953524060) := by decide +kernel
private def ivs_Hi_7_2_20 : List AQInterval := [⟨0,213,3,2608213,2862493,14745919535,14511572023,0⟩,⟨0,216,3,2862494,3060752,7646419535,7413951024,0⟩,⟨0,219,3,3060753,3248117,0,0,0⟩,⟨0,223,3,3248118,3402010,0,0,0⟩,⟨14,169,2,3402011,3611516,2896317178,2822970237,0⟩,⟨1,186,2,3611517,4085058,21889196927,21763083525,0⟩,⟨1,191,2,4085059,4583122,12821694272,12696926700,0⟩,⟨1,197,2,4583123,4770000,0,0,0⟩]
private def mask_Hi_7_2_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Hi_7_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215232, 26133360, 9438384, 3757040848)
  | 1 => (170496, 18046560, 7239040, 2237773920)
  | 14 => (94308, 8706032, 3095676, 953524060)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_20 : checkProfileFor 0 true 20 7 2 ivs_Hi_7_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_20) (mask := mask_Hi_7_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Hi_7_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_20_1.symm | inr hi => subst hi; exact hst_Hi_7_2_20_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_21_0 : statsWU 209 68 31 = (214016, 25878000, 9383648, 3703415248) := by decide +kernel
private theorem hst_Hi_7_2_21_1 : statsWU 179 66 31 = (169344, 17839200, 7188624, 2200449120) := by decide +kernel
private theorem hst_Hi_7_2_21_14 : statsWU 159 51 23 = (93612, 8594672, 3072224, 935706460) := by decide +kernel
private def ivs_Hi_7_2_21 : List AQInterval := [⟨0,216,3,2739284,3052670,7449919535,7217503031,0⟩,⟨0,219,3,3052671,3240423,0,0,0⟩,⟨0,222,3,3240424,3357483,0,0,0⟩,⟨0,225,3,3357484,3449517,0,0,0⟩,⟨14,170,2,3449518,3714673,0,0,0⟩,⟨1,187,2,3714674,4147737,22837194272,22709775931,0⟩,⟨1,192,2,4147738,4714294,6518696927,6396651584,0⟩,⟨1,199,2,4714295,4770000,0,0,0⟩]
private def mask_Hi_7_2_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Hi_7_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214016, 25878000, 9383648, 3703415248)
  | 1 => (169344, 17839200, 7188624, 2200449120)
  | 14 => (93612, 8594672, 3072224, 935706460)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_21 : checkProfileFor 0 true 21 7 2 ivs_Hi_7_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_21) (mask := mask_Hi_7_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Hi_7_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_21_1.symm | inr hi => subst hi; exact hst_Hi_7_2_21_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_22_0 : statsWU 208 68 31 = (212800, 25623856, 9328912, 3650299152) := by decide +kernel
private theorem hst_Hi_7_2_22_1 : statsWU 178 66 31 = (168192, 17632992, 7138208, 2163537888) := by decide +kernel
private theorem hst_Hi_7_2_22_14 : statsWU 158 51 23 = (92916, 8484008, 3048772, 918110884) := by decide +kernel
private def ivs_Hi_7_2_22 : List AQInterval := [⟨0,218,3,2870355,3183036,0,0,0⟩,⟨0,221,3,3183037,3311168,0,0,0⟩,⟨0,224,3,3311169,3409767,0,0,0⟩,⟨14,169,2,3409768,3632190,0,0,0⟩,⟨1,186,2,3632191,4066617,21635696927,21509650618,0⟩,⟨1,191,2,4066618,4569172,12605694272,12480983868,0⟩,⟨1,197,2,4569173,4770000,0,0,0⟩]
private def mask_Hi_7_2_22 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Hi_7_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212800, 25623856, 9328912, 3650299152)
  | 1 => (168192, 17632992, 7138208, 2163537888)
  | 14 => (92916, 8484008, 3048772, 918110884)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_22 : checkProfileFor 0 true 22 7 2 ivs_Hi_7_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_22) (mask := mask_Hi_7_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Hi_7_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_22_1.symm | inr hi => subst hi; exact hst_Hi_7_2_22_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_23_0 : statsWU 207 68 31 = (211584, 25370928, 9274176, 3597690128) := by decide +kernel
private theorem hst_Hi_7_2_23_1 : statsWU 177 66 31 = (167040, 17427936, 7087792, 2127037920) := by decide +kernel
private theorem hst_Hi_7_2_23_14 : statsWU 157 51 23 = (92220, 8374040, 3025320, 900735940) := by decide +kernel
private def ivs_Hi_7_2_23 : List AQInterval := [⟨0,220,3,3001426,3261086,593415285,361126218,0⟩,⟨0,223,3,3261087,3367977,0,0,0⟩,⟨14,169,2,3367978,3582431,2768817178,2695503982,0⟩,⟨1,186,2,3582432,3960053,28472691631,28342733284,0⟩,⟨1,190,2,3960054,4496907,11404196927,11280858555,0⟩,⟨1,196,2,4496908,4770000,0,0,0⟩]
private def mask_Hi_7_2_23 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Hi_7_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211584, 25370928, 9274176, 3597690128)
  | 1 => (167040, 17427936, 7087792, 2127037920)
  | 14 => (92220, 8374040, 3025320, 900735940)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_23 : checkProfileFor 0 true 23 7 2 ivs_Hi_7_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_23) (mask := mask_Hi_7_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Hi_7_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_23_1.symm | inr hi => subst hi; exact hst_Hi_7_2_23_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_24_0 : statsWU 206 68 31 = (210368, 25119216, 9219440, 3545585744) := by decide +kernel
private theorem hst_Hi_7_2_24_1 : statsWU 176 66 31 = (165888, 17224032, 7037376, 2090946912) := by decide +kernel
private theorem hst_Hi_7_2_24_14 : statsWU 156 51 23 = (91524, 8264768, 3001868, 883580236) := by decide +kernel
private def ivs_Hi_7_2_24 : List AQInterval := [⟨0,223,3,3132497,3354703,0,0,0⟩,⟨14,169,2,3354704,3571457,2701317178,2628021847,0⟩,⟨1,186,2,3571458,3948734,28216191631,28086301171,0⟩,⟨1,190,2,3948735,4489698,11267696927,11144394682,0⟩,⟨1,196,2,4489699,4770000,0,0,0⟩]
private def mask_Hi_7_2_24 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Hi_7_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210368, 25119216, 9219440, 3545585744)
  | 1 => (165888, 17224032, 7037376, 2090946912)
  | 14 => (91524, 8264768, 3001868, 883580236)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_24 : checkProfileFor 0 true 24 7 2 ivs_Hi_7_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_24) (mask := mask_Hi_7_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Hi_7_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_24_1.symm | inr hi => subst hi; exact hst_Hi_7_2_24_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_25_0 : statsWU 205 68 31 = (209152, 24868720, 9164704, 3493983568) := by decide +kernel
private theorem hst_Hi_7_2_25_1 : statsWU 175 66 31 = (164736, 17021280, 6986960, 2055262560) := by decide +kernel
private theorem hst_Hi_7_2_25_14 : statsWU 155 51 23 = (90828, 8156192, 2978416, 866642380) := by decide +kernel
private def ivs_Hi_7_2_25 : List AQInterval := [⟨0,226,3,3263568,3368725,0,0,0⟩,⟨14,169,2,3368726,3560387,2618817178,2545543682,0⟩,⟨1,185,2,3560388,3856151,26993694272,26865175844,0⟩,⟨1,189,2,3856152,4337404,17111694272,16985791280,0⟩,⟨1,194,2,4337405,4770000,1036196927,915602619,0⟩]
private def mask_Hi_7_2_25 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Hi_7_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209152, 24868720, 9164704, 3493983568)
  | 1 => (164736, 17021280, 6986960, 2055262560)
  | 14 => (90828, 8156192, 2978416, 866642380)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_25 : checkProfileFor 0 true 25 7 2 ivs_Hi_7_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_25) (mask := mask_Hi_7_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Hi_7_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_25_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_7_2_25_1.symm | inr hi => subst hi; exact hst_Hi_7_2_25_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_26_1 : statsWU 174 66 31 = (163584, 16819680, 6936544, 2019982560) := by decide +kernel
private theorem hst_Hi_7_2_26_6 : statsWU 229 75 36 = (284900, 37779960, 13822090, 5924773740) := by decide +kernel
private def ivs_Hi_7_2_26 : List AQInterval := [⟨6,244,3,3394639,3687799,11642221596,11330113694,0⟩,⟨6,248,3,3687800,3924643,0,0,0⟩,⟨1,189,2,3924644,4329848,16882194272,16756352021,0⟩,⟨1,194,2,4329849,4770000,899696927,779138746,0⟩]
private def mask_Hi_7_2_26 (i : Nat) : Bool := (i == 1) || ((i == 6))
private def pSt_Hi_7_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163584, 16819680, 6936544, 2019982560)
  | 6 => (284900, 37779960, 13822090, 5924773740)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_26 : checkProfileFor 0 true 26 7 2 ivs_Hi_7_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_26) (mask := mask_Hi_7_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_130.symm)
    (by intro i hi; unfold mask_Hi_7_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_26_1.symm | inr hi => subst hi; exact hst_Hi_7_2_26_6.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_27_1 : statsWU 173 66 31 = (162432, 16619232, 6886128, 1985104608) := by decide +kernel
private theorem hst_Hi_7_2_27_14 : statsWU 153 51 23 = (89436, 7941128, 2931512, 833414644) := by decide +kernel
private def ivs_Hi_7_2_27 : List AQInterval := [⟨14,172,2,3525710,3773034,0,0,0⟩,⟨1,188,2,3773035,4250316,15680696927,15556226708,0⟩,⟨1,193,2,4250317,4738186,6743694272,6620535344,0⟩,⟨1,199,2,4738187,4770000,0,0,0⟩]
private def mask_Hi_7_2_27 (i : Nat) : Bool := (i == 1) || ((i == 14))
private def pSt_Hi_7_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162432, 16619232, 6886128, 1985104608)
  | 14 => (89436, 7941128, 2931512, 833414644)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_27 : checkProfileFor 0 true 27 7 2 ivs_Hi_7_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_27) (mask := mask_Hi_7_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Hi_7_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_7_2_27_1.symm | inr hi => subst hi; exact hst_Hi_7_2_27_14.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_28_1 : statsWU 172 66 31 = (161280, 16419936, 6835712, 1950626400) := by decide +kernel
private def ivs_Hi_7_2_28 : List AQInterval := [⟨1,186,2,3656781,4000307,20323196927,20197497993,0⟩,⟨1,190,2,4000308,4459490,10496696927,10373598740,0⟩,⟨1,196,2,4459491,4770000,2552691631,2429593444,0⟩]
private def mask_Hi_7_2_28 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_7_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161280, 16419936, 6835712, 1950626400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_28 : checkProfileFor 0 true 28 7 2 ivs_Hi_7_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_28) (mask := mask_Hi_7_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Hi_7_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_7_2_28_1.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_29_1 : statsWU 171 66 31 = (160128, 16221792, 6785296, 1916545632) := by decide +kernel
private def ivs_Hi_7_2_29 : List AQInterval := [⟨1,188,2,3787852,4231304,15139196927,15014870025,0⟩,⟨1,193,2,4231305,4723962,6257694272,6134663972,0⟩,⟨1,199,2,4723963,4770000,0,0,0⟩]
private def mask_Hi_7_2_29 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_7_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (160128, 16221792, 6785296, 1916545632)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_29 : checkProfileFor 0 true 29 7 2 ivs_Hi_7_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_29) (mask := mask_Hi_7_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Hi_7_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_7_2_29_1.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_30_1 : statsWU 170 66 31 = (158976, 16024800, 6734880, 1882860000) := by decide +kernel
private def ivs_Hi_7_2_30 : List AQInterval := [⟨1,189,2,3918923,4295047,15679194272,15553670415,0⟩,⟨1,194,2,4295048,4770000,6880191631,6755948099,0⟩]
private def mask_Hi_7_2_30 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_7_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (158976, 16024800, 6734880, 1882860000)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_30 : checkProfileFor 0 true 30 7 2 ivs_Hi_7_2_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_30) (mask := mask_Hi_7_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Hi_7_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_7_2_30_1.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_31_1 : statsWU 169 66 31 = (157824, 15828960, 6684464, 1849567200) := by decide +kernel
private def ivs_Hi_7_2_31 : List AQInterval := [⟨1,191,2,4049994,4503372,10495194272,10371042447,0⟩,⟨1,196,2,4503373,4770000,0,0,0⟩]
private def mask_Hi_7_2_31 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_7_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (157824, 15828960, 6684464, 1849567200)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_31 : checkProfileFor 0 true 31 7 2 ivs_Hi_7_2_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_31) (mask := mask_Hi_7_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Hi_7_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_7_2_31_1.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_32_1 : statsWU 168 66 31 = (156672, 15634272, 6634048, 1816664928) := by decide +kernel
private def ivs_Hi_7_2_32 : List AQInterval := [⟨1,192,2,4181065,4634739,4456196927,4334697459,0⟩,⟨1,198,2,4634740,4770000,0,0,0⟩]
private def mask_Hi_7_2_32 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_7_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (156672, 15634272, 6634048, 1816664928)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_32 : checkProfileFor 0 true 32 7 2 ivs_Hi_7_2_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_32) (mask := mask_Hi_7_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Hi_7_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_7_2_32_1.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_33_1 : statsWU 167 66 31 = (155520, 15440736, 6583632, 1784150880) := by decide +kernel
private def ivs_Hi_7_2_33 : List AQInterval := [⟨1,194,2,4312136,4770000,0,0,0⟩]
private def mask_Hi_7_2_33 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_7_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (155520, 15440736, 6583632, 1784150880)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_33 : checkProfileFor 0 true 33 7 2 ivs_Hi_7_2_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_33) (mask := mask_Hi_7_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Hi_7_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_7_2_33_1.symm)
    (by decide +kernel)

private theorem hst_Hi_7_2_34_1 : statsWU 166 66 31 = (154368, 15248352, 6533216, 1752022752) := by decide +kernel
private def ivs_Hi_7_2_34 : List AQInterval := [⟨1,196,2,4443207,4770000,556191631,433621851,0⟩]
private def mask_Hi_7_2_34 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_7_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (154368, 15248352, 6533216, 1752022752)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_7_2_34 : checkProfileFor 0 true 34 7 2 ivs_Hi_7_2_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_7_2) (ySt := yStLit) (pSt := pSt_Hi_7_2_34) (mask := mask_Hi_7_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_7_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Hi_7_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_7_2_34_1.symm)
    (by decide +kernel)

theorem groupHi_7_2_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 7 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_Hi_7_2_5, hpr_Hi_7_2_5⟩
  | 6 => exact ⟨ivs_Hi_7_2_6, hpr_Hi_7_2_6⟩
  | 7 => exact ⟨ivs_Hi_7_2_7, hpr_Hi_7_2_7⟩
  | 8 => exact ⟨ivs_Hi_7_2_8, hpr_Hi_7_2_8⟩
  | 9 => exact ⟨ivs_Hi_7_2_9, hpr_Hi_7_2_9⟩
  | 10 => exact ⟨ivs_Hi_7_2_10, hpr_Hi_7_2_10⟩
  | 11 => exact ⟨ivs_Hi_7_2_11, hpr_Hi_7_2_11⟩
  | 12 => exact ⟨ivs_Hi_7_2_12, hpr_Hi_7_2_12⟩
  | 13 => exact ⟨ivs_Hi_7_2_13, hpr_Hi_7_2_13⟩
  | 14 => exact ⟨ivs_Hi_7_2_14, hpr_Hi_7_2_14⟩
  | 15 => exact ⟨ivs_Hi_7_2_15, hpr_Hi_7_2_15⟩
  | 16 => exact ⟨ivs_Hi_7_2_16, hpr_Hi_7_2_16⟩
  | 17 => exact ⟨ivs_Hi_7_2_17, hpr_Hi_7_2_17⟩
  | 18 => exact ⟨ivs_Hi_7_2_18, hpr_Hi_7_2_18⟩
  | 19 => exact ⟨ivs_Hi_7_2_19, hpr_Hi_7_2_19⟩
  | 20 => exact ⟨ivs_Hi_7_2_20, hpr_Hi_7_2_20⟩
  | 21 => exact ⟨ivs_Hi_7_2_21, hpr_Hi_7_2_21⟩
  | 22 => exact ⟨ivs_Hi_7_2_22, hpr_Hi_7_2_22⟩
  | 23 => exact ⟨ivs_Hi_7_2_23, hpr_Hi_7_2_23⟩
  | 24 => exact ⟨ivs_Hi_7_2_24, hpr_Hi_7_2_24⟩
  | 25 => exact ⟨ivs_Hi_7_2_25, hpr_Hi_7_2_25⟩
  | 26 => exact ⟨ivs_Hi_7_2_26, hpr_Hi_7_2_26⟩
  | 27 => exact ⟨ivs_Hi_7_2_27, hpr_Hi_7_2_27⟩
  | 28 => exact ⟨ivs_Hi_7_2_28, hpr_Hi_7_2_28⟩
  | 29 => exact ⟨ivs_Hi_7_2_29, hpr_Hi_7_2_29⟩
  | 30 => exact ⟨ivs_Hi_7_2_30, hpr_Hi_7_2_30⟩
  | 31 => exact ⟨ivs_Hi_7_2_31, hpr_Hi_7_2_31⟩
  | 32 => exact ⟨ivs_Hi_7_2_32, hpr_Hi_7_2_32⟩
  | 33 => exact ⟨ivs_Hi_7_2_33, hpr_Hi_7_2_33⟩
  | 34 => exact ⟨ivs_Hi_7_2_34, hpr_Hi_7_2_34⟩
  | _ + 35 => omega

private def pTbl_Up_8_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB175, yT175)
  | 1 => (yB186, yT186)
  | 3 => (yB212, yT212)
  | 4 => (yB246, yT246)
  | 6 => (yB136, yT136)
  | 8 => (yB273, yT273)
  | 13 => (yB150, yT150)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_8_3_5_0 : statsWU 225 67 30 = (226765, 29191429, 9807408, 4480688509) := by decide +kernel
private theorem hst_Up_8_3_5_3 : statsWU 211 61 30 = (180048, 21658832, 7128016, 3114533792) := by decide +kernel
private theorem hst_Up_8_3_5_4 : statsWU 205 55 26 = (144585, 16753095, 5161104, 2334853755) := by decide +kernel
private def ivs_Up_8_3_5 : List AQInterval := [⟨0,189,4,637347,963855,15003695188,14680213633,0⟩,⟨4,170,3,963856,1242790,9373114209,9217474329,0⟩,⟨4,175,3,1242791,1510897,4904607990,4747681830,0⟩,⟨4,179,3,1510898,1716600,0,0,0⟩,⟨3,187,3,1716601,1978583,4039030501,3851570277,0⟩,⟨0,201,3,1978584,2269436,10860932377,10632711369,0⟩,⟨0,206,3,2269437,2558320,5064923801,4834832129,0⟩,⟨0,169,0,2558321,4770000,0,0,0⟩]
private def mask_Up_8_3_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226765, 29191429, 9807408, 4480688509)
  | 3 => (180048, 21658832, 7128016, 3114533792)
  | 4 => (144585, 16753095, 5161104, 2334853755)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_5 : checkProfileFor 3301 true 5 8 3 ivs_Up_8_3_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_5) (mask := mask_Up_8_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_246.symm)
    (by intro i hi; unfold mask_Up_8_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_5_3.symm | inr hi => subst hi; exact hst_Up_8_3_5_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_6_0 : statsWU 224 67 30 = (225587, 28926379, 9755235, 4421052259) := by decide +kernel
private theorem hst_Up_8_3_6_3 : statsWU 210 61 30 = (179056, 21449520, 7087840, 3070368960) := by decide +kernel
private theorem hst_Up_8_3_6_4 : statsWU 204 55 26 = (143775, 16587045, 5131575, 2300813505) := by decide +kernel
private def ivs_Up_8_3_6 : List AQInterval := [⟨0,192,4,768418,1110126,5928700742,5609825975,0⟩,⟨4,172,3,1110127,1369540,4336117331,4183050011,0⟩,⟨4,177,3,1369541,1629414,0,0,0⟩,⟨3,185,3,1629415,1873590,3241037905,3056728273,0⟩,⟨3,189,3,1873591,2084740,0,0,0⟩,⟨0,203,3,2084741,2360577,12131423801,11899461862,0⟩,⟨0,208,3,2360578,2669214,0,0,0⟩,⟨0,169,0,2669215,4770000,0,0,0⟩]
private def mask_Up_8_3_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (225587, 28926379, 9755235, 4421052259)
  | 3 => (179056, 21449520, 7087840, 3070368960)
  | 4 => (143775, 16587045, 5131575, 2300813505)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_6 : checkProfileFor 3301 true 6 8 3 ivs_Up_8_3_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_6) (mask := mask_Up_8_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_246.symm)
    (by intro i hi; unfold mask_Up_8_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_6_3.symm | inr hi => subst hi; exact hst_Up_8_3_6_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_7_0 : statsWU 223 67 30 = (224409, 28662507, 9703062, 4361944931) := by decide +kernel
private theorem hst_Up_8_3_7_3 : statsWU 209 61 30 = (178064, 21241200, 7047664, 3026621760) := by decide +kernel
private theorem hst_Up_8_3_7_4 : statsWU 203 55 26 = (142965, 16421805, 5102046, 2267104545) := by decide +kernel
private def ivs_Up_8_3_7 : List AQInterval := [⟨0,195,4,899489,1201119,0,0,0⟩,⟨4,174,3,1201120,1455852,4700611095,4544971612,0⟩,⟨4,178,3,1455853,1664108,0,0,0⟩,⟨3,186,3,1664109,1914920,3629534197,3443649666,0⟩,⟨3,190,3,1914921,2121545,0,0,0⟩,⟨0,204,3,2121546,2397049,12786919535,12553090505,0⟩,⟨0,208,3,2397050,2660404,0,0,0⟩,⟨0,198,2,2660405,3399944,65734114442,65563650185,0⟩,⟨0,171,0,3399945,4770000,0,0,0⟩]
private def mask_Up_8_3_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (224409, 28662507, 9703062, 4361944931)
  | 3 => (178064, 21241200, 7047664, 3026621760)
  | 4 => (142965, 16421805, 5102046, 2267104545)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_7 : checkProfileFor 3301 true 7 8 3 ivs_Up_8_3_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_7) (mask := mask_Up_8_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_246.symm)
    (by intro i hi; unfold mask_Up_8_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_7_3.symm | inr hi => subst hi; exact hst_Up_8_3_7_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_8_0 : statsWU 222 67 30 = (223231, 28399813, 9650889, 4303364169) := by decide +kernel
private theorem hst_Up_8_3_8_3 : statsWU 208 61 30 = (177072, 21033872, 7007488, 2983290208) := by decide +kernel
private theorem hst_Up_8_3_8_4 : statsWU 202 55 26 = (142155, 16257375, 5072517, 2233725255) := by decide +kernel
private def ivs_Up_8_3_8 : List AQInterval := [⟨4,174,3,1030560,1393854,10123101811,9962341425,0⟩,⟨4,177,3,1393855,1615660,0,0,0⟩,⟨3,185,3,1615661,1855850,3239537905,3055228670,0⟩,⟨3,189,3,1855851,2067856,0,0,0⟩,⟨0,203,3,2067857,2342230,12117923801,11885965435,0⟩,⟨0,207,3,2342231,2602908,0,0,0⟩,⟨0,212,3,2602909,2829374,0,0,0⟩,⟨0,199,2,2829375,3482982,59405617291,59237959030,0⟩,⟨0,171,0,3482983,4770000,0,0,0⟩]
private def mask_Up_8_3_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (223231, 28399813, 9650889, 4303364169)
  | 3 => (177072, 21033872, 7007488, 2983290208)
  | 4 => (142155, 16257375, 5072517, 2233725255)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_8 : checkProfileFor 3301 true 8 8 3 ivs_Up_8_3_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_8) (mask := mask_Up_8_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_246.symm)
    (by intro i hi; unfold mask_Up_8_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_8_3.symm | inr hi => subst hi; exact hst_Up_8_3_8_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_9_0 : statsWU 221 67 30 = (222053, 28138297, 9598716, 4245307617) := by decide +kernel
private theorem hst_Up_8_3_9_3 : statsWU 207 61 30 = (176080, 20827536, 6967312, 2940372320) := by decide +kernel
private theorem hst_Up_8_3_9_4 : statsWU 201 55 26 = (141345, 16093755, 5042988, 2200674015) := by decide +kernel
private def ivs_Up_8_3_9 : List AQInterval := [⟨4,177,3,1161631,1558937,5263101811,5103627705,0⟩,⟨4,180,3,1558938,1722778,0,0,0⟩,⟨3,187,3,1722779,1944388,4007530501,3820078614,0⟩,⟨3,191,3,1944389,2146105,0,0,0⟩,⟨0,204,3,2146106,2378231,12744919535,12511101621,0⟩,⟨0,208,3,2378232,2643101,0,0,0⟩,⟨0,213,3,2643102,2858038,0,0,0⟩,⟨3,189,2,2858039,3296141,34544688230,34411772630,0⟩,⟨0,169,0,3296142,4770000,0,0,0⟩]
private def mask_Up_8_3_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222053, 28138297, 9598716, 4245307617)
  | 3 => (176080, 20827536, 6967312, 2940372320)
  | 4 => (141345, 16093755, 5042988, 2200674015)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_9 : checkProfileFor 3301 true 9 8 3 ivs_Up_8_3_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_9) (mask := mask_Up_8_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_246.symm)
    (by intro i hi; unfold mask_Up_8_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_9_3.symm | inr hi => subst hi; exact hst_Up_8_3_9_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_10_0 : statsWU 220 67 30 = (220875, 27877959, 9546543, 4187772919) := by decide +kernel
private theorem hst_Up_8_3_10_3 : statsWU 206 61 30 = (175088, 20622192, 6927136, 2897866112) := by decide +kernel
private theorem hst_Up_8_3_10_4 : statsWU 200 55 26 = (140535, 15930945, 5013459, 2167949205) := by decide +kernel
private def ivs_Up_8_3_10 : List AQInterval := [⟨4,179,3,1292702,1681309,205104895,48193821,0⟩,⟨3,186,3,1681310,1887771,3599534197,3413657606,0⟩,⟨3,190,3,1887772,2094555,0,0,0⟩,⟨0,203,3,2094556,2322488,12075923801,11843976551,0⟩,⟨0,207,3,2322489,2558565,5676919535,5444972285,0⟩,⟨0,211,3,2558566,2770219,0,0,0⟩,⟨0,215,3,2770220,2912886,0,0,0⟩,⟨4,185,2,2912887,3285988,14375745929,14271074894,0⟩,⟨0,168,0,3285989,4770000,0,0,0⟩]
private def mask_Up_8_3_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220875, 27877959, 9546543, 4187772919)
  | 3 => (175088, 20622192, 6927136, 2897866112)
  | 4 => (140535, 15930945, 5013459, 2167949205)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_10 : checkProfileFor 3301 true 10 8 3 ivs_Up_8_3_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_10) (mask := mask_Up_8_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => subst hi; exact hyWU_246.symm)
    (by intro i hi; unfold mask_Up_8_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_10_3.symm | inr hi => subst hi; exact hst_Up_8_3_10_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_11_0 : statsWU 219 67 30 = (219697, 27618799, 9494370, 4130757719) := by decide +kernel
private theorem hst_Up_8_3_11_3 : statsWU 205 61 30 = (174096, 20417840, 6886960, 2855769600) := by decide +kernel
private theorem hst_Up_8_3_11_4 : statsWU 199 55 26 = (139725, 15768945, 4983930, 2135549205) := by decide +kernel
private theorem hst_Up_8_3_11_8 : statsWU 184 50 22 = (106720, 11114221, 3442042, 1391206589) := by decide +kernel
private def ivs_Up_8_3_11 : List AQInterval := [⟨4,181,3,1423773,1733113,541098739,381654805,0⟩,⟨3,187,3,1733114,1925896,3946030501,3758594891,0⟩,⟨3,191,3,1925897,2127757,0,0,0⟩,⟨0,204,3,2127758,2359247,12659419535,12425624250,0⟩,⟨0,208,3,2359248,2624838,0,0,0⟩,⟨0,212,3,2624839,2801660,0,0,0⟩,⟨0,215,3,2801661,2901573,0,0,0⟩,⟨8,175,2,2901574,3270681,2192799361,2112565264,0⟩,⟨0,204,2,3270682,3907522,42490120150,42328073881,0⟩,⟨0,170,0,3907523,4770000,0,0,0⟩]
private def mask_Up_8_3_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (219697, 27618799, 9494370, 4130757719)
  | 3 => (174096, 20417840, 6886960, 2855769600)
  | 4 => (139725, 15768945, 4983930, 2135549205)
  | 8 => (106720, 11114221, 3442042, 1391206589)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_11 : checkProfileFor 3301 true 11 8 3 ivs_Up_8_3_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_11) (mask := mask_Up_8_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Up_8_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_11_4.symm | inr hi => subst hi; exact hst_Up_8_3_11_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_12_0 : statsWU 218 67 30 = (218519, 27360817, 9442197, 4074259661) := by decide +kernel
private theorem hst_Up_8_3_12_3 : statsWU 204 61 30 = (173104, 20214480, 6846784, 2814080800) := by decide +kernel
private theorem hst_Up_8_3_12_4 : statsWU 198 55 26 = (138915, 15607755, 4954401, 2103472395) := by decide +kernel
private theorem hst_Up_8_3_12_8 : statsWU 183 50 22 = (106053, 10991493, 3420054, 1368624637) := by decide +kernel
private def ivs_Up_8_3_12 : List AQInterval := [⟨4,183,3,1554844,1767083,0,0,0⟩,⟨3,188,3,1767084,1960639,4259526818,4070546084,0⟩,⟨3,191,3,1960640,2117400,0,0,0⟩,⟨0,204,3,2117401,2349167,12594919535,12361141321,0⟩,⟨0,207,3,2349168,2566055,0,0,0⟩,⟨0,211,3,2566056,2750766,0,0,0⟩,⟨0,215,3,2750767,2890288,0,0,0⟩,⟨8,174,2,2890289,3195733,1825301117,1745861417,0⟩,⟨4,189,2,3195734,3579071,11776241766,11670606021,0⟩,⟨0,208,2,3579072,4222501,39229114442,39065665175,0⟩,⟨0,171,0,4222502,4770000,0,0,0⟩]
private def mask_Up_8_3_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218519, 27360817, 9442197, 4074259661)
  | 3 => (173104, 20214480, 6846784, 2814080800)
  | 4 => (138915, 15607755, 4954401, 2103472395)
  | 8 => (106053, 10991493, 3420054, 1368624637)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_12 : checkProfileFor 3301 true 12 8 3 ivs_Up_8_3_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_12) (mask := mask_Up_8_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Up_8_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_12_4.symm | inr hi => subst hi; exact hst_Up_8_3_12_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_13_0 : statsWU 217 67 30 = (217341, 27104013, 9390024, 4018276389) := by decide +kernel
private theorem hst_Up_8_3_13_1 : statsWU 187 65 30 = (173538, 18940938, 7262060, 2433233400) := by decide +kernel
private theorem hst_Up_8_3_13_3 : statsWU 203 61 30 = (172112, 20012112, 6806608, 2772797728) := by decide +kernel
private theorem hst_Up_8_3_13_4 : statsWU 197 55 26 = (138105, 15447375, 4924872, 2071717155) := by decide +kernel
private theorem hst_Up_8_3_13_8 : statsWU 182 50 22 = (105386, 10869432, 3398066, 1346287474) := by decide +kernel
private def ivs_Up_8_3_13 : List AQInterval := [⟨3,190,3,1685915,2025405,4876019495,4683968363,0⟩,⟨0,202,3,2025406,2239603,11343928082,11113874125,0⟩,⟨0,206,3,2239604,2486112,4922423801,4692369844,0⟩,⟨0,210,3,2486113,2698097,0,0,0⟩,⟨0,214,3,2698098,2850188,0,0,0⟩,⟨8,174,2,2850189,3125312,5567797609,5485974718,0⟩,⟨4,188,2,3125313,3506568,11249743845,11145072810,0⟩,⟨1,185,2,3506569,3985747,15934194272,15808602925,0⟩,⟨0,169,0,3985748,4770000,0,0,0⟩]
private def mask_Up_8_3_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Up_8_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217341, 27104013, 9390024, 4018276389)
  | 1 => (173538, 18940938, 7262060, 2433233400)
  | 3 => (172112, 20012112, 6806608, 2772797728)
  | 4 => (138105, 15447375, 4924872, 2071717155)
  | 8 => (105386, 10869432, 3398066, 1346287474)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_13 : checkProfileFor 3301 true 13 8 3 ivs_Up_8_3_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_13) (mask := mask_Up_8_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Up_8_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_13_4.symm | inr hi => subst hi; exact hst_Up_8_3_13_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_14_0 : statsWU 216 67 30 = (216163, 26848387, 9337851, 3962805547) := by decide +kernel
private theorem hst_Up_8_3_14_1 : statsWU 186 65 30 = (172422, 18732246, 7214010, 2394207996) := by decide +kernel
private theorem hst_Up_8_3_14_3 : statsWU 202 61 30 = (171120, 19810736, 6766432, 2731918400) := by decide +kernel
private theorem hst_Up_8_3_14_4 : statsWU 196 55 26 = (137295, 15287805, 4895343, 2040281865) := by decide +kernel
private theorem hst_Up_8_3_14_8 : statsWU 181 50 22 = (104719, 10748038, 3376078, 1324193766) := by decide +kernel
private def ivs_Up_8_3_14 : List AQInterval := [⟨3,192,3,1816986,2133538,0,0,0⟩,⟨0,204,3,2133539,2327874,12413419535,12179689358,0⟩,⟨0,207,3,2327875,2521254,5445919535,5214033423,0⟩,⟨0,211,3,2521255,2730940,0,0,0⟩,⟨0,214,3,2730941,2839047,0,0,0⟩,⟨8,174,2,2839048,3113256,5567797609,5485974718,0⟩,⟨4,188,2,3113257,3495127,11249743845,11145072810,0⟩,⟨1,185,2,3495128,3970504,15902694272,15777111262,0⟩,⟨0,168,0,3970505,4770000,0,0,0⟩]
private def mask_Up_8_3_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Up_8_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216163, 26848387, 9337851, 3962805547)
  | 1 => (172422, 18732246, 7214010, 2394207996)
  | 3 => (171120, 19810736, 6766432, 2731918400)
  | 4 => (137295, 15287805, 4895343, 2040281865)
  | 8 => (104719, 10748038, 3376078, 1324193766)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_14 : checkProfileFor 3301 true 14 8 3 ivs_Up_8_3_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_14) (mask := mask_Up_8_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Up_8_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_14_4.symm | inr hi => subst hi; exact hst_Up_8_3_14_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_15_0 : statsWU 215 67 30 = (214985, 26593939, 9285678, 3907844779) := by decide +kernel
private theorem hst_Up_8_3_15_1 : statsWU 185 65 30 = (171306, 18524670, 7165960, 2355598860) := by decide +kernel
private theorem hst_Up_8_3_15_3 : statsWU 201 61 30 = (170128, 19610352, 6726256, 2691440832) := by decide +kernel
private theorem hst_Up_8_3_15_4 : statsWU 195 55 26 = (136485, 15129045, 4865814, 2009164905) := by decide +kernel
private theorem hst_Up_8_3_15_8 : statsWU 180 50 22 = (104052, 10627311, 3354090, 1302342179) := by decide +kernel
private def ivs_Up_8_3_15 : List AQInterval := [⟨3,195,3,1948057,2189857,0,0,0⟩,⟨0,205,3,2189858,2417115,4211428082,3983261860,0⟩,⟨0,209,3,2417116,2632577,0,0,0⟩,⟨0,213,3,2632578,2796567,0,0,0⟩,⟨8,173,2,2796568,3040683,5194299361,5113270867,0⟩,⟨8,176,2,3040684,3284344,2566297609,2485269115,0⟩,⟨4,190,2,3284345,3680555,7604743845,7501037520,0⟩,⟨1,187,2,3680556,4171226,10880694272,10756440418,0⟩,⟨0,168,0,4171227,4770000,0,0,0⟩]
private def mask_Up_8_3_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Up_8_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214985, 26593939, 9285678, 3907844779)
  | 1 => (171306, 18524670, 7165960, 2355598860)
  | 3 => (170128, 19610352, 6726256, 2691440832)
  | 4 => (136485, 15129045, 4865814, 2009164905)
  | 8 => (104052, 10627311, 3354090, 1302342179)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_15 : checkProfileFor 3301 true 15 8 3 ivs_Up_8_3_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_15) (mask := mask_Up_8_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_212.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Up_8_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_15_4.symm | inr hi => subst hi; exact hst_Up_8_3_15_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_16_0 : statsWU 214 67 30 = (213807, 26340669, 9233505, 3853391729) := by decide +kernel
private theorem hst_Up_8_3_16_1 : statsWU 184 65 30 = (170190, 18318210, 7117910, 2317403760) := by decide +kernel
private theorem hst_Up_8_3_16_4 : statsWU 194 55 26 = (135675, 14971095, 4836285, 1978364655) := by decide +kernel
private theorem hst_Up_8_3_16_8 : statsWU 179 50 22 = (103385, 10507251, 3332102, 1280731379) := by decide +kernel
private def ivs_Up_8_3_16 : List AQInterval := [⟨0,207,3,2079128,2422178,13713906837,13474791355,0⟩,⟨0,209,3,2422179,2621551,0,0,0⟩,⟨0,212,3,2621552,2747503,0,0,0⟩,⟨0,214,3,2747504,2813217,0,0,0⟩,⟨8,174,2,2813218,3089608,5567797609,5485974718,0⟩,⟨4,187,2,3089609,3400064,10730745929,10627039604,0⟩,⟨1,184,2,3400065,3788779,21739191631,21611015417,0⟩,⟨1,188,2,3788780,4300488,4850696927,4729093048,0⟩,⟨0,215,2,4300489,4770000,16997617291,16841183014,0⟩]
private def mask_Up_8_3_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213807, 26340669, 9233505, 3853391729)
  | 1 => (170190, 18318210, 7117910, 2317403760)
  | 4 => (135675, 14971095, 4836285, 1978364655)
  | 8 => (103385, 10507251, 3332102, 1280731379)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_16 : checkProfileFor 3301 true 16 8 3 ivs_Up_8_3_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_16) (mask := mask_Up_8_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Up_8_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_16_4.symm | inr hi => subst hi; exact hst_Up_8_3_16_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_17_0 : statsWU 213 67 30 = (212629, 26088577, 9181332, 3799444041) := by decide +kernel
private theorem hst_Up_8_3_17_1 : statsWU 183 65 30 = (169074, 18112866, 7069860, 2279620464) := by decide +kernel
private theorem hst_Up_8_3_17_4 : statsWU 193 55 26 = (134865, 14813955, 4806756, 1947879495) := by decide +kernel
private theorem hst_Up_8_3_17_8 : statsWU 178 50 22 = (102718, 10387858, 3310114, 1259360032) := by decide +kernel
private def ivs_Up_8_3_17 : List AQInterval := [⟨0,209,3,2210199,2567094,6125411052,5889977348,0⟩,⟨0,211,3,2567095,2696213,0,0,0⟩,⟨0,214,3,2696214,2799607,0,0,0⟩,⟨8,174,2,2799608,3078089,5567797609,5485974718,0⟩,⟨8,177,2,3078090,3361896,0,0,0⟩,⟨4,190,2,3361897,3658210,7604743845,7501037520,0⟩,⟨1,187,2,3658211,4150741,10784694272,10660465826,0⟩,⟨1,192,2,4150742,4625259,0,0,0⟩,⟨0,168,0,4625260,4770000,0,0,0⟩]
private def mask_Up_8_3_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212629, 26088577, 9181332, 3799444041)
  | 1 => (169074, 18112866, 7069860, 2279620464)
  | 4 => (134865, 14813955, 4806756, 1947879495)
  | 8 => (102718, 10387858, 3310114, 1259360032)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_17 : checkProfileFor 3301 true 17 8 3 ivs_Up_8_3_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_17) (mask := mask_Up_8_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Up_8_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_17_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_17_4.symm | inr hi => subst hi; exact hst_Up_8_3_17_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_18_0 : statsWU 212 67 30 = (211451, 25837663, 9129159, 3745999359) := by decide +kernel
private theorem hst_Up_8_3_18_1 : statsWU 182 65 30 = (167958, 17908638, 7021810, 2242246740) := by decide +kernel
private theorem hst_Up_8_3_18_4 : statsWU 192 55 26 = (134055, 14657625, 4777227, 1917707805) := by decide +kernel
private theorem hst_Up_8_3_18_8 : statsWU 177 50 22 = (102051, 10269132, 3288126, 1238226804) := by decide +kernel
private def ivs_Up_8_3_18 : List AQInterval := [⟨0,211,3,2341270,2682004,0,0,0⟩,⟨0,213,3,2682005,2753631,0,0,0⟩,⟨8,173,2,2753632,3002977,5194299361,5113270867,0⟩,⟨8,176,2,3002978,3249177,2566297609,2485269115,0⟩,⟨4,189,2,3249178,3579757,7085745929,6983004314,0⟩,⟨1,186,2,3579758,3990591,16618191631,16491370775,0⟩,⟨1,191,2,3990592,4541830,794694272,673109846,0⟩,⟨0,218,2,4541831,4770000,5383120150,5230894867,0⟩]
private def mask_Up_8_3_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211451, 25837663, 9129159, 3745999359)
  | 1 => (167958, 17908638, 7021810, 2242246740)
  | 4 => (134055, 14657625, 4777227, 1917707805)
  | 8 => (102051, 10269132, 3288126, 1238226804)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_18 : checkProfileFor 3301 true 18 8 3 ivs_Up_8_3_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_18) (mask := mask_Up_8_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Up_8_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_18_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_18_4.symm | inr hi => subst hi; exact hst_Up_8_3_18_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_19_0 : statsWU 211 67 30 = (210273, 25587927, 9076986, 3693055327) := by decide +kernel
private theorem hst_Up_8_3_19_1 : statsWU 181 65 30 = (166842, 17705526, 6973760, 2205280356) := by decide +kernel
private theorem hst_Up_8_3_19_4 : statsWU 191 55 26 = (133245, 14502105, 4747698, 1887847965) := by decide +kernel
private theorem hst_Up_8_3_19_8 : statsWU 176 50 22 = (101384, 10151073, 3266138, 1217330361) := by decide +kernel
private def ivs_Up_8_3_19 : List AQInterval := [⟨0,214,3,2472341,2759828,0,0,0⟩,⟨8,173,2,2759829,2989187,5192799361,5111771264,0⟩,⟨8,176,2,2989188,3237878,2564797609,2483769512,0⟩,⟨4,189,2,3237879,3566957,7085745929,6983004314,0⟩,⟨1,186,2,3566958,3978782,16501191631,16374401741,0⟩,⟨1,191,2,3978783,4532596,740694272,619124138,0⟩,⟨0,218,2,4532597,4770000,5383120150,5230894867,0⟩]
private def mask_Up_8_3_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210273, 25587927, 9076986, 3693055327)
  | 1 => (166842, 17705526, 6973760, 2205280356)
  | 4 => (133245, 14502105, 4747698, 1887847965)
  | 8 => (101384, 10151073, 3266138, 1217330361)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_19 : checkProfileFor 3301 true 19 8 3 ivs_Up_8_3_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_19) (mask := mask_Up_8_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Up_8_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_19_4.symm | inr hi => subst hi; exact hst_Up_8_3_19_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_20_0 : statsWU 210 67 30 = (209095, 25339369, 9024813, 3640609589) := by decide +kernel
private theorem hst_Up_8_3_20_1 : statsWU 180 65 30 = (165726, 17503530, 6925710, 2168719080) := by decide +kernel
private theorem hst_Up_8_3_20_4 : statsWU 190 55 26 = (132435, 14347395, 4718169, 1858298355) := by decide +kernel
private theorem hst_Up_8_3_20_8 : statsWU 175 50 22 = (100717, 10033681, 3244150, 1196669369) := by decide +kernel
private def ivs_Up_8_3_20 : List AQInterval := [⟨0,216,3,2603412,2748191,0,0,0⟩,⟨8,173,2,2748192,2975675,5188299361,5107272455,0⟩,⟨8,176,2,2975676,3224579,2560297609,2479270703,0⟩,⟨4,189,2,3224580,3481436,11770241766,11664607609,0⟩,⟨1,185,2,3481437,3899496,15440694272,15315233538,0⟩,⟨1,190,2,3899497,4386920,6574191631,6450029087,0⟩,⟨0,216,2,4386921,4770000,10684120150,10530491869,0⟩]
private def mask_Up_8_3_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209095, 25339369, 9024813, 3640609589)
  | 1 => (165726, 17503530, 6925710, 2168719080)
  | 4 => (132435, 14347395, 4718169, 1858298355)
  | 8 => (100717, 10033681, 3244150, 1196669369)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_20 : checkProfileFor 3301 true 20 8 3 ivs_Up_8_3_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_20) (mask := mask_Up_8_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Up_8_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_20_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_20_4.symm | inr hi => subst hi; exact hst_Up_8_3_20_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_21_0 : statsWU 209 67 30 = (207917, 25091989, 8972640, 3588659789) := by decide +kernel
private theorem hst_Up_8_3_21_1 : statsWU 179 65 30 = (164610, 17302650, 6877660, 2132560680) := by decide +kernel
private theorem hst_Up_8_3_21_4 : statsWU 189 55 26 = (131625, 14193495, 4688640, 1829057355) := by decide +kernel
private theorem hst_Up_8_3_21_8 : statsWU 174 50 22 = (100050, 9916956, 3222162, 1176242494) := by decide +kernel
private def ivs_Up_8_3_21 : List AQInterval := [⟨0,218,3,2734483,2767269,0,0,0⟩,⟨8,174,2,2767270,3025648,5537797609,5455982658,0⟩,⟨8,176,2,3025649,3211556,2551297609,2470273085,0⟩,⟨4,189,2,3211557,3467781,11761241766,11655609991,0⟩,⟨1,185,2,3467782,3887235,15304194272,15178769665,0⟩,⟨1,189,2,3887236,4315822,5513694272,5390860884,0⟩,⟨0,215,2,4315823,4770000,9685123018,9532897735,0⟩]
private def mask_Up_8_3_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207917, 25091989, 8972640, 3588659789)
  | 1 => (164610, 17302650, 6877660, 2132560680)
  | 4 => (131625, 14193495, 4688640, 1829057355)
  | 8 => (100050, 9916956, 3222162, 1176242494)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_21 : checkProfileFor 3301 true 21 8 3 ivs_Up_8_3_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_21) (mask := mask_Up_8_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => subst hi; exact hyWU_273.symm)
    (by intro i hi; unfold mask_Up_8_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_21_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_21_4.symm | inr hi => subst hi; exact hst_Up_8_3_21_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_22_1 : statsWU 178 65 30 = (163494, 17102886, 6829610, 2096802924) := by decide +kernel
private theorem hst_Up_8_3_22_6 : statsWU 233 74 35 = (283680, 38123160, 13582590, 6074813400) := by decide +kernel
private theorem hst_Up_8_3_22_13 : statsWU 208 72 31 = (232512, 28210448, 10718448, 4029516400) := by decide +kernel
private def ivs_Up_8_3_22 : List AQInterval := [⟨6,237,3,2865554,3200389,11933211390,11616974688,0⟩,⟨6,240,3,3200390,3398470,0,0,0⟩,⟨6,243,3,3398471,3502295,0,0,0⟩,⟨1,185,2,3502296,3873399,15146694272,15021311350,0⟩,⟨1,189,2,3873400,4306069,5396694272,5273891850,0⟩,⟨13,215,2,4306070,4770000,17612584406,17442932014,0⟩]
private def mask_Up_8_3_22 (i : Nat) : Bool := (i == 1) || ((i == 6) || ((i == 13)))
private def pSt_Up_8_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163494, 17102886, 6829610, 2096802924)
  | 6 => (283680, 38123160, 13582590, 6074813400)
  | 13 => (232512, 28210448, 10718448, 4029516400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_22 : checkProfileFor 3301 true 22 8 3 ivs_Up_8_3_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_22) (mask := mask_Up_8_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_136.symm | inr hi => subst hi; exact hyWU_150.symm)
    (by intro i hi; unfold mask_Up_8_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_22_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_22_6.symm | inr hi => subst hi; exact hst_Up_8_3_22_13.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_23_1 : statsWU 177 65 30 = (162378, 16904238, 6781560, 2061443580) := by decide +kernel
private theorem hst_Up_8_3_23_4 : statsWU 187 55 26 = (130005, 13888125, 4629582, 1771494705) := by decide +kernel
private theorem hst_Up_8_3_23_6 : statsWU 232 74 35 = (282240, 37787640, 13511880, 5996637240) := by decide +kernel
private theorem hst_Up_8_3_23_13 : statsWU 207 72 31 = (231168, 27930896, 10654688, 3971369584) := by decide +kernel
private def ivs_Up_8_3_23 : List AQInterval := [⟨6,239,3,2996625,3336799,2583716484,2271976601,0⟩,⟨6,242,3,3336800,3457762,0,0,0⟩,⟨4,192,2,3457763,3778960,3953743845,3851003818,0⟩,⟨1,188,2,3778961,4227419,4357196927,4235723661,0⟩,⟨13,214,2,4227420,4745574,24772081224,24599270697,0⟩,⟨13,220,2,4745575,4770000,6791581224,6623529536,0⟩]
private def mask_Up_8_3_23 (i : Nat) : Bool := (i == 1) || ((i == 4) || ((i == 6) || ((i == 13))))
private def pSt_Up_8_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162378, 16904238, 6781560, 2061443580)
  | 4 => (130005, 13888125, 4629582, 1771494705)
  | 6 => (282240, 37787640, 13511880, 5996637240)
  | 13 => (231168, 27930896, 10654688, 3971369584)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_23 : checkProfileFor 3301 true 23 8 3 ivs_Up_8_3_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_23) (mask := mask_Up_8_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_136.symm | inr hi => subst hi; exact hyWU_150.symm)
    (by intro i hi; unfold mask_Up_8_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_23_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_23_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_23_6.symm | inr hi => subst hi; exact hst_Up_8_3_23_13.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_24_1 : statsWU 176 65 30 = (161262, 16706706, 6733510, 2026480416) := by decide +kernel
private theorem hst_Up_8_3_24_4 : statsWU 186 55 26 = (129195, 13736655, 4600053, 1743169815) := by decide +kernel
private theorem hst_Up_8_3_24_6 : statsWU 231 74 35 = (280800, 37453560, 13441170, 5919130680) := by decide +kernel
private theorem hst_Up_8_3_24_13 : statsWU 206 72 31 = (229824, 27652688, 10590928, 3913780528) := by decide +kernel
private def ivs_Up_8_3_24 : List AQInterval := [⟨6,242,3,3127696,3444073,0,0,0⟩,⟨4,192,2,3444074,3767353,3944743845,3842006200,0⟩,⟨1,188,2,3767354,4216110,4220696927,4099259788,0⟩,⟨13,214,2,4216111,4735138,24689581224,24516792532,0⟩,⟨13,220,2,4735139,4770000,6749581224,6581540652,0⟩]
private def mask_Up_8_3_24 (i : Nat) : Bool := (i == 1) || ((i == 4) || ((i == 6) || ((i == 13))))
private def pSt_Up_8_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161262, 16706706, 6733510, 2026480416)
  | 4 => (129195, 13736655, 4600053, 1743169815)
  | 6 => (280800, 37453560, 13441170, 5919130680)
  | 13 => (229824, 27652688, 10590928, 3913780528)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_24 : checkProfileFor 3301 true 24 8 3 ivs_Up_8_3_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_24) (mask := mask_Up_8_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_136.symm | inr hi => subst hi; exact hyWU_150.symm)
    (by intro i hi; unfold mask_Up_8_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_24_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_24_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_24_6.symm | inr hi => subst hi; exact hst_Up_8_3_24_13.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_25_1 : statsWU 175 65 30 = (160146, 16510290, 6685460, 1991911200) := by decide +kernel
private theorem hst_Up_8_3_25_4 : statsWU 185 55 26 = (128385, 13585995, 4570524, 1715147055) := by decide +kernel
private theorem hst_Up_8_3_25_6 : statsWU 230 74 35 = (279360, 37120920, 13370460, 5842290840) := by decide +kernel
private theorem hst_Up_8_3_25_13 : statsWU 205 72 31 = (228480, 27375824, 10527168, 3856746544) := by decide +kernel
private def ivs_Up_8_3_25 : List AQInterval := [⟨6,245,3,3258767,3484109,0,0,0⟩,⟨4,192,2,3484110,3754869,3929743845,3827010170,0⟩,⟨1,188,2,3754870,4128191,10571691631,10446471082,0⟩,⟨1,192,2,4128192,4543351,0,0,0⟩,⟨13,218,2,4543352,4770000,12676081224,12506472105,0⟩]
private def mask_Up_8_3_25 (i : Nat) : Bool := (i == 1) || ((i == 4) || ((i == 6) || ((i == 13))))
private def pSt_Up_8_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (160146, 16510290, 6685460, 1991911200)
  | 4 => (128385, 13585995, 4570524, 1715147055)
  | 6 => (279360, 37120920, 13370460, 5842290840)
  | 13 => (228480, 27375824, 10527168, 3856746544)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_25 : checkProfileFor 3301 true 25 8 3 ivs_Up_8_3_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_25) (mask := mask_Up_8_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_136.symm | inr hi => subst hi; exact hyWU_150.symm)
    (by intro i hi; unfold mask_Up_8_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_25_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_25_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_25_6.symm | inr hi => subst hi; exact hst_Up_8_3_25_13.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_26_1 : statsWU 174 65 30 = (159030, 16314990, 6637410, 1957733700) := by decide +kernel
private theorem hst_Up_8_3_26_4 : statsWU 184 55 26 = (127575, 13436145, 4540995, 1687424805) := by decide +kernel
private theorem hst_Up_8_3_26_6 : statsWU 229 74 35 = (277920, 36789720, 13299750, 5766114840) := by decide +kernel
private theorem hst_Up_8_3_26_13 : statsWU 204 72 31 = (227136, 27100304, 10463408, 3800264944) := by decide +kernel
private def ivs_Up_8_3_26 : List AQInterval := [⟨6,247,3,3389838,3476059,0,0,0⟩,⟨4,192,2,3476060,3741526,3907243845,3804516125,0⟩,⟨1,188,2,3741527,4116208,10315191631,10190038969,0⟩,⟨1,192,2,4116209,4525878,757191631,634568653,0⟩,⟨13,218,2,4525879,4770000,12593581224,12423993940,0⟩]
private def mask_Up_8_3_26 (i : Nat) : Bool := (i == 1) || ((i == 4) || ((i == 6) || ((i == 13))))
private def pSt_Up_8_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (159030, 16314990, 6637410, 1957733700)
  | 4 => (127575, 13436145, 4540995, 1687424805)
  | 6 => (277920, 36789720, 13299750, 5766114840)
  | 13 => (227136, 27100304, 10463408, 3800264944)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_26 : checkProfileFor 3301 true 26 8 3 ivs_Up_8_3_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_26) (mask := mask_Up_8_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_246.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_136.symm | inr hi => subst hi; exact hyWU_150.symm)
    (by intro i hi; unfold mask_Up_8_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_26_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_26_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_26_6.symm | inr hi => subst hi; exact hst_Up_8_3_26_13.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_27_0 : statsWU 203 67 30 = (200849, 23632447, 8659602, 3287243751) := by decide +kernel
private theorem hst_Up_8_3_27_1 : statsWU 173 65 30 = (157914, 16120806, 6589360, 1923945684) := by decide +kernel
private theorem hst_Up_8_3_27_4 : statsWU 183 55 26 = (126765, 13287105, 4511466, 1660001445) := by decide +kernel
private def ivs_Up_8_3_27 : List AQInterval := [⟨4,193,2,3520909,3787923,4360241766,4256568789,0⟩,⟨1,188,2,3787924,4179945,3679196927,3557903105,0⟩,⟨1,193,2,4179946,4584921,0,0,0⟩,⟨0,218,2,4584922,4770000,5299120150,5146917099,0⟩]
private def mask_Up_8_3_27 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4)))
private def pSt_Up_8_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200849, 23632447, 8659602, 3287243751)
  | 1 => (157914, 16120806, 6589360, 1923945684)
  | 4 => (126765, 13287105, 4511466, 1660001445)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_27 : checkProfileFor 3301 true 27 8 3 ivs_Up_8_3_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_27) (mask := mask_Up_8_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => subst hi; exact hyWU_246.symm)
    (by intro i hi; unfold mask_Up_8_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_27_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_3_27_1.symm | inr hi => subst hi; exact hst_Up_8_3_27_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_28_0 : statsWU 202 67 30 = (199671, 23393313, 8607429, 3238699549) := by decide +kernel
private theorem hst_Up_8_3_28_1 : statsWU 172 65 30 = (156798, 15927738, 6541310, 1890544920) := by decide +kernel
private def ivs_Up_8_3_28 : List AQInterval := [⟨1,188,2,3651980,4089520,9715191631,9590197769,0⟩,⟨1,192,2,4089521,4505160,271191631,148697281,0⟩,⟨0,218,2,4505161,4770000,5257120150,5104928215,0⟩]
private def mask_Up_8_3_28 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_8_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199671, 23393313, 8607429, 3238699549)
  | 1 => (156798, 15927738, 6541310, 1890544920)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_28 : checkProfileFor 3301 true 28 8 3 ivs_Up_8_3_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_28) (mask := mask_Up_8_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Up_8_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_28_0.symm | inr hi => subst hi; exact hst_Up_8_3_28_1.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_29_0 : statsWU 201 67 30 = (198493, 23155357, 8555256, 3190632437) := by decide +kernel
private theorem hst_Up_8_3_29_1 : statsWU 171 65 30 = (155682, 15735786, 6493260, 1857529176) := by decide +kernel
private def ivs_Up_8_3_29 : List AQInterval := [⟨1,190,2,3783051,4291287,4693191631,4569526925,0⟩,⟨0,215,2,4291288,4693442,16568617291,16412296556,0⟩,⟨0,220,2,4693443,4770000,0,0,0⟩]
private def mask_Up_8_3_29 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_8_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198493, 23155357, 8555256, 3190632437)
  | 1 => (155682, 15735786, 6493260, 1857529176)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_29 : checkProfileFor 3301 true 29 8 3 ivs_Up_8_3_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_29) (mask := mask_Up_8_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Up_8_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_29_0.symm | inr hi => subst hi; exact hst_Up_8_3_29_1.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_30_0 : statsWU 200 67 30 = (197315, 22918579, 8503083, 3143040059) := by decide +kernel
private theorem hst_Up_8_3_30_1 : statsWU 170 65 30 = (154566, 15544950, 6445210, 1824896220) := by decide +kernel
private def ivs_Up_8_3_30 : List AQInterval := [⟨1,192,2,3914122,4393420,5738686392,5612665094,0⟩,⟨0,216,2,4393421,4770000,10354120150,10200579209,0⟩]
private def mask_Up_8_3_30 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_8_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (197315, 22918579, 8503083, 3143040059)
  | 1 => (154566, 15544950, 6445210, 1824896220)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_30 : checkProfileFor 3301 true 30 8 3 ivs_Up_8_3_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_30) (mask := mask_Up_8_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Up_8_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_30_0.symm | inr hi => subst hi; exact hst_Up_8_3_30_1.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_31_0 : statsWU 199 67 30 = (196137, 22682979, 8450910, 3095920059) := by decide +kernel
private theorem hst_Up_8_3_31_1 : statsWU 169 65 30 = (153450, 15355230, 6397160, 1792643820) := by decide +kernel
private def ivs_Up_8_3_31 : List AQInterval := [⟨1,193,2,4045193,4525261,26689004,0,0⟩,⟨0,218,2,4525262,4770000,5053120150,4900982207,0⟩]
private def mask_Up_8_3_31 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_8_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (196137, 22682979, 8450910, 3095920059)
  | 1 => (153450, 15355230, 6397160, 1792643820)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_31 : checkProfileFor 3301 true 31 8 3 ivs_Up_8_3_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_31) (mask := mask_Up_8_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Up_8_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_31_0.symm | inr hi => subst hi; exact hst_Up_8_3_31_1.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_32_0 : statsWU 198 67 30 = (194959, 22448557, 8398737, 3049270081) := by decide +kernel
private theorem hst_Up_8_3_32_1 : statsWU 168 65 30 = (152334, 15166626, 6349110, 1760769744) := by decide +kernel
private def ivs_Up_8_3_32 : List AQInterval := [⟨1,195,2,4176264,4622250,0,0,0⟩,⟨0,219,2,4622251,4770000,5849617291,5696133518,0⟩]
private def mask_Up_8_3_32 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_8_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (194959, 22448557, 8398737, 3049270081)
  | 1 => (152334, 15166626, 6349110, 1760769744)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_32 : checkProfileFor 3301 true 32 8 3 ivs_Up_8_3_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_32) (mask := mask_Up_8_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_186.symm)
    (by intro i hi; unfold mask_Up_8_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_3_32_0.symm | inr hi => subst hi; exact hst_Up_8_3_32_1.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_33_0 : statsWU 197 67 30 = (193781, 22215313, 8346564, 3003087769) := by decide +kernel
private def ivs_Up_8_3_33 : List AQInterval := [⟨0,215,2,4307335,4723330,9139123018,8987042243,0⟩,⟨0,220,2,4723331,4770000,0,0,0⟩]
private def mask_Up_8_3_33 (i : Nat) : Bool := (i == 0)
private def pSt_Up_8_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (193781, 22215313, 8346564, 3003087769)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_33 : checkProfileFor 3301 true 33 8 3 ivs_Up_8_3_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_33) (mask := mask_Up_8_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Up_8_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_8_3_33_0.symm)
    (by decide +kernel)

private theorem hst_Up_8_3_34_0 : statsWU 196 67 30 = (192603, 21983247, 8294391, 2957370767) := by decide +kernel
private def ivs_Up_8_3_34 : List AQInterval := [⟨0,217,2,4438406,4770000,10676617291,10521855972,0⟩]
private def mask_Up_8_3_34 (i : Nat) : Bool := (i == 0)
private def pSt_Up_8_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (192603, 21983247, 8294391, 2957370767)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_3_34 : checkProfileFor 3301 true 34 8 3 ivs_Up_8_3_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_3) (ySt := yStLit) (pSt := pSt_Up_8_3_34) (mask := mask_Up_8_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Up_8_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_8_3_34_0.symm)
    (by decide +kernel)

theorem groupUp_8_3_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 8 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_Up_8_3_5, hpr_Up_8_3_5⟩
  | 6 => exact ⟨ivs_Up_8_3_6, hpr_Up_8_3_6⟩
  | 7 => exact ⟨ivs_Up_8_3_7, hpr_Up_8_3_7⟩
  | 8 => exact ⟨ivs_Up_8_3_8, hpr_Up_8_3_8⟩
  | 9 => exact ⟨ivs_Up_8_3_9, hpr_Up_8_3_9⟩
  | 10 => exact ⟨ivs_Up_8_3_10, hpr_Up_8_3_10⟩
  | 11 => exact ⟨ivs_Up_8_3_11, hpr_Up_8_3_11⟩
  | 12 => exact ⟨ivs_Up_8_3_12, hpr_Up_8_3_12⟩
  | 13 => exact ⟨ivs_Up_8_3_13, hpr_Up_8_3_13⟩
  | 14 => exact ⟨ivs_Up_8_3_14, hpr_Up_8_3_14⟩
  | 15 => exact ⟨ivs_Up_8_3_15, hpr_Up_8_3_15⟩
  | 16 => exact ⟨ivs_Up_8_3_16, hpr_Up_8_3_16⟩
  | 17 => exact ⟨ivs_Up_8_3_17, hpr_Up_8_3_17⟩
  | 18 => exact ⟨ivs_Up_8_3_18, hpr_Up_8_3_18⟩
  | 19 => exact ⟨ivs_Up_8_3_19, hpr_Up_8_3_19⟩
  | 20 => exact ⟨ivs_Up_8_3_20, hpr_Up_8_3_20⟩
  | 21 => exact ⟨ivs_Up_8_3_21, hpr_Up_8_3_21⟩
  | 22 => exact ⟨ivs_Up_8_3_22, hpr_Up_8_3_22⟩
  | 23 => exact ⟨ivs_Up_8_3_23, hpr_Up_8_3_23⟩
  | 24 => exact ⟨ivs_Up_8_3_24, hpr_Up_8_3_24⟩
  | 25 => exact ⟨ivs_Up_8_3_25, hpr_Up_8_3_25⟩
  | 26 => exact ⟨ivs_Up_8_3_26, hpr_Up_8_3_26⟩
  | 27 => exact ⟨ivs_Up_8_3_27, hpr_Up_8_3_27⟩
  | 28 => exact ⟨ivs_Up_8_3_28, hpr_Up_8_3_28⟩
  | 29 => exact ⟨ivs_Up_8_3_29, hpr_Up_8_3_29⟩
  | 30 => exact ⟨ivs_Up_8_3_30, hpr_Up_8_3_30⟩
  | 31 => exact ⟨ivs_Up_8_3_31, hpr_Up_8_3_31⟩
  | 32 => exact ⟨ivs_Up_8_3_32, hpr_Up_8_3_32⟩
  | 33 => exact ⟨ivs_Up_8_3_33, hpr_Up_8_3_33⟩
  | 34 => exact ⟨ivs_Up_8_3_34, hpr_Up_8_3_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
