import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Hi_4_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB157, yT157)
  | 1 => (yB165, yT165)
  | 3 => (yB184, yT184)
  | 4 => (yB226, yT226)
  | 8 => (yB253, yT253)
  | 12 => (yB175, yT175)
  | 64 => (yB200, yT200)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_4_1_3_0 : statsWU 227 71 32 = (254100, 33202840, 11638660, 5151569500) := by decide +kernel
private theorem hst_Hi_4_1_3_3 : statsWU 213 65 32 = (203643, 24892318, 8580869, 3620713822) := by decide +kernel
private theorem hst_Hi_4_1_3_4 : statsWU 207 59 28 = (165648, 19515840, 6336906, 2751900944) := by decide +kernel
private theorem hst_Hi_4_1_3_8 : statsWU 192 54 24 = (128650, 14036025, 4483450, 1835247275) := by decide +kernel
private def ivs_Hi_4_1_3 : List AQInterval := [⟨4,173,7,389909,552251,8648085349,8282679800,0⟩,⟨4,175,7,552252,606796,0,0,0⟩,⟨4,177,7,606797,652860,0,0,0⟩,⟨4,179,7,652861,694110,0,0,0⟩,⟨8,166,6,694111,750719,9294882388,9047230215,0⟩,⟨8,168,6,750720,830386,171903366,0,0⟩,⟨4,181,6,830387,895247,12101225321,11790474762,0⟩,⟨4,183,6,895248,945834,12899212906,12583322388,0⟩,⟨4,185,6,945835,1027482,1623737804,1320716041,0⟩,⟨4,188,6,1027483,1103868,2775719104,2464968545,0⟩,⟨0,211,7,1103869,1158175,0,0,0⟩,⟨3,197,6,1158176,1255624,4814064723,4441485384,0⟩,⟨0,168,0,1255625,4770000,0,0,0⟩]
private def mask_Hi_4_1_3 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_4_1_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (254100, 33202840, 11638660, 5151569500)
  | 3 => (203643, 24892318, 8580869, 3620713822)
  | 4 => (165648, 19515840, 6336906, 2751900944)
  | 8 => (128650, 14036025, 4483450, 1835247275)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_3 : checkProfileFor 0 true 3 4 1 ivs_Hi_4_1_3 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_3) (mask := mask_Hi_4_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_253.symm)
    (by intro i hi; unfold mask_Hi_4_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_3_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_3_4.symm | inr hi => subst hi; exact hst_Hi_4_1_3_8.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_4_0 : statsWU 226 71 32 = (252780, 32903200, 11576664, 5083551220) := by decide +kernel
private theorem hst_Hi_4_1_4_3 : statsWU 212 65 32 = (202521, 24653332, 8532436, 3569809804) := by decide +kernel
private theorem hst_Hi_4_1_4_4 : statsWU 206 59 28 = (164720, 19323744, 6300598, 2712137072) := by decide +kernel
private theorem hst_Hi_4_1_4_8 : statsWU 191 54 24 = (127875, 13887225, 4455825, 1806677675) := by decide +kernel
private def ivs_Hi_4_1_4 : List AQInterval := [⟨4,178,7,520980,625327,9444549540,9064717011,0⟩,⟨4,178,7,625328,668092,0,0,0⟩,⟨4,180,7,668093,705458,0,0,0⟩,⟨8,166,6,705459,742825,9236382388,8988745698,0⟩,⟨8,168,6,742826,824285,167403366,0,0⟩,⟨4,181,6,824286,887898,12074225321,11763481908,0⟩,⟨4,183,6,887899,938575,12840712906,12524837871,0⟩,⟨4,185,6,938576,1021435,1619237804,1316217232,0⟩,⟨4,188,6,1021436,1098050,2748719104,2437975691,0⟩,⟨0,211,7,1098051,1150171,0,0,0⟩,⟨3,196,6,1150172,1221753,4136072125,3766610824,0⟩,⟨3,199,6,1221754,1298471,6044049996,5665298498,0⟩,⟨3,201,6,1298472,1356047,0,0,0⟩,⟨0,213,6,1356048,1440378,17059851912,16599545498,0⟩,⟨0,168,0,1440379,4770000,0,0,0⟩]
private def mask_Hi_4_1_4 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_4_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (252780, 32903200, 11576664, 5083551220)
  | 3 => (202521, 24653332, 8532436, 3569809804)
  | 4 => (164720, 19323744, 6300598, 2712137072)
  | 8 => (127875, 13887225, 4455825, 1806677675)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_4 : checkProfileFor 0 true 4 4 1 ivs_Hi_4_1_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_4) (mask := mask_Hi_4_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_253.symm)
    (by intro i hi; unfold mask_Hi_4_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_4_4.symm | inr hi => subst hi; exact hst_Hi_4_1_4_8.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_5_0 : statsWU 225 71 32 = (251460, 32604880, 11514668, 5016130900) := by decide +kernel
private theorem hst_Hi_4_1_5_3 : statsWU 211 65 32 = (201399, 24415468, 8484003, 3519382636) := by decide +kernel
private theorem hst_Hi_4_1_5_4 : statsWU 205 59 28 = (163792, 19132576, 6264290, 2672756464) := by decide +kernel
private theorem hst_Hi_4_1_5_8 : statsWU 190 54 24 = (127100, 13739200, 4428200, 1778404900) := by decide +kernel
private def ivs_Hi_4_1_5 : List AQInterval := [⟨4,183,7,652051,717306,0,0,0⟩,⟨8,167,6,717307,784797,0,0,0⟩,⟨8,169,6,784798,845773,380398100,141342962,0⟩,⟨4,182,6,845774,906903,12393719104,12080422981,0⟩,⟨4,184,6,906904,985195,1268244066,967802406,0⟩,⟨4,186,6,985196,1042861,1964231555,1658638820,0⟩,⟨4,188,6,1042862,1092324,2708219104,2397486410,0⟩,⟨4,190,6,1092325,1139373,0,0,0⟩,⟨3,196,6,1139374,1214025,4077572125,3708126307,0⟩,⟨3,198,6,1214026,1267598,5288057346,4912423886,0⟩,⟨3,200,6,1267599,1323474,0,0,0⟩,⟨0,212,6,1323475,1401948,16060860486,15604222352,0⟩,⟨0,215,6,1401949,1488179,18792334853,18324797481,0⟩,⟨0,218,6,1488180,1602075,2280360486,1827369591,0⟩,⟨0,221,6,1602076,1677378,5095834853,4631922488,0⟩,⟨0,168,0,1677379,4770000,0,0,0⟩]
private def mask_Hi_4_1_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_4_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (251460, 32604880, 11514668, 5016130900)
  | 3 => (201399, 24415468, 8484003, 3519382636)
  | 4 => (163792, 19132576, 6264290, 2672756464)
  | 8 => (127100, 13739200, 4428200, 1778404900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_5 : checkProfileFor 0 true 5 4 1 ivs_Hi_4_1_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_5) (mask := mask_Hi_4_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_253.symm)
    (by intro i hi; unfold mask_Hi_4_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_5_4.symm | inr hi => subst hi; exact hst_Hi_4_1_5_8.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_6_0 : statsWU 224 71 32 = (250140, 32307880, 11452672, 4949305900) := by decide +kernel
private theorem hst_Hi_4_1_6_1 : statsWU 194 69 32 = (201267, 22862510, 8939062, 3050198668) := by decide +kernel
private theorem hst_Hi_4_1_6_3 : statsWU 210 65 32 = (200277, 24178726, 8435570, 3469430074) := by decide +kernel
private theorem hst_Hi_4_1_6_4 : statsWU 204 59 28 = (162864, 18942336, 6227982, 2633757264) := by decide +kernel
private theorem hst_Hi_4_1_6_8 : statsWU 189 54 24 = (126325, 13591950, 4400575, 1750427400) := by decide +kernel
private def ivs_Hi_4_1_6 : List AQInterval := [⟨8,171,6,783122,885655,792887609,549558369,0⟩,⟨4,183,6,885656,923396,12657712906,12341886305,0⟩,⟨4,184,6,923397,977218,1259244066,958804788,0⟩,⟨4,186,6,977219,1035952,1937231555,1631645966,0⟩,⟨4,188,6,1035953,1085085,2649719104,2339001893,0⟩,⟨4,190,6,1085086,1131130,0,0,0⟩,⟨3,196,6,1131131,1206350,3998072125,3628647348,0⟩,⟨3,198,6,1206351,1260230,5156057346,4780458822,0⟩,⟨3,200,6,1260231,1314933,0,0,0⟩,⟨0,212,6,1314934,1393676,15957360486,15500749745,0⟩,⟨0,215,6,1393677,1480551,18594334853,18126849885,0⟩,⟨0,217,6,1480552,1567148,1321869087,872546472,0⟩,⟨0,220,6,1567149,1647622,4006843367,3546599282,0⟩,⟨0,223,6,1647623,1725471,0,0,0⟩,⟨1,194,5,1725472,1844277,9795732405,9488404383,0⟩,⟨0,168,0,1844278,4770000,0,0,0⟩]
private def mask_Hi_4_1_6 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Hi_4_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (250140, 32307880, 11452672, 4949305900)
  | 1 => (201267, 22862510, 8939062, 3050198668)
  | 3 => (200277, 24178726, 8435570, 3469430074)
  | 4 => (162864, 18942336, 6227982, 2633757264)
  | 8 => (126325, 13591950, 4400575, 1750427400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_6 : checkProfileFor 0 true 6 4 1 ivs_Hi_4_1_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_6) (mask := mask_Hi_4_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_253.symm)
    (by intro i hi; unfold mask_Hi_4_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_6_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_6_4.symm | inr hi => subst hi; exact hst_Hi_4_1_6_8.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_7_0 : statsWU 223 71 32 = (248820, 32012200, 11390676, 4883073580) := by decide +kernel
private theorem hst_Hi_4_1_7_1 : statsWU 193 69 32 = (200013, 22619234, 8881719, 3003003124) := by decide +kernel
private theorem hst_Hi_4_1_7_3 : statsWU 209 65 32 = (199155, 23943106, 8387137, 3419949874) := by decide +kernel
private theorem hst_Hi_4_1_7_4 : statsWU 203 59 28 = (161936, 18753024, 6191674, 2595137616) := by decide +kernel
private def ivs_Hi_4_1_7 : List AQInterval := [⟨4,186,6,914193,1028265,1896731555,1591156685,0⟩,⟨4,188,6,1028266,1077660,2570219104,2259522934,0⟩,⟨4,189,6,1077661,1101334,0,0,0⟩,⟨4,190,6,1101335,1122949,0,0,0⟩,⟨3,195,6,1122950,1163566,3354579550,2988272811,0⟩,⟨3,197,6,1163567,1225289,4440564723,4068084237,0⟩,⟨3,199,6,1225290,1274998,5550549996,5171929111,0⟩,⟨3,201,6,1274999,1330397,0,0,0⟩,⟨0,212,6,1330398,1382390,15825360486,15368784681,0⟩,⟨0,214,6,1382391,1445880,17505343367,17041526679,0⟩,⟨0,216,6,1445881,1529516,400877713,0,0⟩,⟨0,219,6,1529517,1616118,2964351912,2507776107,0⟩,⟨0,222,6,1616119,1694286,0,0,0⟩,⟨1,193,5,1694287,1803419,8438239024,8133898030,0⟩,⟨1,196,5,1803420,1923195,0,0,0⟩,⟨1,200,5,1923196,2063634,0,0,0⟩,⟨0,168,0,2063635,4770000,0,0,0⟩]
private def mask_Hi_4_1_7 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_4_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (248820, 32012200, 11390676, 4883073580)
  | 1 => (200013, 22619234, 8881719, 3003003124)
  | 3 => (199155, 23943106, 8387137, 3419949874)
  | 4 => (161936, 18753024, 6191674, 2595137616)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_7 : checkProfileFor 0 true 7 4 1 ivs_Hi_4_1_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_7) (mask := mask_Hi_4_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => subst hi; exact hyWU_226.symm)
    (by intro i hi; unfold mask_Hi_4_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_7_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_7_3.symm | inr hi => subst hi; exact hst_Hi_4_1_7_4.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_8_0 : statsWU 222 71 32 = (247500, 31717840, 11328680, 4817431300) := by decide +kernel
private theorem hst_Hi_4_1_8_1 : statsWU 192 69 32 = (198759, 22377212, 8824376, 2956292878) := by decide +kernel
private theorem hst_Hi_4_1_8_3 : statsWU 208 65 32 = (198033, 23708608, 8338704, 3370939792) := by decide +kernel
private theorem hst_Hi_4_1_8_4 : statsWU 202 59 28 = (161008, 18564640, 6155366, 2556895664) := by decide +kernel
private theorem hst_Hi_4_1_8_8 : statsWU 187 54 24 = (124775, 13299775, 4345325, 1695352025) := by decide +kernel
private def ivs_Hi_4_1_8 : List AQInterval := [⟨4,191,6,1045264,1106195,3411700575,3093425675,0⟩,⟨4,191,6,1106196,1121767,0,0,0⟩,⟨3,195,6,1121768,1146134,3251079550,2884800204,0⟩,⟨3,196,6,1146135,1184909,3762572125,3393209677,0⟩,⟨3,197,6,1184910,1214565,4277064723,3904627510,0⟩,⟨3,198,6,1214566,1241106,4794557346,4419054499,0⟩,⟨3,199,6,1241107,1264839,5313549996,4934991837,0⟩,⟨3,200,6,1264840,1293325,0,0,0⟩,⟨3,201,6,1293326,1317388,0,0,0⟩,⟨8,179,5,1317389,1362216,704500605,506054200,0⟩,⟨0,213,6,1362217,1404796,16462851912,16002703504,0⟩,⟨0,215,6,1404797,1463785,18078334853,17610986453,0⟩,⟨0,217,6,1463786,1552805,1138869087,689594906,0⟩,⟨0,220,6,1552806,1635322,3645343367,3185194959,0⟩,⟨0,223,6,1635323,1711839,0,0,0⟩,⟨1,194,5,1711840,1829998,9158232405,8851073108,0⟩,⟨1,197,5,1829999,1951927,0,0,0⟩,⟨1,201,5,1951928,2088834,360719274,50675375,0⟩,⟨0,226,5,2088835,2235162,8654039685,8270503940,0⟩,⟨0,168,0,2235163,4770000,0,0,0⟩]
private def mask_Hi_4_1_8 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Hi_4_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (247500, 31717840, 11328680, 4817431300)
  | 1 => (198759, 22377212, 8824376, 2956292878)
  | 3 => (198033, 23708608, 8338704, 3370939792)
  | 4 => (161008, 18564640, 6155366, 2556895664)
  | 8 => (124775, 13299775, 4345325, 1695352025)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_8 : checkProfileFor 0 true 8 4 1 ivs_Hi_4_1_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_8) (mask := mask_Hi_4_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_253.symm)
    (by intro i hi; unfold mask_Hi_4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_8_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_8_4.symm | inr hi => subst hi; exact hst_Hi_4_1_8_8.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_9_0 : statsWU 221 71 32 = (246180, 31424800, 11266684, 4752376420) := by decide +kernel
private theorem hst_Hi_4_1_9_1 : statsWU 191 69 32 = (197505, 22136444, 8767033, 2910065422) := by decide +kernel
private theorem hst_Hi_4_1_9_3 : statsWU 207 65 32 = (196911, 23475232, 8290271, 3322397584) := by decide +kernel
private theorem hst_Hi_4_1_9_64 : statsWU 221 63 28 = (198882, 25015980, 8089956, 3765674418) := by decide +kernel
private def ivs_Hi_4_1_9 : List AQInterval := [⟨64,209,6,1176335,1264758,9948538481,9564182137,0⟩,⟨64,210,6,1264759,1304238,0,0,0⟩,⟨64,212,6,1304239,1361441,0,0,0⟩,⟨64,214,6,1361442,1410967,0,0,0⟩,⟨0,215,6,1410968,1453059,17754334853,17287072205,0⟩,⟨0,216,6,1453060,1511607,217877713,0,0⟩,⟨0,218,6,1511608,1574206,1801860486,1348996234,0⟩,⟨0,220,6,1574207,1627558,3408343367,2948257685,0⟩,⟨0,222,6,1627559,1679273,0,0,0⟩,⟨3,204,5,1679274,1766348,5894229854,5586921682,0⟩,⟨1,195,5,1766349,1853530,9744725821,9434797449,0⟩,⟨1,198,5,1853531,1979166,0,0,0⟩,⟨1,202,5,1979167,2109928,0,0,0⟩,⟨0,226,5,2109929,2229404,8555039685,8171530142,0⟩,⟨1,196,4,2229405,2474775,17702388558,17454960690,0⟩,⟨0,168,0,2474776,4770000,0,0,0⟩]
private def mask_Hi_4_1_9 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 64))))
private def pSt_Hi_4_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (246180, 31424800, 11266684, 4752376420)
  | 1 => (197505, 22136444, 8767033, 2910065422)
  | 3 => (196911, 23475232, 8290271, 3322397584)
  | 64 => (198882, 25015980, 8089956, 3765674418)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_9 : checkProfileFor 0 true 9 4 1 ivs_Hi_4_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_9) (mask := mask_Hi_4_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => subst hi; exact hyWU_200.symm)
    (by intro i hi; unfold mask_Hi_4_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_9_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_9_3.symm | inr hi => subst hi; exact hst_Hi_4_1_9_64.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_10_0 : statsWU 220 71 32 = (244860, 31133080, 11204688, 4687906300) := by decide +kernel
private theorem hst_Hi_4_1_10_1 : statsWU 190 69 32 = (196251, 21896930, 8709690, 2864318248) := by decide +kernel
private theorem hst_Hi_4_1_10_3 : statsWU 206 65 32 = (195789, 23242978, 8241838, 3274321006) := by decide +kernel
private theorem hst_Hi_4_1_10_64 : statsWU 220 63 28 = (197838, 24785256, 8046514, 3714684414) := by decide +kernel
private def ivs_Hi_4_1_10 : List AQInterval := [⟨64,214,6,1307406,1399714,0,0,0⟩,⟨0,215,6,1399715,1437148,17380834853,16913671058,0⟩,⟨0,216,6,1437149,1498883,85877713,0,0⟩,⟨0,218,6,1498884,1565951,1603860486,1151048638,0⟩,⟨0,220,6,1565952,1619644,3129343367,2669331527,0⟩,⟨0,222,6,1619645,1670546,0,0,0⟩,⟨3,204,5,1670547,1758197,5817729854,5510441929,0⟩,⟨1,195,5,1758198,1844268,9255725821,8945926871,0⟩,⟨1,198,5,1844269,1970368,0,0,0⟩,⟨1,201,5,1970369,2070601,0,0,0⟩,⟨0,225,5,2070602,2193246,7376046819,6995681516,0⟩,⟨0,229,5,2193247,2333783,0,0,0⟩,⟨1,198,4,2333784,2586989,5816399202,5576342830,0⟩,⟨0,168,0,2586990,4770000,0,0,0⟩]
private def mask_Hi_4_1_10 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 64))))
private def pSt_Hi_4_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (244860, 31133080, 11204688, 4687906300)
  | 1 => (196251, 21896930, 8709690, 2864318248)
  | 3 => (195789, 23242978, 8241838, 3274321006)
  | 64 => (197838, 24785256, 8046514, 3714684414)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_10 : checkProfileFor 0 true 10 4 1 ivs_Hi_4_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_10) (mask := mask_Hi_4_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => subst hi; exact hyWU_200.symm)
    (by intro i hi; unfold mask_Hi_4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_10_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_10_3.symm | inr hi => subst hi; exact hst_Hi_4_1_10_64.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_11_0 : statsWU 219 71 32 = (243540, 30842680, 11142692, 4624018300) := by decide +kernel
private theorem hst_Hi_4_1_11_1 : statsWU 189 69 32 = (194997, 21658670, 8652347, 2819048848) := by decide +kernel
private theorem hst_Hi_4_1_11_3 : statsWU 205 65 32 = (194667, 23011846, 8193405, 3226707814) := by decide +kernel
private theorem hst_Hi_4_1_11_12 : statsWU 199 67 30 = (196137, 22682979, 8450910, 3095920059) := by decide +kernel
private def ivs_Hi_4_1_11 : List AQInterval := [⟨0,218,6,1438477,1554936,1366860486,914111364,0⟩,⟨0,220,6,1554937,1610222,2805343367,2345417279,0⟩,⟨0,222,6,1610223,1654718,4233326372,3766275325,0⟩,⟨3,204,5,1654719,1748536,5718729854,5411468131,0⟩,⟨3,206,5,1748537,1815903,7130217516,6817684030,0⟩,⟨12,204,5,1815904,1927153,0,0,0⟩,⟨1,200,5,1927154,2027523,0,0,0⟩,⟨0,224,5,2027524,2154236,6231553976,5854332913,0⟩,⟨0,228,5,2154237,2294651,0,0,0⟩,⟨1,197,4,2294652,2496337,18389383276,18139676628,0⟩,⟨1,202,4,2496338,2730294,10509878023,10260171375,0⟩,⟨0,168,0,2730295,4770000,0,0,0⟩]
private def mask_Hi_4_1_11 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 12))))
private def pSt_Hi_4_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (243540, 30842680, 11142692, 4624018300)
  | 1 => (194997, 21658670, 8652347, 2819048848)
  | 3 => (194667, 23011846, 8193405, 3226707814)
  | 12 => (196137, 22682979, 8450910, 3095920059)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_11 : checkProfileFor 0 true 11 4 1 ivs_Hi_4_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_11) (mask := mask_Hi_4_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Hi_4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_11_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_11_3.symm | inr hi => subst hi; exact hst_Hi_4_1_11_12.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_12_0 : statsWU 218 71 32 = (242220, 30553600, 11080696, 4560709780) := by decide +kernel
private theorem hst_Hi_4_1_12_1 : statsWU 188 69 32 = (193743, 21421664, 8595004, 2774254714) := by decide +kernel
private theorem hst_Hi_4_1_12_3 : statsWU 204 65 32 = (193545, 22781836, 8144972, 3179555764) := by decide +kernel
private theorem hst_Hi_4_1_12_12 : statsWU 198 67 30 = (194959, 22448557, 8398737, 3049270081) := by decide +kernel
private def ivs_Hi_4_1_12 : List AQInterval := [⟨0,223,6,1569548,1656380,4401317926,3930869353,0⟩,⟨3,204,5,1656381,1737387,5594229854,5287001082,0⟩,⟨3,206,5,1737388,1806272,6945717516,6633232861,0⟩,⟨3,208,5,1806273,1882990,0,0,0⟩,⟨12,206,5,1882991,1990875,636723791,328400093,0⟩,⟨0,223,5,1990876,2111910,5120061155,4745984332,0⟩,⟨0,227,5,2111911,2240050,9090532576,8704059031,0⟩,⟨1,196,4,2240051,2452506,16907388558,16660171100,0⟩,⟨1,201,4,2452507,2690631,8984383276,8737165818,0⟩,⟨1,206,4,2690632,2918510,0,0,0⟩,⟨0,168,0,2918511,4770000,0,0,0⟩]
private def mask_Hi_4_1_12 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 12))))
private def pSt_Hi_4_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (242220, 30553600, 11080696, 4560709780)
  | 1 => (193743, 21421664, 8595004, 2774254714)
  | 3 => (193545, 22781836, 8144972, 3179555764)
  | 12 => (194959, 22448557, 8398737, 3049270081)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_12 : checkProfileFor 0 true 12 4 1 ivs_Hi_4_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_12) (mask := mask_Hi_4_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Hi_4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_12_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_12_3.symm | inr hi => subst hi; exact hst_Hi_4_1_12_12.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_13_0 : statsWU 217 71 32 = (240900, 30265840, 11018700, 4497978100) := by decide +kernel
private theorem hst_Hi_4_1_13_1 : statsWU 187 69 32 = (192489, 21185912, 8537661, 2729933338) := by decide +kernel
private theorem hst_Hi_4_1_13_3 : statsWU 203 65 32 = (192423, 22552948, 8096539, 3132862612) := by decide +kernel
private theorem hst_Hi_4_1_13_12 : statsWU 197 67 30 = (193781, 22215313, 8346564, 3003087769) := by decide +kernel
private def ivs_Hi_4_1_13 : List AQInterval := [⟨3,206,5,1700619,1795655,6726717516,6414290823,0⟩,⟨3,208,5,1795656,1873029,0,0,0⟩,⟨12,206,5,1873030,1982123,339723791,31478699,0⟩,⟨0,223,5,1982124,2104142,4995561155,4621517283,0⟩,⟨0,226,5,2104143,2204334,7874039685,7490710380,0⟩,⟨1,195,4,2204335,2404151,15465893867,15221165599,0⟩,⟨1,199,4,2404152,2609952,6362393867,6120074992,0⟩,⟨1,204,4,2609953,2833910,0,0,0⟩,⟨1,209,4,2833911,3016421,0,0,0⟩,⟨1,196,3,3016422,3414966,30623539429,30432587590,0⟩,⟨0,169,0,3414967,4770000,0,0,0⟩]
private def mask_Hi_4_1_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 12))))
private def pSt_Hi_4_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (240900, 30265840, 11018700, 4497978100)
  | 1 => (192489, 21185912, 8537661, 2729933338)
  | 3 => (192423, 22552948, 8096539, 3132862612)
  | 12 => (193781, 22215313, 8346564, 3003087769)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_13 : checkProfileFor 0 true 13 4 1 ivs_Hi_4_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_13) (mask := mask_Hi_4_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Hi_4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_13_3.symm | inr hi => subst hi; exact hst_Hi_4_1_13_12.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_14_0 : statsWU 216 71 32 = (239580, 29979400, 10956704, 4435820620) := by decide +kernel
private theorem hst_Hi_4_1_14_1 : statsWU 186 69 32 = (191235, 20951414, 8480318, 2686082212) := by decide +kernel
private theorem hst_Hi_4_1_14_12 : statsWU 196 67 30 = (192603, 21983247, 8294391, 2957370767) := by decide +kernel
private def ivs_Hi_4_1_14 : List AQInterval := [⟨12,206,5,1831690,1970561,0,0,0⟩,⟨12,208,5,1970562,2029758,1425711155,1112162143,0⟩,⟨0,224,5,2029759,2132098,5769553976,5392455189,0⟩,⟨0,227,5,2132099,2226904,8537032576,8150705524,0⟩,⟨1,195,4,2226905,2396662,15123893867,14879256115,0⟩,⟨1,199,4,2396663,2603572,6060893867,5818654789,0⟩,⟨1,204,4,2603573,2827039,0,0,0⟩,⟨1,209,4,2827040,3009550,0,0,0⟩,⟨1,196,3,3009551,3387309,30427039429,30236139597,0⟩,⟨0,168,0,3387310,4770000,0,0,0⟩]
private def mask_Hi_4_1_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Hi_4_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (239580, 29979400, 10956704, 4435820620)
  | 1 => (191235, 20951414, 8480318, 2686082212)
  | 12 => (192603, 21983247, 8294391, 2957370767)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_14 : checkProfileFor 0 true 14 4 1 ivs_Hi_4_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_14) (mask := mask_Hi_4_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Hi_4_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_14_1.symm | inr hi => subst hi; exact hst_Hi_4_1_14_12.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_15_0 : statsWU 215 71 32 = (238260, 29694280, 10894708, 4374234700) := by decide +kernel
private theorem hst_Hi_4_1_15_1 : statsWU 185 69 32 = (189981, 20718170, 8422975, 2642698828) := by decide +kernel
private theorem hst_Hi_4_1_15_12 : statsWU 195 67 30 = (191425, 21752359, 8242218, 2912116719) := by decide +kernel
private def ivs_Hi_4_1_15 : List AQInterval := [⟨12,209,5,1962761,2041570,1583204881,1267123406,0⟩,⟨0,225,5,2041571,2157628,6438546819,6058429641,0⟩,⟨0,228,5,2157629,2265074,0,0,0⟩,⟨1,196,4,2265075,2430895,15752388558,15505476790,0⟩,⟨1,200,4,2430896,2636303,6776388558,6531852438,0⟩,⟨1,205,4,2636304,2859797,0,0,0⟩,⟨1,210,4,2859798,3035354,0,0,0⟩,⟨1,196,3,3035355,3372699,30202039429,30011199147,0⟩,⟨1,202,3,3372700,3782938,15575539429,15388570294,0⟩,⟨0,169,0,3782939,4770000,0,0,0⟩]
private def mask_Hi_4_1_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Hi_4_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (238260, 29694280, 10894708, 4374234700)
  | 1 => (189981, 20718170, 8422975, 2642698828)
  | 12 => (191425, 21752359, 8242218, 2912116719)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_15 : checkProfileFor 0 true 15 4 1 ivs_Hi_4_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_15) (mask := mask_Hi_4_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Hi_4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_1_15_1.symm | inr hi => subst hi; exact hst_Hi_4_1_15_12.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_16_0 : statsWU 214 71 32 = (236940, 29410480, 10832712, 4313217700) := by decide +kernel
private theorem hst_Hi_4_1_16_1 : statsWU 184 69 32 = (188727, 20486180, 8365632, 2599780678) := by decide +kernel
private def ivs_Hi_4_1_16 : List AQInterval := [⟨0,226,5,2093832,2180798,6980039685,6596946992,0⟩,⟨0,229,5,2180799,2288884,0,0,0⟩,⟨1,197,4,2288885,2462952,16230883276,15981747911,0⟩,⟨1,201,4,2462953,2667173,7352383276,7105597754,0⟩,⟨1,206,4,2667174,2890867,0,0,0⟩,⟨0,232,4,2890868,3127192,2391746044,2091792297,0⟩,⟨1,198,3,3127193,3530055,21337043401,21150126273,0⟩,⟨1,204,3,3530056,3924310,6655043401,6472012109,0⟩,⟨0,169,0,3924311,4770000,0,0,0⟩]
private def mask_Hi_4_1_16 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (236940, 29410480, 10832712, 4313217700)
  | 1 => (188727, 20486180, 8365632, 2599780678)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_16 : checkProfileFor 0 true 16 4 1 ivs_Hi_4_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_16) (mask := mask_Hi_4_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Hi_4_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_16_0.symm | inr hi => subst hi; exact hst_Hi_4_1_16_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_17_0 : statsWU 213 71 32 = (235620, 29128000, 10770716, 4252766980) := by decide +kernel
private theorem hst_Hi_4_1_17_1 : statsWU 183 69 32 = (187473, 20255444, 8308289, 2557325254) := by decide +kernel
private def ivs_Hi_4_1_17 : List AQInterval := [⟨1,195,4,2224903,2369401,13833893867,13589597535,0⟩,⟨1,199,4,2369402,2583333,4905893867,4663960479,0⟩,⟨1,204,4,2583334,2803049,0,0,0⟩,⟨1,209,4,2803050,2986041,0,0,0⟩,⟨1,195,3,2986042,3312665,28379543401,28190762358,0⟩,⟨1,201,3,3312666,3725864,13813043401,13628117625,0⟩,⟨1,208,3,3725865,4150993,527539429,344552998,0⟩,⟨0,169,0,4150994,4770000,0,0,0⟩]
private def mask_Hi_4_1_17 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (235620, 29128000, 10770716, 4252766980)
  | 1 => (187473, 20255444, 8308289, 2557325254)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_17 : checkProfileFor 0 true 17 4 1 ivs_Hi_4_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_17) (mask := mask_Hi_4_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Hi_4_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_17_0.symm | inr hi => subst hi; exact hst_Hi_4_1_17_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_18_0 : statsWU 212 71 32 = (234300, 28846840, 10708720, 4192879900) := by decide +kernel
private theorem hst_Hi_4_1_18_1 : statsWU 182 69 32 = (186219, 20025962, 8250946, 2515330048) := by decide +kernel
private def ivs_Hi_4_1_18 : List AQInterval := [⟨1,198,4,2355974,2531719,3503399202,3263955004,0⟩,⟨1,202,4,2531720,2712381,0,0,0⟩,⟨1,207,4,2712382,2908464,0,0,0⟩,⟨0,232,4,2908465,3115814,2186246044,1886346686,0⟩,⟨1,197,3,3115815,3469927,19576047393,19391181167,0⟩,⟨1,203,3,3469928,3869338,4949547393,4768552314,0⟩,⟨1,211,3,3869339,4284748,0,0,0⟩,⟨0,169,0,4284749,4770000,0,0,0⟩]
private def mask_Hi_4_1_18 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (234300, 28846840, 10708720, 4192879900)
  | 1 => (186219, 20025962, 8250946, 2515330048)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_18 : checkProfileFor 0 true 18 4 1 ivs_Hi_4_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_18) (mask := mask_Hi_4_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Hi_4_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_18_0.symm | inr hi => subst hi; exact hst_Hi_4_1_18_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_19_0 : statsWU 211 71 32 = (232980, 28567000, 10646724, 4133553820) := by decide +kernel
private theorem hst_Hi_4_1_19_1 : statsWU 181 69 32 = (184965, 19797734, 8193603, 2473792552) := by decide +kernel
private def ivs_Hi_4_1_19 : List AQInterval := [⟨1,201,4,2487045,2645250,5612383276,5366058274,0⟩,⟨1,205,4,2645251,2822385,0,0,0⟩,⟨1,209,4,2822386,2967093,0,0,0⟩,⟨0,233,4,2967094,3147365,3177740309,2875301739,0⟩,⟨1,198,3,3147366,3513911,20566043401,20379330331,0⟩,⟨1,204,3,3513912,3909808,6064043401,5881168527,0⟩,⟨1,211,3,3909809,4278985,0,0,0⟩,⟨0,168,0,4278986,4770000,0,0,0⟩]
private def mask_Hi_4_1_19 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (232980, 28567000, 10646724, 4133553820)
  | 1 => (184965, 19797734, 8193603, 2473792552)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_19 : checkProfileFor 0 true 19 4 1 ivs_Hi_4_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_19) (mask := mask_Hi_4_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Hi_4_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_19_0.symm | inr hi => subst hi; exact hst_Hi_4_1_19_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_20_0 : statsWU 210 71 32 = (231660, 28288480, 10584728, 4074786100) := by decide +kernel
private theorem hst_Hi_4_1_20_1 : statsWU 180 69 32 = (183711, 19570760, 8136260, 2432710258) := by decide +kernel
private def ivs_Hi_4_1_20 : List AQInterval := [⟨1,206,4,2618116,2847059,0,0,0⟩,⟨0,231,4,2847060,3020958,14763728894,14453692141,0⟩,⟨1,196,3,3020959,3343089,28570039429,28379631083,0⟩,⟨1,201,3,3343090,3710907,13042043401,12857321683,0⟩,⟨1,208,3,3710908,4135620,0,0,0⟩,⟨1,191,2,4135621,4770000,37181699595,37052597974,0⟩]
private def mask_Hi_4_1_20 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (231660, 28288480, 10584728, 4074786100)
  | 1 => (183711, 19570760, 8136260, 2432710258)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_20 : checkProfileFor 0 true 20 4 1 ivs_Hi_4_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_20) (mask := mask_Hi_4_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Hi_4_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_20_0.symm | inr hi => subst hi; exact hst_Hi_4_1_20_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_21_0 : statsWU 209 71 32 = (230340, 28011280, 10522732, 4016574100) := by decide +kernel
private theorem hst_Hi_4_1_21_1 : statsWU 179 69 32 = (182457, 19345040, 8078917, 2392080658) := by decide +kernel
private def ivs_Hi_4_1_21 : List AQInterval := [⟨1,210,4,2749187,2963931,0,0,0⟩,⟨0,233,4,2963932,3134732,2751740309,2449414487,0⟩,⟨1,198,3,3134733,3502280,19880543401,19694011760,0⟩,⟨1,204,3,3502281,3900131,5518043401,5335313035,0⟩,⟨1,211,3,3900132,4266993,0,0,0⟩,⟨1,192,2,4266994,4770000,38606696927,38476158960,0⟩]
private def mask_Hi_4_1_21 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (230340, 28011280, 10522732, 4016574100)
  | 1 => (182457, 19345040, 8078917, 2392080658)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_21 : checkProfileFor 0 true 21 4 1 ivs_Hi_4_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_21) (mask := mask_Hi_4_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Hi_4_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_21_0.symm | inr hi => subst hi; exact hst_Hi_4_1_21_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_22_0 : statsWU 208 71 32 = (229020, 27735400, 10460736, 3958915180) := by decide +kernel
private theorem hst_Hi_4_1_22_1 : statsWU 178 69 32 = (181203, 19120574, 8021574, 2351901244) := by decide +kernel
private def ivs_Hi_4_1_22 : List AQInterval := [⟨0,231,4,2880258,3048971,411751796,114605633,0⟩,⟨1,196,3,3048972,3391391,17198551404,17015906790,0⟩,⟨1,202,3,3391392,3745696,13522039429,13335613787,0⟩,⟨1,208,3,3745697,4121865,0,0,0⟩,⟨1,216,3,4121866,4473984,0,0,0⟩,⟨1,195,2,4473985,4770000,34487694272,34357192432,0⟩]
private def mask_Hi_4_1_22 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (229020, 27735400, 10460736, 3958915180)
  | 1 => (181203, 19120574, 8021574, 2351901244)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_22 : checkProfileFor 0 true 22 4 1 ivs_Hi_4_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_22) (mask := mask_Hi_4_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Hi_4_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_22_0.symm | inr hi => subst hi; exact hst_Hi_4_1_22_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_23_1 : statsWU 177 69 32 = (179949, 18897362, 7964231, 2312169508) := by decide +kernel
private def ivs_Hi_4_1_23 : List AQInterval := [⟨1,195,3,3011329,3271019,26078543401,25890371356,0⟩,⟨1,200,3,3271020,3647552,10820547393,10637998456,0⟩,⟨1,207,3,3647553,4064490,0,0,0⟩,⟨1,214,3,4064491,4381989,0,0,0⟩,⟨1,193,2,4381990,4770000,31322699595,31195148656,0⟩]
private def mask_Hi_4_1_23 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_4_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (179949, 18897362, 7964231, 2312169508)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_23 : checkProfileFor 0 true 23 4 1 ivs_Hi_4_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_23) (mask := mask_Hi_4_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Hi_4_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_4_1_23_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_24_0 : statsWU 206 71 32 = (226380, 27187600, 10336744, 3845246020) := by decide +kernel
private theorem hst_Hi_4_1_24_1 : statsWU 176 69 32 = (178695, 18675404, 7906888, 2272882942) := by decide +kernel
private def ivs_Hi_4_1_24 : List AQInterval := [⟨1,198,3,3142400,3483961,18554543401,18368362708,0⟩,⟨1,204,3,3483962,3885271,4432043401,4249600463,0⟩,⟨1,211,3,3885272,4245790,0,0,0⟩,⟨0,238,3,4245791,4616561,5013928082,4785549465,0⟩,⟨1,196,2,4616562,4770000,27184196927,27056682115,0⟩]
private def mask_Hi_4_1_24 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226380, 27187600, 10336744, 3845246020)
  | 1 => (178695, 18675404, 7906888, 2272882942)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_24 : checkProfileFor 0 true 24 4 1 ivs_Hi_4_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_24) (mask := mask_Hi_4_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Hi_4_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_24_0.symm | inr hi => subst hi; exact hst_Hi_4_1_24_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_25_1 : statsWU 175 69 32 = (177441, 18454700, 7849545, 2234039038) := by decide +kernel
private def ivs_Hi_4_1_25 : List AQInterval := [⟨1,200,3,3273471,3635188,9979047393,9796721173,0⟩,⟨1,206,3,3635189,3998826,0,0,0⟩,⟨1,213,3,3998827,4322996,0,0,0⟩,⟨1,192,2,4322997,4770000,29563202275,29437180977,0⟩]
private def mask_Hi_4_1_25 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_4_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (177441, 18454700, 7849545, 2234039038)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_25 : checkProfileFor 0 true 25 4 1 ivs_Hi_4_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_25) (mask := mask_Hi_4_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Hi_4_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_4_1_25_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_26_1 : statsWU 174 69 32 = (176187, 18235250, 7792202, 2195635288) := by decide +kernel
private def ivs_Hi_4_1_26 : List AQInterval := [⟨1,202,3,3404542,3724648,11491039429,11305151325,0⟩,⟨1,208,3,3724649,4089628,0,0,0⟩,⟨1,215,3,4089629,4393577,0,0,0⟩,⟨1,193,2,4393578,4770000,30848699595,30721274108,0⟩]
private def mask_Hi_4_1_26 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_4_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (176187, 18235250, 7792202, 2195635288)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_26 : checkProfileFor 0 true 26 4 1 ivs_Hi_4_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_26) (mask := mask_Hi_4_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Hi_4_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_4_1_26_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_27_0 : statsWU 203 71 32 = (222420, 26375800, 10150756, 3678824380) := by decide +kernel
private theorem hst_Hi_4_1_27_1 : statsWU 173 69 32 = (174933, 18017054, 7734859, 2157669184) := by decide +kernel
private def ivs_Hi_4_1_27 : List AQInterval := [⟨1,204,3,3535613,3867808,2977043401,2794985553,0⟩,⟨1,211,3,3867809,4220348,0,0,0⟩,⟨0,237,3,4220349,4557619,3270932377,3044720189,0⟩,⟨1,195,2,4557620,4770000,25205699595,25079767622,0⟩]
private def mask_Hi_4_1_27 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222420, 26375800, 10150756, 3678824380)
  | 1 => (174933, 18017054, 7734859, 2157669184)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_27 : checkProfileFor 0 true 27 4 1 ivs_Hi_4_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_27) (mask := mask_Hi_4_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Hi_4_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_27_0.symm | inr hi => subst hi; exact hst_Hi_4_1_27_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_28_1 : statsWU 172 69 32 = (173679, 17800112, 7677516, 2120138218) := by decide +kernel
private def ivs_Hi_4_1_28 : List AQInterval := [⟨1,207,3,3666684,4021608,0,0,0⟩,⟨1,213,3,4021609,4292228,0,0,0⟩,⟨1,192,2,4292229,4770000,37157696927,37027542462,0⟩]
private def mask_Hi_4_1_28 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_4_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (173679, 17800112, 7677516, 2120138218)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_28 : checkProfileFor 0 true 28 4 1 ivs_Hi_4_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_28) (mask := mask_Hi_4_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Hi_4_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_4_1_28_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_29_0 : statsWU 201 71 32 = (219780, 25841200, 10026764, 3570567220) := by decide +kernel
private theorem hst_Hi_4_1_29_1 : statsWU 171 69 32 = (172425, 17584424, 7620173, 2083039882) := by decide +kernel
private def ivs_Hi_4_1_29 : List AQInterval := [⟨1,209,3,3797755,4105189,0,0,0⟩,⟨0,235,3,4105190,4401559,11820928082,11590747879,0⟩,⟨1,193,2,4401560,4770000,30158699595,30031456728,0⟩]
private def mask_Hi_4_1_29 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (219780, 25841200, 10026764, 3570567220)
  | 1 => (172425, 17584424, 7620173, 2083039882)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_29 : checkProfileFor 0 true 29 4 1 ivs_Hi_4_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_29) (mask := mask_Hi_4_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Hi_4_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_29_0.symm | inr hi => subst hi; exact hst_Hi_4_1_29_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_30_0 : statsWU 200 71 32 = (218460, 25575880, 9964768, 3517237900) := by decide +kernel
private theorem hst_Hi_4_1_30_1 : statsWU 170 69 32 = (171171, 17369990, 7562830, 2046371668) := by decide +kernel
private def ivs_Hi_4_1_30 : List AQInterval := [⟨1,212,3,3928826,4221992,0,0,0⟩,⟨0,237,3,4221993,4541421,2679932377,2453876607,0⟩,⟨1,195,2,4541422,4770000,24515699595,24389950242,0⟩]
private def mask_Hi_4_1_30 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218460, 25575880, 9964768, 3517237900)
  | 1 => (171171, 17369990, 7562830, 2046371668)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_30 : checkProfileFor 0 true 30 4 1 ivs_Hi_4_1_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_30) (mask := mask_Hi_4_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Hi_4_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_30_0.symm | inr hi => subst hi; exact hst_Hi_4_1_30_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_31_0 : statsWU 199 71 32 = (217140, 25311880, 9902772, 3464437900) := by decide +kernel
private theorem hst_Hi_4_1_31_1 : statsWU 169 69 32 = (169917, 17156810, 7505487, 2010131068) := by decide +kernel
private def ivs_Hi_4_1_31 : List AQInterval := [⟨0,235,3,4059897,4390314,11207428082,10977410252,0⟩,⟨1,193,2,4390315,4770000,29558699595,29431615528,0⟩]
private def mask_Hi_4_1_31 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217140, 25311880, 9902772, 3464437900)
  | 1 => (169917, 17156810, 7505487, 2010131068)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_31 : checkProfileFor 0 true 31 4 1 ivs_Hi_4_1_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_31) (mask := mask_Hi_4_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Hi_4_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_31_0.symm | inr hi => subst hi; exact hst_Hi_4_1_31_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_32_0 : statsWU 198 71 32 = (215820, 25049200, 9840776, 3412164580) := by decide +kernel
private theorem hst_Hi_4_1_32_1 : statsWU 168 69 32 = (168663, 16944884, 7448144, 1974315574) := by decide +kernel
private def ivs_Hi_4_1_32 : List AQInterval := [⟨0,237,3,4190968,4529637,2133932377,1908021115,0⟩,⟨1,195,2,4529638,4770000,23915699595,23790109042,0⟩]
private def mask_Hi_4_1_32 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215820, 25049200, 9840776, 3412164580)
  | 1 => (168663, 16944884, 7448144, 1974315574)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_32 : checkProfileFor 0 true 32 4 1 ivs_Hi_4_1_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_32) (mask := mask_Hi_4_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Hi_4_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_1_32_0.symm | inr hi => subst hi; exact hst_Hi_4_1_32_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_33_1 : statsWU 167 69 32 = (167409, 16734212, 7390801, 1938922678) := by decide +kernel
private def ivs_Hi_4_1_33 : List AQInterval := [⟨1,192,2,4322039,4770000,27589202275,27463703429,0⟩]
private def mask_Hi_4_1_33 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_4_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (167409, 16734212, 7390801, 1938922678)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_33 : checkProfileFor 0 true 33 4 1 ivs_Hi_4_1_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_33) (mask := mask_Hi_4_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Hi_4_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_4_1_33_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_1_34_1 : statsWU 166 69 32 = (166155, 16524794, 7333458, 1903949872) := by decide +kernel
private def ivs_Hi_4_1_34 : List AQInterval := [⟨1,194,2,4453110,4770000,29609696927,29481540166,0⟩]
private def mask_Hi_4_1_34 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_4_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (166155, 16524794, 7333458, 1903949872)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_1_34 : checkProfileFor 0 true 34 4 1 ivs_Hi_4_1_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_1) (ySt := yStLit) (pSt := pSt_Hi_4_1_34) (mask := mask_Hi_4_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Hi_4_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_4_1_34_1.symm)
    (by decide +kernel)

theorem groupHi_4_1_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 4 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_Hi_4_1_3, hpr_Hi_4_1_3⟩
  | 4 => exact ⟨ivs_Hi_4_1_4, hpr_Hi_4_1_4⟩
  | 5 => exact ⟨ivs_Hi_4_1_5, hpr_Hi_4_1_5⟩
  | 6 => exact ⟨ivs_Hi_4_1_6, hpr_Hi_4_1_6⟩
  | 7 => exact ⟨ivs_Hi_4_1_7, hpr_Hi_4_1_7⟩
  | 8 => exact ⟨ivs_Hi_4_1_8, hpr_Hi_4_1_8⟩
  | 9 => exact ⟨ivs_Hi_4_1_9, hpr_Hi_4_1_9⟩
  | 10 => exact ⟨ivs_Hi_4_1_10, hpr_Hi_4_1_10⟩
  | 11 => exact ⟨ivs_Hi_4_1_11, hpr_Hi_4_1_11⟩
  | 12 => exact ⟨ivs_Hi_4_1_12, hpr_Hi_4_1_12⟩
  | 13 => exact ⟨ivs_Hi_4_1_13, hpr_Hi_4_1_13⟩
  | 14 => exact ⟨ivs_Hi_4_1_14, hpr_Hi_4_1_14⟩
  | 15 => exact ⟨ivs_Hi_4_1_15, hpr_Hi_4_1_15⟩
  | 16 => exact ⟨ivs_Hi_4_1_16, hpr_Hi_4_1_16⟩
  | 17 => exact ⟨ivs_Hi_4_1_17, hpr_Hi_4_1_17⟩
  | 18 => exact ⟨ivs_Hi_4_1_18, hpr_Hi_4_1_18⟩
  | 19 => exact ⟨ivs_Hi_4_1_19, hpr_Hi_4_1_19⟩
  | 20 => exact ⟨ivs_Hi_4_1_20, hpr_Hi_4_1_20⟩
  | 21 => exact ⟨ivs_Hi_4_1_21, hpr_Hi_4_1_21⟩
  | 22 => exact ⟨ivs_Hi_4_1_22, hpr_Hi_4_1_22⟩
  | 23 => exact ⟨ivs_Hi_4_1_23, hpr_Hi_4_1_23⟩
  | 24 => exact ⟨ivs_Hi_4_1_24, hpr_Hi_4_1_24⟩
  | 25 => exact ⟨ivs_Hi_4_1_25, hpr_Hi_4_1_25⟩
  | 26 => exact ⟨ivs_Hi_4_1_26, hpr_Hi_4_1_26⟩
  | 27 => exact ⟨ivs_Hi_4_1_27, hpr_Hi_4_1_27⟩
  | 28 => exact ⟨ivs_Hi_4_1_28, hpr_Hi_4_1_28⟩
  | 29 => exact ⟨ivs_Hi_4_1_29, hpr_Hi_4_1_29⟩
  | 30 => exact ⟨ivs_Hi_4_1_30, hpr_Hi_4_1_30⟩
  | 31 => exact ⟨ivs_Hi_4_1_31, hpr_Hi_4_1_31⟩
  | 32 => exact ⟨ivs_Hi_4_1_32, hpr_Hi_4_1_32⟩
  | 33 => exact ⟨ivs_Hi_4_1_33, hpr_Hi_4_1_33⟩
  | 34 => exact ⟨ivs_Hi_4_1_34, hpr_Hi_4_1_34⟩
  | _ + 35 => omega

private def pTbl_Up_11_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB190, yT190)
  | 3 => (yB229, yT229)
  | 4 => (yB261, yT261)
  | 6 => (yB152, yT152)
  | 10 => (yB209, yT209)
  | 14 => (yB284, yT284)
  | 15 => (yB189, yT189)
  | 16 => (yB202, yT202)
  | 17 => (yB183, yT183)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_11_1_10_0 : statsWU 220 64 32 = (205821, 25834710, 8550960, 3874054338) := by decide +kernel
private theorem hst_Up_11_1_10_3 : statsWU 206 58 32 = (160200, 18756075, 6033740, 2630886075) := by decide +kernel
private theorem hst_Up_11_1_10_4 : statsWU 200 52 28 = (127575, 14371749, 4313673, 1952321049) := by decide +kernel
private def ivs_Up_11_1_10 : List AQInterval := [⟨4,171,2,1281899,1914955,9938737626,9831944626,0⟩,⟨4,175,2,1914956,2303522,0,0,0⟩,⟨3,184,2,2303523,2696562,6554685770,6428201570,0⟩,⟨3,189,2,2696563,3073077,0,0,0⟩,⟨0,203,2,3073078,3605923,9095617291,8941274410,0⟩,⟨0,209,2,3605924,4084956,0,0,0⟩,⟨0,169,0,4084957,4770000,0,0,0⟩]
private def mask_Up_11_1_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205821, 25834710, 8550960, 3874054338)
  | 3 => (160200, 18756075, 6033740, 2630886075)
  | 4 => (127575, 14371749, 4313673, 1952321049)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_10 : checkProfileFor 3301 true 10 11 1 ivs_Up_11_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_10) (mask := mask_Up_11_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_229.symm | inr hi => subst hi; exact hyWU_261.symm)
    (by intro i hi; unfold mask_Up_11_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_1_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_1_10_3.symm | inr hi => subst hi; exact hst_Up_11_1_10_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_11_0 : statsWU 219 64 32 = (204732, 25595130, 8504672, 3821346738) := by decide +kernel
private theorem hst_Up_11_1_11_3 : statsWU 205 58 32 = (159300, 18570675, 5999085, 2592693675) := by decide +kernel
private theorem hst_Up_11_1_11_4 : statsWU 199 52 28 = (126846, 14225949, 4288518, 1923161049) := by decide +kernel
private def ivs_Up_11_1_11 : List AQInterval := [⟨4,173,2,1412970,2007331,10303233514,10194711579,0⟩,⟨4,176,2,2007332,2352904,0,0,0⟩,⟨3,185,2,2352905,2805352,2144688230,2020347830,0⟩,⟨0,200,2,2805353,3266364,19523614442,19365380564,0⟩,⟨0,205,2,3266365,3782392,4195117291,4042071409,0⟩,⟨0,211,2,3782393,4183931,0,0,0⟩,⟨0,169,0,4183932,4770000,0,0,0⟩]
private def mask_Up_11_1_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204732, 25595130, 8504672, 3821346738)
  | 3 => (159300, 18570675, 5999085, 2592693675)
  | 4 => (126846, 14225949, 4288518, 1923161049)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_11 : checkProfileFor 3301 true 11 11 1 ivs_Up_11_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_11) (mask := mask_Up_11_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_229.symm | inr hi => subst hi; exact hyWU_261.symm)
    (by intro i hi; unfold mask_Up_11_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_1_11_3.symm | inr hi => subst hi; exact hst_Up_11_1_11_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_12_0 : statsWU 218 64 32 = (203643, 25356639, 8458384, 3769117209) := by decide +kernel
private theorem hst_Up_11_1_12_3 : statsWU 204 58 32 = (158400, 18386175, 5964430, 2554871175) := by decide +kernel
private theorem hst_Up_11_1_12_4 : statsWU 198 52 28 = (126117, 14080878, 4263363, 1894291920) := by decide +kernel
private def ivs_Up_11_1_12 : List AQInterval := [⟨4,174,2,1544041,2123605,6835235566,6728446139,0⟩,⟨4,178,2,2123606,2445669,0,0,0⟩,⟨3,186,2,2445670,2855162,2504685770,2379273470,0⟩,⟨0,200,2,2855163,3255752,19523614442,19365380564,0⟩,⟨0,205,2,3255753,3772732,4195117291,4042071409,0⟩,⟨0,211,2,3772733,4174153,0,0,0⟩,⟨0,168,0,4174154,4770000,0,0,0⟩]
private def mask_Up_11_1_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203643, 25356639, 8458384, 3769117209)
  | 3 => (158400, 18386175, 5964430, 2554871175)
  | 4 => (126117, 14080878, 4263363, 1894291920)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_12 : checkProfileFor 3301 true 12 11 1 ivs_Up_11_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_12) (mask := mask_Up_11_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_229.symm | inr hi => subst hi; exact hyWU_261.symm)
    (by intro i hi; unfold mask_Up_11_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_1_12_3.symm | inr hi => subst hi; exact hst_Up_11_1_12_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_13_0 : statsWU 217 64 32 = (202554, 25119237, 8412096, 3717363573) := by decide +kernel
private theorem hst_Up_11_1_13_3 : statsWU 203 58 32 = (157500, 18202575, 5929775, 2517416775) := by decide +kernel
private theorem hst_Up_11_1_13_4 : statsWU 197 52 28 = (125388, 13936536, 4238208, 1865712204) := by decide +kernel
private def ivs_Up_11_1_13 : List AQInterval := [⟨4,175,2,1675112,2233022,3373237626,3268182295,0⟩,⟨3,183,2,2233023,2608501,6193188230,6067776327,0⟩,⟨3,188,2,2608502,2991148,0,0,0⟩,⟨0,202,2,2991149,3445148,14623114442,14466177563,0⟩,⟨0,207,2,3445149,3933767,0,0,0⟩,⟨0,213,2,3933768,4260056,0,0,0⟩,⟨0,192,1,4260057,4770000,82702307932,82604168341,0⟩]
private def mask_Up_11_1_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202554, 25119237, 8412096, 3717363573)
  | 3 => (157500, 18202575, 5929775, 2517416775)
  | 4 => (125388, 13936536, 4238208, 1865712204)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_13 : checkProfileFor 3301 true 13 11 1 ivs_Up_11_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_13) (mask := mask_Up_11_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_229.symm | inr hi => subst hi; exact hyWU_261.symm)
    (by intro i hi; unfold mask_Up_11_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_1_13_3.symm | inr hi => subst hi; exact hst_Up_11_1_13_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_14_0 : statsWU 216 64 32 = (201465, 24882924, 8365808, 3666083652) := by decide +kernel
private theorem hst_Up_11_1_14_3 : statsWU 202 58 32 = (156600, 18019875, 5895120, 2480328675) := by decide +kernel
private theorem hst_Up_11_1_14_4 : statsWU 196 52 28 = (124659, 13792923, 4213053, 1837420443) := by decide +kernel
private def ivs_Up_11_1_14 : List AQInterval := [⟨4,177,2,1806183,2385088,92737626,0,0⟩,⟨3,185,2,2385089,2778940,2143188230,2018848227,0⟩,⟨3,190,2,2778941,3086577,0,0,0⟩,⟨0,203,2,3086578,3566419,9095617291,8941274410,0⟩,⟨0,208,2,3566420,3988402,0,0,0⟩,⟨0,213,2,3988403,4249933,0,0,0⟩,⟨3,181,1,4249934,4770000,51946344731,51870954431,0⟩]
private def mask_Up_11_1_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201465, 24882924, 8365808, 3666083652)
  | 3 => (156600, 18019875, 5895120, 2480328675)
  | 4 => (124659, 13792923, 4213053, 1837420443)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_14 : checkProfileFor 3301 true 14 11 1 ivs_Up_11_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_14) (mask := mask_Up_11_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_229.symm | inr hi => subst hi; exact hyWU_261.symm)
    (by intro i hi; unfold mask_Up_11_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_1_14_3.symm | inr hi => subst hi; exact hst_Up_11_1_14_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_15_0 : statsWU 215 64 32 = (200376, 24647700, 8319520, 3615275268) := by decide +kernel
private theorem hst_Up_11_1_15_3 : statsWU 201 58 32 = (155700, 17838075, 5860465, 2443605075) := by decide +kernel
private theorem hst_Up_11_1_15_4 : statsWU 195 52 28 = (123930, 13650039, 4187898, 1809415179) := by decide +kernel
private def ivs_Up_11_1_15 : List AQInterval := [⟨4,178,2,1937254,2421544,259235566,154186587,0⟩,⟨3,185,2,2421545,2769609,2138688230,2014349418,0⟩,⟨3,190,2,2769610,3077135,0,0,0⟩,⟨0,203,2,3077136,3555795,9095617291,8941274410,0⟩,⟨0,208,2,3555796,3978773,0,0,0⟩,⟨0,213,2,3978774,4239259,0,0,0⟩,⟨0,217,2,4239260,4377646,0,0,0⟩,⟨3,182,1,4377647,4770000,49246344731,49171669031,0⟩]
private def mask_Up_11_1_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200376, 24647700, 8319520, 3615275268)
  | 3 => (155700, 17838075, 5860465, 2443605075)
  | 4 => (123930, 13650039, 4187898, 1809415179)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_15 : checkProfileFor 3301 true 15 11 1 ivs_Up_11_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_15) (mask := mask_Up_11_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_229.symm | inr hi => subst hi; exact hyWU_261.symm)
    (by intro i hi; unfold mask_Up_11_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_1_15_3.symm | inr hi => subst hi; exact hst_Up_11_1_15_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_16_0 : statsWU 214 64 32 = (199287, 24413565, 8273232, 3564936243) := by decide +kernel
private theorem hst_Up_11_1_16_3 : statsWU 200 58 32 = (154800, 17657175, 5825810, 2407244175) := by decide +kernel
private theorem hst_Up_11_1_16_4 : statsWU 194 52 28 = (123201, 13507884, 4162743, 1781694954) := by decide +kernel
private theorem hst_Up_11_1_16_14 : statsWU 164 47 24 = (84900, 7929400, 2586100, 886462900) := by decide +kernel
private def ivs_Up_11_1_16 : List AQInterval := [⟨4,180,2,2068325,2492496,0,0,0⟩,⟨3,186,2,2492497,2819492,2474685770,2349281410,0⟩,⟨3,190,2,2819493,3067018,0,0,0⟩,⟨0,203,2,3067019,3545321,9094117291,8939774807,0⟩,⟨0,208,2,3545322,3969264,0,0,0⟩,⟨0,213,2,3969265,4228698,0,0,0⟩,⟨0,216,2,4228699,4339394,0,0,0⟩,⟨14,155,1,4339395,4770000,14228909886,14189368686,0⟩]
private def mask_Up_11_1_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Up_11_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199287, 24413565, 8273232, 3564936243)
  | 3 => (154800, 17657175, 5825810, 2407244175)
  | 4 => (123201, 13507884, 4162743, 1781694954)
  | 14 => (84900, 7929400, 2586100, 886462900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_16 : checkProfileFor 3301 true 16 11 1 ivs_Up_11_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_16) (mask := mask_Up_11_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_229.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_261.symm | inr hi => subst hi; exact hyWU_284.symm)
    (by intro i hi; unfold mask_Up_11_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_1_16_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_1_16_4.symm | inr hi => subst hi; exact hst_Up_11_1_16_14.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_17_0 : statsWU 213 64 32 = (198198, 24180519, 8226944, 3515064399) := by decide +kernel
private theorem hst_Up_11_1_17_3 : statsWU 199 58 32 = (153900, 17477175, 5791155, 2371244175) := by decide +kernel
private theorem hst_Up_11_1_17_14 : statsWU 163 47 24 = (84300, 7831000, 2567400, 870325300) := by decide +kernel
private def ivs_Up_11_1_17 : List AQInterval := [⟨3,186,2,2199396,2740730,7136680878,7008100518,0⟩,⟨3,189,2,2740731,3008217,0,0,0⟩,⟨0,202,2,3008218,3402987,14593114442,14436185503,0⟩,⟨0,206,2,3402988,3783568,4816114442,4661773149,0⟩,⟨0,211,2,3783569,4125440,0,0,0⟩,⟨0,215,2,4125441,4295157,0,0,0⟩,⟨0,217,2,4295158,4348935,0,0,0⟩,⟨14,155,1,4348936,4770000,14228909886,14189368686,0⟩]
private def mask_Up_11_1_17 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 14)))
private def pSt_Up_11_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198198, 24180519, 8226944, 3515064399)
  | 3 => (153900, 17477175, 5791155, 2371244175)
  | 14 => (84300, 7831000, 2567400, 870325300)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_17 : checkProfileFor 3301 true 17 11 1 ivs_Up_11_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_17) (mask := mask_Up_11_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_229.symm | inr hi => subst hi; exact hyWU_284.symm)
    (by intro i hi; unfold mask_Up_11_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_1_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_1_17_3.symm | inr hi => subst hi; exact hst_Up_11_1_17_14.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_18_6 : statsWU 237 71 37 = (269730, 36602916, 12426672, 5918634330) := by decide +kernel
private theorem hst_Up_11_1_18_10 : statsWU 228 61 33 = (196912, 25368912, 7811008, 3931156128) := by decide +kernel
private theorem hst_Up_11_1_18_15 : statsWU 228 64 33 = (214533, 27790554, 8921264, 4313187054) := by decide +kernel
private def ivs_Up_11_1_18 : List AQInterval := [⟨10,208,2,2330467,2960268,18074602851,17912150848,0⟩,⟨10,213,2,2960269,3435526,4283605560,4125879048,0⟩,⟨15,218,2,3435527,3923993,1183082613,1017066741,0⟩,⟨6,230,2,3923994,4441203,11508986195,11301959429,0⟩,⟨6,236,2,4441204,4770000,0,0,0⟩]
private def mask_Up_11_1_18 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_11_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (269730, 36602916, 12426672, 5918634330)
  | 10 => (196912, 25368912, 7811008, 3931156128)
  | 15 => (214533, 27790554, 8921264, 4313187054)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_18 : checkProfileFor 3301 true 18 11 1 ivs_Up_11_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_18) (mask := mask_Up_11_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_209.symm | inr hi => subst hi; exact hyWU_189.symm)
    (by intro i hi; unfold mask_Up_11_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_1_18_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_1_18_10.symm | inr hi => subst hi; exact hst_Up_11_1_18_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_19_6 : statsWU 236 71 37 = (268398, 36287232, 12363846, 5843817222) := by decide +kernel
private theorem hst_Up_11_1_19_10 : statsWU 227 61 33 = (195920, 25142736, 7770832, 3879588000) := by decide +kernel
private theorem hst_Up_11_1_19_15 : statsWU 227 64 33 = (213444, 27542262, 8874976, 4256576478) := by decide +kernel
private def ivs_Up_11_1_19 : List AQInterval := [⟨10,209,2,2461538,3008580,18470600148,18306970246,0⟩,⟨10,213,2,3008581,3427764,4283605560,4125879048,0⟩,⟨15,218,2,3427765,3915249,1183082613,1017066741,0⟩,⟨6,230,2,3915250,4431719,11507486195,11300459826,0⟩,⟨6,236,2,4431720,4770000,0,0,0⟩]
private def mask_Up_11_1_19 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_11_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (268398, 36287232, 12363846, 5843817222)
  | 10 => (195920, 25142736, 7770832, 3879588000)
  | 15 => (213444, 27542262, 8874976, 4256576478)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_19 : checkProfileFor 3301 true 19 11 1 ivs_Up_11_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_19) (mask := mask_Up_11_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_209.symm | inr hi => subst hi; exact hyWU_189.symm)
    (by intro i hi; unfold mask_Up_11_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_1_19_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_1_19_10.symm | inr hi => subst hi; exact hst_Up_11_1_19_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_20_6 : statsWU 235 71 37 = (267066, 35972880, 12301020, 5769630150) := by decide +kernel
private theorem hst_Up_11_1_20_10 : statsWU 226 61 33 = (194928, 24917552, 7730656, 3828471232) := by decide +kernel
private theorem hst_Up_11_1_20_16 : statsWU 226 62 33 = (200704, 25703168, 8088768, 3951253248) := by decide +kernel
private def ivs_Up_11_1_20 : List AQInterval := [⟨10,211,2,2592609,3181744,14006600148,13844151718,0⟩,⟨16,215,2,3181745,3599682,3554596866,3393611778,0⟩,⟨6,226,2,3599683,4104966,15833493075,15628053118,0⟩,⟨6,232,2,4104967,4606284,5513486195,5308046238,0⟩,⟨6,238,2,4606285,4770000,0,0,0⟩]
private def mask_Up_11_1_20 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Up_11_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (267066, 35972880, 12301020, 5769630150)
  | 10 => (194928, 24917552, 7730656, 3828471232)
  | 16 => (200704, 25703168, 8088768, 3951253248)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_20 : checkProfileFor 3301 true 20 11 1 ivs_Up_11_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_20) (mask := mask_Up_11_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_209.symm | inr hi => subst hi; exact hyWU_202.symm)
    (by intro i hi; unfold mask_Up_11_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_1_20_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_1_20_10.symm | inr hi => subst hi; exact hst_Up_11_1_20_16.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_21_6 : statsWU 234 71 37 = (265734, 35659860, 12238194, 5696070450) := by decide +kernel
private theorem hst_Up_11_1_21_10 : statsWU 225 61 33 = (193936, 24693360, 7690480, 3777803840) := by decide +kernel
private theorem hst_Up_11_1_21_16 : statsWU 225 62 33 = (199680, 25471744, 8046608, 3898951424) := by decide +kernel
private def ivs_Up_11_1_21 : List AQInterval := [⟨10,212,2,2723680,3296624,9142102851,8982014983,0⟩,⟨16,217,2,3296625,3744669,0,0,0⟩,⟨6,228,2,3744670,4223495,17472986195,17264380957,0⟩,⟨6,233,2,4223496,4704984,0,0,0⟩,⟨6,239,2,4704985,4770000,0,0,0⟩]
private def mask_Up_11_1_21 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Up_11_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (265734, 35659860, 12238194, 5696070450)
  | 10 => (193936, 24693360, 7690480, 3777803840)
  | 16 => (199680, 25471744, 8046608, 3898951424)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_21 : checkProfileFor 3301 true 21 11 1 ivs_Up_11_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_21) (mask := mask_Up_11_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_209.symm | inr hi => subst hi; exact hyWU_202.symm)
    (by intro i hi; unfold mask_Up_11_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_1_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_1_21_10.symm | inr hi => subst hi; exact hst_Up_11_1_21_16.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_22_6 : statsWU 233 71 37 = (264402, 35348172, 12175368, 5623135458) := by decide +kernel
private theorem hst_Up_11_1_22_10 : statsWU 224 61 33 = (192944, 24470160, 7650304, 3727583840) := by decide +kernel
private theorem hst_Up_11_1_22_15 : statsWU 224 64 33 = (210177, 26803920, 8736112, 4089709008) := by decide +kernel
private def ivs_Up_11_1_22 : List AQInterval := [⟨10,214,2,2854751,3388432,9923597451,9761158946,0⟩,⟨15,218,2,3388433,3829232,7159076806,6989173907,0⟩,⟨6,229,2,3829233,4344012,10652489630,10447053246,0⟩,⟨6,235,2,4344013,4770000,0,0,0⟩]
private def mask_Up_11_1_22 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_11_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (264402, 35348172, 12175368, 5623135458)
  | 10 => (192944, 24470160, 7650304, 3727583840)
  | 15 => (210177, 26803920, 8736112, 4089709008)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_22 : checkProfileFor 3301 true 22 11 1 ivs_Up_11_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_22) (mask := mask_Up_11_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_209.symm | inr hi => subst hi; exact hyWU_189.symm)
    (by intro i hi; unfold mask_Up_11_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_1_22_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_1_22_10.symm | inr hi => subst hi; exact hst_Up_11_1_22_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_23_6 : statsWU 232 71 37 = (263070, 35037816, 12112542, 5550822510) := by decide +kernel
private theorem hst_Up_11_1_23_10 : statsWU 223 61 33 = (191952, 24247952, 7610128, 3677809248) := by decide +kernel
private theorem hst_Up_11_1_23_15 : statsWU 223 64 33 = (209088, 26559984, 8689824, 4035067344) := by decide +kernel
private def ivs_Up_11_1_23 : List AQInterval := [⟨10,215,2,2985822,3501435,5063600148,4903518632,0⟩,⟨15,219,2,3501436,3938985,1717079706,1549768423,0⟩,⟨6,230,2,3938986,4394806,11456486195,11249473324,0⟩,⟨6,235,2,4394807,4770000,0,0,0⟩]
private def mask_Up_11_1_23 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_11_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (263070, 35037816, 12112542, 5550822510)
  | 10 => (191952, 24247952, 7610128, 3677809248)
  | 15 => (209088, 26559984, 8689824, 4035067344)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_23 : checkProfileFor 3301 true 23 11 1 ivs_Up_11_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_23) (mask := mask_Up_11_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_209.symm | inr hi => subst hi; exact hyWU_189.symm)
    (by intro i hi; unfold mask_Up_11_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_1_23_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_1_23_10.symm | inr hi => subst hi; exact hst_Up_11_1_23_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_24_6 : statsWU 231 71 37 = (261738, 34728792, 12049716, 5479128942) := by decide +kernel
private theorem hst_Up_11_1_24_10 : statsWU 222 61 33 = (190960, 24026736, 7569952, 3628478080) := by decide +kernel
private def ivs_Up_11_1_24 : List AQInterval := [⟨10,217,2,3116893,3654970,599600148,440700104,0⟩,⟨6,227,2,3654971,4132008,16577489630,16370485096,0⟩,⟨6,232,2,4132009,4611005,0,0,0⟩,⟨6,238,2,4611006,4770000,0,0,0⟩]
private def mask_Up_11_1_24 (i : Nat) : Bool := (i == 6) || ((i == 10))
private def pSt_Up_11_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (261738, 34728792, 12049716, 5479128942)
  | 10 => (190960, 24026736, 7569952, 3628478080)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_24 : checkProfileFor 3301 true 24 11 1 ivs_Up_11_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_24) (mask := mask_Up_11_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => subst hi; exact hyWU_209.symm)
    (by intro i hi; unfold mask_Up_11_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_1_24_6.symm | inr hi => subst hi; exact hst_Up_11_1_24_10.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_25_6 : statsWU 230 71 37 = (260406, 34421100, 11986890, 5408052090) := by decide +kernel
private theorem hst_Up_11_1_25_16 : statsWU 221 62 33 = (195584, 24556288, 7877968, 3694341888) := by decide +kernel
private def ivs_Up_11_1_25 : List AQInterval := [⟨16,218,2,3247964,3767982,0,0,0⟩,⟨6,228,2,3767983,4249504,9788493075,9584653028,0⟩,⟨6,234,2,4249505,4732220,0,0,0⟩,⟨6,240,2,4732221,4770000,0,0,0⟩]
private def mask_Up_11_1_25 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Up_11_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (260406, 34421100, 11986890, 5408052090)
  | 16 => (195584, 24556288, 7877968, 3694341888)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_25 : checkProfileFor 3301 true 25 11 1 ivs_Up_11_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_25) (mask := mask_Up_11_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => subst hi; exact hyWU_202.symm)
    (by intro i hi; unfold mask_Up_11_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_1_25_6.symm | inr hi => subst hi; exact hst_Up_11_1_25_16.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_26_6 : statsWU 229 71 37 = (259074, 34114740, 11924064, 5337589290) := by decide +kernel
private theorem hst_Up_11_1_26_16 : statsWU 220 62 33 = (194560, 24329984, 7835808, 3644328704) := by decide +kernel
private def ivs_Up_11_1_26 : List AQInterval := [⟨16,220,2,3379035,3860580,194588566,31197658,0⟩,⟨6,229,2,3860581,4305500,10541489630,10336082624,0⟩,⟨6,235,2,4305501,4770000,0,0,0⟩]
private def mask_Up_11_1_26 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Up_11_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (259074, 34114740, 11924064, 5337589290)
  | 16 => (194560, 24329984, 7835808, 3644328704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_26 : checkProfileFor 3301 true 26 11 1 ivs_Up_11_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_26) (mask := mask_Up_11_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => subst hi; exact hyWU_202.symm)
    (by intro i hi; unfold mask_Up_11_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_1_26_6.symm | inr hi => subst hi; exact hst_Up_11_1_26_16.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_27_6 : statsWU 228 71 37 = (257742, 33809712, 11861238, 5267737878) := by decide +kernel
private theorem hst_Up_11_1_27_15 : statsWU 219 64 33 = (204732, 25595130, 8504672, 3821346738) := by decide +kernel
private def ivs_Up_11_1_27 : List AQInterval := [⟨15,221,2,3510106,4007625,2656073914,2486214685,0⟩,⟨6,231,2,4007626,4482986,4547489630,4343669036,0⟩,⟨6,236,2,4482987,4770000,0,0,0⟩]
private def mask_Up_11_1_27 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Up_11_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (257742, 33809712, 11861238, 5267737878)
  | 15 => (204732, 25595130, 8504672, 3821346738)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_27 : checkProfileFor 3301 true 27 11 1 ivs_Up_11_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_27) (mask := mask_Up_11_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => subst hi; exact hyWU_189.symm)
    (by intro i hi; unfold mask_Up_11_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_1_27_6.symm | inr hi => subst hi; exact hst_Up_11_1_27_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_28_6 : statsWU 227 71 37 = (256410, 33506016, 11798412, 5198495190) := by decide +kernel
private theorem hst_Up_11_1_28_17 : statsWU 218 65 33 = (209253, 26104078, 8823034, 3882465202) := by decide +kernel
private def ivs_Up_11_1_28 : List AQInterval := [⟨17,223,2,3641177,4182190,1585065325,1412079721,0⟩,⟨6,233,2,4182191,4639392,0,0,0⟩,⟨6,238,2,4639393,4770000,0,0,0⟩]
private def mask_Up_11_1_28 (i : Nat) : Bool := (i == 6) || ((i == 17))
private def pSt_Up_11_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (256410, 33506016, 11798412, 5198495190)
  | 17 => (209253, 26104078, 8823034, 3882465202)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_28 : checkProfileFor 3301 true 28 11 1 ivs_Up_11_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_28) (mask := mask_Up_11_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => subst hi; exact hyWU_183.symm)
    (by intro i hi; unfold mask_Up_11_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_1_28_6.symm | inr hi => subst hi; exact hst_Up_11_1_28_17.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_29_6 : statsWU 226 71 37 = (255078, 33203652, 11735586, 5129858562) := by decide +kernel
private def ivs_Up_11_1_29 : List AQInterval := [⟨6,231,2,3772248,4395611,11819482770,11611014100,0⟩,⟨6,236,2,4395612,4770000,0,0,0⟩]
private def mask_Up_11_1_29 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (255078, 33203652, 11735586, 5129858562)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_29 : checkProfileFor 3301 true 29 11 1 ivs_Up_11_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_29) (mask := mask_Up_11_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_152.symm)
    (by intro i hi; unfold mask_Up_11_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_1_29_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_30_6 : statsWU 225 71 37 = (253746, 32902620, 11672760, 5061825330) := by decide +kernel
private def ivs_Up_11_1_30 : List AQInterval := [⟨6,232,2,3903319,4438747,12398479356,12188502086,0⟩,⟨6,236,2,4438748,4770000,0,0,0⟩]
private def mask_Up_11_1_30 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (253746, 32902620, 11672760, 5061825330)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_30 : checkProfileFor 3301 true 30 11 1 ivs_Up_11_1_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_30) (mask := mask_Up_11_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_152.symm)
    (by intro i hi; unfold mask_Up_11_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_1_30_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_31_6 : statsWU 224 71 37 = (252414, 32602920, 11609934, 4994392830) := by decide +kernel
private def ivs_Up_11_1_31 : List AQInterval := [⟨6,234,2,4034390,4611571,6404479356,6196088498,0⟩,⟨6,238,2,4611572,4770000,0,0,0⟩]
private def mask_Up_11_1_31 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (252414, 32602920, 11609934, 4994392830)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_31 : checkProfileFor 3301 true 31 11 1 ivs_Up_11_1_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_31) (mask := mask_Up_11_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_152.symm)
    (by intro i hi; unfold mask_Up_11_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_1_31_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_32_6 : statsWU 223 71 37 = (251082, 32304552, 11547108, 4927558398) := by decide +kernel
private def ivs_Up_11_1_32 : List AQInterval := [⟨6,235,2,4165461,4723366,0,0,0⟩,⟨6,240,2,4723367,4770000,0,0,0⟩]
private def mask_Up_11_1_32 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (251082, 32304552, 11547108, 4927558398)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_32 : checkProfileFor 3301 true 32 11 1 ivs_Up_11_1_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_32) (mask := mask_Up_11_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_152.symm)
    (by intro i hi; unfold mask_Up_11_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_1_32_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_33_6 : statsWU 222 71 37 = (249750, 32007516, 11484282, 4861319370) := by decide +kernel
private def ivs_Up_11_1_33 : List AQInterval := [⟨6,237,2,4296532,4770000,917475954,709186728,0⟩]
private def mask_Up_11_1_33 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (249750, 32007516, 11484282, 4861319370)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_33 : checkProfileFor 3301 true 33 11 1 ivs_Up_11_1_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_33) (mask := mask_Up_11_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_152.symm)
    (by intro i hi; unfold mask_Up_11_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_1_33_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_1_34_6 : statsWU 221 71 37 = (248418, 31711812, 11421456, 4795673082) := by decide +kernel
private def ivs_Up_11_1_34 : List AQInterval := [⟨6,239,2,4427603,4770000,0,0,0⟩]
private def mask_Up_11_1_34 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (248418, 31711812, 11421456, 4795673082)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_1_34 : checkProfileFor 3301 true 34 11 1 ivs_Up_11_1_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_1) (ySt := yStLit) (pSt := pSt_Up_11_1_34) (mask := mask_Up_11_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_152.symm)
    (by intro i hi; unfold mask_Up_11_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_1_34_6.symm)
    (by decide +kernel)

theorem groupUp_11_1_ok (d : Nat) (hd1 : 10 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 11 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
  | 9 => omega
  | 10 => exact ⟨ivs_Up_11_1_10, hpr_Up_11_1_10⟩
  | 11 => exact ⟨ivs_Up_11_1_11, hpr_Up_11_1_11⟩
  | 12 => exact ⟨ivs_Up_11_1_12, hpr_Up_11_1_12⟩
  | 13 => exact ⟨ivs_Up_11_1_13, hpr_Up_11_1_13⟩
  | 14 => exact ⟨ivs_Up_11_1_14, hpr_Up_11_1_14⟩
  | 15 => exact ⟨ivs_Up_11_1_15, hpr_Up_11_1_15⟩
  | 16 => exact ⟨ivs_Up_11_1_16, hpr_Up_11_1_16⟩
  | 17 => exact ⟨ivs_Up_11_1_17, hpr_Up_11_1_17⟩
  | 18 => exact ⟨ivs_Up_11_1_18, hpr_Up_11_1_18⟩
  | 19 => exact ⟨ivs_Up_11_1_19, hpr_Up_11_1_19⟩
  | 20 => exact ⟨ivs_Up_11_1_20, hpr_Up_11_1_20⟩
  | 21 => exact ⟨ivs_Up_11_1_21, hpr_Up_11_1_21⟩
  | 22 => exact ⟨ivs_Up_11_1_22, hpr_Up_11_1_22⟩
  | 23 => exact ⟨ivs_Up_11_1_23, hpr_Up_11_1_23⟩
  | 24 => exact ⟨ivs_Up_11_1_24, hpr_Up_11_1_24⟩
  | 25 => exact ⟨ivs_Up_11_1_25, hpr_Up_11_1_25⟩
  | 26 => exact ⟨ivs_Up_11_1_26, hpr_Up_11_1_26⟩
  | 27 => exact ⟨ivs_Up_11_1_27, hpr_Up_11_1_27⟩
  | 28 => exact ⟨ivs_Up_11_1_28, hpr_Up_11_1_28⟩
  | 29 => exact ⟨ivs_Up_11_1_29, hpr_Up_11_1_29⟩
  | 30 => exact ⟨ivs_Up_11_1_30, hpr_Up_11_1_30⟩
  | 31 => exact ⟨ivs_Up_11_1_31, hpr_Up_11_1_31⟩
  | 32 => exact ⟨ivs_Up_11_1_32, hpr_Up_11_1_32⟩
  | 33 => exact ⟨ivs_Up_11_1_33, hpr_Up_11_1_33⟩
  | 34 => exact ⟨ivs_Up_11_1_34, hpr_Up_11_1_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
