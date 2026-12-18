import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Lo2110 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 4 => (yB214, yT214)
  | 7 => (yB167, yT167)
  | 8 => (yB243, yT243)
  | 10 => (yB159, yT159)
  | 16 => (yB156, yT156)
  | 17 => (yB138, yT138)
  | 21 => (yB100, yT100)
  | 34 => (yB120, yT120)
  | 40 => (yB180, yT180)
  | 43 => (yB207, yT207)
  | 53 => (yB238, yT238)
  | 65 => (yB167, yT167)
  | 67 => (yB112, yT112)
  | 75 => (yB142, yT142)
  | 86 => (yB167, yT167)
  | 102 => (yB167, yT167)
  | 103 => (yB121, yT121)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo2110_1_4 : statsWU 209 61 28 = (176987, 21112232, 6983229, 3008286000) := by decide +kernel
private theorem hst_Lo2110_1_8 : statsWU 194 56 24 = (137775, 15234175, 4959100, 2014478125) := by decide +kernel
private theorem hst_Lo2110_1_102 : statsWU 209 69 30 = (217620, 26363020, 9637280, 3775348640) := by decide +kernel
private def ivs_Lo2110_1 : List AQInterval := [⟨4,170,16,132127,183660,6180804084,5307388998,0⟩,⟨4,169,15,183661,190930,0,0,0⟩,⟨4,170,15,190931,204698,0,0,0⟩,⟨8,158,13,204699,232173,1005235985,503155643,0⟩,⟨8,160,13,232174,262234,1269213127,757988287,0⟩,⟨4,174,14,262235,282017,5780707195,5067433175,0⟩,⟨4,176,14,282018,306502,6260678205,5535768115,0⟩,⟨4,178,14,306503,328522,6796149392,6059658812,0⟩,⟨4,180,14,328523,348145,7384120794,6636121184,0⟩,⟨4,181,14,348146,356203,7696106587,6942384222,0⟩,⟨4,182,14,356204,361771,8020092448,7260671148,0⟩,⟨4,180,13,361772,374856,0,0,0⟩,⟨4,181,13,374857,393251,0,0,0⟩,⟨4,182,13,393252,408406,0,0,0⟩,⟨4,183,13,408407,423048,0,0,0⟩,⟨4,185,13,423049,450827,0,0,0⟩,⟨102,189,14,450828,463711,5118618289,4251929574,0⟩,⟨102,190,14,463712,475649,6754000631,5880126216,0⟩,⟨102,191,14,475650,486679,8433783055,7552750730,0⟩,⟨4,189,13,486680,500636,0,0,0⟩,⟨4,187,12,500637,514076,13364913665,12731601003,0⟩,⟨4,188,12,514077,525200,13879401375,13241073412,0⟩,⟨4,189,12,525201,535275,14410389135,13767061354,0⟩,⟨4,193,13,535276,539151,755735185,54903145,0⟩,⟨4,154,0,539152,3970000,0,0,0⟩]
private def mask_Lo2110_1 (i : Nat) : Bool := (i == 4) || ((i == 8) || ((i == 102)))
private def pSt_Lo2110_1 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (176987, 21112232, 6983229, 3008286000)
  | 8 => (137775, 15234175, 4959100, 2014478125)
  | 102 => (217620, 26363020, 9637280, 3775348640)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo2110_1 : checkProfileFor 2110 false 1 2 1 ivs_Lo2110_1 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo2110) (ySt := yStLit) (pSt := pSt_Lo2110_1) (mask := mask_Lo2110_1) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo2110_1 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_214.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_243.symm | inr hi => subst hi; exact hyWU_167.symm)
    (by intro i hi; unfold mask_Lo2110_1 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo2110_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo2110_1_8.symm | inr hi => subst hi; exact hst_Lo2110_1_102.symm)
    (by decide +kernel)

private theorem hst_Lo2110_2_53 : statsWU 215 57 26 = (162000, 19660464, 5982678, 2872401984) := by decide +kernel
private theorem hst_Lo2110_2_75 : statsWU 215 73 33 = (250223, 31300876, 11757659, 4616769084) := by decide +kernel
private def ivs_Lo2110_2 : List AQInterval := [⟨53,180,13,263198,320613,18690820581,18061785594,0⟩,⟨53,182,13,320614,343989,19460396723,18821807534,0⟩,⟨53,184,13,343990,365314,20289172969,19641064514,0⟩,⟨53,183,12,365315,388572,3728225088,3181984848,0⟩,⟨53,185,12,388573,422047,4808602916,4253444468,0⟩,⟨53,187,12,422048,452251,5922280757,5358205689,0⟩,⟨53,189,12,452252,479860,7091458626,6518472099,0⟩,⟨53,191,12,479861,504918,8334636543,7752749673,0⟩,⟨53,193,12,504919,527125,9670314533,9079546376,0⟩,⟨53,194,12,527126,535585,10380703565,9785504888,0⟩,⟨53,195,12,535586,540346,11120692627,10521072164,0⟩,⟨53,192,11,540347,560903,0,0,0⟩,⟨53,193,11,560904,582664,0,0,0⟩,⟨53,195,11,582665,618565,368704100,0,0⟩,⟨75,204,13,618566,644844,8770382854,7849534605,0⟩,⟨75,206,13,644845,670743,13358346256,12422476321,0⟩,⟨75,207,13,670744,682700,15707828085,14764492168,0⟩,⟨75,208,13,682701,694032,18090610005,17139840660,0⟩,⟨75,209,13,694033,704073,20506692020,19548523389,0⟩,⟨75,210,13,704074,712544,22956074135,21990542345,0⟩,⟨75,211,13,712545,717197,25435056354,24462199517,0⟩,⟨75,159,0,717198,3970000,0,0,0⟩]
private def mask_Lo2110_2 (i : Nat) : Bool := (i == 53) || ((i == 75))
private def pSt_Lo2110_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 53 => (162000, 19660464, 5982678, 2872401984)
  | 75 => (250223, 31300876, 11757659, 4616769084)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo2110_2 : checkProfileFor 2110 false 2 2 1 ivs_Lo2110_2 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo2110) (ySt := yStLit) (pSt := pSt_Lo2110_2) (mask := mask_Lo2110_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo2110_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo2110_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo2110_2_53.symm | inr hi => subst hi; exact hst_Lo2110_2_75.symm)
    (by decide +kernel)

private theorem hst_Lo2110_3_34 : statsWU 237 78 35 = (315216, 43286628, 15837114, 7026771444) := by decide +kernel
private theorem hst_Lo2110_3_40 : statsWU 237 66 30 = (235135, 31631966, 10047162, 5101546310) := by decide +kernel
private def ivs_Lo2110_3 : List AQInterval := [⟨40,209,14,394269,456447,0,0,0⟩,⟨40,211,14,456448,481182,289874405,0,0⟩,⟨40,213,14,481183,503402,1836440627,859872237,0⟩,⟨40,215,14,503403,523141,3453306989,2463210824,0⟩,⟨40,216,14,523142,532340,4285790234,3288953009,0⟩,⟨40,217,14,532341,539587,5133073528,4129513108,0⟩,⟨40,215,13,539588,558145,0,0,0⟩,⟨40,216,13,558146,572046,0,0,0⟩,⟨40,217,13,572047,585357,0,0,0⟩,⟨34,221,14,585358,602104,3785713819,2560093434,0⟩,⟨34,223,14,602105,630095,8018468253,6774303998,0⟩,⟨34,225,14,630096,655563,12358522976,11095918071,0⟩,⟨34,227,14,655564,678660,16798478026,15517551571,0⟩,⟨34,229,14,678661,699537,21327233440,20028120415,0⟩,⟨34,230,14,699538,709190,23621211295,22313060565,0⟩,⟨34,231,14,709191,716614,25933689255,24616540520,0⟩,⟨34,232,14,716615,721396,28264667325,26938562270,0⟩,⟨34,228,13,721397,739556,0,0,0⟩,⟨34,229,13,739557,757366,0,0,0⟩,⟨34,231,13,757367,788438,0,0,0⟩,⟨34,233,13,788439,817777,0,0,0⟩,⟨34,235,13,817778,845341,0,0,0⟩,⟨34,237,13,845342,872048,0,0,0⟩,⟨34,239,13,872049,897927,0,0,0⟩,⟨34,176,0,897928,3970000,0,0,0⟩]
private def mask_Lo2110_3 (i : Nat) : Bool := (i == 34) || ((i == 40))
private def pSt_Lo2110_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 34 => (315216, 43286628, 15837114, 7026771444)
  | 40 => (235135, 31631966, 10047162, 5101546310)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo2110_3 : checkProfileFor 2110 false 3 2 1 ivs_Lo2110_3 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo2110) (ySt := yStLit) (pSt := pSt_Lo2110_3) (mask := mask_Lo2110_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo2110_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_120.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Lo2110_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo2110_3_34.symm | inr hi => subst hi; exact hst_Lo2110_3_40.symm)
    (by decide +kernel)

private theorem hst_Lo2110_4_10 : statsWU 242 70 33 = (268736, 37080077, 12198826, 6114171329) := by decide +kernel
private theorem hst_Lo2110_4_16 : statsWU 242 71 33 = (275145, 38028575, 12653865, 6273828665) := by decide +kernel
private theorem hst_Lo2110_4_17 : statsWU 242 74 33 = (294168, 40862815, 14042476, 6752160079) := by decide +kernel
private theorem hst_Lo2110_4_21 : statsWU 261 90 38 = (448539, 68253718, 25817038, 12226741826) := by decide +kernel
private def ivs_Lo2110_4 : List AQInterval := [⟨16,226,15,525340,538120,1612302345,342405741,0⟩,⟨10,223,14,538121,554667,0,0,0⟩,⟨10,220,13,554668,569780,3723533511,2743351230,0⟩,⟨10,221,13,569781,588514,4256015805,3268663307,0⟩,⟨10,223,13,588515,619029,5334480441,4332802992,0⟩,⟨21,249,16,619030,632739,0,0,0⟩,⟨21,251,16,632740,657606,98446085,0,0⟩,⟨21,252,16,657607,668928,2573713115,514243061,0⟩,⟨21,254,16,668929,688139,7531647573,5445625365,0⟩,⟨21,255,16,688140,697149,10006915011,7907700096,0⟩,⟨21,256,16,697150,704545,12482182596,10369833333,0⟩,⟨21,257,16,704546,711281,14953750333,12828327463,0⟩,⟨17,232,13,711282,720127,21418589534,20257464975,0⟩,⟨17,232,13,720128,724048,0,0,0⟩,⟨21,250,14,724049,737543,2855824488,1158139343,0⟩,⟨21,251,14,737544,757337,6178394881,4468599251,0⟩,⟨21,253,14,757338,788818,12901235903,11167304658,0⟩,⟨21,255,14,788819,816880,19716577270,17958637450,0⟩,⟨21,258,14,816881,854576,30094990050,28301310305,0⟩,⟨21,261,14,854577,889024,40628803817,38799759312,0⟩,⟨21,263,14,889025,909733,47721646939,45869260819,0⟩,⟨21,260,13,909734,953447,0,0,0⟩,⟨21,263,13,953448,999646,0,0,0⟩,⟨21,266,13,999647,1043373,2197325515,539818755,0⟩,⟨21,269,13,1043374,1079376,14651445266,12960743351,0⟩,⟨21,194,0,1079377,3970000,0,0,0⟩]
private def mask_Lo2110_4 (i : Nat) : Bool := (i == 10) || ((i == 16) || ((i == 17) || ((i == 21))))
private def pSt_Lo2110_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (268736, 37080077, 12198826, 6114171329)
  | 16 => (275145, 38028575, 12653865, 6273828665)
  | 17 => (294168, 40862815, 14042476, 6752160079)
  | 21 => (448539, 68253718, 25817038, 12226741826)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo2110_4 : checkProfileFor 2110 false 4 2 1 ivs_Lo2110_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo2110) (ySt := yStLit) (pSt := pSt_Lo2110_4) (mask := mask_Lo2110_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo2110_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_159.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_138.symm | inr hi => subst hi; exact hyWU_100.symm)
    (by intro i hi; unfold mask_Lo2110_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo2110_4_10.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo2110_4_16.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo2110_4_17.symm | inr hi => subst hi; exact hst_Lo2110_4_21.symm)
    (by decide +kernel)

private theorem hst_Lo2110_5_21 : statsWU 260 90 38 = (446472, 67714231, 25694630, 12085935719) := by decide +kernel
private theorem hst_Lo2110_5_67 : statsWU 260 82 34 = (377300, 56524685, 19794670, 10046708385) := by decide +kernel
private theorem hst_Lo2110_5_103 : statsWU 260 78 33 = (347208, 51694501, 17390864, 9169731609) := by decide +kernel
private def ivs_Lo2110_5 : List AQInterval := [⟨67,251,15,656411,698366,1505367555,0,0⟩,⟨67,252,15,698367,707111,3051941550,1361008978,0⟩,⟨67,253,15,707112,713773,4583715645,2882334430,0⟩,⟨103,250,14,713774,718712,39737985446,38259043331,0⟩,⟨103,246,13,718713,740170,0,0,0⟩,⟨103,248,13,740171,776519,396392575,0,0⟩,⟨21,254,14,776520,799831,13300806541,11555175706,0⟩,⟨21,256,14,799832,827026,19476048095,17706551605,0⟩,⟨21,258,14,827027,852158,25654990050,23861786705,0⟩,⟨21,260,14,852159,875357,31830232444,30013496924,0⟩,⟨21,262,14,875358,896749,37990675314,36150598179,0⟩,⟨21,259,13,896750,933834,0,0,0⟩,⟨21,262,13,933835,981436,0,0,0⟩,⟨21,265,13,981437,1025654,0,0,0⟩,⟨21,268,13,1025655,1065766,6159971909,4480758380,0⟩,⟨21,271,13,1065767,1099865,17570692323,15858658804,0⟩,⟨21,268,12,1099866,1160833,0,0,0⟩,⟨21,272,12,1160834,1221771,0,0,0⟩,⟨21,276,12,1221772,1279809,2907960185,1343541191,0⟩,⟨21,194,0,1279810,3970000,0,0,0⟩]
private def mask_Lo2110_5 (i : Nat) : Bool := (i == 21) || ((i == 67) || ((i == 103)))
private def pSt_Lo2110_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (446472, 67714231, 25694630, 12085935719)
  | 67 => (377300, 56524685, 19794670, 10046708385)
  | 103 => (347208, 51694501, 17390864, 9169731609)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo2110_5 : checkProfileFor 2110 false 5 2 1 ivs_Lo2110_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo2110) (ySt := yStLit) (pSt := pSt_Lo2110_5) (mask := mask_Lo2110_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo2110_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_100.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_112.symm | inr hi => subst hi; exact hyWU_121.symm)
    (by intro i hi; unfold mask_Lo2110_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo2110_5_21.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo2110_5_67.symm | inr hi => subst hi; exact hst_Lo2110_5_103.symm)
    (by decide +kernel)

private theorem hst_Lo2110_6_7 : statsWU 204 69 30 = (211420, 25079620, 9355180, 3509672440) := by decide +kernel
private theorem hst_Lo2110_6_65 : statsWU 202 69 30 = (208940, 24574940, 9242340, 3406969440) := by decide +kernel
private theorem hst_Lo2110_6_86 : statsWU 203 69 30 = (210180, 24826660, 9298760, 3458068600) := by decide +kernel
private def ivs_Lo2110_6 : List AQInterval := [⟨86,202,11,787482,824066,2022307007,1349987904,0⟩,⟨7,204,11,824067,843678,5534278659,4850356834,0⟩,⟨65,204,11,843679,863839,5342279881,4658862246,0⟩,⟨86,206,11,863840,879718,8806251731,8111314744,0⟩,⟨86,207,11,879719,890812,10458238086,9757720073,0⟩,⟨65,207,11,890813,894923,10298238950,9598079825,0⟩,⟨86,208,11,894924,896452,12090224518,11384158033,0⟩,⟨86,203,10,896453,921391,0,0,0⟩,⟨7,205,10,921392,954960,0,0,0⟩,⟨7,207,10,954961,998047,0,0,0⟩,⟨65,208,10,998048,1041362,1606455029,992941948,0⟩,⟨65,210,10,1041363,1071410,6054429955,5430521032,0⟩,⟨65,212,10,1071411,1097555,10486405141,9852205184,0⟩,⟨86,208,9,1097556,1156527,90649193,0,0⟩,⟨65,210,9,1156528,1211728,5686626552,5140803162,0⟩,⟨65,213,9,1211729,1263755,13758592535,13198463250,0⟩,⟨65,216,9,1263756,1315220,0,0,0⟩,⟨65,211,8,1315221,1397583,21042784207,20558025769,0⟩,⟨65,214,8,1397584,1458128,30318753895,29821040950,0⟩,⟨65,152,0,1458129,3970000,0,0,0⟩]
private def mask_Lo2110_6 (i : Nat) : Bool := (i == 7) || ((i == 65) || ((i == 86)))
private def pSt_Lo2110_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (211420, 25079620, 9355180, 3509672440)
  | 65 => (208940, 24574940, 9242340, 3406969440)
  | 86 => (210180, 24826660, 9298760, 3458068600)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo2110_6 : checkProfileFor 2110 false 6 2 1 ivs_Lo2110_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo2110) (ySt := yStLit) (pSt := pSt_Lo2110_6) (mask := mask_Lo2110_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo2110_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => subst hi; exact hyWU_167.symm)
    (by intro i hi; unfold mask_Lo2110_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo2110_6_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo2110_6_65.symm | inr hi => subst hi; exact hst_Lo2110_6_86.symm)
    (by decide +kernel)

private theorem hst_Lo2110_7_43 : statsWU 185 62 28 = (157325, 16903810, 6275745, 2144678760) := by decide +kernel
private def ivs_Lo2110_7 : List AQInterval := [⟨43,187,9,918553,956394,0,0,0⟩,⟨43,188,9,956395,981000,1266960926,854322699,0⟩,⟨43,190,9,981001,1020608,4622942011,4202461446,0⟩,⟨43,192,9,1020609,1054755,7930923264,7502671821,0⟩,⟨43,193,9,1054756,1069979,9562913961,9130807251,0⟩,⟨43,194,9,1069980,1083453,11178904709,10742964567,0⟩,⟨43,195,9,1083454,1097709,0,0,0⟩,⟨43,189,8,1097710,1132684,8451089054,8088604631,0⟩,⟨43,191,8,1132685,1183826,12599072139,12229460772,0⟩,⟨43,193,8,1183827,1227250,16751055357,16374369450,0⟩,⟨43,195,8,1227251,1264832,20899038730,20515340215,0⟩,⟨43,197,8,1264833,1309693,0,0,0⟩,⟨43,199,8,1309694,1349433,0,0,0⟩,⟨43,193,7,1349434,1416458,34539177076,34209048153,0⟩,⟨43,196,7,1416459,1483613,41891155250,41551631719,0⟩,⟨43,198,7,1483614,1560681,0,0,0⟩,⟨43,201,7,1560682,1630831,5295169765,4965040842,0⟩,⟨43,140,0,1630832,3970000,0,0,0⟩]
private def mask_Lo2110_7 (i : Nat) : Bool := (i == 43)
private def pSt_Lo2110_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 43 => (157325, 16903810, 6275745, 2144678760)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo2110_7 : checkProfileFor 2110 false 7 2 1 ivs_Lo2110_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo2110) (ySt := yStLit) (pSt := pSt_Lo2110_7) (mask := mask_Lo2110_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo2110_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_207.symm)
    (by intro i hi; unfold mask_Lo2110_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo2110_7_43.symm)
    (by decide +kernel)

theorem groupLo2110_ok (d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ 7) :
    ∃ ivs : List AQInterval, checkProfileFor 2110 false d 2 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => exact ⟨ivs_Lo2110_1, hpr_Lo2110_1⟩
  | 2 => exact ⟨ivs_Lo2110_2, hpr_Lo2110_2⟩
  | 3 => exact ⟨ivs_Lo2110_3, hpr_Lo2110_3⟩
  | 4 => exact ⟨ivs_Lo2110_4, hpr_Lo2110_4⟩
  | 5 => exact ⟨ivs_Lo2110_5, hpr_Lo2110_5⟩
  | 6 => exact ⟨ivs_Lo2110_6, hpr_Lo2110_6⟩
  | 7 => exact ⟨ivs_Lo2110_7, hpr_Lo2110_7⟩
  | _ + 8 => omega

private def pTbl_Lo2280 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 7 => (yB167, yT167)
  | 20 => (yB140, yT140)
  | 21 => (yB100, yT100)
  | 22 => (yB121, yT121)
  | 28 => (yB127, yT127)
  | 29 => (yB86, yT86)
  | 33 => (yB96, yT96)
  | 34 => (yB120, yT120)
  | 39 => (yB107, yT107)
  | 51 => (yB207, yT207)
  | 52 => (yB175, yT175)
  | 54 => (yB214, yT214)
  | 67 => (yB112, yT112)
  | 94 => (yB96, yT96)
  | 95 => (yB120, yT120)
  | 104 => (yB258, yT258)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo2280_1_54 : statsWU 223 61 28 = (190791, 24100798, 7540667, 3655534854) := by decide +kernel
private theorem hst_Lo2280_1_104 : statsWU 223 53 25 = (148915, 18529550, 5134805, 2799062890) := by decide +kernel
private def ivs_Lo2280_1 : List AQInterval := [⟨104,176,14,132127,184815,5259789786,4619970294,0⟩,⟨104,177,13,184816,215318,0,0,0⟩,⟨104,180,13,215319,254663,0,0,0⟩,⟨54,184,14,254664,285077,16936659759,16164566616,0⟩,⟨54,186,14,285078,309256,17872730525,17088931043,0⟩,⟨54,188,14,309257,331759,18923501395,18128024555,0⟩,⟨54,190,14,331760,352572,20107472405,19300359495,0⟩,⟨54,192,14,352573,369699,21428343592,20609650192,0⟩,⟨54,191,13,369700,399663,0,0,0⟩,⟨54,193,13,399664,429165,0,0,0⟩,⟨54,195,13,429166,457124,0,0,0⟩,⟨54,197,13,457125,483593,64777956,0,0⟩,⟨54,199,13,483594,507105,1652050870,917768801,0⟩,⟨54,201,13,507106,527641,3416923905,2671747362,0⟩,⟨54,202,13,527642,535403,4371510479,3620901388,0⟩,⟨54,203,13,535404,540929,5374197096,4618167367,0⟩,⟨54,164,0,540930,3970000,0,0,0⟩]
private def mask_Lo2280_1 (i : Nat) : Bool := (i == 54) || ((i == 104))
private def pSt_Lo2280_1 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 54 => (190791, 24100798, 7540667, 3655534854)
  | 104 => (148915, 18529550, 5134805, 2799062890)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo2280_1 : checkProfileFor 2280 false 1 2 1 ivs_Lo2280_1 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo2280) (ySt := yStLit) (pSt := pSt_Lo2280_1) (mask := mask_Lo2280_1) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo2280_1 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_214.symm | inr hi => subst hi; exact hyWU_258.symm)
    (by intro i hi; unfold mask_Lo2280_1 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo2280_1_54.symm | inr hi => subst hi; exact hst_Lo2280_1_104.symm)
    (by decide +kernel)

private theorem hst_Lo2280_2_34 : statsWU 238 78 35 = (316800, 43663620, 15918840, 7116495540) := by decide +kernel
private theorem hst_Lo2280_2_51 : statsWU 238 62 28 = (211120, 28308350, 8481340, 4575029270) := by decide +kernel
private def ivs_Lo2280_2 : List AQInterval := [⟨51,200,15,263198,311993,0,0,0⟩,⟨51,200,14,311994,338041,29401670031,28513217379,0⟩,⟨51,202,14,338042,358723,30356240005,29455764605,0⟩,⟨51,204,14,358724,381737,0,0,0⟩,⟨51,203,13,381738,405705,8563548440,7787860065,0⟩,⟨51,205,13,405706,435037,9836320364,9049349249,0⟩,⟨51,207,13,435038,462093,11142392301,10344140034,0⟩,⟨51,209,13,462094,486925,12503964266,11694436008,0⟩,⟨51,211,13,486926,509571,13939536279,13118743146,0⟩,⟨51,212,13,509572,520083,14690622311,13864203291,0⟩,⟨51,213,13,520084,529303,15467608365,14635569413,0⟩,⟨51,214,13,529304,536898,16274194445,15436542707,0⟩,⟨51,215,13,536899,538992,17110380555,16267124765,0⟩,⟨51,212,12,538993,562861,0,0,0⟩,⟨51,213,12,562862,582628,0,0,0⟩,⟨34,221,14,582629,602156,4969713819,3743966394,0⟩,⟨34,223,14,602157,630188,9627968253,8383631303,0⟩,⟨34,225,14,630189,655660,14467522976,13204691781,0⟩,⟨34,227,14,655661,678724,19480978026,18199763746,0⟩,⟨34,229,14,678725,699541,24657233440,23357763115,0⟩,⟨34,230,14,699542,709157,27302711295,25994165550,0⟩,⟨34,231,14,709158,716499,29985189255,28667605805,0⟩,⟨34,232,14,716500,721122,32704667325,31378085870,0⟩,⟨34,176,0,721123,3970000,0,0,0⟩]
private def mask_Lo2280_2 (i : Nat) : Bool := (i == 34) || ((i == 51))
private def pSt_Lo2280_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 34 => (316800, 43663620, 15918840, 7116495540)
  | 51 => (211120, 28308350, 8481340, 4575029270)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo2280_2 : checkProfileFor 2280 false 2 2 1 ivs_Lo2280_2 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo2280) (ySt := yStLit) (pSt := pSt_Lo2280_2) (mask := mask_Lo2280_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo2280_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_120.symm | inr hi => subst hi; exact hyWU_207.symm)
    (by intro i hi; unfold mask_Lo2280_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo2280_2_34.symm | inr hi => subst hi; exact hst_Lo2280_2_51.symm)
    (by decide +kernel)

private theorem hst_Lo2280_3_20 : statsWU 262 74 31 = (318208, 47398560, 15125792, 8453733024) := by decide +kernel
private theorem hst_Lo2280_3_21 : statsWU 262 90 38 = (450606, 68795272, 25939446, 12368628974) := by decide +kernel
private theorem hst_Lo2280_3_67 : statsWU 262 82 34 = (380730, 57421630, 19979330, 10281260360) := by decide +kernel
private def ivs_Lo2280_3 : List AQInterval := [⟨20,229,15,394269,445942,19391969881,18028131564,0⟩,⟨20,231,15,445943,469575,21441725545,20060065898,0⟩,⟨20,233,15,469576,491476,23554381330,22154941641,0⟩,⟨20,235,15,491477,511677,25741037275,24323873124,0⟩,⟨20,237,15,511678,530224,27997993420,26563176664,0⟩,⟨20,238,15,530225,537746,29148671580,27705060877,0⟩,⟨20,236,14,537747,557160,0,0,0⟩,⟨20,237,14,557161,573481,0,0,0⟩,⟨20,239,14,573482,601625,0,0,0⟩,⟨67,244,15,601626,621762,0,0,0⟩,⟨67,246,15,621763,647489,0,0,0⟩,⟨67,248,15,647490,671483,1342646120,0,0⟩,⟨67,250,15,671484,691610,5723393655,4052860134,0⟩,⟨67,252,15,691611,709183,10211441550,8519740783,0⟩,⟨67,253,15,709184,717039,12494315645,10792085644,0⟩,⟨67,250,14,717040,732253,0,0,0⟩,⟨21,251,14,732254,758022,8028394881,6318400751,0⟩,⟨21,253,14,758023,789307,15287735903,13553548593,0⟩,⟨21,255,14,789308,817268,22713577270,20955315880,0⟩,⟨21,258,14,817269,854942,34146490050,32352375590,0⟩,⟨21,261,14,854943,889316,45901303817,44071693587,0⟩,⟨21,263,14,889317,910009,53900646939,52047597829,0⟩,⟨21,194,0,910010,3970000,0,0,0⟩]
private def mask_Lo2280_3 (i : Nat) : Bool := (i == 20) || ((i == 21) || ((i == 67)))
private def pSt_Lo2280_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (318208, 47398560, 15125792, 8453733024)
  | 21 => (450606, 68795272, 25939446, 12368628974)
  | 67 => (380730, 57421630, 19979330, 10281260360)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo2280_3 : checkProfileFor 2280 false 3 2 1 ivs_Lo2280_3 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo2280) (ySt := yStLit) (pSt := pSt_Lo2280_3) (mask := mask_Lo2280_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo2280_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_140.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_100.symm | inr hi => subst hi; exact hyWU_112.symm)
    (by intro i hi; unfold mask_Lo2280_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo2280_3_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo2280_3_21.symm | inr hi => subst hi; exact hst_Lo2280_3_67.symm)
    (by decide +kernel)

private theorem hst_Lo2280_4_28 : statsWU 276 76 34 = (359695, 56279475, 17691485, 10563822255) := by decide +kernel
private theorem hst_Lo2280_4_33 : statsWU 276 92 41 = (504504, 80818738, 29885933, 15283626358) := by decide +kernel
private theorem hst_Lo2280_4_39 : statsWU 276 87 38 = (455325, 72411625, 25497745, 13660580375) := by decide +kernel
private def ivs_Lo2280_4 : List AQInterval := [⟨28,253,16,525340,544172,13589379883,11833134856,0⟩,⟨28,250,15,544173,553048,0,0,0⟩,⟨28,251,15,553049,565165,0,0,0⟩,⟨28,252,15,565166,576817,0,0,0⟩,⟨39,256,16,576818,591015,0,0,0⟩,⟨39,258,16,591016,616899,0,0,0⟩,⟨39,260,16,616900,641370,0,0,0⟩,⟨39,262,16,641371,664160,1711517204,0,0⟩,⟨39,264,16,664161,683797,6077453667,3954306798,0⟩,⟨39,266,16,683798,701129,10480390525,8331703852,0⟩,⟨39,267,16,701130,709210,12689259115,10527865663,0⟩,⟨39,268,16,709211,716009,14905527820,12731472450,0⟩,⟨39,269,16,716010,721219,17125496645,14938826600,0⟩,⟨39,265,15,721220,730217,0,0,0⟩,⟨33,266,15,730218,751835,0,0,0⟩,⟨33,268,15,751836,781823,0,0,0⟩,⟨33,270,15,781824,809037,0,0,0⟩,⟨33,273,15,809038,847313,1456073230,0,0⟩,⟨33,276,15,847314,879106,11978774610,9783908897,0⟩,⟨33,278,15,879107,898232,19093809455,16872313776,0⟩,⟨33,275,14,898233,927949,0,0,0⟩,⟨39,272,13,927950,967753,0,0,0⟩,⟨33,275,13,967754,1012845,49730754050,47880975426,0⟩,⟨33,278,13,1012846,1052625,62802767990,60917420945,0⟩,⟨33,281,13,1052626,1088961,76174482788,74253875791,0⟩,⟨33,205,0,1088962,3970000,0,0,0⟩]
private def mask_Lo2280_4 (i : Nat) : Bool := (i == 28) || ((i == 33) || ((i == 39)))
private def pSt_Lo2280_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 28 => (359695, 56279475, 17691485, 10563822255)
  | 33 => (504504, 80818738, 29885933, 15283626358)
  | 39 => (455325, 72411625, 25497745, 13660580375)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo2280_4 : checkProfileFor 2280 false 4 2 1 ivs_Lo2280_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo2280) (ySt := yStLit) (pSt := pSt_Lo2280_4) (mask := mask_Lo2280_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo2280_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_127.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_96.symm | inr hi => subst hi; exact hyWU_107.symm)
    (by intro i hi; unfold mask_Lo2280_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo2280_4_28.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo2280_4_33.symm | inr hi => subst hi; exact hst_Lo2280_4_39.symm)
    (by decide +kernel)

private theorem hst_Lo2280_5_29 : statsWU 298 100 45 = (641424, 111044276, 41338705, 22677990524) := by decide +kernel
private theorem hst_Lo2280_5_94 : statsWU 298 92 41 = (552552, 94632538, 32809623, 19257027790) := by decide +kernel
private def ivs_Lo2280_5 : List AQInterval := [⟨94,286,17,656411,695887,15111233976,12344100306,0⟩,⟨94,288,17,695888,711227,19173758889,16376379774,0⟩,⟨94,289,17,711228,717125,21182821521,18370391739,0⟩,⟨94,286,16,717126,732029,0,0,0⟩,⟨29,287,16,732030,756158,92853019,0,0⟩,⟨29,289,16,756159,783435,7533468853,4701594408,0⟩,⟨29,291,16,783436,807954,15011085060,12145142457,0⟩,⟨29,294,16,807955,841331,26281160164,23364424587,0⟩,⟨29,297,16,841332,872201,37584536348,34617432984,0⟩,⟨29,299,16,872202,891355,45121354475,42120938841,0⟩,⟨29,301,16,891356,908670,52650773189,49617279118,0⟩,⟨29,298,15,908671,944904,0,0,0⟩,⟨29,301,15,944905,983046,0,0,0⟩,⟨29,304,15,983047,1019852,0,0,0⟩,⟨29,307,15,1019853,1054991,0,0,0⟩,⟨29,310,15,1054992,1089086,1580206785,0,0⟩,⟨29,307,14,1089087,1133827,0,0,0⟩,⟨29,304,13,1133828,1193133,47949820578,45610544527,0⟩,⟨29,308,13,1193134,1245720,69846285589,67451069459,0⟩,⟨29,312,13,1245721,1293060,92234852264,89784303862,0⟩,⟨29,222,0,1293061,3970000,0,0,0⟩]
private def mask_Lo2280_5 (i : Nat) : Bool := (i == 29) || ((i == 94))
private def pSt_Lo2280_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 29 => (641424, 111044276, 41338705, 22677990524)
  | 94 => (552552, 94632538, 32809623, 19257027790)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo2280_5 : checkProfileFor 2280 false 5 2 1 ivs_Lo2280_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo2280) (ySt := yStLit) (pSt := pSt_Lo2280_5) (mask := mask_Lo2280_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo2280_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_86.symm | inr hi => subst hi; exact hyWU_96.symm)
    (by intro i hi; unfold mask_Lo2280_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo2280_5_29.symm | inr hi => subst hi; exact hst_Lo2280_5_94.symm)
    (by decide +kernel)

private theorem hst_Lo2280_6_22 : statsWU 224 78 33 = (290904, 38040781, 14501612, 5852628369) := by decide +kernel
private theorem hst_Lo2280_6_52 : statsWU 210 67 30 = (209095, 25339369, 9024813, 3640609589) := by decide +kernel
private theorem hst_Lo2280_6_95 : statsWU 234 78 35 = (310464, 42165156, 15591936, 6762100884) := by decide +kernel
private def ivs_Lo2280_6 : List AQInterval := [⟨52,206,11,787482,803162,1990319315,1322889664,0⟩,⟨52,207,11,803163,819492,3602305846,2929369011,0⟩,⟨22,223,12,819493,837168,21405449861,20390919934,0⟩,⟨22,224,12,837169,851494,23633431025,22611202077,0⟩,⟨22,225,12,851495,864811,25841412275,24811520433,0⟩,⟨22,226,12,864812,877171,28029393615,26991876594,0⟩,⟨22,227,12,877172,888627,30193375049,29148272549,0⟩,⟨95,235,12,888628,896947,57201180915,56076326673,0⟩,⟨22,223,11,896948,915650,0,0,0⟩,⟨22,224,11,915651,942254,0,0,0⟩,⟨22,226,11,942255,982576,3213723313,2309559386,0⟩,⟨22,228,11,982577,1015935,8949688345,8031072824,0⟩,⟨22,230,11,1015936,1046556,14681653656,13748697701,0⟩,⟨22,232,11,1046557,1074648,20397619275,19450446750,0⟩,⟨22,234,11,1074649,1100374,26085585231,25124332704,0⟩,⟨22,230,10,1100375,1167507,3165938220,2347097136,0⟩,⟨22,233,10,1167508,1220652,13353890530,12515105357,0⟩,⟨22,236,10,1220653,1268295,23637843425,22779336880,0⟩,⟨22,232,9,1268296,1349217,14650151559,13914866271,0⟩,⟨22,236,9,1349218,1427190,30118094325,29358551940,0⟩,⟨22,240,9,1427191,1495030,45906038051,45122587929,0⟩,⟨95,176,0,1495031,3970000,0,0,0⟩]
private def mask_Lo2280_6 (i : Nat) : Bool := (i == 22) || ((i == 52) || ((i == 95)))
private def pSt_Lo2280_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 22 => (290904, 38040781, 14501612, 5852628369)
  | 52 => (209095, 25339369, 9024813, 3640609589)
  | 95 => (310464, 42165156, 15591936, 6762100884)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo2280_6 : checkProfileFor 2280 false 6 2 1 ivs_Lo2280_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo2280) (ySt := yStLit) (pSt := pSt_Lo2280_6) (mask := mask_Lo2280_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo2280_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_121.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_120.symm)
    (by intro i hi; unfold mask_Lo2280_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo2280_6_22.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo2280_6_52.symm | inr hi => subst hi; exact hst_Lo2280_6_95.symm)
    (by decide +kernel)

private theorem hst_Lo2280_7_7 : statsWU 203 69 30 = (210180, 24826660, 9298760, 3458068600) := by decide +kernel
private def ivs_Lo2280_7 : List AQInterval := [⟨7,207,10,918553,989517,0,0,0⟩,⟨7,209,10,989518,1028075,1710441415,1091513254,0⟩,⟨7,211,10,1028076,1058358,5678416221,5049092218,0⟩,⟨7,213,10,1058359,1084774,9578391274,8938776237,0⟩,⟨7,208,9,1084775,1132030,0,0,0⟩,⟨7,210,9,1132031,1177277,4090625859,3544685751,0⟩,⟨7,213,9,1177278,1233486,11554591545,10994287977,0⟩,⟨7,215,9,1233487,1266849,16518568919,15948790152,0⟩,⟨7,217,9,1266850,1302176,0,0,0⟩,⟨7,212,8,1302177,1380512,22474773405,21985584447,0⟩,⟨7,215,8,1380513,1443171,31222742961,30720599496,0⟩,⟨7,218,8,1443172,1512515,0,0,0⟩,⟨7,221,8,1512516,1576211,0,0,0⟩,⟨7,215,7,1576212,1662572,60726895659,60282445028,0⟩,⟨7,154,0,1662573,3970000,0,0,0⟩]
private def mask_Lo2280_7 (i : Nat) : Bool := (i == 7)
private def pSt_Lo2280_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (210180, 24826660, 9298760, 3458068600)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo2280_7 : checkProfileFor 2280 false 7 2 1 ivs_Lo2280_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo2280) (ySt := yStLit) (pSt := pSt_Lo2280_7) (mask := mask_Lo2280_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo2280_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_167.symm)
    (by intro i hi; unfold mask_Lo2280_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo2280_7_7.symm)
    (by decide +kernel)

theorem groupLo2280_ok (d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ 7) :
    ∃ ivs : List AQInterval, checkProfileFor 2280 false d 2 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => exact ⟨ivs_Lo2280_1, hpr_Lo2280_1⟩
  | 2 => exact ⟨ivs_Lo2280_2, hpr_Lo2280_2⟩
  | 3 => exact ⟨ivs_Lo2280_3, hpr_Lo2280_3⟩
  | 4 => exact ⟨ivs_Lo2280_4, hpr_Lo2280_4⟩
  | 5 => exact ⟨ivs_Lo2280_5, hpr_Lo2280_5⟩
  | 6 => exact ⟨ivs_Lo2280_6, hpr_Lo2280_6⟩
  | 7 => exact ⟨ivs_Lo2280_7, hpr_Lo2280_7⟩
  | _ + 8 => omega

private def pTbl_Lo2450 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 18 => (yB81, yT81)
  | 20 => (yB140, yT140)
  | 21 => (yB100, yT100)
  | 22 => (yB121, yT121)
  | 23 => (yB100, yT100)
  | 28 => (yB127, yT127)
  | 33 => (yB96, yT96)
  | 39 => (yB107, yT107)
  | 40 => (yB180, yT180)
  | 78 => (yB108, yT108)
  | 87 => (yB234, yT234)
  | 95 => (yB120, yT120)
  | 105 => (yB88, yT88)
  | 118 => (yB85, yT85)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo2450_1_40 : statsWU 239 66 30 = (237429, 32179085, 10147354, 5232034765) := by decide +kernel
private theorem hst_Lo2450_1_87 : statsWU 239 58 27 = (189056, 25266080, 7129038, 4092244128) := by decide +kernel
private def ivs_Lo2450_1 : List AQInterval := [⟨87,189,15,132127,187703,16033618199,15165722604,0⟩,⟨87,190,14,187704,219103,0,0,0⟩,⟨87,193,14,219104,257535,0,0,0⟩,⟨87,196,14,257536,293083,0,0,0⟩,⟨87,199,14,293084,325563,0,0,0⟩,⟨40,203,15,325564,345650,28794419995,27727368159,0⟩,⟨87,201,13,345651,368184,34963109073,34208659404,0⟩,⟨40,204,14,368185,385356,0,0,0⟩,⟨40,206,14,385357,414953,0,0,0⟩,⟨40,208,14,414954,441981,0,0,0⟩,⟨40,210,14,441982,467700,0,0,0⟩,⟨40,212,14,467701,491206,1669957501,700105954,0⟩,⟨40,214,14,491207,511851,3634623788,2651177373,0⟩,⟨40,216,14,511852,529812,5802790234,4805790239,0⟩,⟨40,217,14,529813,536836,6964573528,5960816593,0⟩,⟨40,218,14,536837,538937,8178156876,7167658881,0⟩,⟨40,176,0,538938,3970000,0,0,0⟩]
private def mask_Lo2450_1 (i : Nat) : Bool := (i == 40) || ((i == 87))
private def pSt_Lo2450_1 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 40 => (237429, 32179085, 10147354, 5232034765)
  | 87 => (189056, 25266080, 7129038, 4092244128)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo2450_1 : checkProfileFor 2450 false 1 2 1 ivs_Lo2450_1 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo2450) (ySt := yStLit) (pSt := pSt_Lo2450_1) (mask := mask_Lo2450_1) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo2450_1 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_234.symm)
    (by intro i hi; unfold mask_Lo2450_1 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo2450_1_40.symm | inr hi => subst hi; exact hst_Lo2450_1_87.symm)
    (by decide +kernel)

private theorem hst_Lo2450_2_20 : statsWU 263 74 31 = (319616, 47768864, 15194256, 8551122976) := by decide +kernel
private theorem hst_Lo2450_2_21 : statsWU 263 90 38 = (452673, 69338893, 26061854, 12511601297) := by decide +kernel
private def ivs_Lo2450_2 : List AQInterval := [⟨20,222,17,263198,319101,12350287320,10755927777,0⟩,⟨20,224,17,319102,336918,13482437529,11868189477,0⟩,⟨20,226,17,336919,353449,14692287987,13058241942,0⟩,⟨20,227,17,353450,360526,15324963324,13681058181,0⟩,⟨20,226,16,360527,374212,0,0,0⟩,⟨20,227,16,374213,385552,0,0,0⟩,⟨20,226,15,385553,406019,16483836541,15146774286,0⟩,⟨20,228,15,406020,432568,18533592084,17178660462,0⟩,⟨20,230,15,432569,457114,20675847700,19303065767,0⟩,⟨20,232,15,457115,479904,22932803420,21542200157,0⟩,⟨20,234,15,479905,500957,25322959280,23914575975,0⟩,⟨20,236,15,500958,520297,27861115320,26435007553,0⟩,⟨20,237,15,520298,529077,29185693420,27750749227,0⟩,⟨20,238,15,529078,536291,30543571580,29099811208,0⟩,⟨20,239,15,536292,541636,31934749805,30482195486,0⟩,⟨20,236,14,541637,555308,0,0,0⟩,⟨20,237,14,555309,571654,0,0,0⟩,⟨20,239,14,571655,600630,0,0,0⟩,⟨20,241,14,600631,627282,0,0,0⟩,⟨21,250,16,627283,649569,6499479180,4465815714,0⟩,⟨21,252,16,649570,670416,13211213115,11150601686,0⟩,⟨21,254,16,670417,689556,20096847573,18009477153,0⟩,⟨21,255,16,689557,698520,23600715011,21500041518,0⟩,⟨21,256,16,698521,706707,27145282596,25031360022,0⟩,⟨21,257,16,706708,713464,30726850333,28599735052,0⟩,⟨21,258,16,713465,717600,34345418227,32205168598,0⟩,⟨21,194,0,717601,3970000,0,0,0⟩]
private def mask_Lo2450_2 (i : Nat) : Bool := (i == 20) || ((i == 21))
private def pSt_Lo2450_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (319616, 47768864, 15194256, 8551122976)
  | 21 => (452673, 69338893, 26061854, 12511601297)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo2450_2 : checkProfileFor 2450 false 2 2 1 ivs_Lo2450_2 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo2450) (ySt := yStLit) (pSt := pSt_Lo2450_2) (mask := mask_Lo2450_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo2450_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_140.symm | inr hi => subst hi; exact hyWU_100.symm)
    (by intro i hi; unfold mask_Lo2450_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo2450_2_20.symm | inr hi => subst hi; exact hst_Lo2450_2_21.symm)
    (by decide +kernel)

private theorem hst_Lo2450_3_28 : statsWU 277 76 34 = (361200, 56696360, 17767120, 10679299400) := by decide +kernel
private theorem hst_Lo2450_3_33 : statsWU 277 92 41 = (506688, 81423706, 30018828, 15451202494) := by decide +kernel
private theorem hst_Lo2450_3_39 : statsWU 277 87 38 = (457275, 72951775, 25609740, 13810201925) := by decide +kernel
private def ivs_Lo2450_3 : List AQInterval := [⟨28,242,16,394269,444393,3936356361,2290908873,0⟩,⟨28,245,16,444394,476186,6814880549,5139026831,0⟩,⟨28,247,16,476187,495975,8805430131,7109346881,0⟩,⟨28,249,16,495976,513973,10866279853,9150015108,0⟩,⟨28,251,16,513974,530523,13004829756,11268447036,0⟩,⟨28,252,16,530524,536824,14103704789,12357292261,0⟩,⟨28,253,16,536825,541120,15217379883,13460960176,0⟩,⟨28,250,15,541121,549997,0,0,0⟩,⟨28,251,15,549998,563271,0,0,0⟩,⟨39,255,16,563272,575799,0,0,0⟩,⟨39,256,16,575800,591185,0,0,0⟩,⟨39,258,16,591186,617382,0,0,0⟩,⟨39,260,16,617383,642133,0,0,0⟩,⟨39,262,16,642134,664034,4157217204,2059500567,0⟩,⟨39,264,16,664035,683473,9174353667,7050874509,0⟩,⟨39,266,16,683474,700758,14309890525,12160792957,0⟩,⟨39,267,16,700759,708808,16918359115,14756511892,0⟩,⟨39,268,16,708809,715270,19552727820,17378173818,0⟩,⟨39,269,16,715271,719378,22212996645,20025780725,0⟩,⟨39,265,15,719379,729514,0,0,0⟩,⟨33,266,15,729515,752535,0,0,0⟩,⟨33,268,15,752536,782647,0,0,0⟩,⟨33,270,15,782648,810271,0,0,0⟩,⟨33,273,15,810272,847587,4852673230,2697724279,0⟩,⟨33,276,15,847588,879144,16529774610,14334420587,0⟩,⟨33,278,15,879145,898196,24514309455,22292232171,0⟩,⟨33,205,0,898197,3970000,0,0,0⟩]
private def mask_Lo2450_3 (i : Nat) : Bool := (i == 28) || ((i == 33) || ((i == 39)))
private def pSt_Lo2450_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 28 => (361200, 56696360, 17767120, 10679299400)
  | 33 => (506688, 81423706, 30018828, 15451202494)
  | 39 => (457275, 72951775, 25609740, 13810201925)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo2450_3 : checkProfileFor 2450 false 3 2 1 ivs_Lo2450_3 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo2450) (ySt := yStLit) (pSt := pSt_Lo2450_3) (mask := mask_Lo2450_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo2450_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_127.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_96.symm | inr hi => subst hi; exact hyWU_107.symm)
    (by intro i hi; unfold mask_Lo2450_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo2450_3_28.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo2450_3_33.symm | inr hi => subst hi; exact hst_Lo2450_3_39.symm)
    (by decide +kernel)

private theorem hst_Lo2450_4_18 : statsWU 326 103 47 = (753768, 141640896, 50191160, 31557151224) := by decide +kernel
private theorem hst_Lo2450_4_78 : statsWU 307 85 38 = (497016, 86555352, 27346956, 18072132624) := by decide +kernel
private def ivs_Lo2450_4 : List AQInterval := [⟨78,282,18,525340,542993,3764159856,1047624630,0⟩,⟨78,279,17,542994,551516,0,0,0⟩,⟨78,277,16,551517,575519,4558917941,2341632447,0⟩,⟨18,302,19,575520,589802,0,0,0⟩,⟨18,304,19,589803,611970,0,0,0⟩,⟨18,306,19,611971,632579,0,0,0⟩,⟨18,308,19,632580,652203,3922875188,0,0⟩,⟨18,310,19,652204,669548,10053669664,5951446432,0⟩,⟨18,312,19,669549,686025,16236264647,12091686279,0⟩,⟨18,314,19,686026,701323,22455860187,18269143842,0⟩,⟨18,316,19,701324,714896,28705056335,24476440213,0⟩,⟨18,317,19,714897,720277,31838904653,27589434518,0⟩,⟨18,310,17,720278,747326,0,0,0⟩,⟨18,312,17,747327,773961,0,0,0⟩,⟨18,315,17,773962,808092,11324093604,7747338381,0⟩,⟨18,318,17,808093,838959,23585751178,19951137175,0⟩,⟨18,321,17,838960,867577,36147109670,32454969176,0⟩,⟨18,323,17,867578,885465,44671815917,40941540794,0⟩,⟨18,325,17,885466,901677,53303822685,49535608257,0⟩,⟨18,322,16,901678,930580,0,0,0⟩,⟨18,324,16,930581,954669,0,0,0⟩,⟨18,321,15,954670,990131,67476352980,64314145157,0⟩,⟨18,324,15,990132,1025986,82638827270,79425085671,0⟩,⟨18,327,15,1025987,1059111,98223102370,94958103307,0⟩,⟨18,330,15,1059112,1089477,114195878415,110879955368,0⟩,⟨18,241,0,1089478,3970000,0,0,0⟩]
private def mask_Lo2450_4 (i : Nat) : Bool := (i == 18) || ((i == 78))
private def pSt_Lo2450_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 18 => (753768, 141640896, 50191160, 31557151224)
  | 78 => (497016, 86555352, 27346956, 18072132624)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo2450_4 : checkProfileFor 2450 false 4 2 1 ivs_Lo2450_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo2450) (ySt := yStLit) (pSt := pSt_Lo2450_4) (mask := mask_Lo2450_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo2450_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_81.symm | inr hi => subst hi; exact hyWU_108.symm)
    (by intro i hi; unfold mask_Lo2450_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo2450_4_18.symm | inr hi => subst hi; exact hst_Lo2450_4_78.symm)
    (by decide +kernel)

private theorem hst_Lo2450_5_18 : statsWU 325 103 47 = (751032, 140748960, 50004384, 31266380088) := by decide +kernel
private theorem hst_Lo2450_5_105 : statsWU 325 98 44 = (685575, 127681950, 43429815, 28306942950) := by decide +kernel
private theorem hst_Lo2450_5_118 : statsWU 325 100 46 = (713460, 133210220, 46181824, 29555773280) := by decide +kernel
private def ivs_Lo2450_5 : List AQInterval := [⟨18,313,19,656411,691461,12972812344,8807819839,0⟩,⟨18,315,19,691462,705667,18075008182,13868115900,0⟩,⟨105,312,18,705668,712122,49707659793,46033963125,0⟩,⟨105,313,18,712123,716914,52057114826,48365314164,0⟩,⟨105,309,17,716915,717218,0,0,0⟩,⟨118,309,17,717219,723239,0,0,0⟩,⟨18,310,17,723240,743171,0,0,0⟩,⟨18,312,17,743172,771087,0,0,0⟩,⟨18,314,17,771088,795424,5422641257,1865437490,0⟩,⟨18,317,17,795425,827081,16677898559,13062836012,0⟩,⟨18,320,17,827082,856484,28044156728,24371567690,0⟩,⟨18,322,17,856485,874892,35666062731,31955339064,0⟩,⟨18,324,17,874893,891593,43313869233,39565206261,0⟩,⟨18,326,17,891594,907026,50976476279,47190088382,0⟩,⟨18,322,16,907027,927882,0,0,0⟩,⟨18,324,16,927883,951777,0,0,0⟩,⟨18,321,15,951778,987873,65855752980,62693719043,0⟩,⟨18,324,15,987874,1024163,80219027270,77005545309,0⟩,⟨18,327,15,1024164,1057369,94826502370,91561867753,0⟩,⟨18,330,15,1057370,1087388,109644878415,106329443678,0⟩,⟨18,326,14,1087389,1128394,15562320388,12670643848,0⟩,⟨18,329,14,1128395,1169846,31235402319,28295170694,0⟩,⟨18,332,14,1169847,1207453,47330284859,44341694664,0⟩,⟨18,335,14,1207454,1242341,63813668134,60776969479,0⟩,⟨18,338,14,1242342,1274304,80652252270,77567748860,0⟩,⟨18,241,0,1274305,3970000,0,0,0⟩]
private def mask_Lo2450_5 (i : Nat) : Bool := (i == 18) || ((i == 105) || ((i == 118)))
private def pSt_Lo2450_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 18 => (751032, 140748960, 50004384, 31266380088)
  | 105 => (685575, 127681950, 43429815, 28306942950)
  | 118 => (713460, 133210220, 46181824, 29555773280)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo2450_5 : checkProfileFor 2450 false 5 2 1 ivs_Lo2450_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo2450) (ySt := yStLit) (pSt := pSt_Lo2450_5) (mask := mask_Lo2450_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo2450_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_81.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_88.symm | inr hi => subst hi; exact hyWU_85.symm)
    (by intro i hi; unfold mask_Lo2450_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo2450_5_18.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo2450_5_105.symm | inr hi => subst hi; exact hst_Lo2450_5_118.symm)
    (by decide +kernel)

private theorem hst_Lo2450_6_23 : statsWU 259 90 38 = (444405, 67176811, 25572222, 11946206519) := by decide +kernel
private def ivs_Lo2450_6 : List AQInterval := [⟨23,257,14,787482,830753,19595519020,17814624660,0⟩,⟨23,259,14,830754,855297,25375461190,23571034655,0⟩,⟨23,261,14,855298,877010,31063403817,29235635667,0⟩,⟨23,262,14,877011,886851,33871375314,32032012779,0⟩,⟨23,263,14,886852,896063,36651346939,34800443614,0⟩,⟨23,264,14,896064,902978,39403318697,37540930162,0⟩,⟨23,259,13,902979,921264,0,0,0⟩,⟨23,261,13,921265,956591,0,0,0⟩,⟨23,263,13,956592,988173,0,0,0⟩,⟨23,266,13,988174,1032095,0,0,0⟩,⟨23,269,13,1032096,1071782,5239745266,3550095401,0⟩,⟨23,271,13,1071783,1093484,12543692323,10832299165,0⟩,⟨23,267,12,1093485,1138031,0,0,0⟩,⟨23,270,12,1138032,1184738,0,0,0⟩,⟨23,273,12,1184739,1229866,0,0,0⟩,⟨23,276,12,1229867,1273178,0,0,0⟩,⟨23,272,11,1273179,1336933,0,0,0⟩,⟨23,276,11,1336934,1403416,0,0,0⟩,⟨23,280,11,1403417,1466954,2184399650,754843541,0⟩,⟨23,194,0,1466955,3970000,0,0,0⟩]
private def mask_Lo2450_6 (i : Nat) : Bool := (i == 23)
private def pSt_Lo2450_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 23 => (444405, 67176811, 25572222, 11946206519)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo2450_6 : checkProfileFor 2450 false 6 2 1 ivs_Lo2450_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo2450) (ySt := yStLit) (pSt := pSt_Lo2450_6) (mask := mask_Lo2450_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo2450_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_100.symm)
    (by intro i hi; unfold mask_Lo2450_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo2450_6_23.symm)
    (by decide +kernel)

private theorem hst_Lo2450_7_22 : statsWU 223 78 33 = (289340, 37690445, 14421355, 5774153105) := by decide +kernel
private theorem hst_Lo2450_7_95 : statsWU 233 78 35 = (308880, 41794500, 15510210, 6675367380) := by decide +kernel
private def ivs_Lo2450_7 : List AQInterval := [⟨22,226,11,918553,975773,1077723313,173771384,0⟩,⟨22,228,11,975774,1010383,6269688345,5351338814,0⟩,⟨22,230,11,1010384,1041143,11393653656,10461024035,0⟩,⟨22,232,11,1041144,1069395,16437619275,15490839780,0⟩,⟨22,234,11,1069396,1093849,21389585231,20428798782,0⟩,⟨22,229,10,1093850,1141610,0,0,0⟩,⟨22,232,10,1141611,1199058,7881906366,7049951181,0⟩,⟨22,235,10,1199059,1248664,17345859056,16494182499,0⟩,⟨22,238,10,1248665,1292430,26749812391,25878676482,0⟩,⟨22,233,9,1292431,1365558,17126137171,16384894104,0⟩,⟨22,237,9,1365559,1441362,31830080159,31064743956,0⟩,⟨22,240,9,1441363,1499697,0,0,0⟩,⟨22,235,8,1499698,1593821,49294325019,48624464934,0⟩,⟨22,239,8,1593822,1675419,65930274650,65238766949,0⟩,⟨95,176,0,1675420,3970000,0,0,0⟩]
private def mask_Lo2450_7 (i : Nat) : Bool := (i == 22) || ((i == 95))
private def pSt_Lo2450_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 22 => (289340, 37690445, 14421355, 5774153105)
  | 95 => (308880, 41794500, 15510210, 6675367380)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo2450_7 : checkProfileFor 2450 false 7 2 1 ivs_Lo2450_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo2450) (ySt := yStLit) (pSt := pSt_Lo2450_7) (mask := mask_Lo2450_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo2450_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_121.symm | inr hi => subst hi; exact hyWU_120.symm)
    (by intro i hi; unfold mask_Lo2450_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo2450_7_22.symm | inr hi => subst hi; exact hst_Lo2450_7_95.symm)
    (by decide +kernel)

theorem groupLo2450_ok (d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ 7) :
    ∃ ivs : List AQInterval, checkProfileFor 2450 false d 2 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => exact ⟨ivs_Lo2450_1, hpr_Lo2450_1⟩
  | 2 => exact ⟨ivs_Lo2450_2, hpr_Lo2450_2⟩
  | 3 => exact ⟨ivs_Lo2450_3, hpr_Lo2450_3⟩
  | 4 => exact ⟨ivs_Lo2450_4, hpr_Lo2450_4⟩
  | 5 => exact ⟨ivs_Lo2450_5, hpr_Lo2450_5⟩
  | 6 => exact ⟨ivs_Lo2450_6, hpr_Lo2450_6⟩
  | 7 => exact ⟨ivs_Lo2450_7, hpr_Lo2450_7⟩
  | _ + 8 => omega


end Koala7000.Anchor25QCert
