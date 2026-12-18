import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Lo_3_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (yB148, yT148)
  | 5 => (yB220, yT220)
  | 7 => (yB171, yT171)
  | 9 => (yB248, yT248)
  | 30 => (yB178, yT178)
  | 52 => (yB180, yT180)
  | 79 => (yB193, yT193)
  | 80 => (yB220, yT220)
  | 96 => (yB173, yT173)
  | 111 => (yB168, yT168)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo_3_1_2_2 : statsWU 215 72 33 = (244800, 30566340, 11361780, 4505520540) := by decide +kernel
private theorem hst_Lo_3_1_2_5 : statsWU 208 60 28 = (171303, 20308178, 6656834, 2878664932) := by decide +kernel
private theorem hst_Lo_3_1_2_9 : statsWU 193 55 24 = (133200, 14630400, 4718700, 1923795600) := by decide +kernel
private def ivs_Lo_3_1_2 : List AQInterval := [⟨5,173,10,262139,369910,15554667736,15024214995,0⟩,⟨5,175,10,369911,399864,0,0,0⟩,⟨5,174,9,399865,439393,20038861434,19584861762,0⟩,⟨5,176,9,439394,480444,21394842699,20933270649,0⟩,⟨5,178,9,480445,516993,22894824060,22425703452,0⟩,⟨5,180,9,516994,549178,24526805541,24050170914,0⟩,⟨5,181,9,549179,571137,0,0,0⟩,⟨9,168,8,571138,605576,0,0,0⟩,⟨9,170,8,605577,650625,1063197487,744494224,0⟩,⟨9,172,8,650626,688577,2555183505,2230781307,0⟩,⟨5,185,8,688578,730333,40486942341,40063033284,0⟩,⟨5,186,8,730334,768093,0,0,0⟩,⟨5,188,8,768094,816789,330983759,0,0⟩,⟨5,190,8,816790,857217,2566967121,2156659284,0⟩,⟨5,192,8,857218,892599,5018950574,4601830217,0⟩,⟨5,194,8,892600,920614,7678934139,7255025082,0⟩,⟨2,159,0,920615,3970000,0,0,0⟩]
private def mask_Lo_3_1_2 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_3_1_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (244800, 30566340, 11361780, 4505520540)
  | 5 => (171303, 20308178, 6656834, 2878664932)
  | 9 => (133200, 14630400, 4718700, 1923795600)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_2 : checkProfileFor 2550 false 2 3 1 ivs_Lo_3_1_2 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_2) (mask := mask_Lo_3_1_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_220.symm | inr hi => subst hi; exact hyWU_248.symm)
    (by intro i hi; unfold mask_Lo_3_1_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_3_1_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_3_1_2_5.symm | inr hi => subst hi; exact hst_Lo_3_1_2_9.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_3_2 : statsWU 214 72 33 = (243440, 30273940, 11296925, 4442654540) := by decide +kernel
private theorem hst_Lo_3_1_3_5 : statsWU 207 60 28 = (170346, 20109122, 6618786, 2837261284) := by decide +kernel
private theorem hst_Lo_3_1_3_9 : statsWU 192 55 24 = (132400, 14476000, 4689700, 1893996400) := by decide +kernel
private def ivs_Lo_3_1_3 : List AQInterval := [⟨5,180,10,393210,426026,0,0,0⟩,⟨5,177,9,426027,497079,21838833366,21373512048,0⟩,⟨5,179,9,497080,531530,23218814784,22745979447,0⟩,⟨5,181,9,531531,560871,24674796334,24194491839,0⟩,⟨5,182,9,560872,586147,0,0,0⟩,⟨9,169,8,586148,626922,335204505,19359642,0⟩,⟨9,171,8,626923,667935,1679190486,1357646688,0⟩,⟨5,184,8,667936,709010,38966950574,38546460878,0⟩,⟨5,185,8,709011,727392,40114942341,39691070205,0⟩,⟨5,186,8,727393,764781,0,0,0⟩,⟨5,188,8,764782,814453,286983759,0,0⟩,⟨5,190,8,814454,854973,2458967121,2048670003,0⟩,⟨5,192,8,854974,890433,4802950574,4385851655,0⟩,⟨5,194,8,890434,917735,7306934139,6883062003,0⟩,⟨5,195,8,917736,930985,0,0,0⟩,⟨9,179,7,930986,955394,0,0,0⟩,⟨5,191,7,955395,995748,26811107133,26453977843,0⟩,⟨5,193,7,995749,1046918,29771092590,29407895949,0⟩,⟨2,206,8,1046919,1083841,53578534539,52991428707,0⟩,⟨2,159,0,1083842,3970000,0,0,0⟩]
private def mask_Lo_3_1_3 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_3_1_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (243440, 30273940, 11296925, 4442654540)
  | 5 => (170346, 20109122, 6618786, 2837261284)
  | 9 => (132400, 14476000, 4689700, 1893996400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_3 : checkProfileFor 2550 false 3 3 1 ivs_Lo_3_1_3 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_3) (mask := mask_Lo_3_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_220.symm | inr hi => subst hi; exact hyWU_248.symm)
    (by intro i hi; unfold mask_Lo_3_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_3_1_3_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_3_1_3_5.symm | inr hi => subst hi; exact hst_Lo_3_1_3_9.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_4_2 : statsWU 213 72 33 = (242080, 29982900, 11232070, 4380371980) := by decide +kernel
private theorem hst_Lo_3_1_4_5 : statsWU 206 60 28 = (169389, 19911023, 6580738, 2796254791) := by decide +kernel
private theorem hst_Lo_3_1_4_7 : statsWU 206 68 30 = (209157, 24973910, 9140753, 3525128048) := by decide +kernel
private theorem hst_Lo_3_1_4_9 : statsWU 191 55 24 = (131600, 14322400, 4660700, 1864505200) := by decide +kernel
private def ivs_Lo_3_1_4 : List AQInterval := [⟨5,183,9,524281,572247,25018778040,24531176685,0⟩,⟨9,169,8,572248,624483,263204505,0,0⟩,⟨9,171,8,624484,665522,1523190486,1201662171,0⟩,⟨9,173,8,665523,700667,2863176547,2535981454,0⟩,⟨5,185,8,700668,724458,39646942341,39223116654,0⟩,⟨5,186,8,724459,761482,0,0,0⟩,⟨5,188,8,761483,812069,214983759,0,0⟩,⟨5,190,8,812070,852742,2302967121,1892685486,0⟩,⟨5,192,8,852743,887984,4514950574,4097880239,0⟩,⟨5,193,8,887985,902236,5662942341,5242489566,0⟩,⟨5,194,8,902237,916562,0,0,0⟩,⟨5,195,8,916563,924735,0,0,0⟩,⟨9,179,7,924736,949641,0,0,0⟩,⟨9,180,7,949642,976031,0,0,0⟩,⟨7,197,8,976032,997778,11558763215,11066612240,0⟩,⟨7,198,8,997779,1021120,13658753066,13162364513,0⟩,⟨7,199,8,1021121,1041860,15790742961,15290131122,0⟩,⟨7,200,8,1041861,1060209,17954732903,17449913261,0⟩,⟨2,206,8,1060210,1078384,51910534539,51323594256,0⟩,⟨2,207,8,1078385,1115739,0,0,0⟩,⟨2,209,8,1115740,1168711,0,0,0⟩,⟨2,211,8,1168712,1216310,0,0,0⟩,⟨2,213,8,1216311,1259393,1798545705,1221011940,0⟩,⟨2,159,0,1259394,3970000,0,0,0⟩]
private def mask_Lo_3_1_4 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_3_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (242080, 29982900, 11232070, 4380371980)
  | 5 => (169389, 19911023, 6580738, 2796254791)
  | 7 => (209157, 24973910, 9140753, 3525128048)
  | 9 => (131600, 14322400, 4660700, 1864505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_4 : checkProfileFor 2550 false 4 3 1 ivs_Lo_3_1_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_4) (mask := mask_Lo_3_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_220.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => subst hi; exact hyWU_248.symm)
    (by intro i hi; unfold mask_Lo_3_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_3_1_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_3_1_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_3_1_4_7.symm | inr hi => subst hi; exact hst_Lo_3_1_4_9.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_5_2 : statsWU 212 72 33 = (240720, 29693220, 11167215, 4318670140) := by decide +kernel
private theorem hst_Lo_3_1_5_5 : statsWU 205 60 28 = (168432, 19713881, 6542690, 2755643539) := by decide +kernel
private theorem hst_Lo_3_1_5_7 : statsWU 205 68 30 = (207948, 24724856, 9086472, 3473822924) := by decide +kernel
private theorem hst_Lo_3_1_5_79 : statsWU 212 64 29 = (195480, 23749830, 8078765, 3436964730) := by decide +kernel
private def ivs_Lo_3_1_5 : List AQInterval := [⟨79,195,9,655352,723007,18094618254,17544269064,0⟩,⟨5,186,8,723008,758166,0,0,0⟩,⟨5,188,8,758167,809634,106983759,0,0⟩,⟨5,190,8,809635,850516,2086967121,1676706924,0⟩,⟨5,192,8,850517,884924,4142950574,3725917160,0⟩,⟨5,193,8,884925,899268,5194942341,4774536015,0⟩,⟨79,199,8,899269,928168,0,0,0⟩,⟨79,200,8,928169,953254,0,0,0⟩,⟨79,202,8,953255,999686,0,0,0⟩,⟨79,204,8,999687,1041150,0,0,0⟩,⟨79,206,8,1041151,1077991,0,0,0⟩,⟨79,207,8,1077992,1092398,0,0,0⟩,⟨2,208,8,1092399,1137702,0,0,0⟩,⟨2,210,8,1137703,1188198,0,0,0⟩,⟨2,212,8,1188199,1234248,0,0,0⟩,⟨2,214,8,1234249,1273561,2950534539,2368453536,0⟩,⟨7,204,7,1273562,1355195,0,0,0⟩,⟨2,212,7,1355196,1432745,34234742209,33732001259,0⟩,⟨2,215,7,1432746,1496962,43570712823,43055379033,0⟩,⟨2,159,0,1496963,3970000,0,0,0⟩]
private def mask_Lo_3_1_5 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 79))))
private def pSt_Lo_3_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (240720, 29693220, 11167215, 4318670140)
  | 5 => (168432, 19713881, 6542690, 2755643539)
  | 7 => (207948, 24724856, 9086472, 3473822924)
  | 79 => (195480, 23749830, 8078765, 3436964730)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_5 : checkProfileFor 2550 false 5 3 1 ivs_Lo_3_1_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_5) (mask := mask_Lo_3_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_220.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => subst hi; exact hyWU_193.symm)
    (by intro i hi; unfold mask_Lo_3_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_3_1_5_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_3_1_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_3_1_5_7.symm | inr hi => subst hi; exact hst_Lo_3_1_5_79.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_6_2 : statsWU 211 72 33 = (239360, 29404900, 11102360, 4257546300) := by decide +kernel
private theorem hst_Lo_3_1_6_7 : statsWU 204 68 30 = (206739, 24477011, 9032191, 3423014699) := by decide +kernel
private theorem hst_Lo_3_1_6_52 : statsWU 210 66 30 = (204166, 24694910, 8694570, 3545766980) := by decide +kernel
private theorem hst_Lo_3_1_6_80 : statsWU 211 60 28 = (174174, 20911088, 6770978, 3005277946) := by decide +kernel
private def ivs_Lo_3_1_6 : List AQInterval := [⟨80,195,8,786423,849774,5914924959,5487546519,0⟩,⟨80,197,8,849775,885261,7762908321,7328741181,0⟩,⟨80,198,8,885262,899636,8698900035,8261350455,0⟩,⟨80,199,8,899637,914644,0,0,0⟩,⟨52,199,8,914645,946117,0,0,0⟩,⟨52,200,8,946118,974534,1262782526,779319896,0⟩,⟨52,202,8,974535,1018923,4390762923,3899207448,0⟩,⟨52,204,8,1018924,1056711,7570743453,7071142773,0⟩,⟨52,205,8,1056712,1072314,9178733775,8675131335,0⟩,⟨52,206,8,1072315,1085341,10794724138,10287135421,0⟩,⟨80,201,7,1085342,1120327,0,0,0⟩,⟨2,209,8,1120328,1157590,0,0,0⟩,⟨2,211,8,1157591,1205652,0,0,0⟩,⟨2,213,8,1205653,1250530,0,0,0⟩,⟨2,215,8,1250531,1285269,3514523430,2927976177,0⟩,⟨7,204,7,1285270,1351652,0,0,0⟩,⟨2,212,7,1351653,1429593,33166742209,32664107258,0⟩,⟨2,215,7,1429594,1494180,42006712823,41491534260,0⟩,⟨2,217,7,1494181,1562985,0,0,0⟩,⟨2,220,7,1562986,1635263,0,0,0⟩,⟨2,159,0,1635264,3970000,0,0,0⟩]
private def mask_Lo_3_1_6 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 52) || ((i == 80))))
private def pSt_Lo_3_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (239360, 29404900, 11102360, 4257546300)
  | 7 => (206739, 24477011, 9032191, 3423014699)
  | 52 => (204166, 24694910, 8694570, 3545766980)
  | 80 => (174174, 20911088, 6770978, 3005277946)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_6 : checkProfileFor 2550 false 6 3 1 ivs_Lo_3_1_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_6) (mask := mask_Lo_3_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_220.symm)
    (by intro i hi; unfold mask_Lo_3_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_3_1_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_3_1_6_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_3_1_6_52.symm | inr hi => subst hi; exact hst_Lo_3_1_6_80.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_7_2 : statsWU 210 72 33 = (238000, 29117940, 11037505, 4196997740) := by decide +kernel
private theorem hst_Lo_3_1_7_5 : statsWU 203 60 28 = (166518, 19322468, 6466594, 2675599102) := by decide +kernel
private theorem hst_Lo_3_1_7_7 : statsWU 203 68 30 = (205530, 24230375, 8977910, 3372700955) := by decide +kernel
private theorem hst_Lo_3_1_7_30 : statsWU 209 66 32 = (204435, 24625370, 8735617, 3519612250) := by decide +kernel
private def ivs_Lo_3_1_7 : List AQInterval := [⟨30,202,8,917494,1014968,0,0,0⟩,⟨30,204,8,1014969,1055733,1414733373,911741916,0⟩,⟨30,205,8,1055734,1070433,2834723615,2327717297,0⟩,⟨30,206,8,1070434,1083127,4250713898,3739709393,0⟩,⟨5,196,7,1083128,1109727,0,0,0⟩,⟨5,197,7,1109728,1140393,0,0,0⟩,⟨2,210,8,1140394,1175045,0,0,0⟩,⟨2,212,8,1175046,1220701,0,0,0⟩,⟨2,214,8,1220702,1262679,0,0,0⟩,⟨2,215,8,1262680,1281084,0,0,0⟩,⟨7,204,7,1281085,1346807,0,0,0⟩,⟨2,211,7,1346808,1401704,29194752096,28696436505,0⟩,⟨2,214,7,1401705,1470983,37474722570,36963863367,0⟩,⟨2,216,7,1470984,1533806,0,0,0⟩,⟨2,219,7,1533807,1607867,0,0,0⟩,⟨2,222,7,1607868,1676854,0,0,0⟩,⟨2,215,6,1676855,1793974,38582934600,38156141338,0⟩,⟨2,159,0,1793975,3970000,0,0,0⟩]
private def mask_Lo_3_1_7 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 30))))
private def pSt_Lo_3_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (238000, 29117940, 11037505, 4196997740)
  | 5 => (166518, 19322468, 6466594, 2675599102)
  | 7 => (205530, 24230375, 8977910, 3372700955)
  | 30 => (204435, 24625370, 8735617, 3519612250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_7 : checkProfileFor 2550 false 7 3 1 ivs_Lo_3_1_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_7) (mask := mask_Lo_3_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_220.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Lo_3_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_3_1_7_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_3_1_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_3_1_7_7.symm | inr hi => subst hi; exact hst_Lo_3_1_7_30.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_8_2 : statsWU 209 72 33 = (236640, 28832340, 10972650, 4137021740) := by decide +kernel
private theorem hst_Lo_3_1_8_5 : statsWU 202 60 28 = (165561, 19128197, 6428546, 2636162089) := by decide +kernel
private theorem hst_Lo_3_1_8_30 : statsWU 208 66 32 = (203280, 24383975, 8685006, 3469160695) := by decide +kernel
private theorem hst_Lo_3_1_8_96 : statsWU 212 67 32 = (213246, 26057988, 9245632, 3777864354) := by decide +kernel
private theorem hst_Lo_3_1_8_111 : statsWU 216 68 33 = (223992, 27874050, 9863961, 4116590358) := by decide +kernel
private def ivs_Lo_3_1_8 : List AQInterval := [⟨111,212,8,1048565,1085693,23398586970,22835291610,0⟩,⟨111,213,8,1085694,1108956,0,0,0⟩,⟨5,197,7,1108957,1134310,0,0,0⟩,⟨5,198,7,1134311,1162449,0,0,0⟩,⟨5,199,7,1162450,1188290,0,0,0⟩,⟨30,204,7,1188291,1212684,31966904553,31528839270,0⟩,⟨96,208,7,1212685,1239507,46146843484,45683126443,0⟩,⟨96,209,7,1239508,1262469,48058834689,47591436267,0⟩,⟨96,210,7,1262470,1309165,0,0,0⟩,⟨96,212,7,1309166,1366042,2842870056,2394000021,0⟩,⟨2,212,7,1366043,1422827,30554742209,30052366499,0⟩,⟨2,214,7,1422828,1467740,35722722570,35212037253,0⟩,⟨2,216,7,1467741,1529806,0,0,0⟩,⟨2,219,7,1529807,1603099,0,0,0⟩,⟨2,222,7,1603100,1671207,0,0,0⟩,⟨2,215,6,1671208,1791582,37838934600,37412215180,0⟩,⟨2,219,6,1791583,1895453,50894900854,50453488464,0⟩,⟨2,222,6,1895454,2011488,3862926106,3436206686,0⟩,⟨2,159,0,2011489,3970000,0,0,0⟩]
private def mask_Lo_3_1_8 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 30) || ((i == 96) || ((i == 111)))))
private def pSt_Lo_3_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (236640, 28832340, 10972650, 4137021740)
  | 5 => (165561, 19128197, 6428546, 2636162089)
  | 30 => (203280, 24383975, 8685006, 3469160695)
  | 96 => (213246, 26057988, 9245632, 3777864354)
  | 111 => (223992, 27874050, 9863961, 4116590358)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_8 : checkProfileFor 2550 false 8 3 1 ivs_Lo_3_1_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_8) (mask := mask_Lo_3_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_220.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_173.symm | inr hi => subst hi; exact hyWU_168.symm)
    (by intro i hi; unfold mask_Lo_3_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_3_1_8_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_3_1_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_3_1_8_30.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_3_1_8_96.symm | inr hi => subst hi; exact hst_Lo_3_1_8_111.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_9_2 : statsWU 208 72 33 = (235280, 28548100, 10907795, 4077615580) := by decide +kernel
private theorem hst_Lo_3_1_9_7 : statsWU 201 68 30 = (203112, 23740730, 8869348, 3273547238) := by decide +kernel
private theorem hst_Lo_3_1_9_30 : statsWU 207 66 32 = (202125, 24143735, 8634395, 3419190775) := by decide +kernel
private def ivs_Lo_3_1_9 : List AQInterval := [⟨2,216,8,1179636,1226673,0,0,0⟩,⟨30,206,7,1226674,1253702,34514887406,34069761875,0⟩,⟨30,207,7,1253703,1273070,36162878884,35714206555,0⟩,⟨30,208,7,1273071,1318754,0,0,0⟩,⟨7,205,7,1318755,1365199,0,0,0⟩,⟨2,212,7,1365200,1419124,28990742209,28488521726,0⟩,⟨2,214,7,1419125,1464258,33774722570,33264230592,0⟩,⟨2,216,7,1464259,1525552,0,0,0⟩,⟨2,219,7,1525553,1597739,0,0,0⟩,⟨2,222,7,1597740,1664355,0,0,0⟩,⟨2,214,6,1664356,1758447,33874943129,33452003149,0⟩,⟨2,218,6,1758448,1869172,46322909231,45885276281,0⟩,⟨2,221,6,1869173,1983307,0,0,0⟩,⟨2,225,6,1983308,2085461,0,0,0⟩,⟨2,217,5,2085462,2256546,74799101546,74434991408,0⟩,⟨2,159,0,2256547,3970000,0,0,0⟩]
private def mask_Lo_3_1_9 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 30)))
private def pSt_Lo_3_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (235280, 28548100, 10907795, 4077615580)
  | 7 => (203112, 23740730, 8869348, 3273547238)
  | 30 => (202125, 24143735, 8634395, 3419190775)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_9 : checkProfileFor 2550 false 9 3 1 ivs_Lo_3_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_9) (mask := mask_Lo_3_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_171.symm | inr hi => subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Lo_3_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_3_1_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_3_1_9_7.symm | inr hi => subst hi; exact hst_Lo_3_1_9_30.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_10_2 : statsWU 207 72 33 = (233920, 28265220, 10842940, 4018776540) := by decide +kernel
private theorem hst_Lo_3_1_10_7 : statsWU 200 68 30 = (201903, 23497721, 8815067, 3224702429) := by decide +kernel
private def ivs_Lo_3_1_10 : List AQInterval := [⟨7,207,7,1310707,1412110,654904482,219918728,0⟩,⟨2,214,7,1412111,1460021,31618722570,31108444575,0⟩,⟨2,216,7,1460022,1520297,0,0,0⟩,⟨2,218,7,1520298,1568976,0,0,0⟩,⟨2,220,7,1568977,1614283,0,0,0⟩,⟨2,222,7,1614284,1656798,0,0,0⟩,⟨2,214,6,1656799,1755211,33010943129,32588088901,0⟩,⟨2,217,6,1755212,1841343,41914917649,41481064139,0⟩,⟨2,220,6,1841344,1949546,0,0,0⟩,⟨2,224,6,1949547,2054996,8242909231,7809055721,0⟩,⟨2,228,6,2054997,2153401,0,0,0⟩,⟨2,218,5,2153402,2311572,27483129975,27135002263,0⟩,⟨2,223,5,2311573,2471460,45879094514,45515062982,0⟩,⟨2,159,0,2471461,3970000,0,0,0⟩]
private def mask_Lo_3_1_10 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_3_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (233920, 28265220, 10842940, 4018776540)
  | 7 => (201903, 23497721, 8815067, 3224702429)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_10 : checkProfileFor 2550 false 10 3 1 ivs_Lo_3_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_10) (mask := mask_Lo_3_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => subst hi; exact hyWU_171.symm)
    (by intro i hi; unfold mask_Lo_3_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_3_1_10_2.symm | inr hi => subst hi; exact hst_Lo_3_1_10_7.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_11_2 : statsWU 206 72 33 = (232560, 27983700, 10778085, 3960501900) := by decide +kernel
private theorem hst_Lo_3_1_11_7 : statsWU 199 68 30 = (200694, 23255921, 8760786, 3176342429) := by decide +kernel
private def ivs_Lo_3_1_11 : List AQInterval := [⟨2,216,7,1441778,1513675,0,0,0⟩,⟨2,218,7,1513676,1561635,0,0,0⟩,⟨2,220,7,1561636,1605705,0,0,0⟩,⟨7,207,6,1605706,1658595,48339049634,47956956587,0⟩,⟨2,214,6,1658596,1751821,32014943129,31592187754,0⟩,⟨2,217,6,1751822,1838290,40470917649,40037207456,0⟩,⟨2,220,6,1838291,1946002,0,0,0⟩,⟨2,224,6,1946003,2052758,6798909231,6365199038,0⟩,⟨2,228,6,2052759,2149590,0,0,0⟩,⟨2,218,5,2149591,2272037,76579094514,76212016007,0⟩,⟨2,222,5,2272038,2440428,41367101546,41006309534,0⟩,⟨2,226,5,2440429,2599552,5819108610,5464649145,0⟩,⟨2,159,0,2599553,3970000,0,0,0⟩]
private def mask_Lo_3_1_11 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_3_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (232560, 27983700, 10778085, 3960501900)
  | 7 => (200694, 23255921, 8760786, 3176342429)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_11 : checkProfileFor 2550 false 11 3 1 ivs_Lo_3_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_11) (mask := mask_Lo_3_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => subst hi; exact hyWU_171.symm)
    (by intro i hi; unfold mask_Lo_3_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_3_1_11_2.symm | inr hi => subst hi; exact hst_Lo_3_1_11_7.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_12_2 : statsWU 205 72 33 = (231200, 27703540, 10713230, 3902788940) := by decide +kernel
private theorem hst_Lo_3_1_12_7 : statsWU 198 68 30 = (199485, 23015330, 8706505, 3128464820) := by decide +kernel
private def ivs_Lo_3_1_12 : List AQInterval := [⟨7,206,6,1572849,1627624,44671057180,44292323944,0⟩,⟨7,208,6,1627625,1713118,3191087694,2828585406,0⟩,⟨2,216,6,1713119,1807776,36218926106,35788995353,0⟩,⟨2,219,6,1807777,1911785,0,0,0⟩,⟨2,223,6,1911786,2027138,2390917649,1960986896,0⟩,⟨2,227,6,2027139,2122971,0,0,0⟩,⟨2,218,5,2122972,2269899,75415094514,75048131534,0⟩,⟨2,222,5,2269900,2438428,40459101546,40098399653,0⟩,⟨2,226,5,2438429,2597756,5135108610,4780717032,0⟩,⟨2,231,5,2597757,2749993,0,0,0⟩,⟨2,159,0,2749994,3970000,0,0,0⟩]
private def mask_Lo_3_1_12 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_3_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (231200, 27703540, 10713230, 3902788940)
  | 7 => (199485, 23015330, 8706505, 3128464820)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_12 : checkProfileFor 2550 false 12 3 1 ivs_Lo_3_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_12) (mask := mask_Lo_3_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => subst hi; exact hyWU_171.symm)
    (by intro i hi; unfold mask_Lo_3_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_3_1_12_2.symm | inr hi => subst hi; exact hst_Lo_3_1_12_7.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_13_2 : statsWU 204 72 33 = (229840, 27424740, 10648375, 3845634940) := by decide +kernel
private def ivs_Lo_3_1_13 : List AQInterval := [⟨2,216,6,1703920,1804160,34606926106,34177155344,0⟩,⟨2,219,6,1804161,1907279,0,0,0⟩,⟨2,223,6,1907280,2024553,778917649,349146887,0⟩,⟨2,227,6,2024554,2118918,0,0,0⟩,⟨2,217,5,2118919,2237054,70903101546,70539378086,0⟩,⟨2,221,5,2237055,2405640,36075108610,35717646237,0⟩,⟨2,225,5,2405641,2566093,871115704,519963646,0⟩,⟨2,230,5,2566094,2717984,0,0,0⟩,⟨2,219,4,2717985,2991056,63287295401,63001288264,0⟩,⟨2,159,0,2991057,3970000,0,0,0⟩]
private def mask_Lo_3_1_13 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_3_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (229840, 27424740, 10648375, 3845634940)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_13 : checkProfileFor 2550 false 13 3 1 ivs_Lo_3_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_13) (mask := mask_Lo_3_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Lo_3_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_3_1_13_2.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_14_2 : statsWU 203 72 33 = (228480, 27147300, 10583520, 3789037180) := by decide +kernel
private def ivs_Lo_3_1_14 : List AQInterval := [⟨2,220,6,1834991,1933138,0,0,0⟩,⟨2,223,6,1933139,2019537,0,0,0⟩,⟨2,226,6,2019538,2092146,0,0,0⟩,⟨2,217,5,2092147,2234326,69599101546,69235507508,0⟩,⟨2,221,5,2234327,2403415,35043108610,34685748663,0⟩,⟨2,225,5,2403416,2563816,79115704,0,0⟩,⟨2,230,5,2563817,2715228,0,0,0⟩,⟨2,219,4,2715229,2980528,62843295401,62557332331,0⟩,⟨2,225,4,2980529,3253224,44115284050,43826673387,0⟩,⟨2,159,0,3253225,3970000,0,0,0⟩]
private def mask_Lo_3_1_14 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_3_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (228480, 27147300, 10583520, 3789037180)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_14 : checkProfileFor 2550 false 14 3 1 ivs_Lo_3_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_14) (mask := mask_Lo_3_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Lo_3_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_3_1_14_2.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_15_2 : statsWU 202 72 33 = (227120, 26871220, 10518665, 3732992940) := by decide +kernel
private def ivs_Lo_3_1_15 : List AQInterval := [⟨2,225,6,1966062,2064683,1446900854,1010396178,0⟩,⟨2,216,5,2064684,2198045,65215108610,64854754092,0⟩,⟨2,220,5,2198046,2368648,30779115704,30424995277,0⟩,⟨2,225,5,2368649,2560360,0,0,0⟩,⟨2,230,5,2560361,2712306,0,0,0⟩,⟨2,218,4,2712307,2937025,58479301110,58196037640,0⟩,⟨2,224,4,2937026,3215205,39571289714,39285378651,0⟩,⟨2,230,4,3215206,3470084,20947278411,20658728489,0⟩,⟨2,160,0,3470085,3970000,0,0,0⟩]
private def mask_Lo_3_1_15 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_3_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (227120, 26871220, 10518665, 3732992940)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_15 : checkProfileFor 2550 false 15 3 1 ivs_Lo_3_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_15) (mask := mask_Lo_3_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Lo_3_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_3_1_15_2.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_16_2 : statsWU 201 72 33 = (225760, 26596500, 10453810, 3677499500) := by decide +kernel
private def ivs_Lo_3_1_16 : List AQInterval := [⟨2,217,5,2097133,2227956,66539101546,66175811213,0⟩,⟨2,220,5,2227957,2365689,29615115704,29261110804,0⟩,⟨2,225,5,2365690,2556522,0,0,0⟩,⟨2,230,5,2556523,2708773,0,0,0⟩,⟨2,218,4,2708774,2934662,57955301110,57672089647,0⟩,⟨2,224,4,2934663,3213292,38959289714,38673439392,0⟩,⟨2,230,4,3213293,3468555,20243278411,19954798361,0⟩,⟨2,158,0,3468556,3970000,0,0,0⟩]
private def mask_Lo_3_1_16 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_3_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (225760, 26596500, 10453810, 3677499500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_16 : checkProfileFor 2550 false 16 3 1 ivs_Lo_3_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_16) (mask := mask_Lo_3_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Lo_3_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_3_1_16_2.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_17_2 : statsWU 200 72 33 = (224400, 26323140, 10388955, 3622554140) := by decide +kernel
private def ivs_Lo_3_1_17 : List AQInterval := [⟨2,220,5,2228204,2362542,28311115704,27957240226,0⟩,⟨2,224,5,2362543,2517472,0,0,0⟩,⟨2,229,5,2517473,2676345,0,0,0⟩,⟨2,234,5,2676346,2814070,0,0,0⟩,⟨2,221,4,2814071,3050961,68283284050,67992274713,0⟩,⟨2,226,4,3050962,3326236,4079301110,3801436840,0⟩,⟨2,233,4,3326237,3600072,0,0,0⟩,⟨2,158,0,3600073,3970000,0,0,0⟩]
private def mask_Lo_3_1_17 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_3_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (224400, 26323140, 10388955, 3622554140)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_17 : checkProfileFor 2550 false 17 3 1 ivs_Lo_3_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_17) (mask := mask_Lo_3_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Lo_3_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_3_1_17_2.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_18_2 : statsWU 199 72 33 = (223040, 26051140, 10324100, 3568154140) := by decide +kernel
private def ivs_Lo_3_1_18 : List AQInterval := [⟨2,224,5,2359275,2513381,0,0,0⟩,⟨2,228,5,2513382,2643684,0,0,0⟩,⟨2,232,5,2643685,2755781,0,0,0⟩,⟨2,219,4,2755782,2971503,60199295401,59913594748,0⟩,⟨2,224,4,2971504,3209395,37451289714,37165589061,0⟩,⟨2,230,4,3209396,3465492,18527278411,18238968674,0⟩,⟨2,236,4,3465493,3707469,0,0,0⟩,⟨2,220,3,3707470,3970000,89271465154,89050271046,0⟩]
private def mask_Lo_3_1_18 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_3_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (223040, 26051140, 10324100, 3568154140)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_18 : checkProfileFor 2550 false 18 3 1 ivs_Lo_3_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_18) (mask := mask_Lo_3_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Lo_3_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_3_1_18_2.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_19_2 : statsWU 198 72 33 = (221680, 25780500, 10259245, 3514296780) := by decide +kernel
private def ivs_Lo_3_1_19 : List AQInterval := [⟨2,228,5,2490346,2638903,2055094514,1695412514,0⟩,⟨2,232,5,2638904,2750592,0,0,0⟩,⟨2,219,4,2750593,2969136,59287295401,59001685264,0⟩,⟨2,224,4,2969137,3207378,36539289714,36253679577,0⟩,⟨2,230,4,3207379,3463795,17503278411,17215070306,0⟩,⟨2,236,4,3463796,3703498,0,0,0⟩,⟨2,220,3,3703499,3970000,88819465154,88598315907,0⟩]
private def mask_Lo_3_1_19 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_3_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (221680, 25780500, 10259245, 3514296780)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_19 : checkProfileFor 2550 false 19 3 1 ivs_Lo_3_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_19) (mask := mask_Lo_3_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Lo_3_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_3_1_19_2.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_20_2 : statsWU 197 72 33 = (220320, 25511220, 10194390, 3460979340) := by decide +kernel
private def ivs_Lo_3_1_20 : List AQInterval := [⟨2,232,5,2621417,2744273,0,0,0⟩,⟨2,219,4,2744274,2966680,58263295401,57977786896,0⟩,⟨2,224,4,2966681,3205288,35515289714,35229781209,0⟩,⟨2,230,4,3205289,3462030,16359278411,16071183848,0⟩,⟨2,236,4,3462031,3699150,0,0,0⟩,⟨2,219,3,3699151,3970000,84087469411,83868479844,0⟩]
private def mask_Lo_3_1_20 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_3_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (220320, 25511220, 10194390, 3460979340)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_20 : checkProfileFor 2550 false 20 3 1 ivs_Lo_3_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_20) (mask := mask_Lo_3_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Lo_3_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_3_1_20_2.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_21_2 : statsWU 196 72 33 = (218960, 25243300, 10129535, 3408199100) := by decide +kernel
private def ivs_Lo_3_1_21 : List AQInterval := [⟨2,219,4,2752488,2964013,57119295401,56833900438,0⟩,⟨2,224,4,2964014,3203103,34371289714,34085894751,0⟩,⟨2,230,4,3203104,3460198,15087278411,14799310094,0⟩,⟨2,236,4,3460199,3694469,0,0,0⟩,⟨2,219,3,3694470,3970000,83563469411,83344531851,0⟩]
private def mask_Lo_3_1_21 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_3_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (218960, 25243300, 10129535, 3408199100)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_21 : checkProfileFor 2550 false 21 3 1 ivs_Lo_3_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_21) (mask := mask_Lo_3_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Lo_3_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_3_1_21_2.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_22_2 : statsWU 195 72 33 = (217600, 24976740, 10064680, 3355953340) := by decide +kernel
private def ivs_Lo_3_1_22 : List AQInterval := [⟨2,222,4,2883559,3121504,26699301110,26419191805,0⟩,⟨2,228,4,3121505,3390091,7171289714,6888594351,0⟩,⟨2,234,4,3390092,3618782,0,0,0⟩,⟨2,218,3,3618783,3970000,78899473685,78682695805,0⟩]
private def mask_Lo_3_1_22 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_3_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (217600, 24976740, 10064680, 3355953340)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_22 : checkProfileFor 2550 false 22 3 1 ivs_Lo_3_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_22) (mask := mask_Lo_3_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Lo_3_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_3_1_22_2.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_23_2 : statsWU 194 72 33 = (216240, 24711540, 9999825, 3304239340) := by decide +kernel
private def ivs_Lo_3_1_23 : List AQInterval := [⟨2,225,4,3014630,3235469,34695284050,34407608322,0⟩,⟨2,230,4,3235470,3468152,0,0,0⟩,⟨2,236,4,3468153,3683973,0,0,0⟩,⟨2,219,3,3683974,3970000,82279469411,82060659288,0⟩]
private def mask_Lo_3_1_23 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_3_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (216240, 24711540, 9999825, 3304239340)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_23 : checkProfileFor 2550 false 23 3 1 ivs_Lo_3_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_23) (mask := mask_Lo_3_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Lo_3_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_3_1_23_2.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_24_2 : statsWU 193 72 33 = (214880, 24447700, 9934970, 3253054380) := by decide +kernel
private def ivs_Lo_3_1_24 : List AQInterval := [⟨2,228,4,3145701,3385427,4495289714,4212859944,0⟩,⟨2,234,4,3385428,3609146,0,0,0⟩,⟨2,218,3,3609147,3970000,77615473685,77398823242,0⟩]
private def mask_Lo_3_1_24 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_3_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (214880, 24447700, 9934970, 3253054380)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_24 : checkProfileFor 2550 false 24 3 1 ivs_Lo_3_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_24) (mask := mask_Lo_3_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Lo_3_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_3_1_24_2.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_25_2 : statsWU 192 72 33 = (213520, 24185220, 9870115, 3202395740) := by decide +kernel
private def ivs_Lo_3_1_25 : List AQInterval := [⟨2,231,4,3276772,3496981,0,0,0⟩,⟨2,237,4,3496982,3703591,0,0,0⟩,⟨2,219,3,3703592,3970000,80643469411,80424821661,0⟩]
private def mask_Lo_3_1_25 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_3_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (213520, 24185220, 9870115, 3202395740)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_25 : checkProfileFor 2550 false 25 3 1 ivs_Lo_3_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_25) (mask := mask_Lo_3_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Lo_3_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_3_1_25_2.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_26_2 : statsWU 191 72 33 = (212160, 23924100, 9805260, 3152260700) := by decide +kernel
private def ivs_Lo_3_1_26 : List AQInterval := [⟨2,234,4,3407843,3596787,0,0,0⟩,⟨2,217,3,3596788,3955022,72243477975,72029063833,0⟩,⟨2,224,3,3955023,3970000,34095473685,33883142602,0⟩]
private def mask_Lo_3_1_26 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_3_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (212160, 23924100, 9805260, 3152260700)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_26 : checkProfileFor 2550 false 26 3 1 ivs_Lo_3_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_26) (mask := mask_Lo_3_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Lo_3_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_3_1_26_2.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_27_2 : statsWU 190 72 33 = (210800, 23664340, 9740405, 3102646540) := by decide +kernel
private def ivs_Lo_3_1_27 : List AQInterval := [⟨2,216,3,3538914,3843908,99195469411,98974980375,0⟩,⟨2,222,3,3843909,3970000,57919469411,57703077018,0⟩]
private def mask_Lo_3_1_27 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_3_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (210800, 23664340, 9740405, 3102646540)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_27 : checkProfileFor 2550 false 27 3 1 ivs_Lo_3_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_27) (mask := mask_Lo_3_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Lo_3_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_3_1_27_2.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_28_2 : statsWU 189 72 33 = (209440, 23405940, 9675550, 3053550540) := by decide +kernel
private def ivs_Lo_3_1_28 : List AQInterval := [⟨2,219,3,3669985,3970000,77435469411,77217140055,0⟩]
private def mask_Lo_3_1_28 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_3_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (209440, 23405940, 9675550, 3053550540)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_28 : checkProfileFor 2550 false 28 3 1 ivs_Lo_3_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_28) (mask := mask_Lo_3_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Lo_3_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_3_1_28_2.symm)
    (by decide +kernel)

private theorem hst_Lo_3_1_29_2 : statsWU 188 72 33 = (208080, 23148900, 9610695, 3004969980) := by decide +kernel
private def ivs_Lo_3_1_29 : List AQInterval := [⟨2,221,3,3801056,3970000,52187473685,51973346971,0⟩]
private def mask_Lo_3_1_29 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_3_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (208080, 23148900, 9610695, 3004969980)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_3_1_29 : checkProfileFor 2550 false 29 3 1 ivs_Lo_3_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_3_1) (ySt := yStLit) (pSt := pSt_Lo_3_1_29) (mask := mask_Lo_3_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_3_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Lo_3_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_3_1_29_2.symm)
    (by decide +kernel)

theorem groupLo_3_1_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 29) :
    ∃ ivs : List AQInterval, checkProfileFor 2550 false d 3 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact ⟨ivs_Lo_3_1_2, hpr_Lo_3_1_2⟩
  | 3 => exact ⟨ivs_Lo_3_1_3, hpr_Lo_3_1_3⟩
  | 4 => exact ⟨ivs_Lo_3_1_4, hpr_Lo_3_1_4⟩
  | 5 => exact ⟨ivs_Lo_3_1_5, hpr_Lo_3_1_5⟩
  | 6 => exact ⟨ivs_Lo_3_1_6, hpr_Lo_3_1_6⟩
  | 7 => exact ⟨ivs_Lo_3_1_7, hpr_Lo_3_1_7⟩
  | 8 => exact ⟨ivs_Lo_3_1_8, hpr_Lo_3_1_8⟩
  | 9 => exact ⟨ivs_Lo_3_1_9, hpr_Lo_3_1_9⟩
  | 10 => exact ⟨ivs_Lo_3_1_10, hpr_Lo_3_1_10⟩
  | 11 => exact ⟨ivs_Lo_3_1_11, hpr_Lo_3_1_11⟩
  | 12 => exact ⟨ivs_Lo_3_1_12, hpr_Lo_3_1_12⟩
  | 13 => exact ⟨ivs_Lo_3_1_13, hpr_Lo_3_1_13⟩
  | 14 => exact ⟨ivs_Lo_3_1_14, hpr_Lo_3_1_14⟩
  | 15 => exact ⟨ivs_Lo_3_1_15, hpr_Lo_3_1_15⟩
  | 16 => exact ⟨ivs_Lo_3_1_16, hpr_Lo_3_1_16⟩
  | 17 => exact ⟨ivs_Lo_3_1_17, hpr_Lo_3_1_17⟩
  | 18 => exact ⟨ivs_Lo_3_1_18, hpr_Lo_3_1_18⟩
  | 19 => exact ⟨ivs_Lo_3_1_19, hpr_Lo_3_1_19⟩
  | 20 => exact ⟨ivs_Lo_3_1_20, hpr_Lo_3_1_20⟩
  | 21 => exact ⟨ivs_Lo_3_1_21, hpr_Lo_3_1_21⟩
  | 22 => exact ⟨ivs_Lo_3_1_22, hpr_Lo_3_1_22⟩
  | 23 => exact ⟨ivs_Lo_3_1_23, hpr_Lo_3_1_23⟩
  | 24 => exact ⟨ivs_Lo_3_1_24, hpr_Lo_3_1_24⟩
  | 25 => exact ⟨ivs_Lo_3_1_25, hpr_Lo_3_1_25⟩
  | 26 => exact ⟨ivs_Lo_3_1_26, hpr_Lo_3_1_26⟩
  | 27 => exact ⟨ivs_Lo_3_1_27, hpr_Lo_3_1_27⟩
  | 28 => exact ⟨ivs_Lo_3_1_28, hpr_Lo_3_1_28⟩
  | 29 => exact ⟨ivs_Lo_3_1_29, hpr_Lo_3_1_29⟩
  | _ + 30 => omega

private def pTbl_Hi_6_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB167, yT167)
  | 1 => (yB175, yT175)
  | 3 => (yB198, yT198)
  | 4 => (yB238, yT238)
  | 6 => (yB126, yT126)
  | 8 => (yB267, yT267)
  | 12 => (yB188, yT188)
  | 13 => (yB140, yT140)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_6_3_3_0 : statsWU 227 69 30 = (239940, 31239940, 10652840, 4841556440) := by decide +kernel
private theorem hst_Hi_6_3_3_3 : statsWU 213 63 30 = (192355, 23422515, 7853540, 3402867985) := by decide +kernel
private theorem hst_Hi_6_3_3_4 : statsWU 207 57 26 = (155088, 18198576, 5722038, 2563176384) := by decide +kernel
private theorem hst_Hi_6_3_3_8 : statsWU 192 52 22 = (119071, 12934533, 3979207, 1689149049) := by decide +kernel
private def ivs_Hi_6_3_3 : List AQInterval := [⟨4,169,5,383307,577385,0,0,0⟩,⟨8,156,4,577386,755400,2356098726,2196169261,0⟩,⟨8,160,4,755401,904554,0,0,0⟩,⟨4,174,4,904555,1091176,5672491862,5469259622,0⟩,⟨4,178,4,1091177,1265786,0,0,0⟩,⟨4,182,4,1265787,1407746,0,0,0⟩,⟨3,189,4,1407747,1543801,9860371549,9608266624,0⟩,⟨0,203,4,1543802,1741470,19758728894,19447370131,0⟩,⟨0,169,0,1741471,4770000,0,0,0⟩]
private def mask_Hi_6_3_3 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_6_3_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (239940, 31239940, 10652840, 4841556440)
  | 3 => (192355, 23422515, 7853540, 3402867985)
  | 4 => (155088, 18198576, 5722038, 2563176384)
  | 8 => (119071, 12934533, 3979207, 1689149049)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_3 : checkProfileFor 0 true 3 6 3 ivs_Hi_6_3_3 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_3) (mask := mask_Hi_6_3_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Hi_6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_3_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_3_4.symm | inr hi => subst hi; exact hst_Hi_6_3_3_8.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_4_0 : statsWU 226 69 30 = (238700, 30958460, 10596420, 4777660480) := by decide +kernel
private theorem hst_Hi_6_3_4_3 : statsWU 212 63 30 = (191301, 23198013, 7809489, 3355049059) := by decide +kernel
private theorem hst_Hi_6_3_4_4 : statsWU 206 57 26 = (154224, 18019728, 5689458, 2526154848) := by decide +kernel
private theorem hst_Hi_6_3_4_8 : statsWU 191 52 22 = (118358, 12797637, 3954850, 1662865017) := by decide +kernel
private def ivs_Hi_6_3_4 : List AQInterval := [⟨8,158,4,514378,771076,8302077884,8132300437,0⟩,⟨8,160,4,771077,899694,0,0,0⟩,⟨4,174,4,899695,1085804,5672491862,5469259622,0⟩,⟨4,178,4,1085805,1260468,0,0,0⟩,⟨4,182,4,1260469,1402398,0,0,0⟩,⟨3,189,4,1402399,1536765,9843871549,9591770991,0⟩,⟨3,192,4,1536766,1684764,1437876468,1189953541,0⟩,⟨0,206,4,1684765,1882382,9722234592,9415794262,0⟩,⟨0,169,0,1882383,4770000,0,0,0⟩]
private def mask_Hi_6_3_4 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_6_3_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (238700, 30958460, 10596420, 4777660480)
  | 3 => (191301, 23198013, 7809489, 3355049059)
  | 4 => (154224, 18019728, 5689458, 2526154848)
  | 8 => (118358, 12797637, 3954850, 1662865017)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_4 : checkProfileFor 0 true 4 6 3 ivs_Hi_6_3_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_4) (mask := mask_Hi_6_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Hi_6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_4_4.symm | inr hi => subst hi; exact hst_Hi_6_3_4_8.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_5_0 : statsWU 225 69 30 = (237460, 30678220, 10540000, 4714326240) := by decide +kernel
private theorem hst_Hi_6_3_5_3 : statsWU 211 63 30 = (190247, 22974565, 7765438, 3307678083) := by decide +kernel
private theorem hst_Hi_6_3_5_4 : statsWU 205 57 26 = (153360, 17841744, 5656878, 2489490144) := by decide +kernel
private def ivs_Hi_6_3_5 : List AQInterval := [⟨3,182,5,645449,857684,3227181076,2901213904,0⟩,⟨4,173,4,857685,1008936,12855979392,12645895329,0⟩,⟨4,176,4,1008937,1158216,6140483538,5933822806,0⟩,⟨4,180,4,1158217,1329574,0,0,0⟩,⟨3,188,4,1329575,1491721,9317376468,9067368100,0⟩,⟨3,191,4,1491722,1641502,936881404,691050667,0⟩,⟨0,205,4,1641503,1835788,8997740309,8693761379,0⟩,⟨0,209,4,1835789,2024212,0,0,0⟩,⟨0,168,0,2024213,4770000,0,0,0⟩]
private def mask_Hi_6_3_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_6_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (237460, 30678220, 10540000, 4714326240)
  | 3 => (190247, 22974565, 7765438, 3307678083)
  | 4 => (153360, 17841744, 5656878, 2489490144)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_5 : checkProfileFor 0 true 5 6 3 ivs_Hi_6_3_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_5) (mask := mask_Hi_6_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => subst hi; exact hyWU_238.symm)
    (by intro i hi; unfold mask_Hi_6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_5_3.symm | inr hi => subst hi; exact hst_Hi_6_3_5_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_6_0 : statsWU 224 69 30 = (236220, 30399220, 10483580, 4651551240) := by decide +kernel
private theorem hst_Hi_6_3_6_3 : statsWU 210 63 30 = (189193, 22752171, 7721387, 3260752949) := by decide +kernel
private theorem hst_Hi_6_3_6_4 : statsWU 204 57 26 = (152496, 17664624, 5624298, 2453180544) := by decide +kernel
private theorem hst_Hi_6_3_6_8 : statsWU 189 52 22 = (116932, 12525984, 3906136, 1611114764) := by decide +kernel
private def ivs_Hi_6_3_6 : List AQInterval := [⟨8,163,4,776520,974202,0,0,0⟩,⟨4,175,4,974203,1115371,5895987695,5691042003,0⟩,⟨4,179,4,1115372,1288107,0,0,0⟩,⟨4,182,4,1288108,1391837,0,0,0⟩,⟨3,189,4,1391838,1522939,9777871549,9525788459,0⟩,⟨3,192,4,1522940,1671965,1412376468,1164460290,0⟩,⟨0,205,4,1671966,1828631,8981240309,8677265746,0⟩,⟨0,209,4,1828632,2017507,0,0,0⟩,⟨0,213,4,2017508,2163594,0,0,0⟩,⟨0,168,0,2163595,4770000,0,0,0⟩]
private def mask_Hi_6_3_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_6_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (236220, 30399220, 10483580, 4651551240)
  | 3 => (189193, 22752171, 7721387, 3260752949)
  | 4 => (152496, 17664624, 5624298, 2453180544)
  | 8 => (116932, 12525984, 3906136, 1611114764)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_6 : checkProfileFor 0 true 6 6 3 ivs_Hi_6_3_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_6) (mask := mask_Hi_6_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Hi_6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_6_4.symm | inr hi => subst hi; exact hst_Hi_6_3_6_8.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_7_0 : statsWU 223 69 30 = (234980, 30121460, 10427160, 4589333000) := by decide +kernel
private theorem hst_Hi_6_3_7_3 : statsWU 209 63 30 = (188139, 22530831, 7677336, 3214271549) := by decide +kernel
private theorem hst_Hi_6_3_7_4 : statsWU 203 57 26 = (151632, 17488368, 5591718, 2417224320) := by decide +kernel
private def ivs_Hi_6_3_7 : List AQInterval := [⟨4,177,4,907591,1183220,6348979392,6140617515,0⟩,⟨4,180,4,1183221,1319186,0,0,0⟩,⟨4,183,4,1319187,1414218,0,0,0⟩,⟨3,190,4,1414219,1551111,10205366648,9951224716,0⟩,⟨3,193,4,1551112,1699861,1872871549,1622880649,0⟩,⟨0,206,4,1699862,1861937,9639734592,9333316097,0⟩,⟨0,210,4,1861938,2051481,378734592,74767175,0⟩,⟨0,214,4,2051482,2189458,0,0,0⟩,⟨0,205,3,2189459,2543945,42356428082,42118166150,0⟩,⟨0,169,0,2543946,4770000,0,0,0⟩]
private def mask_Hi_6_3_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_6_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (234980, 30121460, 10427160, 4589333000)
  | 3 => (188139, 22530831, 7677336, 3214271549)
  | 4 => (151632, 17488368, 5591718, 2417224320)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_7 : checkProfileFor 0 true 7 6 3 ivs_Hi_6_3_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_7) (mask := mask_Hi_6_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => subst hi; exact hyWU_238.symm)
    (by intro i hi; unfold mask_Hi_6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_7_3.symm | inr hi => subst hi; exact hst_Hi_6_3_7_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_8_0 : statsWU 222 69 30 = (233740, 29844940, 10370740, 4527669040) := by decide +kernel
private theorem hst_Hi_6_3_8_3 : statsWU 208 63 30 = (187085, 22310545, 7633285, 3168231775) := by decide +kernel
private theorem hst_Hi_6_3_8_4 : statsWU 202 57 26 = (150768, 17312976, 5559138, 2381619744) := by decide +kernel
private def ivs_Hi_6_3_8 : List AQInterval := [⟨4,180,4,1038662,1268467,6998467036,6785027926,0⟩,⟨4,182,4,1268468,1379467,0,0,0⟩,⟨3,189,4,1379468,1508322,9651871549,9399821807,0⟩,⟨3,192,4,1508323,1658086,1346376468,1098477758,0⟩,⟨0,205,4,1658087,1813196,8915240309,8611283214,0⟩,⟨0,209,4,1813197,2004230,0,0,0⟩,⟨0,213,4,2004231,2150401,0,0,0⟩,⟨0,216,4,2150402,2242275,0,0,0⟩,⟨4,191,3,2242276,2467596,7105114209,6950074593,0⟩,⟨0,209,3,2467597,2778269,35925923801,35687664251,0⟩,⟨0,169,0,2778270,4770000,0,0,0⟩]
private def mask_Hi_6_3_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_6_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (233740, 29844940, 10370740, 4527669040)
  | 3 => (187085, 22310545, 7633285, 3168231775)
  | 4 => (150768, 17312976, 5559138, 2381619744)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_8 : checkProfileFor 0 true 8 6 3 ivs_Hi_6_3_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_8) (mask := mask_Hi_6_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => subst hi; exact hyWU_238.symm)
    (by intro i hi; unfold mask_Hi_6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_8_3.symm | inr hi => subst hi; exact hst_Hi_6_3_8_4.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_9_0 : statsWU 221 69 30 = (232500, 29569660, 10314320, 4466556880) := by decide +kernel
private theorem hst_Hi_6_3_9_3 : statsWU 207 63 30 = (186031, 22091313, 7589234, 3122631519) := by decide +kernel
private theorem hst_Hi_6_3_9_4 : statsWU 201 57 26 = (149904, 17138448, 5526558, 2346365088) := by decide +kernel
private theorem hst_Hi_6_3_9_12 : statsWU 201 65 28 = (186789, 21702788, 7787863, 2986522486) := by decide +kernel
private def ivs_Hi_6_3_9 : List AQInterval := [⟨4,183,4,1169733,1402140,285971140,75937893,0⟩,⟨3,189,4,1402141,1500180,9560371549,9308346024,0⟩,⟨3,192,4,1500181,1651280,1292376468,1044492050,0⟩,⟨0,205,4,1651281,1805591,8861240309,8557297506,0⟩,⟨0,208,4,1805592,1953538,0,0,0⟩,⟨0,212,4,1953539,2106733,1659723217,1350900887,0⟩,⟨0,215,4,2106734,2205698,0,0,0⟩,⟨4,190,3,2205699,2412564,6604117331,6450449747,0⟩,⟨12,194,3,2412565,2676734,15434534264,15245551942,0⟩,⟨0,213,3,2676735,3003256,29510419535,29272164352,0⟩,⟨0,169,0,3003257,4770000,0,0,0⟩]
private def mask_Hi_6_3_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 12))))
private def pSt_Hi_6_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (232500, 29569660, 10314320, 4466556880)
  | 3 => (186031, 22091313, 7589234, 3122631519)
  | 4 => (149904, 17138448, 5526558, 2346365088)
  | 12 => (186789, 21702788, 7787863, 2986522486)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_9 : checkProfileFor 0 true 9 6 3 ivs_Hi_6_3_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_9) (mask := mask_Hi_6_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Hi_6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_9_4.symm | inr hi => subst hi; exact hst_Hi_6_3_9_12.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_10_0 : statsWU 220 69 30 = (231260, 29295620, 10257900, 4405994040) := by decide +kernel
private theorem hst_Hi_6_3_10_1 : statsWU 190 67 30 = (185535, 20615589, 7981353, 2692708329) := by decide +kernel
private theorem hst_Hi_6_3_10_3 : statsWU 206 63 30 = (184977, 21873135, 7545183, 3077468673) := by decide +kernel
private theorem hst_Hi_6_3_10_4 : statsWU 200 57 26 = (149040, 16964784, 5493978, 2311458624) := by decide +kernel
private theorem hst_Hi_6_3_10_12 : statsWU 200 65 28 = (185687, 21481286, 7740680, 2942000584) := by decide +kernel
private def ivs_Hi_6_3_10 : List AQInterval := [⟨4,186,4,1300804,1450439,0,0,0⟩,⟨3,190,4,1450440,1562790,366886355,123172025,0⟩,⟨3,193,4,1562791,1678928,1655371549,1405438214,0⟩,⟨0,206,4,1678929,1839580,9422234592,9115873662,0⟩,⟨0,209,4,1839581,1989304,0,0,0⟩,⟨0,213,4,1989305,2136203,0,0,0⟩,⟨0,216,4,2136204,2226171,0,0,0⟩,⟨4,190,3,2226172,2404743,6604117331,6450449747,0⟩,⟨12,194,3,2404744,2668104,15398534264,15209561470,0⟩,⟨1,191,3,2668105,2926157,9506535478,9319604058,0⟩,⟨0,168,0,2926158,4770000,0,0,0⟩]
private def mask_Hi_6_3_10 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 12)))))
private def pSt_Hi_6_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (231260, 29295620, 10257900, 4405994040)
  | 1 => (185535, 20615589, 7981353, 2692708329)
  | 3 => (184977, 21873135, 7545183, 3077468673)
  | 4 => (149040, 16964784, 5493978, 2311458624)
  | 12 => (185687, 21481286, 7740680, 2942000584)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_10 : checkProfileFor 0 true 10 6 3 ivs_Hi_6_3_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_10) (mask := mask_Hi_6_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Hi_6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_10_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_10_4.symm | inr hi => subst hi; exact hst_Hi_6_3_10_12.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_11_0 : statsWU 219 69 30 = (230020, 29022820, 10201480, 4345978040) := by decide +kernel
private theorem hst_Hi_6_3_11_1 : statsWU 189 67 30 = (184357, 20391769, 7929180, 2650182529) := by decide +kernel
private theorem hst_Hi_6_3_11_3 : statsWU 205 63 30 = (183923, 21656011, 7501132, 3032741129) := by decide +kernel
private theorem hst_Hi_6_3_11_4 : statsWU 199 57 26 = (148176, 16791984, 5461398, 2276898624) := by decide +kernel
private theorem hst_Hi_6_3_11_12 : statsWU 199 65 28 = (184585, 21260886, 7693497, 2897920584) := by decide +kernel
private def ivs_Hi_6_3_11 : List AQInterval := [⟨3,193,4,1431875,1598428,10845852066,10585751561,0⟩,⟨3,194,4,1598429,1702844,1955366648,1703408216,0⟩,⟨0,206,4,1702845,1830717,9308234592,9001903834,0⟩,⟨0,209,4,1830718,1981479,0,0,0⟩,⟨0,212,4,1981480,2095392,0,0,0⟩,⟨0,215,4,2095393,2189796,0,0,0⟩,⟨4,190,3,2189797,2397039,6604117331,6450449747,0⟩,⟨12,193,3,2397040,2606391,14510538080,14323315262,0⟩,⟨1,190,3,2606392,2872203,8365039429,8179978673,0⟩,⟨1,194,3,2872204,3124379,0,0,0⟩,⟨0,168,0,3124380,4770000,0,0,0⟩]
private def mask_Hi_6_3_11 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 12)))))
private def pSt_Hi_6_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (230020, 29022820, 10201480, 4345978040)
  | 1 => (184357, 20391769, 7929180, 2650182529)
  | 3 => (183923, 21656011, 7501132, 3032741129)
  | 4 => (148176, 16791984, 5461398, 2276898624)
  | 12 => (184585, 21260886, 7693497, 2897920584)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_11 : checkProfileFor 0 true 11 6 3 ivs_Hi_6_3_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_11) (mask := mask_Hi_6_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Hi_6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_11_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_11_4.symm | inr hi => subst hi; exact hst_Hi_6_3_11_12.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_12_0 : statsWU 218 69 30 = (228780, 28751260, 10145060, 4286506400) := by decide +kernel
private theorem hst_Hi_6_3_12_1 : statsWU 188 67 30 = (183179, 20169127, 7877007, 2608103191) := by decide +kernel
private theorem hst_Hi_6_3_12_3 : statsWU 204 63 30 = (182869, 21439941, 7457081, 2988446779) := by decide +kernel
private theorem hst_Hi_6_3_12_4 : statsWU 198 57 26 = (147312, 16620048, 5428818, 2242683360) := by decide +kernel
private theorem hst_Hi_6_3_12_12 : statsWU 198 65 28 = (183483, 21041588, 7646314, 2854280282) := by decide +kernel
private def ivs_Hi_6_3_12 : List AQInterval := [⟨3,196,4,1562946,1745727,2558356905,2302370908,0⟩,⟨0,207,4,1745728,1861521,9755228894,9446517724,0⟩,⟨0,210,4,1861522,2015088,8234592,0,0⟩,⟨0,213,4,2015089,2120778,0,0,0⟩,⟨0,216,4,2120779,2206485,0,0,0⟩,⟨4,190,3,2206486,2388168,6604117331,6450449747,0⟩,⟨4,193,3,2388169,2573102,1420117331,1267821779,0⟩,⟨12,196,3,2573103,2808488,7898538080,7713065238,0⟩,⟨1,193,3,2808489,3063970,1297039429,1113849337,0⟩,⟨0,219,3,3063971,3396961,4163432377,3936983974,0⟩,⟨0,168,0,3396962,4770000,0,0,0⟩]
private def mask_Hi_6_3_12 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 12)))))
private def pSt_Hi_6_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (228780, 28751260, 10145060, 4286506400)
  | 1 => (183179, 20169127, 7877007, 2608103191)
  | 3 => (182869, 21439941, 7457081, 2988446779)
  | 4 => (147312, 16620048, 5428818, 2242683360)
  | 12 => (183483, 21041588, 7646314, 2854280282)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_12 : checkProfileFor 0 true 12 6 3 ivs_Hi_6_3_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_12) (mask := mask_Hi_6_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Hi_6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_12_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_12_4.symm | inr hi => subst hi; exact hst_Hi_6_3_12_12.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_13_0 : statsWU 217 69 30 = (227540, 28480940, 10088640, 4227576640) := by decide +kernel
private theorem hst_Hi_6_3_13_1 : statsWU 187 67 30 = (182001, 19947663, 7824834, 2566467959) := by decide +kernel
private theorem hst_Hi_6_3_13_4 : statsWU 197 57 26 = (146448, 16448976, 5396238, 2208811104) := by decide +kernel
private theorem hst_Hi_6_3_13_12 : statsWU 197 65 28 = (182381, 20823392, 7599131, 2811077474) := by decide +kernel
private def ivs_Hi_6_3_13 : List AQInterval := [⟨0,209,4,1694017,1922964,10667217562,10353766212,0⟩,⟨0,211,4,1922965,2045384,455228894,148979124,0⟩,⟨0,214,4,2045385,2142505,0,0,0⟩,⟨0,216,4,2142506,2196111,0,0,0⟩,⟨4,190,3,2196112,2379151,6602617331,6448950144,0⟩,⟨4,193,3,2379152,2565517,1420117331,1267821779,0⟩,⟨12,196,3,2565518,2800923,7849038080,7663578339,0⟩,⟨1,193,3,2800924,3056650,1153039429,969887449,0⟩,⟨0,219,3,3056651,3390334,4158932377,3932485165,0⟩,⟨1,184,2,3390335,4047577,43444191631,43310270827,0⟩,⟨0,171,0,4047578,4770000,0,0,0⟩]
private def mask_Hi_6_3_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 12))))
private def pSt_Hi_6_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (227540, 28480940, 10088640, 4227576640)
  | 1 => (182001, 19947663, 7824834, 2566467959)
  | 4 => (146448, 16448976, 5396238, 2208811104)
  | 12 => (182381, 20823392, 7599131, 2811077474)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_13 : checkProfileFor 0 true 13 6 3 ivs_Hi_6_3_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_13) (mask := mask_Hi_6_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Hi_6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_13_4.symm | inr hi => subst hi; exact hst_Hi_6_3_13_12.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_14_0 : statsWU 216 69 30 = (226300, 28211860, 10032220, 4169186280) := by decide +kernel
private theorem hst_Hi_6_3_14_1 : statsWU 186 67 30 = (180823, 19727377, 7772661, 2525274477) := by decide +kernel
private theorem hst_Hi_6_3_14_4 : statsWU 196 57 26 = (145584, 16278768, 5363658, 2175280128) := by decide +kernel
private theorem hst_Hi_6_3_14_12 : statsWU 196 65 28 = (181279, 20606298, 7551948, 2768309956) := by decide +kernel
private def ivs_Hi_6_3_14 : List AQInterval := [⟨0,212,4,1825088,2069691,813723217,505124795,0⟩,⟨0,214,4,2069692,2132569,0,0,0⟩,⟨4,189,3,2132570,2264841,12745111095,12587342501,0⟩,⟨4,191,3,2264842,2418859,7090114209,6935078563,0⟩,⟨12,194,3,2418860,2632429,15103034264,14914139679,0⟩,⟨12,197,3,2632430,2843580,8591534264,8404363056,0⟩,⟨1,194,3,2843581,3093382,1928535478,1743609702,0⟩,⟨0,219,3,3093383,3383796,4149932377,3923487547,0⟩,⟨0,225,3,3383797,3694865,0,0,0⟩,⟨0,168,0,3694866,4770000,0,0,0⟩]
private def mask_Hi_6_3_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 12))))
private def pSt_Hi_6_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226300, 28211860, 10032220, 4169186280)
  | 1 => (180823, 19727377, 7772661, 2525274477)
  | 4 => (145584, 16278768, 5363658, 2175280128)
  | 12 => (181279, 20606298, 7551948, 2768309956)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_14 : checkProfileFor 0 true 14 6 3 ivs_Hi_6_3_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_14) (mask := mask_Hi_6_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Hi_6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_14_4.symm | inr hi => subst hi; exact hst_Hi_6_3_14_12.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_15_0 : statsWU 215 69 30 = (225060, 27944020, 9975800, 4111332840) := by decide +kernel
private theorem hst_Hi_6_3_15_1 : statsWU 185 67 30 = (179645, 19508269, 7720488, 2484520389) := by decide +kernel
private theorem hst_Hi_6_3_15_4 : statsWU 195 57 26 = (144720, 16109424, 5331078, 2142088704) := by decide +kernel
private theorem hst_Hi_6_3_15_12 : statsWU 195 65 28 = (180177, 20390306, 7504765, 2725975524) := by decide +kernel
private def ivs_Hi_6_3_15 : List AQInterval := [⟨0,215,4,1956159,2136378,2081206323,1765565518,0⟩,⟨4,189,3,2136379,2254596,12709111095,12551352029,0⟩,⟨4,191,3,2254597,2410342,7073614209,6918582930,0⟩,⟨4,194,3,2410343,2593727,1906114209,1752450595,0⟩,⟨12,197,3,2593728,2835359,8491034264,8303889655,0⟩,⟨1,194,3,2835360,3086264,1703535478,1518669252,0⟩,⟨0,219,3,3086265,3377143,4133432377,3906991914,0⟩,⟨0,225,3,3377144,3688496,0,0,0⟩,⟨1,187,2,3688497,4337969,31570194272,31440464597,0⟩,⟨0,170,0,4337970,4770000,0,0,0⟩]
private def mask_Hi_6_3_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 12))))
private def pSt_Hi_6_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (225060, 27944020, 9975800, 4111332840)
  | 1 => (179645, 19508269, 7720488, 2484520389)
  | 4 => (144720, 16109424, 5331078, 2142088704)
  | 12 => (180177, 20390306, 7504765, 2725975524)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_15 : checkProfileFor 0 true 15 6 3 ivs_Hi_6_3_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_15) (mask := mask_Hi_6_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Hi_6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_15_4.symm | inr hi => subst hi; exact hst_Hi_6_3_15_12.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_16_0 : statsWU 214 69 30 = (223820, 27677420, 9919380, 4054013840) := by decide +kernel
private theorem hst_Hi_6_3_16_1 : statsWU 184 67 30 = (178467, 19290339, 7668315, 2444203339) := by decide +kernel
private theorem hst_Hi_6_3_16_4 : statsWU 194 57 26 = (143856, 15940944, 5298498, 2109235104) := by decide +kernel
private theorem hst_Hi_6_3_16_12 : statsWU 194 65 28 = (179075, 20175416, 7457582, 2684071974) := by decide +kernel
private def ivs_Hi_6_3_16 : List AQInterval := [⟨0,219,4,2087230,2160367,0,0,0⟩,⟨4,190,3,2160368,2351170,6572617331,6418958084,0⟩,⟨4,193,3,2351171,2539647,1405117331,1252825749,0⟩,⟨12,196,3,2539648,2775380,7603038080,7417643447,0⟩,⟨1,193,3,2775381,3034525,562039429,379043867,0⟩,⟨0,218,3,3034526,3271203,13413923801,13181622427,0⟩,⟨0,223,3,3271204,3587208,0,0,0⟩,⟨0,228,3,3587209,3804255,0,0,0⟩,⟨1,188,2,3804256,4452542,25004696927,24877758956,0⟩,⟨0,170,0,4452543,4770000,0,0,0⟩]
private def mask_Hi_6_3_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 12))))
private def pSt_Hi_6_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (223820, 27677420, 9919380, 4054013840)
  | 1 => (178467, 19290339, 7668315, 2444203339)
  | 4 => (143856, 15940944, 5298498, 2109235104)
  | 12 => (179075, 20175416, 7457582, 2684071974)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_16 : checkProfileFor 0 true 16 6 3 ivs_Hi_6_3_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_16) (mask := mask_Hi_6_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Hi_6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_16_4.symm | inr hi => subst hi; exact hst_Hi_6_3_16_12.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_17_1 : statsWU 183 67 30 = (177289, 19073587, 7616142, 2404320971) := by decide +kernel
private theorem hst_Hi_6_3_17_6 : statsWU 238 76 35 = (303912, 41747202, 14920038, 6796421478) := by decide +kernel
private theorem hst_Hi_6_3_17_13 : statsWU 213 74 31 = (249216, 30978464, 11771056, 4531951776) := by decide +kernel
private def ivs_Hi_6_3_17 : List AQInterval := [⟨6,238,4,2218301,2471432,11820465551,11406660541,0⟩,⟨6,241,4,2471433,2621458,0,0,0⟩,⟨6,245,4,2621459,2752354,0,0,0⟩,⟨1,192,3,2752355,2971249,0,0,0⟩,⟨13,217,3,2971250,3245125,20661869460,20406076405,0⟩,⟨13,222,3,3245126,3597345,2898874224,2649673751,0⟩,⟨13,229,3,3597346,3950801,0,0,0⟩,⟨6,252,3,3950802,4320817,0,0,0⟩,⟨6,186,0,4320818,4770000,0,0,0⟩]
private def mask_Hi_6_3_17 (i : Nat) : Bool := (i == 1) || ((i == 6) || ((i == 13)))
private def pSt_Hi_6_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (177289, 19073587, 7616142, 2404320971)
  | 6 => (303912, 41747202, 14920038, 6796421478)
  | 13 => (249216, 30978464, 11771056, 4531951776)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_17 : checkProfileFor 0 true 17 6 3 ivs_Hi_6_3_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_17) (mask := mask_Hi_6_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_126.symm | inr hi => subst hi; exact hyWU_140.symm)
    (by intro i hi; unfold mask_Hi_6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_17_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_17_6.symm | inr hi => subst hi; exact hst_Hi_6_3_17_13.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_18_0 : statsWU 212 69 30 = (221340, 27147940, 9806540, 3940969240) := by decide +kernel
private theorem hst_Hi_6_3_18_1 : statsWU 182 67 30 = (176111, 18858013, 7563969, 2364870929) := by decide +kernel
private theorem hst_Hi_6_3_18_4 : statsWU 192 57 26 = (142128, 15606576, 5233338, 2044534464) := by decide +kernel
private theorem hst_Hi_6_3_18_12 : statsWU 192 65 28 = (176871, 19748942, 7363216, 2601548704) := by decide +kernel
private def ivs_Hi_6_3_18 : List AQInterval := [⟨4,193,3,2349372,2521705,1363117331,1210836865,0⟩,⟨12,196,3,2521706,2756698,7337538080,7152213716,0⟩,⟨12,199,3,2756699,2959419,869538080,685925580,0⟩,⟨0,217,3,2959420,3210175,12314428082,12084117266,0⟩,⟨0,221,3,3210176,3448625,5892923801,5662612985,0⟩,⟨0,226,3,3448626,3712342,0,0,0⟩,⟨1,187,2,3712343,4236680,31321194272,31191530499,0⟩,⟨1,193,2,4236681,4770000,15667194272,15541673591,0⟩]
private def mask_Hi_6_3_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 12))))
private def pSt_Hi_6_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (221340, 27147940, 9806540, 3940969240)
  | 1 => (176111, 18858013, 7563969, 2364870929)
  | 4 => (142128, 15606576, 5233338, 2044534464)
  | 12 => (176871, 19748942, 7363216, 2601548704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_18 : checkProfileFor 0 true 18 6 3 ivs_Hi_6_3_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_18) (mask := mask_Hi_6_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Hi_6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_18_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_18_4.symm | inr hi => subst hi; exact hst_Hi_6_3_18_12.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_19_0 : statsWU 211 69 30 = (220100, 26885060, 9750120, 3885238680) := by decide +kernel
private theorem hst_Hi_6_3_19_1 : statsWU 181 67 30 = (174933, 18643617, 7511796, 2325850857) := by decide +kernel
private theorem hst_Hi_6_3_19_12 : statsWU 191 65 28 = (175769, 19537358, 7316033, 2560924576) := by decide +kernel
private def ivs_Hi_6_3_19 : List AQInterval := [⟨12,196,3,2480443,2679580,15550026681,15358003339,0⟩,⟨12,198,3,2679581,2849896,8546530464,8357862566,0⟩,⟨1,194,3,2849897,3053877,472035478,287495189,0⟩,⟨0,219,3,3053878,3349078,3957932377,3731538363,0⟩,⟨0,224,3,3349079,3614248,0,0,0⟩,⟨0,229,3,3614249,3819186,0,0,0⟩,⟨1,188,2,3819187,4385822,24800696927,24673812948,0⟩,⟨1,195,2,4385823,4770000,10366194272,10242076589,0⟩]
private def mask_Hi_6_3_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Hi_6_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220100, 26885060, 9750120, 3885238680)
  | 1 => (174933, 18643617, 7511796, 2325850857)
  | 12 => (175769, 19537358, 7316033, 2560924576)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_19 : checkProfileFor 0 true 19 6 3 ivs_Hi_6_3_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_19) (mask := mask_Hi_6_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Hi_6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_19_1.symm | inr hi => subst hi; exact hst_Hi_6_3_19_12.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_20_0 : statsWU 210 69 30 = (218860, 26623420, 9693700, 3830032640) := by decide +kernel
private theorem hst_Hi_6_3_20_1 : statsWU 180 67 30 = (173755, 18430399, 7459623, 2287258399) := by decide +kernel
private theorem hst_Hi_6_3_20_12 : statsWU 190 65 28 = (174667, 19326876, 7268850, 2520722514) := by decide +kernel
private def ivs_Hi_6_3_20 : List AQInterval := [⟨12,198,3,2611514,2839876,8290030464,8101430453,0⟩,⟨12,201,3,2839877,3035334,1934530464,1747612542,0⟩,⟨0,218,3,3035335,3242459,12966923801,12734740733,0⟩,⟨0,222,3,3242460,3510150,0,0,0⟩,⟨0,227,3,3510151,3737936,0,0,0⟩,⟨1,187,2,3737937,4220004,31067694272,30938097592,0⟩,⟨1,193,2,4220005,4770000,15517194272,15391713291,0⟩]
private def mask_Hi_6_3_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Hi_6_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218860, 26623420, 9693700, 3830032640)
  | 1 => (173755, 18430399, 7459623, 2287258399)
  | 12 => (174667, 19326876, 7268850, 2520722514)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_20 : checkProfileFor 0 true 20 6 3 ivs_Hi_6_3_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_20) (mask := mask_Hi_6_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Hi_6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_20_1.symm | inr hi => subst hi; exact hst_Hi_6_3_20_12.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_21_0 : statsWU 209 69 30 = (217620, 26363020, 9637280, 3775348640) := by decide +kernel
private theorem hst_Hi_6_3_21_1 : statsWU 179 67 30 = (172577, 18218359, 7407450, 2249091199) := by decide +kernel
private theorem hst_Hi_6_3_21_12 : statsWU 189 65 28 = (173565, 19117496, 7221667, 2480940314) := by decide +kernel
private def ivs_Hi_6_3_21 : List AQInterval := [⟨12,200,3,2742585,2982309,1022534264,837366318,0⟩,⟨0,217,3,2982310,3187571,11948428082,11718214134,0⟩,⟨0,221,3,3187572,3428886,5526923801,5296709853,0⟩,⟨0,226,3,3428887,3690697,0,0,0⟩,⟨1,186,2,3690698,4140358,29749196927,29621003245,0⟩,⟨1,192,2,4140359,4770000,14198696927,14074618944,0⟩]
private def mask_Hi_6_3_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Hi_6_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217620, 26363020, 9637280, 3775348640)
  | 1 => (172577, 18218359, 7407450, 2249091199)
  | 12 => (173565, 19117496, 7221667, 2480940314)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_21 : checkProfileFor 0 true 21 6 3 ivs_Hi_6_3_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_21) (mask := mask_Hi_6_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Hi_6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_21_1.symm | inr hi => subst hi; exact hst_Hi_6_3_21_12.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_22_0 : statsWU 208 69 30 = (216380, 26103860, 9580860, 3721184200) := by decide +kernel
private theorem hst_Hi_6_3_22_1 : statsWU 178 67 30 = (171399, 18007497, 7355277, 2211346901) := by decide +kernel
private theorem hst_Hi_6_3_22_12 : statsWU 188 65 28 = (172463, 18909218, 7174484, 2441575772) := by decide +kernel
private def ivs_Hi_6_3_22 : List AQInterval := [⟨12,203,3,2873656,3113559,0,0,0⟩,⟨0,220,3,3113560,3375880,4508428082,4280183254,0⟩,⟨0,225,3,3375881,3637616,0,0,0⟩,⟨0,229,3,3637617,3793665,0,0,0⟩,⟨1,187,2,3793666,4291791,23285699595,23160275782,0⟩,⟨1,193,2,4291792,4770000,15301194272,15175770459,0⟩]
private def mask_Hi_6_3_22 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Hi_6_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216380, 26103860, 9580860, 3721184200)
  | 1 => (171399, 18007497, 7355277, 2211346901)
  | 12 => (172463, 18909218, 7174484, 2441575772)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_22 : checkProfileFor 0 true 22 6 3 ivs_Hi_6_3_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_22) (mask := mask_Hi_6_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Hi_6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_6_3_22_1.symm | inr hi => subst hi; exact hst_Hi_6_3_22_12.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_23_0 : statsWU 207 69 30 = (215140, 25845940, 9524440, 3667536840) := by decide +kernel
private theorem hst_Hi_6_3_23_1 : statsWU 177 67 30 = (170221, 17797813, 7303104, 2174023149) := by decide +kernel
private def ivs_Hi_6_3_23 : List AQInterval := [⟨0,218,3,3004727,3219227,12375923801,12143897151,0⟩,⟨0,222,3,3219228,3456759,5976919535,5744892885,0⟩,⟨0,226,3,3456760,3672755,0,0,0⟩,⟨1,186,2,3672756,4121985,29411696927,29283592570,0⟩,⟨1,191,2,4121986,4716081,12800699595,12678050812,0⟩,⟨1,198,2,4716082,4770000,0,0,0⟩]
private def mask_Hi_6_3_23 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_6_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215140, 25845940, 9524440, 3667536840)
  | 1 => (170221, 17797813, 7303104, 2174023149)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_23 : checkProfileFor 0 true 23 6 3 ivs_Hi_6_3_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_23) (mask := mask_Hi_6_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Hi_6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_23_0.symm | inr hi => subst hi; exact hst_Hi_6_3_23_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_24_0 : statsWU 206 69 30 = (213900, 25589260, 9468020, 3614404080) := by decide +kernel
private theorem hst_Hi_6_3_24_1 : statsWU 176 67 30 = (169043, 17589307, 7250931, 2137117587) := by decide +kernel
private def ivs_Hi_6_3_24 : List AQInterval := [⟨0,221,3,3135798,3406774,4935923801,4705866271,0⟩,⟨0,225,3,3406775,3619559,0,0,0⟩,⟨0,229,3,3619560,3773461,0,0,0⟩,⟨1,187,2,3773462,4274879,22991699595,22866353594,0⟩,⟨1,193,2,4274880,4770000,15007194272,14881848271,0⟩]
private def mask_Hi_6_3_24 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_6_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213900, 25589260, 9468020, 3614404080)
  | 1 => (169043, 17589307, 7250931, 2137117587)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_24 : checkProfileFor 0 true 24 6 3 ivs_Hi_6_3_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_24) (mask := mask_Hi_6_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Hi_6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_24_0.symm | inr hi => subst hi; exact hst_Hi_6_3_24_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_25_0 : statsWU 205 69 30 = (212660, 25333820, 9411600, 3561783440) := by decide +kernel
private theorem hst_Hi_6_3_25_1 : statsWU 175 67 30 = (167865, 17381979, 7198758, 2100627859) := by decide +kernel
private def ivs_Hi_6_3_25 : List AQInterval := [⟨0,223,3,3266869,3518290,0,0,0⟩,⟨0,227,3,3518291,3694126,0,0,0⟩,⟨1,186,2,3694127,4103561,28978196927,28850207303,0⟩,⟨1,191,2,4103562,4625696,19924194272,19797546905,0⟩,⟨1,197,2,4625697,4770000,4562694272,4440112582,0⟩]
private def mask_Hi_6_3_25 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_6_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212660, 25333820, 9411600, 3561783440)
  | 1 => (167865, 17381979, 7198758, 2100627859)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_25 : checkProfileFor 0 true 25 6 3 ivs_Hi_6_3_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_25) (mask := mask_Hi_6_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Hi_6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_25_0.symm | inr hi => subst hi; exact hst_Hi_6_3_25_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_26_0 : statsWU 204 69 30 = (211420, 25079620, 9355180, 3509672440) := by decide +kernel
private theorem hst_Hi_6_3_26_1 : statsWU 174 67 30 = (166687, 17175829, 7146585, 2064551609) := by decide +kernel
private def ivs_Hi_6_3_26 : List AQInterval := [⟨0,227,3,3397940,3681432,0,0,0⟩,⟨1,186,2,3681433,4093069,28721696927,28593775190,0⟩,⟨1,191,2,4093070,4619448,19694694272,19568107646,0⟩,⟨1,197,2,4619449,4770000,4405194272,4282654267,0⟩]
private def mask_Hi_6_3_26 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_6_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211420, 25079620, 9355180, 3509672440)
  | 1 => (166687, 17175829, 7146585, 2064551609)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_26 : checkProfileFor 0 true 26 6 3 ivs_Hi_6_3_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_26) (mask := mask_Hi_6_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Hi_6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_26_0.symm | inr hi => subst hi; exact hst_Hi_6_3_26_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_27_0 : statsWU 203 69 30 = (210180, 24826660, 9298760, 3458068600) := by decide +kernel
private theorem hst_Hi_6_3_27_1 : statsWU 173 67 30 = (165509, 16970857, 7094412, 2028886481) := by decide +kernel
private def ivs_Hi_6_3_27 : List AQInterval := [⟨0,229,3,3529011,3736177,0,0,0⟩,⟨1,187,2,3736178,4161487,29440194272,29311028337,0⟩,⟨1,192,2,4161488,4757052,13304696927,13180855556,0⟩,⟨1,199,2,4757053,4770000,0,0,0⟩]
private def mask_Hi_6_3_27 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_6_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210180, 24826660, 9298760, 3458068600)
  | 1 => (165509, 16970857, 7094412, 2028886481)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_27 : checkProfileFor 0 true 27 6 3 ivs_Hi_6_3_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_27) (mask := mask_Hi_6_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Hi_6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_6_3_27_0.symm | inr hi => subst hi; exact hst_Hi_6_3_27_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_28_1 : statsWU 172 67 30 = (164331, 16767063, 7042239, 1993630119) := by decide +kernel
private def ivs_Hi_6_3_28 : List AQInterval := [⟨1,186,2,3660082,4070565,28121696927,27993933990,0⟩,⟨1,191,2,4070566,4606324,19153194272,19026750963,0⟩,⟨1,197,2,4606325,4770000,4021194272,3898755899,0⟩]
private def mask_Hi_6_3_28 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_6_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (164331, 16767063, 7042239, 1993630119)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_28 : checkProfileFor 0 true 28 6 3 ivs_Hi_6_3_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_28) (mask := mask_Hi_6_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Hi_6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_6_3_28_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_29_1 : statsWU 171 67 30 = (163153, 16564447, 6990066, 1958780167) := by decide +kernel
private def ivs_Hi_6_3_29 : List AQInterval := [⟨1,187,2,3791153,4229772,21836699595,21711659284,0⟩,⟨1,193,2,4229773,4770000,13852194272,13727153961,0⟩]
private def mask_Hi_6_3_29 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_6_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163153, 16564447, 6990066, 1958780167)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_29 : checkProfileFor 0 true 29 6 3 ivs_Hi_6_3_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_29) (mask := mask_Hi_6_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Hi_6_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_6_3_29_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_30_1 : statsWU 170 67 30 = (161975, 16363009, 6937893, 1924334269) := by decide +kernel
private def ivs_Hi_6_3_30 : List AQInterval := [⟨1,189,2,3922224,4372013,23413194272,23285623483,0⟩,⟨1,194,2,4372014,4770000,7517696927,7395387182,0⟩]
private def mask_Hi_6_3_30 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_6_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161975, 16363009, 6937893, 1924334269)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_30 : checkProfileFor 0 true 30 6 3 ivs_Hi_6_3_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_30) (mask := mask_Hi_6_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Hi_6_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_6_3_30_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_31_1 : statsWU 169 67 30 = (160797, 16162749, 6885720, 1890290069) := by decide +kernel
private def ivs_Hi_6_3_31 : List AQInterval := [⟨1,190,2,4053295,4517742,17173196927,17048331693,0⟩,⟨1,196,2,4517743,4770000,2216696927,2095790180,0⟩]
private def mask_Hi_6_3_31 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_6_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (160797, 16162749, 6885720, 1890290069)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_31 : checkProfileFor 0 true 31 6 3 ivs_Hi_6_3_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_31) (mask := mask_Hi_6_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Hi_6_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_6_3_31_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_32_1 : statsWU 168 67 30 = (159619, 15963667, 6833547, 1856645211) := by decide +kernel
private def ivs_Hi_6_3_32 : List AQInterval := [⟨1,192,2,4184366,4724063,11872196927,11748734691,0⟩,⟨1,198,2,4724064,4770000,0,0,0⟩]
private def mask_Hi_6_3_32 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_6_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (159619, 15963667, 6833547, 1856645211)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_32 : checkProfileFor 0 true 32 6 3 ivs_Hi_6_3_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_32) (mask := mask_Hi_6_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Hi_6_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_6_3_32_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_33_1 : statsWU 167 67 30 = (158441, 15765763, 6781374, 1823397339) := by decide +kernel
private def ivs_Hi_6_3_33 : List AQInterval := [⟨1,193,2,4315437,4770000,5618699595,5497951648,0⟩]
private def mask_Hi_6_3_33 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_6_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (158441, 15765763, 6781374, 1823397339)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_33 : checkProfileFor 0 true 33 6 3 ivs_Hi_6_3_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_33) (mask := mask_Hi_6_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Hi_6_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_6_3_33_1.symm)
    (by decide +kernel)

private theorem hst_Hi_6_3_34_1 : statsWU 166 67 30 = (157263, 15569037, 6729201, 1790544097) := by decide +kernel
private def ivs_Hi_6_3_34 : List AQInterval := [⟨1,195,2,4446508,4770000,7096194272,6972942049,0⟩]
private def mask_Hi_6_3_34 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_6_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (157263, 15569037, 6729201, 1790544097)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_6_3_34 : checkProfileFor 0 true 34 6 3 ivs_Hi_6_3_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_6_3) (ySt := yStLit) (pSt := pSt_Hi_6_3_34) (mask := mask_Hi_6_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_6_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Hi_6_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_6_3_34_1.symm)
    (by decide +kernel)

theorem groupHi_6_3_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 6 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_Hi_6_3_3, hpr_Hi_6_3_3⟩
  | 4 => exact ⟨ivs_Hi_6_3_4, hpr_Hi_6_3_4⟩
  | 5 => exact ⟨ivs_Hi_6_3_5, hpr_Hi_6_3_5⟩
  | 6 => exact ⟨ivs_Hi_6_3_6, hpr_Hi_6_3_6⟩
  | 7 => exact ⟨ivs_Hi_6_3_7, hpr_Hi_6_3_7⟩
  | 8 => exact ⟨ivs_Hi_6_3_8, hpr_Hi_6_3_8⟩
  | 9 => exact ⟨ivs_Hi_6_3_9, hpr_Hi_6_3_9⟩
  | 10 => exact ⟨ivs_Hi_6_3_10, hpr_Hi_6_3_10⟩
  | 11 => exact ⟨ivs_Hi_6_3_11, hpr_Hi_6_3_11⟩
  | 12 => exact ⟨ivs_Hi_6_3_12, hpr_Hi_6_3_12⟩
  | 13 => exact ⟨ivs_Hi_6_3_13, hpr_Hi_6_3_13⟩
  | 14 => exact ⟨ivs_Hi_6_3_14, hpr_Hi_6_3_14⟩
  | 15 => exact ⟨ivs_Hi_6_3_15, hpr_Hi_6_3_15⟩
  | 16 => exact ⟨ivs_Hi_6_3_16, hpr_Hi_6_3_16⟩
  | 17 => exact ⟨ivs_Hi_6_3_17, hpr_Hi_6_3_17⟩
  | 18 => exact ⟨ivs_Hi_6_3_18, hpr_Hi_6_3_18⟩
  | 19 => exact ⟨ivs_Hi_6_3_19, hpr_Hi_6_3_19⟩
  | 20 => exact ⟨ivs_Hi_6_3_20, hpr_Hi_6_3_20⟩
  | 21 => exact ⟨ivs_Hi_6_3_21, hpr_Hi_6_3_21⟩
  | 22 => exact ⟨ivs_Hi_6_3_22, hpr_Hi_6_3_22⟩
  | 23 => exact ⟨ivs_Hi_6_3_23, hpr_Hi_6_3_23⟩
  | 24 => exact ⟨ivs_Hi_6_3_24, hpr_Hi_6_3_24⟩
  | 25 => exact ⟨ivs_Hi_6_3_25, hpr_Hi_6_3_25⟩
  | 26 => exact ⟨ivs_Hi_6_3_26, hpr_Hi_6_3_26⟩
  | 27 => exact ⟨ivs_Hi_6_3_27, hpr_Hi_6_3_27⟩
  | 28 => exact ⟨ivs_Hi_6_3_28, hpr_Hi_6_3_28⟩
  | 29 => exact ⟨ivs_Hi_6_3_29, hpr_Hi_6_3_29⟩
  | 30 => exact ⟨ivs_Hi_6_3_30, hpr_Hi_6_3_30⟩
  | 31 => exact ⟨ivs_Hi_6_3_31, hpr_Hi_6_3_31⟩
  | 32 => exact ⟨ivs_Hi_6_3_32, hpr_Hi_6_3_32⟩
  | 33 => exact ⟨ivs_Hi_6_3_33, hpr_Hi_6_3_33⟩
  | 34 => exact ⟨ivs_Hi_6_3_34, hpr_Hi_6_3_34⟩
  | _ + 35 => omega

private def pTbl_Up_9_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB181, yT181)
  | 3 => (yB219, yT219)
  | 4 => (yB252, yT252)
  | 8 => (yB278, yT278)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_9_4_5_0 : statsWU 225 66 29 = (220020, 28271335, 9360925, 4337063975) := by decide +kernel
private theorem hst_Up_9_4_5_3 : statsWU 211 60 29 = (174720, 20976880, 6803190, 3014713040) := by decide +kernel
private theorem hst_Up_9_4_5_4 : statsWU 205 54 25 = (139620, 16144765, 4889105, 2248800905) := by decide +kernel
private def ivs_Up_9_4_5 : List AQInterval := [⟨4,169,3,633746,1076700,0,0,0⟩,⟨3,177,3,1076701,1371191,1133534197,948310274,0⟩,⟨0,191,3,1371192,1594715,14625923801,14393301651,0⟩,⟨0,195,3,1594716,1835173,8226919535,7994297385,0⟩,⟨0,199,3,1835174,2064146,0,0,0⟩,⟨0,203,3,2064147,2217356,0,0,0⟩,⟨4,178,2,2217357,2659729,15907243845,15801340125,0⟩,⟨0,169,0,2659730,4770000,0,0,0⟩]
private def mask_Up_9_4_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_4_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220020, 28271335, 9360925, 4337063975)
  | 3 => (174720, 20976880, 6803190, 3014713040)
  | 4 => (139620, 16144765, 4889105, 2248800905)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_5 : checkProfileFor 3301 true 5 9 4 ivs_Up_9_4_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_5) (mask := mask_Up_9_4_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => subst hi; exact hyWU_252.symm)
    (by intro i hi; unfold mask_Up_9_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_5_3.symm | inr hi => subst hi; exact hst_Up_9_4_5_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_6_0 : statsWU 224 66 29 = (218880, 28014835, 9311270, 4279351475) := by decide +kernel
private theorem hst_Up_9_4_6_3 : statsWU 210 60 29 = (173760, 20774320, 6764965, 2971972880) := by decide +kernel
private theorem hst_Up_9_4_6_4 : statsWU 204 54 25 = (138840, 15984865, 4861220, 2216021405) := by decide +kernel
private theorem hst_Up_9_4_6_8 : statsWU 189 49 21 = (105589, 11236456, 3332175, 1442558194) := by decide +kernel
private def ivs_Up_9_4_6 : List AQInterval := [⟨4,171,3,764817,1124473,0,0,0⟩,⟨3,177,3,1124474,1363541,1129034197,943811465,0⟩,⟨3,181,3,1363542,1544012,0,0,0⟩,⟨0,194,3,1544013,1780280,7785923801,7555111971,0⟩,⟨0,198,3,1780281,2006484,1386919535,1156107705,0⟩,⟨0,202,3,2006485,2173548,0,0,0⟩,⟨8,167,2,2173549,2579352,1931799361,1851634342,0⟩,⟨0,197,2,2579353,3230018,46666117291,46501830751,0⟩,⟨0,171,0,3230019,4770000,0,0,0⟩]
private def mask_Up_9_4_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218880, 28014835, 9311270, 4279351475)
  | 3 => (173760, 20774320, 6764965, 2971972880)
  | 4 => (138840, 15984865, 4861220, 2216021405)
  | 8 => (105589, 11236456, 3332175, 1442558194)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_6 : checkProfileFor 3301 true 6 9 4 ivs_Up_9_4_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_6) (mask := mask_Up_9_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Up_9_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_6_4.symm | inr hi => subst hi; exact hst_Up_9_4_6_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_7_0 : statsWU 223 66 29 = (217740, 27759475, 9261615, 4222150835) := by decide +kernel
private theorem hst_Up_9_4_7_3 : statsWU 209 60 29 = (172800, 20572720, 6726740, 2929636880) := by decide +kernel
private theorem hst_Up_9_4_7_4 : statsWU 203 54 25 = (138060, 15825745, 4833335, 2183560925) := by decide +kernel
private theorem hst_Up_9_4_7_8 : statsWU 188 49 21 = (104951, 11115874, 3311616, 1419768196) := by decide +kernel
private def ivs_Up_9_4_7 : List AQInterval := [⟨3,178,3,895888,1274507,13975008633,13776237085,0⟩,⟨3,180,3,1274508,1495700,0,0,0⟩,⟨0,194,3,1495701,1771454,7769423801,7538616338,0⟩,⟨0,198,3,1771455,1998138,1370419535,1139612072,0⟩,⟨0,202,3,1998139,2164476,0,0,0⟩,⟨8,167,2,2164477,2570129,1931799361,1851634342,0⟩,⟨4,182,2,2570130,3004644,8887243845,8783198085,0⟩,⟨0,169,0,3004645,4770000,0,0,0⟩]
private def mask_Up_9_4_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217740, 27759475, 9261615, 4222150835)
  | 3 => (172800, 20572720, 6726740, 2929636880)
  | 4 => (138060, 15825745, 4833335, 2183560925)
  | 8 => (104951, 11115874, 3311616, 1419768196)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_7 : checkProfileFor 3301 true 7 9 4 ivs_Up_9_4_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_7) (mask := mask_Up_9_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Up_9_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_7_4.symm | inr hi => subst hi; exact hst_Up_9_4_7_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_8_0 : statsWU 222 66 29 = (216600, 27505255, 9211960, 4165459775) := by decide +kernel
private theorem hst_Up_9_4_8_3 : statsWU 208 60 29 = (171840, 20372080, 6688515, 2887703120) := by decide +kernel
private theorem hst_Up_9_4_8_4 : statsWU 202 54 25 = (137280, 15667405, 4805450, 2151417905) := by decide +kernel
private theorem hst_Up_9_4_8_8 : statsWU 187 49 21 = (104313, 10995930, 3291057, 1397218724) := by decide +kernel
private def ivs_Up_9_4_8 : List AQInterval := [⟨3,180,3,1026959,1411918,8003512236,7807751536,0⟩,⟨0,192,3,1411919,1616356,14939419535,14705020810,0⟩,⟨0,196,3,1616357,1899065,527428082,300236892,0⟩,⟨0,200,3,1899066,2079842,0,0,0⟩,⟨8,166,2,2079843,2445863,5045797609,4964112874,0⟩,⟨4,181,2,2445864,2864443,12788741766,12682838046,0⟩,⟨0,200,2,2864444,3397351,42392614442,42228327902,0⟩,⟨0,170,0,3397352,4770000,0,0,0⟩]
private def mask_Up_9_4_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216600, 27505255, 9211960, 4165459775)
  | 3 => (171840, 20372080, 6688515, 2887703120)
  | 4 => (137280, 15667405, 4805450, 2151417905)
  | 8 => (104313, 10995930, 3291057, 1397218724)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_8 : checkProfileFor 3301 true 8 9 4 ivs_Up_9_4_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_8) (mask := mask_Up_9_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Up_9_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_8_4.symm | inr hi => subst hi; exact hst_Up_9_4_8_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_9_0 : statsWU 221 66 29 = (215460, 27252175, 9162305, 4109276015) := by decide +kernel
private theorem hst_Up_9_4_9_3 : statsWU 207 60 29 = (170880, 20172400, 6650290, 2846169680) := by decide +kernel
private theorem hst_Up_9_4_9_4 : statsWU 201 54 25 = (136500, 15509845, 4777565, 2119590785) := by decide +kernel
private theorem hst_Up_9_4_9_8 : statsWU 186 49 21 = (103675, 10876624, 3270498, 1374908502) := by decide +kernel
private def ivs_Up_9_4_9 : List AQInterval := [⟨3,182,3,1158030,1539746,2036515857,1843771960,0⟩,⟨0,194,3,1539747,1752850,7707923801,7477132615,0⟩,⟨0,198,3,1752851,1981145,1308919535,1078128349,0⟩,⟨0,202,3,1981146,2144708,0,0,0⟩,⟨8,167,2,2144709,2493077,5296295862,5213851269,0⟩,⟨4,181,2,2493078,2854659,12788741766,12682838046,0⟩,⟨4,185,2,2854660,3227829,5768741766,5664696006,0⟩,⟨0,168,0,3227830,4770000,0,0,0⟩]
private def mask_Up_9_4_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215460, 27252175, 9162305, 4109276015)
  | 3 => (170880, 20172400, 6650290, 2846169680)
  | 4 => (136500, 15509845, 4777565, 2119590785)
  | 8 => (103675, 10876624, 3270498, 1374908502)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_9 : checkProfileFor 3301 true 9 9 4 ivs_Up_9_4_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_9) (mask := mask_Up_9_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Up_9_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_9_4.symm | inr hi => subst hi; exact hst_Up_9_4_9_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_10_0 : statsWU 220 66 29 = (214320, 27000235, 9112650, 4053597275) := by decide +kernel
private theorem hst_Up_9_4_10_3 : statsWU 206 60 29 = (169920, 19973680, 6612065, 2805034640) := by decide +kernel
private theorem hst_Up_9_4_10_4 : statsWU 200 54 25 = (135720, 15353065, 4749680, 2088078005) := by decide +kernel
private theorem hst_Up_9_4_10_8 : statsWU 185 49 21 = (103037, 10757956, 3249939, 1352836254) := by decide +kernel
private def ivs_Up_9_4_10 : List AQInterval := [⟨3,185,3,1289101,1627575,0,0,0⟩,⟨0,196,3,1627576,1880452,485428082,258248008,0⟩,⟨0,200,3,1880453,2061000,0,0,0⟩,⟨8,166,2,2061001,2428547,5045797609,4964112874,0⟩,⟨4,180,2,2428548,2778036,12397243845,12292269105,0⟩,⟨4,184,2,2778037,3159399,5377243845,5274127065,0⟩,⟨0,203,2,3159400,3677647,31276117291,31115903971,0⟩,⟨0,169,0,3677648,4770000,0,0,0⟩]
private def mask_Up_9_4_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214320, 27000235, 9112650, 4053597275)
  | 3 => (169920, 19973680, 6612065, 2805034640)
  | 4 => (135720, 15353065, 4749680, 2088078005)
  | 8 => (103037, 10757956, 3249939, 1352836254)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_10 : checkProfileFor 3301 true 10 9 4 ivs_Up_9_4_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_10) (mask := mask_Up_9_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Up_9_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_10_4.symm | inr hi => subst hi; exact hst_Up_9_4_10_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_11_0 : statsWU 219 66 29 = (213180, 26749435, 9062995, 3998421275) := by decide +kernel
private theorem hst_Up_9_4_11_3 : statsWU 205 60 29 = (168960, 19775920, 6573840, 2764296080) := by decide +kernel
private theorem hst_Up_9_4_11_4 : statsWU 199 54 25 = (134940, 15197065, 4721795, 2056878005) := by decide +kernel
private theorem hst_Up_9_4_11_8 : statsWU 184 49 21 = (102399, 10639926, 3229380, 1331000704) := by decide +kernel
private def ivs_Up_9_4_11 : List AQInterval := [⟨0,197,3,1420172,1775638,16431898465,16188739935,0⟩,⟨0,198,3,1775639,1963098,1194919535,964158521,0⟩,⟨0,202,3,1963099,2124020,0,0,0⟩,⟨8,166,2,2124021,2419489,5045797609,4964112874,0⟩,⟨4,180,2,2419490,2767107,12397243845,12292269105,0⟩,⟨4,184,2,2767108,3149489,5377243845,5274127065,0⟩,⟨3,193,2,3149490,3605057,11864688230,11737775270,0⟩,⟨0,168,0,3605058,4770000,0,0,0⟩]
private def mask_Up_9_4_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213180, 26749435, 9062995, 3998421275)
  | 3 => (168960, 19775920, 6573840, 2764296080)
  | 4 => (134940, 15197065, 4721795, 2056878005)
  | 8 => (102399, 10639926, 3229380, 1331000704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_11 : checkProfileFor 3301 true 11 9 4 ivs_Up_9_4_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_11) (mask := mask_Up_9_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Up_9_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_11_4.symm | inr hi => subst hi; exact hst_Up_9_4_11_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_12_0 : statsWU 218 66 29 = (212040, 26499775, 9013340, 3943745735) := by decide +kernel
private theorem hst_Up_9_4_12_3 : statsWU 204 60 29 = (168000, 19579120, 6535615, 2723952080) := by decide +kernel
private theorem hst_Up_9_4_12_4 : statsWU 198 54 25 = (134160, 15041845, 4693910, 2025989225) := by decide +kernel
private theorem hst_Up_9_4_12_8 : statsWU 183 49 21 = (101761, 10522534, 3208821, 1309400576) := by decide +kernel
private def ivs_Up_9_4_12 : List AQInterval := [⟨0,199,3,1551243,1920963,9240902641,9001305201,0⟩,⟨0,201,3,1920964,2078922,0,0,0⟩,⟨8,166,2,2078923,2410095,5045797609,4964112874,0⟩,⟨4,180,2,2410096,2756345,12397243845,12292269105,0⟩,⟨4,184,2,2756346,3139723,5377243845,5274127065,0⟩,⟨3,193,2,3139724,3594596,11864688230,11737775270,0⟩,⟨0,208,2,3594597,4179386,15044620150,14889837790,0⟩,⟨0,170,0,4179387,4770000,0,0,0⟩]
private def mask_Up_9_4_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212040, 26499775, 9013340, 3943745735)
  | 3 => (168000, 19579120, 6535615, 2723952080)
  | 4 => (134160, 15041845, 4693910, 2025989225)
  | 8 => (101761, 10522534, 3208821, 1309400576)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_12 : checkProfileFor 3301 true 12 9 4 ivs_Up_9_4_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_12) (mask := mask_Up_9_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Up_9_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_12_4.symm | inr hi => subst hi; exact hst_Up_9_4_12_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_13_0 : statsWU 217 66 29 = (210900, 26251255, 8963685, 3889568375) := by decide +kernel
private theorem hst_Up_9_4_13_3 : statsWU 203 60 29 = (167040, 19383280, 6497390, 2684000720) := by decide +kernel
private theorem hst_Up_9_4_13_4 : statsWU 197 54 25 = (133380, 14887405, 4666025, 1995410105) := by decide +kernel
private theorem hst_Up_9_4_13_8 : statsWU 182 49 21 = (101123, 10405780, 3188262, 1288034594) := by decide +kernel
private def ivs_Up_9_4_13 : List AQInterval := [⟨0,201,3,1682314,2053997,2051406837,1815378030,0⟩,⟨8,166,2,2053998,2400870,5045797609,4964112874,0⟩,⟨8,170,2,2400871,2725242,0,0,0⟩,⟨4,184,2,2725243,3130101,5377243845,5274127065,0⟩,⟨3,193,2,3130102,3584270,11864688230,11737775270,0⟩,⟨0,208,2,3584271,4077083,21872614442,21713758862,0⟩,⟨0,168,0,4077084,4770000,0,0,0⟩]
private def mask_Up_9_4_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210900, 26251255, 8963685, 3889568375)
  | 3 => (167040, 19383280, 6497390, 2684000720)
  | 4 => (133380, 14887405, 4666025, 1995410105)
  | 8 => (101123, 10405780, 3188262, 1288034594)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_13 : checkProfileFor 3301 true 13 9 4 ivs_Up_9_4_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_13) (mask := mask_Up_9_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Up_9_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_13_4.symm | inr hi => subst hi; exact hst_Up_9_4_13_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_14_0 : statsWU 216 66 29 = (209760, 26003875, 8914030, 3835886915) := by decide +kernel
private theorem hst_Up_9_4_14_3 : statsWU 202 60 29 = (166080, 19188400, 6459165, 2644440080) := by decide +kernel
private theorem hst_Up_9_4_14_4 : statsWU 196 54 25 = (132600, 14733745, 4638140, 1965139085) := by decide +kernel
private theorem hst_Up_9_4_14_8 : statsWU 181 49 21 = (100485, 10289664, 3167703, 1266901482) := by decide +kernel
private def ivs_Up_9_4_14 : List AQInterval := [⟨0,204,3,1813385,2130871,0,0,0⟩,⟨8,166,2,2130872,2391813,5045797609,4964112874,0⟩,⟨8,169,2,2391814,2657733,0,0,0⟩,⟨4,183,2,2657734,2995544,9278741766,9173767026,0⟩,⟨4,187,2,2995545,3355729,2258741766,2155624986,0⟩,⟨3,195,2,3355730,3766405,7544688230,7418918630,0⟩,⟨0,210,2,3766406,4340128,9914620150,9761195530,0⟩,⟨0,169,0,4340129,4770000,0,0,0⟩]
private def mask_Up_9_4_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209760, 26003875, 8914030, 3835886915)
  | 3 => (166080, 19188400, 6459165, 2644440080)
  | 4 => (132600, 14733745, 4638140, 1965139085)
  | 8 => (100485, 10289664, 3167703, 1266901482)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_14 : checkProfileFor 3301 true 14 9 4 ivs_Up_9_4_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_14) (mask := mask_Up_9_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Up_9_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_14_4.symm | inr hi => subst hi; exact hst_Up_9_4_14_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_15_0 : statsWU 215 66 29 = (208620, 25757635, 8864375, 3782699075) := by decide +kernel
private theorem hst_Up_9_4_15_3 : statsWU 201 60 29 = (165120, 18994480, 6420940, 2605268240) := by decide +kernel
private theorem hst_Up_9_4_15_4 : statsWU 195 54 25 = (131820, 14580865, 4610255, 1935174605) := by decide +kernel
private theorem hst_Up_9_4_15_8 : statsWU 180 49 21 = (99847, 10174186, 3147144, 1245999964) := by decide +kernel
private def ivs_Up_9_4_15 : List AQInterval := [⟨0,206,3,1944456,2122241,0,0,0⟩,⟨8,166,2,2122242,2382944,5044297609,4962613271,0⟩,⟨8,169,2,2382945,2648875,0,0,0⟩,⟨4,183,2,2648876,2985287,9278741766,9173767026,0⟩,⟨4,187,2,2985288,3346388,2258741766,2155624986,0⟩,⟨3,195,2,3346389,3756231,7544688230,7418918630,0⟩,⟨0,209,2,3756232,4196092,15886117291,15729977191,0⟩,⟨0,215,2,4196093,4765792,496117291,344050411,0⟩,⟨0,170,0,4765793,4770000,0,0,0⟩]
private def mask_Up_9_4_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208620, 25757635, 8864375, 3782699075)
  | 3 => (165120, 18994480, 6420940, 2605268240)
  | 4 => (131820, 14580865, 4610255, 1935174605)
  | 8 => (99847, 10174186, 3147144, 1245999964)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_15 : checkProfileFor 3301 true 15 9 4 ivs_Up_9_4_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_15) (mask := mask_Up_9_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Up_9_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_15_4.symm | inr hi => subst hi; exact hst_Up_9_4_15_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_16_0 : statsWU 214 66 29 = (207480, 25512535, 8814720, 3730002575) := by decide +kernel
private theorem hst_Up_9_4_16_3 : statsWU 200 60 29 = (164160, 18801520, 6382715, 2566483280) := by decide +kernel
private theorem hst_Up_9_4_16_4 : statsWU 194 54 25 = (131040, 14428765, 4582370, 1905515105) := by decide +kernel
private theorem hst_Up_9_4_16_8 : statsWU 179 49 21 = (99209, 10059346, 3126585, 1225328764) := by decide +kernel
private def ivs_Up_9_4_16 : List AQInterval := [⟨8,168,2,2075527,2478389,5525794121,5442597610,0⟩,⟨4,181,2,2478390,2779186,12787241766,12681338443,0⟩,⟨4,184,2,2779187,3100484,5377243845,5274127065,0⟩,⟨3,192,2,3100485,3485651,11246690698,11120921098,0⟩,⟨3,196,2,3485652,3872023,2606690698,2483207818,0⟩,⟨0,211,2,3872024,4381945,10756117291,10601334931,0⟩,⟨0,217,2,4381946,4770000,0,0,0⟩]
private def mask_Up_9_4_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207480, 25512535, 8814720, 3730002575)
  | 3 => (164160, 18801520, 6382715, 2566483280)
  | 4 => (131040, 14428765, 4582370, 1905515105)
  | 8 => (99209, 10059346, 3126585, 1225328764)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_16 : checkProfileFor 3301 true 16 9 4 ivs_Up_9_4_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_16) (mask := mask_Up_9_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Up_9_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_16_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_16_4.symm | inr hi => subst hi; exact hst_Up_9_4_16_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_17_0 : statsWU 213 66 29 = (206340, 25268575, 8765065, 3677795135) := by decide +kernel
private theorem hst_Up_9_4_17_3 : statsWU 199 60 29 = (163200, 18609520, 6344490, 2528083280) := by decide +kernel
private theorem hst_Up_9_4_17_4 : statsWU 193 54 25 = (130260, 14277445, 4554485, 1876159025) := by decide +kernel
private theorem hst_Up_9_4_17_8 : statsWU 178 49 21 = (98571, 9945144, 3106026, 1204886606) := by decide +kernel
private def ivs_Up_9_4_17 : List AQInterval := [⟨8,169,2,2206598,2592466,2410295862,2328615097,0⟩,⟨4,182,2,2592467,2902244,8887243845,8783198085,0⟩,⟨4,186,2,2902245,3269897,1867243845,1765056045,0⟩,⟨3,194,2,3269898,3673052,6926690698,6802064458,0⟩,⟨0,209,2,3673053,4174573,15884617291,15728477588,0⟩,⟨0,214,2,4174574,4683289,0,0,0⟩,⟨0,168,0,4683290,4770000,0,0,0⟩]
private def mask_Up_9_4_17 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (206340, 25268575, 8765065, 3677795135)
  | 3 => (163200, 18609520, 6344490, 2528083280)
  | 4 => (130260, 14277445, 4554485, 1876159025)
  | 8 => (98571, 9945144, 3106026, 1204886606)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_17 : checkProfileFor 3301 true 17 9 4 ivs_Up_9_4_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_17) (mask := mask_Up_9_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Up_9_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_17_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_17_4.symm | inr hi => subst hi; exact hst_Up_9_4_17_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_18_0 : statsWU 212 66 29 = (205200, 25025755, 8715410, 3626074475) := by decide +kernel
private theorem hst_Up_9_4_18_3 : statsWU 198 60 29 = (162240, 18418480, 6306265, 2490066320) := by decide +kernel
private theorem hst_Up_9_4_18_4 : statsWU 192 54 25 = (129480, 14126905, 4526600, 1847104805) := by decide +kernel
private theorem hst_Up_9_4_18_8 : statsWU 177 49 21 = (97933, 9831580, 3085467, 1184672214) := by decide +kernel
private def ivs_Up_9_4_18 : List AQInterval := [⟨8,171,2,2337669,2731093,0,0,0⟩,⟨4,184,2,2731094,3080165,5377243845,5274127065,0⟩,⟨4,188,2,3080166,3404466,0,0,0⟩,⟨3,196,2,3404467,3782605,8159685770,8032776780,0⟩,⟨0,210,2,3782606,4299663,9914620150,9761195530,0⟩,⟨0,216,2,4299664,4770000,1352614442,1199189822,0⟩]
private def mask_Up_9_4_18 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205200, 25025755, 8715410, 3626074475)
  | 3 => (162240, 18418480, 6306265, 2490066320)
  | 4 => (129480, 14126905, 4526600, 1847104805)
  | 8 => (97933, 9831580, 3085467, 1184672214)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_18 : checkProfileFor 3301 true 18 9 4 ivs_Up_9_4_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_18) (mask := mask_Up_9_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Up_9_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_18_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_18_4.symm | inr hi => subst hi; exact hst_Up_9_4_18_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_19_0 : statsWU 211 66 29 = (204060, 24784075, 8665755, 3574838315) := by decide +kernel
private theorem hst_Up_9_4_19_3 : statsWU 197 60 29 = (161280, 18228400, 6268040, 2452430480) := by decide +kernel
private theorem hst_Up_9_4_19_4 : statsWU 191 54 25 = (128700, 13977145, 4498715, 1818350885) := by decide +kernel
private theorem hst_Up_9_4_19_8 : statsWU 176 49 21 = (97295, 9718654, 3064908, 1164684312) := by decide +kernel
private def ivs_Up_9_4_19 : List AQInterval := [⟨8,173,2,2468740,2804522,0,0,0⟩,⟨4,185,2,2804523,3130542,5762741766,5658697594,0⟩,⟨3,193,2,3130543,3517931,11834688230,11707783210,0⟩,⟨3,197,2,3517932,3902722,3218688230,3094063578,0⟩,⟨0,211,2,3902723,4352466,10750117291,10595336519,0⟩,⟨0,216,2,4352467,4770000,0,0,0⟩]
private def mask_Up_9_4_19 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_9_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204060, 24784075, 8665755, 3574838315)
  | 3 => (161280, 18228400, 6268040, 2452430480)
  | 4 => (128700, 13977145, 4498715, 1818350885)
  | 8 => (97295, 9718654, 3064908, 1164684312)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_19 : checkProfileFor 3301 true 19 9 4 ivs_Up_9_4_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_19) (mask := mask_Up_9_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_252.symm | inr hi => subst hi; exact hyWU_278.symm)
    (by intro i hi; unfold mask_Up_9_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_19_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_19_4.symm | inr hi => subst hi; exact hst_Up_9_4_19_8.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_20_0 : statsWU 210 66 29 = (202920, 24543535, 8616100, 3524084375) := by decide +kernel
private theorem hst_Up_9_4_20_3 : statsWU 196 60 29 = (160320, 18039280, 6229815, 2415173840) := by decide +kernel
private theorem hst_Up_9_4_20_4 : statsWU 190 54 25 = (127920, 13828165, 4470830, 1789895705) := by decide +kernel
private def ivs_Up_9_4_20 : List AQInterval := [⟨4,184,2,2599811,2989772,9626739693,9520849868,0⟩,⟨4,187,2,2989773,3297337,2252741766,2149626574,0⟩,⟨3,194,2,3297338,3640039,6911690698,6787068428,0⟩,⟨0,208,2,3640040,4076488,15029620150,14874841760,0⟩,⟨0,213,2,4076489,4533807,5620117291,5466694259,0⟩,⟨0,219,2,4533808,4770000,0,0,0⟩]
private def mask_Up_9_4_20 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202920, 24543535, 8616100, 3524084375)
  | 3 => (160320, 18039280, 6229815, 2415173840)
  | 4 => (127920, 13828165, 4470830, 1789895705)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_20 : checkProfileFor 3301 true 20 9 4 ivs_Up_9_4_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_20) (mask := mask_Up_9_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => subst hi; exact hyWU_252.symm)
    (by intro i hi; unfold mask_Up_9_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_20_3.symm | inr hi => subst hi; exact hst_Up_9_4_20_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_21_0 : statsWU 209 66 29 = (201780, 24304135, 8566445, 3473810375) := by decide +kernel
private theorem hst_Up_9_4_21_3 : statsWU 195 60 29 = (159360, 17851120, 6191590, 2378294480) := by decide +kernel
private theorem hst_Up_9_4_21_4 : statsWU 189 54 25 = (127140, 13679965, 4442945, 1761737705) := by decide +kernel
private def ivs_Up_9_4_21 : List AQInterval := [⟨4,185,2,2730882,3109937,5738741766,5634703946,0⟩,⟨4,188,2,3109938,3373923,0,0,0⟩,⟨3,195,2,3373924,3693612,7492188230,7366432525,0⟩,⟨0,209,2,3693613,4131745,15833617291,15677491086,0⟩,⟨0,214,2,4131746,4645059,0,0,0⟩,⟨0,220,2,4645060,4770000,0,0,0⟩]
private def mask_Up_9_4_21 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201780, 24304135, 8566445, 3473810375)
  | 3 => (159360, 17851120, 6191590, 2378294480)
  | 4 => (127140, 13679965, 4442945, 1761737705)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_21 : checkProfileFor 3301 true 21 9 4 ivs_Up_9_4_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_21) (mask := mask_Up_9_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => subst hi; exact hyWU_252.symm)
    (by intro i hi; unfold mask_Up_9_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_21_3.symm | inr hi => subst hi; exact hst_Up_9_4_21_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_22_0 : statsWU 208 66 29 = (200640, 24065875, 8516790, 3424014035) := by decide +kernel
private theorem hst_Up_9_4_22_3 : statsWU 194 60 29 = (158400, 17663920, 6153365, 2341790480) := by decide +kernel
private theorem hst_Up_9_4_22_4 : statsWU 188 54 25 = (126360, 13532545, 4415060, 1733875325) := by decide +kernel
private def ivs_Up_9_4_22 : List AQInterval := [⟨4,187,2,2861953,3200523,6452737626,6346867254,0⟩,⟨3,193,2,3200524,3482955,11738688230,11611808618,0⟩,⟨3,197,2,3482956,3871554,3172188230,3047575885,0⟩,⟨0,211,2,3871555,4321647,10703617291,10548848826,0⟩,⟨0,216,2,4321648,4765354,0,0,0⟩,⟨0,222,2,4765355,4770000,0,0,0⟩]
private def mask_Up_9_4_22 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200640, 24065875, 8516790, 3424014035)
  | 3 => (158400, 17663920, 6153365, 2341790480)
  | 4 => (126360, 13532545, 4415060, 1733875325)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_22 : checkProfileFor 3301 true 22 9 4 ivs_Up_9_4_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_22) (mask := mask_Up_9_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => subst hi; exact hyWU_252.symm)
    (by intro i hi; unfold mask_Up_9_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_22_3.symm | inr hi => subst hi; exact hst_Up_9_4_22_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_23_0 : statsWU 207 66 29 = (199500, 23828755, 8467135, 3374693075) := by decide +kernel
private theorem hst_Up_9_4_23_3 : statsWU 193 60 29 = (157440, 17477680, 6115140, 2305659920) := by decide +kernel
private theorem hst_Up_9_4_23_4 : statsWU 187 54 25 = (125580, 13385905, 4387175, 1706307005) := by decide +kernel
private def ivs_Up_9_4_23 : List AQInterval := [⟨4,188,2,2993024,3317785,2575239693,2471216165,0⟩,⟨3,195,2,3317786,3671476,7418688230,7292951978,0⟩,⟨0,209,2,3671477,4109683,15760117291,15604010539,0⟩,⟨0,214,2,4109684,4562097,6398614442,6243854314,0⟩,⟨0,219,2,4562098,4770000,0,0,0⟩]
private def mask_Up_9_4_23 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199500, 23828755, 8467135, 3374693075)
  | 3 => (157440, 17477680, 6115140, 2305659920)
  | 4 => (125580, 13385905, 4387175, 1706307005)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_23 : checkProfileFor 3301 true 23 9 4 ivs_Up_9_4_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_23) (mask := mask_Up_9_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => subst hi; exact hyWU_252.symm)
    (by intro i hi; unfold mask_Up_9_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_23_3.symm | inr hi => subst hi; exact hst_Up_9_4_23_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_24_0 : statsWU 206 66 29 = (198360, 23592775, 8417480, 3325845215) := by decide +kernel
private theorem hst_Up_9_4_24_3 : statsWU 192 60 29 = (156480, 17292400, 6076915, 2269900880) := by decide +kernel
private theorem hst_Up_9_4_24_4 : statsWU 186 54 25 = (124800, 13240045, 4359290, 1679031185) := by decide +kernel
private def ivs_Up_9_4_24 : List AQInterval := [⟨4,190,2,3124095,3450314,0,0,0⟩,⟨3,196,2,3450315,3788798,2522690698,2399230050,0⟩,⟨0,210,2,3788799,4236446,9830620150,9677217762,0⟩,⟨0,215,2,4236447,4681751,443617291,291564306,0⟩,⟨0,221,2,4681752,4770000,0,0,0⟩]
private def mask_Up_9_4_24 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_9_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198360, 23592775, 8417480, 3325845215)
  | 3 => (156480, 17292400, 6076915, 2269900880)
  | 4 => (124800, 13240045, 4359290, 1679031185)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_24 : checkProfileFor 3301 true 24 9 4 ivs_Up_9_4_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_24) (mask := mask_Up_9_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_219.symm | inr hi => subst hi; exact hyWU_252.symm)
    (by intro i hi; unfold mask_Up_9_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_9_4_24_3.symm | inr hi => subst hi; exact hst_Up_9_4_24_4.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_25_0 : statsWU 205 66 29 = (197220, 23357935, 8367825, 3277468175) := by decide +kernel
private theorem hst_Up_9_4_25_3 : statsWU 191 60 29 = (155520, 17108080, 6038690, 2234511440) := by decide +kernel
private def ivs_Up_9_4_25 : List AQInterval := [⟨3,196,2,3255166,3708784,7844685770,7717860150,0⟩,⟨0,209,2,3708785,4087443,15638617291,15482542696,0⟩,⟨0,213,2,4087444,4485143,5500117291,5346726019,0⟩,⟨0,218,2,4485144,4770000,0,0,0⟩]
private def mask_Up_9_4_25 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_9_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (197220, 23357935, 8367825, 3277468175)
  | 3 => (155520, 17108080, 6038690, 2234511440)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_25 : checkProfileFor 3301 true 25 9 4 ivs_Up_9_4_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_25) (mask := mask_Up_9_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => subst hi; exact hyWU_219.symm)
    (by intro i hi; unfold mask_Up_9_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_25_0.symm | inr hi => subst hi; exact hst_Up_9_4_25_3.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_26_0 : statsWU 204 66 29 = (196080, 23124235, 8318170, 3229559675) := by decide +kernel
private theorem hst_Up_9_4_26_3 : statsWU 190 60 29 = (154560, 16924720, 6000465, 2199489680) := by decide +kernel
private def ivs_Up_9_4_26 : List AQInterval := [⟨3,197,2,3386237,3750825,8272183319,8144271507,0⟩,⟨0,210,2,3750826,4139055,16313614442,16156230144,0⟩,⟨0,214,2,4139056,4595540,0,0,0⟩,⟨0,220,2,4595541,4770000,0,0,0⟩]
private def mask_Up_9_4_26 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_9_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (196080, 23124235, 8318170, 3229559675)
  | 3 => (154560, 16924720, 6000465, 2199489680)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_26 : checkProfileFor 3301 true 26 9 4 ivs_Up_9_4_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_26) (mask := mask_Up_9_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => subst hi; exact hyWU_219.symm)
    (by intro i hi; unfold mask_Up_9_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_26_0.symm | inr hi => subst hi; exact hst_Up_9_4_26_3.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_27_0 : statsWU 203 66 29 = (194940, 22891675, 8268515, 3182117435) := by decide +kernel
private theorem hst_Up_9_4_27_3 : statsWU 189 60 29 = (153600, 16742320, 5962240, 2164833680) := by decide +kernel
private def ivs_Up_9_4_27 : List AQInterval := [⟨3,199,2,3517308,3926405,3952183319,3825414867,0⟩,⟨0,212,2,3926406,4330586,11183614442,11027587884,0⟩,⟨0,216,2,4330587,4716710,0,0,0⟩,⟨0,221,2,4716711,4770000,0,0,0⟩]
private def mask_Up_9_4_27 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_9_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (194940, 22891675, 8268515, 3182117435)
  | 3 => (153600, 16742320, 5962240, 2164833680)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_27 : checkProfileFor 3301 true 27 9 4 ivs_Up_9_4_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_27) (mask := mask_Up_9_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => subst hi; exact hyWU_219.symm)
    (by intro i hi; unfold mask_Up_9_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_27_0.symm | inr hi => subst hi; exact hst_Up_9_4_27_3.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_28_0 : statsWU 202 66 29 = (193800, 22660255, 8218860, 3135139175) := by decide +kernel
private theorem hst_Up_9_4_28_3 : statsWU 188 60 29 = (152640, 16560880, 5924015, 2130541520) := by decide +kernel
private def ivs_Up_9_4_28 : List AQInterval := [⟨3,201,2,3648379,4083728,0,0,0⟩,⟨0,213,2,4083729,4455598,5296117291,5142780011,0⟩,⟨0,218,2,4455599,4770000,0,0,0⟩]
private def mask_Up_9_4_28 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_9_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (193800, 22660255, 8218860, 3135139175)
  | 3 => (152640, 16560880, 5924015, 2130541520)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_28 : checkProfileFor 3301 true 28 9 4 ivs_Up_9_4_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_28) (mask := mask_Up_9_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_181.symm | inr hi => subst hi; exact hyWU_219.symm)
    (by intro i hi; unfold mask_Up_9_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_9_4_28_0.symm | inr hi => subst hi; exact hst_Up_9_4_28_3.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_29_0 : statsWU 201 66 29 = (192660, 22429975, 8169205, 3088622615) := by decide +kernel
private def ivs_Up_9_4_29 : List AQInterval := [⟨0,211,2,3779450,4248666,10210117291,10055479439,0⟩,⟨0,215,2,4248667,4633969,166117291,14137751,0⟩,⟨0,220,2,4633970,4770000,0,0,0⟩]
private def mask_Up_9_4_29 (i : Nat) : Bool := (i == 0)
private def pSt_Up_9_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (192660, 22429975, 8169205, 3088622615)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_29 : checkProfileFor 3301 true 29 9 4 ivs_Up_9_4_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_29) (mask := mask_Up_9_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Up_9_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_9_4_29_0.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_30_0 : statsWU 200 66 29 = (191520, 22200835, 8119550, 3042565475) := by decide +kernel
private def ivs_Up_9_4_30 : List AQInterval := [⟨0,213,2,3910521,4355236,11464111603,11306883723,0⟩,⟨0,216,2,4355237,4686117,0,0,0⟩,⟨0,221,2,4686118,4770000,0,0,0⟩]
private def mask_Up_9_4_30 (i : Nat) : Bool := (i == 0)
private def pSt_Up_9_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (191520, 22200835, 8119550, 3042565475)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_30 : checkProfileFor 3301 true 30 9 4 ivs_Up_9_4_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_30) (mask := mask_Up_9_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Up_9_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_9_4_30_0.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_31_0 : statsWU 199 66 29 = (190380, 21972835, 8069895, 2996965475) := by decide +kernel
private def ivs_Up_9_4_31 : List AQInterval := [⟨0,214,2,4041592,4484024,5642614442,5488054402,0⟩,⟨0,218,2,4484025,4770000,0,0,0⟩]
private def mask_Up_9_4_31 (i : Nat) : Bool := (i == 0)
private def pSt_Up_9_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (190380, 21972835, 8069895, 2996965475)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_31 : checkProfileFor 3301 true 31 9 4 ivs_Up_9_4_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_31) (mask := mask_Up_9_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Up_9_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_9_4_31_0.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_32_0 : statsWU 198 66 29 = (189240, 21745975, 8020240, 2951820335) := by decide +kernel
private def ivs_Up_9_4_32 : List AQInterval := [⟨0,216,2,4172663,4659624,512614442,359412142,0⟩,⟨0,220,2,4659625,4770000,0,0,0⟩]
private def mask_Up_9_4_32 (i : Nat) : Bool := (i == 0)
private def pSt_Up_9_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (189240, 21745975, 8020240, 2951820335)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_32 : checkProfileFor 3301 true 32 9 4 ivs_Up_9_4_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_32) (mask := mask_Up_9_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Up_9_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_9_4_32_0.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_33_0 : statsWU 197 66 29 = (188100, 21520255, 7970585, 2907127775) := by decide +kernel
private def ivs_Up_9_4_33 : List AQInterval := [⟨0,217,2,4303734,4709495,0,0,0⟩,⟨0,221,2,4709496,4770000,0,0,0⟩]
private def mask_Up_9_4_33 (i : Nat) : Bool := (i == 0)
private def pSt_Up_9_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (188100, 21520255, 7970585, 2907127775)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_33 : checkProfileFor 3301 true 33 9 4 ivs_Up_9_4_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_33) (mask := mask_Up_9_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Up_9_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_9_4_33_0.symm)
    (by decide +kernel)

private theorem hst_Up_9_4_34_0 : statsWU 196 66 29 = (186960, 21295675, 7920930, 2862885515) := by decide +kernel
private def ivs_Up_9_4_34 : List AQInterval := [⟨0,219,2,4434805,4770000,0,0,0⟩]
private def mask_Up_9_4_34 (i : Nat) : Bool := (i == 0)
private def pSt_Up_9_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (186960, 21295675, 7920930, 2862885515)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_9_4_34 : checkProfileFor 3301 true 34 9 4 ivs_Up_9_4_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_9_4) (ySt := yStLit) (pSt := pSt_Up_9_4_34) (mask := mask_Up_9_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_9_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Up_9_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_9_4_34_0.symm)
    (by decide +kernel)

theorem groupUp_9_4_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 9 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_Up_9_4_5, hpr_Up_9_4_5⟩
  | 6 => exact ⟨ivs_Up_9_4_6, hpr_Up_9_4_6⟩
  | 7 => exact ⟨ivs_Up_9_4_7, hpr_Up_9_4_7⟩
  | 8 => exact ⟨ivs_Up_9_4_8, hpr_Up_9_4_8⟩
  | 9 => exact ⟨ivs_Up_9_4_9, hpr_Up_9_4_9⟩
  | 10 => exact ⟨ivs_Up_9_4_10, hpr_Up_9_4_10⟩
  | 11 => exact ⟨ivs_Up_9_4_11, hpr_Up_9_4_11⟩
  | 12 => exact ⟨ivs_Up_9_4_12, hpr_Up_9_4_12⟩
  | 13 => exact ⟨ivs_Up_9_4_13, hpr_Up_9_4_13⟩
  | 14 => exact ⟨ivs_Up_9_4_14, hpr_Up_9_4_14⟩
  | 15 => exact ⟨ivs_Up_9_4_15, hpr_Up_9_4_15⟩
  | 16 => exact ⟨ivs_Up_9_4_16, hpr_Up_9_4_16⟩
  | 17 => exact ⟨ivs_Up_9_4_17, hpr_Up_9_4_17⟩
  | 18 => exact ⟨ivs_Up_9_4_18, hpr_Up_9_4_18⟩
  | 19 => exact ⟨ivs_Up_9_4_19, hpr_Up_9_4_19⟩
  | 20 => exact ⟨ivs_Up_9_4_20, hpr_Up_9_4_20⟩
  | 21 => exact ⟨ivs_Up_9_4_21, hpr_Up_9_4_21⟩
  | 22 => exact ⟨ivs_Up_9_4_22, hpr_Up_9_4_22⟩
  | 23 => exact ⟨ivs_Up_9_4_23, hpr_Up_9_4_23⟩
  | 24 => exact ⟨ivs_Up_9_4_24, hpr_Up_9_4_24⟩
  | 25 => exact ⟨ivs_Up_9_4_25, hpr_Up_9_4_25⟩
  | 26 => exact ⟨ivs_Up_9_4_26, hpr_Up_9_4_26⟩
  | 27 => exact ⟨ivs_Up_9_4_27, hpr_Up_9_4_27⟩
  | 28 => exact ⟨ivs_Up_9_4_28, hpr_Up_9_4_28⟩
  | 29 => exact ⟨ivs_Up_9_4_29, hpr_Up_9_4_29⟩
  | 30 => exact ⟨ivs_Up_9_4_30, hpr_Up_9_4_30⟩
  | 31 => exact ⟨ivs_Up_9_4_31, hpr_Up_9_4_31⟩
  | 32 => exact ⟨ivs_Up_9_4_32, hpr_Up_9_4_32⟩
  | 33 => exact ⟨ivs_Up_9_4_33, hpr_Up_9_4_33⟩
  | 34 => exact ⟨ivs_Up_9_4_34, hpr_Up_9_4_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
