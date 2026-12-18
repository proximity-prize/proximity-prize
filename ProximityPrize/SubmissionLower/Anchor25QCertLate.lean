import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_3451d6 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 42 => (yB16, yT16)
  | 99 => (yB21, yT21)
  | 110 => (yB20, yT20)
  | 124 => (yB22, yT22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_3451d6_6_42 : statsWU 483 167 72 = (2806704, 790752352, 300946004, 261994613776) := by decide +kernel
private theorem hst_3451d6_6_99 : statsWU 474 164 70 = (2650785, 732965660, 278798185, 238336369170) := by decide +kernel
private theorem hst_3451d6_6_110 : statsWU 475 165 70 = (2682096, 743585840, 283581100, 242347367200) := by decide +kernel
private theorem hst_3451d6_6_124 : statsWU 471 164 69 = (2620800, 720699280, 275128910, 232940315440) := by decide +kernel
private def ivs_3451d6_6 : List AQInterval := [⟨99,469,26,789875,842188,13802666094,0,0⟩,⟨99,471,26,842189,856370,20646821367,1315926657,0⟩,⟨99,473,26,856371,868733,27435478079,7966501211,0⟩,⟨110,475,26,868734,876010,40859711355,21082791909,0⟩,⟨42,482,26,876011,882523,94419213896,73636627151,0⟩,⟨42,483,26,882524,888143,98020537080,77166801186,0⟩,⟨110,478,26,888144,891709,51033696048,31049506872,0⟩,⟨99,478,26,891710,894055,44135626608,24324195555,0⟩,⟨124,476,26,894056,894465,29787176401,10197810871,0⟩,⟨110,479,26,894466,895057,54390525108,34337584266,0⟩,⟨42,485,26,895058,896291,105172184692,84176657866,0⟩,⟨42,475,24,896292,908456,0,0,0⟩,⟨42,477,24,908457,930806,0,0,0⟩,⟨42,480,24,930807,958800,0,0,0⟩,⟨42,483,24,958801,984643,0,0,0⟩,⟨42,487,24,984644,1017556,14635385974,0,0⟩,⟨42,491,24,1017557,1046924,33401221374,14622754149,0⟩,⟨42,495,24,1046925,1074695,52143061958,33097846066,0⟩,⟨42,499,24,1074696,1101052,70829408238,51519719680,0⟩,⟨42,490,22,1101053,1141377,0,0,0⟩,⟨42,495,22,1141378,1185962,0,0,0⟩,⟨42,500,22,1185963,1228233,23043464221,5952149731,0⟩,⟨42,506,22,1228234,1273867,56621555544,39160609043,0⟩,⟨42,497,20,1273868,1333054,0,0,0⟩,⟨42,504,20,1333055,1398189,43266292326,27887884358,0⟩,⟨42,511,20,1398190,1457984,87881323744,72106580354,0⟩,⟨42,355,0,1457985,4770000,0,0,0⟩]
private def mask_3451d6_6 (i : Nat) : Bool := (i == 42) || ((i == 99) || ((i == 110) || ((i == 124))))
private def pSt_3451d6_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (2806704, 790752352, 300946004, 261994613776)
  | 99 => (2650785, 732965660, 278798185, 238336369170)
  | 110 => (2682096, 743585840, 283581100, 242347367200)
  | 124 => (2620800, 720699280, 275128910, 232940315440)
  | _ => (0, 0, 0, 0)
private theorem hpr_3451d6_6 : checkProfileFor 3451 true 6 2 1 ivs_3451d6_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_3451d6) (ySt := yStLit) (pSt := pSt_3451d6_6) (mask := mask_3451d6_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_3451d6_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_16.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_21.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_20.symm | inr hi => subst hi; exact hyWU_22.symm)
    (by intro i hi; unfold mask_3451d6_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_3451d6_6_42.symm | inr hi => cases hi with | inl h => subst h; exact hst_3451d6_6_99.symm | inr hi => cases hi with | inl h => subst h; exact hst_3451d6_6_110.symm | inr hi => subst hi; exact hst_3451d6_6_124.symm)
    (by decide +kernel)

theorem group3451d6_ok :
    ∃ ivs : List AQInterval, checkProfileFor 3451 true 6 2 1 ivs = true :=
  ⟨ivs_3451d6_6, hpr_3451d6_6⟩

private def pTbl_3511d6 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 50 => (yB9, yT9)
  | 100 => (yB13, yT13)
  | 101 => (yB10, yT10)
  | 116 => (yB13, yT13)
  | 125 => (yB14, yT14)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_3511d6_6_50 : statsWU 504 175 73 = (3182185, 936023521, 356183867, 323673447259) := by decide +kernel
private theorem hst_3511d6_6_100 : statsWU 496 171 72 = (3003950, 868736500, 328980924, 295536620050) := by decide +kernel
private theorem hst_3511d6_6_101 : statsWU 505 174 73 = (3162612, 931139521, 352302345, 322500528389) := by decide +kernel
private theorem hst_3511d6_6_116 : statsWU 497 171 72 = (3011250, 872364600, 329803050, 297339785750) := by decide +kernel
private theorem hst_3511d6_6_125 : statsWU 492 170 71 = (2937600, 842943000, 319495632, 284483472600) := by decide +kernel
private def ivs_3511d6_6 : List AQInterval := [⟨100,488,27,789935,832402,20338995111,0,0⟩,⟨100,490,27,832403,845707,27807106455,5212994418,0⟩,⟨100,492,27,845708,858377,35221219275,12471434407,0⟩,⟨100,494,27,858378,870228,42576833643,19672005983,0⟩,⟨116,496,27,870229,877338,50134939632,27071689122,0⟩,⟨101,503,27,877339,883611,108244857726,83942709960,0⟩,⟨101,504,27,883612,889003,112101160005,87719496315,0⟩,⟨116,499,27,889004,892210,61001865513,37707813495,0⟩,⟨125,496,27,892211,893980,33985169406,11215913673,0⟩,⟨50,505,27,893981,895867,123132992574,98483438842,0⟩,⟨101,506,27,895868,896682,119759765895,95219613453,0⟩,⟨101,496,25,896683,909030,0,0,0⟩,⟨50,497,25,909031,927875,0,0,0⟩,⟨50,500,25,927876,954996,0,0,0⟩,⟨50,503,25,954997,979890,0,0,0⟩,⟨50,507,25,979891,1011629,9623191786,0,0⟩,⟨50,511,25,1011630,1041088,29953439325,7887908968,0⟩,⟨50,515,25,1041089,1068133,50259692464,27892283704,0⟩,⟨50,519,25,1068134,1093889,70508951736,47842114460,0⟩,⟨50,511,23,1093890,1137550,0,0,0⟩,⟨50,516,23,1137551,1179919,0,0,0⟩,⟨50,522,23,1179920,1229143,13632055524,0,0⟩,⟨50,528,23,1229144,1273351,49964024710,29316597012,0⟩,⟨50,519,21,1273352,1328209,0,0,0⟩,⟨50,526,21,1328210,1392331,18642617814,422443749,0⟩,⟨50,533,21,1392332,1449623,66788512374,48116735723,0⟩,⟨50,370,0,1449624,4770000,0,0,0⟩]
private def mask_3511d6_6 (i : Nat) : Bool := (i == 50) || ((i == 100) || ((i == 101) || ((i == 116) || ((i == 125)))))
private def pSt_3511d6_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 50 => (3182185, 936023521, 356183867, 323673447259)
  | 100 => (3003950, 868736500, 328980924, 295536620050)
  | 101 => (3162612, 931139521, 352302345, 322500528389)
  | 116 => (3011250, 872364600, 329803050, 297339785750)
  | 125 => (2937600, 842943000, 319495632, 284483472600)
  | _ => (0, 0, 0, 0)
private theorem hpr_3511d6_6 : checkProfileFor 3511 true 6 2 1 ivs_3511d6_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_3511d6) (ySt := yStLit) (pSt := pSt_3511d6_6) (mask := mask_3511d6_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_3511d6_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_9.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_13.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_10.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_13.symm | inr hi => subst hi; exact hyWU_14.symm)
    (by intro i hi; unfold mask_3511d6_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_3511d6_6_50.symm | inr hi => cases hi with | inl h => subst h; exact hst_3511d6_6_100.symm | inr hi => cases hi with | inl h => subst h; exact hst_3511d6_6_101.symm | inr hi => cases hi with | inl h => subst h; exact hst_3511d6_6_116.symm | inr hi => subst hi; exact hst_3511d6_6_125.symm)
    (by decide +kernel)

theorem group3511d6_ok :
    ∃ ivs : List AQInterval, checkProfileFor 3511 true 6 2 1 ivs = true :=
  ⟨ivs_3511d6_6, hpr_3511d6_6⟩

private def pTbl_3531d2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 38 => (yB83, yT83)
  | 45 => (yB69, yT69)
  | 61 => (yB53, yT53)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_3531d2_2_38 : statsWU 388 102 46 = (905502, 198148663, 59943048, 52186406525) := by decide +kernel
private theorem hst_3531d2_2_45 : statsWU 388 111 52 = (1060530, 234323600, 76463206, 61885581970) := by decide +kernel
private theorem hst_3531d2_2_61 : statsWU 388 128 56 = (1352325, 304138586, 111411972, 80785684622) := by decide +kernel
private def ivs_3531d2_2 : List AQInterval := [⟨38,324,24,265671,317111,7510948796,1236163311,0⟩,⟨38,326,24,317112,329902,8216065659,1888264794,0⟩,⟨38,328,24,329903,342098,8961432726,2580688338,0⟩,⟨38,330,24,342099,352634,9750550046,3316952651,0⟩,⟨38,331,24,352635,357010,10163483818,3703500215,0⟩,⟨38,332,24,357011,359136,10588667674,4102328432,0⟩,⟨38,328,22,359137,367939,0,0,0⟩,⟨38,329,22,367940,378852,0,0,0⟩,⟨38,330,22,378853,388486,0,0,0⟩,⟨38,331,22,388487,397435,0,0,0⟩,⟨38,330,21,397436,412325,0,0,1⟩,⟨38,332,21,412326,431748,0,0,1⟩,⟨45,339,23,431749,450114,0,0,1⟩,⟨45,341,23,450115,466165,0,0,1⟩,⟨45,338,21,466166,486564,0,0,1⟩,⟨45,341,21,486565,512799,0,0,1⟩,⟨45,344,21,512800,537335,0,0,1⟩,⟨45,347,21,537336,560223,0,0,1⟩,⟨45,349,21,560224,574593,0,0,1⟩,⟨45,351,21,574594,596462,0,0,0⟩,⟨45,354,21,596463,624872,3505471217,0,0⟩,⟨61,364,23,624873,650327,14944405282,6367907092,0⟩,⟨61,367,23,650328,673079,23874367713,15181678739,0⟩,⟨61,370,23,673080,694399,33098332076,24290152626,0⟩,⟨61,372,23,694400,707846,39403392827,30518651133,0⟩,⟨61,374,23,707847,720704,45827454590,36866525420,0⟩,⟨61,283,0,720705,4770000,0,0,0⟩]
private def mask_3531d2_2 (i : Nat) : Bool := (i == 38) || ((i == 45) || ((i == 61)))
private def pSt_3531d2_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 38 => (905502, 198148663, 59943048, 52186406525)
  | 45 => (1060530, 234323600, 76463206, 61885581970)
  | 61 => (1352325, 304138586, 111411972, 80785684622)
  | _ => (0, 0, 0, 0)
private theorem hpr_3531d2_2 : checkProfileFor 3531 true 2 2 1 ivs_3531d2_2 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_3531d2) (ySt := yStLit) (pSt := pSt_3531d2_2) (mask := mask_3531d2_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_3531d2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_83.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_69.symm | inr hi => subst hi; exact hyWU_53.symm)
    (by intro i hi; unfold mask_3531d2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_3531d2_2_38.symm | inr hi => cases hi with | inl h => subst h; exact hst_3531d2_2_45.symm | inr hi => subst hi; exact hst_3531d2_2_61.symm)
    (by decide +kernel)

theorem group3531d2_ok :
    ∃ ivs : List AQInterval, checkProfileFor 3531 true 2 2 1 ivs = true :=
  ⟨ivs_3531d2_2, hpr_3531d2_2⟩

private def pTbl_3550d6 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 48 => (yB3, yT3)
  | 85 => (yB7, yT7)
  | 126 => (yB6, yT6)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_3550d6_6_48 : statsWU 526 181 76 = (3562713, 1092369432, 412927746, 394038800232) := by decide +kernel
private theorem hst_3550d6_6_85 : statsWU 515 177 74 = (3334500, 1000842700, 377741150, 353459241200) := by decide +kernel
private theorem hst_3550d6_6_126 : statsWU 515 178 74 = (3362625, 1010050125, 382747400, 356809690125) := by decide +kernel
private def ivs_3550d6_6 : List AQInterval := [⟨85,507,28,789974,836611,19806870999,0,0⟩,⟨85,509,28,836612,849578,27721940796,1687582383,0⟩,⟨85,511,28,849579,861632,35581512180,9374912935,0⟩,⟨85,513,28,861633,873023,43381085225,17002920445,0⟩,⟨85,514,28,873024,878339,47256872394,20793187859,0⟩,⟨85,515,28,878340,883485,51116160006,24567135954,0⟩,⟨85,516,28,883486,888465,54958948071,28324768710,0⟩,⟨48,525,28,888466,893563,143671752012,115149756663,0⟩,⟨48,526,28,893564,896933,147835531243,119224788529,0⟩,⟨48,516,26,896934,907114,0,0,0⟩,⟨48,518,26,907115,927633,0,0,0⟩,⟨48,521,26,927634,953533,0,0,0⟩,⟨48,524,26,953534,977438,0,0,0⟩,⟨48,528,26,977439,1007956,10359788326,0,0⟩,⟨48,532,26,1007957,1036538,32029448367,6393955854,0⟩,⟨48,536,26,1036539,1062751,53691614163,27719209188,0⟩,⟨48,540,26,1062752,1087750,75313286268,49006484223,0⟩,⟨48,532,24,1087751,1127037,0,0,0⟩,⟨126,522,23,1127038,1166917,28149114855,7344748293,0⟩,⟨48,543,24,1166918,1214974,0,0,0⟩,⟨48,549,24,1214975,1259611,35320142326,11348781709,0⟩,⟨48,541,22,1259612,1315997,0,0,0⟩,⟨48,548,22,1315998,1377057,0,0,0⟩,⟨48,555,22,1377058,1434466,41319699953,19553130843,0⟩,⟨48,386,0,1434467,4770000,0,0,0⟩]
private def mask_3550d6_6 (i : Nat) : Bool := (i == 48) || ((i == 85) || ((i == 126)))
private def pSt_3550d6_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 48 => (3562713, 1092369432, 412927746, 394038800232)
  | 85 => (3334500, 1000842700, 377741150, 353459241200)
  | 126 => (3362625, 1010050125, 382747400, 356809690125)
  | _ => (0, 0, 0, 0)
private theorem hpr_3550d6_6 : checkProfileFor 3550 true 6 2 1 ivs_3550d6_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_3550d6) (ySt := yStLit) (pSt := pSt_3550d6_6) (mask := mask_3550d6_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_3550d6_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_3.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_7.symm | inr hi => subst hi; exact hyWU_6.symm)
    (by intro i hi; unfold mask_3550d6_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_3550d6_6_48.symm | inr hi => cases hi with | inl h => subst h; exact hst_3550d6_6_85.symm | inr hi => subst hi; exact hst_3550d6_6_126.symm)
    (by decide +kernel)

theorem group3550d6_ok :
    ∃ ivs : List AQInterval, checkProfileFor 3550 true 6 2 1 ivs = true :=
  ⟨ivs_3550d6_6, hpr_3550d6_6⟩

private def pTbl_3570d5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 32 => (yB34, yT34)
  | 117 => (yB45, yT45)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_3570d5_5_32 : statsWU 461 147 63 = (2113440, 562251200, 199810240, 177154728800) := by decide +kernel
private theorem hst_3570d5_5_117 : statsWU 448 139 61 = (1858791, 478904399, 166693231, 146473463051) := by decide +kernel
private def ivs_3570d5_5 : List AQInterval := [⟨117,419,23,658923,711081,0,0,2⟩,⟨32,434,24,711082,722590,0,0,2⟩,⟨32,435,24,722591,729400,0,0,2⟩,⟨32,436,24,729401,735978,0,0,2⟩,⟨32,437,24,735979,742331,0,0,2⟩,⟨32,438,24,742332,747633,0,0,2⟩,⟨117,425,23,747634,749835,0,0,2⟩,⟨32,439,24,749836,752296,0,0,2⟩,⟨32,439,24,752297,759309,0,0,0⟩,⟨32,440,24,759310,771672,0,0,0⟩,⟨32,442,24,771673,790283,28662330314,14817525406,0⟩,⟨32,444,24,790284,806710,58054865414,44103318322,0⟩,⟨32,446,24,806711,822395,87617601170,73559563195,0⟩,⟨32,449,24,822396,844502,132231806174,118014561274,0⟩,⟨32,451,24,844503,858506,162127543850,147804552442,0⟩,⟨32,453,24,858507,871772,192119482406,177691088689,0⟩,⟨32,455,24,871773,884398,222192821906,207659396281,0⟩,⟨32,457,24,884399,896407,252325362414,237687301881,0⟩,⟨32,448,22,896408,910632,0,0,0⟩,⟨32,450,22,910633,932581,0,0,0⟩,⟨32,453,22,932582,962082,0,0,0⟩,⟨32,457,22,962083,998806,5155192720,0,0⟩,⟨32,461,22,998807,1030963,77430508820,64447954564,0⟩,⟨32,465,22,1030964,1061175,151008227795,137830759243,0⟩,⟨32,469,22,1061176,1089395,225732950114,212361833299,0⟩,⟨32,460,20,1089396,1131709,0,0,0⟩,⟨32,464,20,1131710,1170541,68746541024,57206437834,0⟩,⟨32,469,20,1170542,1215230,173100789946,161336310296,0⟩,⟨32,474,20,1215231,1257068,280540842785,268553376175,0⟩,⟨32,338,0,1257069,4770000,0,0,0⟩]
private def mask_3570d5_5 (i : Nat) : Bool := (i == 32) || ((i == 117))
private def pSt_3570d5_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 32 => (2113440, 562251200, 199810240, 177154728800)
  | 117 => (1858791, 478904399, 166693231, 146473463051)
  | _ => (0, 0, 0, 0)
private theorem hpr_3570d5_5 : checkProfileFor 3570 true 5 2 1 ivs_3570d5_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_3570d5) (ySt := yStLit) (pSt := pSt_3570d5_5) (mask := mask_3570d5_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_3570d5_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_34.symm | inr hi => subst hi; exact hyWU_45.symm)
    (by intro i hi; unfold mask_3570d5_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_3570d5_5_32.symm | inr hi => subst hi; exact hst_3570d5_5_117.symm)
    (by decide +kernel)

theorem group3570d5_ok :
    ∃ ivs : List AQInterval, checkProfileFor 3570 true 5 2 1 ivs = true :=
  ⟨ivs_3570d5_5, hpr_3570d5_5⟩

private def pTbl_3570d6 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 35 => (yB1, yT1)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_3570d6_6_35 : statsWU 551 190 79 = (4094720, 1315522880, 497605240, 497126002240) := by decide +kernel
private def ivs_3570d6_6 : List AQInterval := [⟨35,543,30,789994,840614,25586853940,0,0⟩,⟨35,545,30,840615,852838,34646326205,426137055,0⟩,⟨35,547,30,852839,864028,43644300330,9212957202,0⟩,⟨35,549,30,864029,874807,52576276395,17934566937,0⟩,⟨35,551,30,874808,884599,61437754480,26586499291,0⟩,⟨35,552,30,884600,889255,65841494305,30885784049,0⟩,⟨35,553,30,889256,893769,70225734665,35165786898,0⟩,⟨35,554,30,893770,896883,74590475570,39426511818,0⟩,⟨35,539,27,896884,907109,0,0,0⟩,⟨35,541,27,907110,927433,0,0,0⟩,⟨35,544,27,927434,952677,231918444,0,0⟩,⟨35,548,27,952678,983554,24172451826,0,0⟩,⟨35,552,27,983555,1011390,48160990392,17972409290,0⟩,⟨35,556,27,1011391,1037888,72166034718,41591697450,0⟩,⟨35,560,27,1037889,1063349,96154585380,65197011705,0⟩,⟨35,564,27,1063350,1087742,120095142954,88757089640,0⟩,⟨35,556,25,1087743,1125984,0,0,0⟩,⟨35,561,25,1125985,1165454,0,0,0⟩,⟨35,567,25,1165455,1211275,13765397511,0,0⟩,⟨35,573,25,1211276,1253389,56164574311,27595191851,0⟩,⟨35,579,25,1253390,1292496,98887765211,69787362300,0⟩,⟨35,570,23,1292497,1347980,0,0,0⟩,⟨35,577,23,1347981,1405556,24989544453,0,0⟩,⟨35,584,23,1405557,1457195,81314625220,54942298722,0⟩,⟨35,404,0,1457196,4770000,0,0,0⟩]
private def mask_3570d6_6 (i : Nat) : Bool := (i == 35)
private def pSt_3570d6_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 35 => (4094720, 1315522880, 497605240, 497126002240)
  | _ => (0, 0, 0, 0)
private theorem hpr_3570d6_6 : checkProfileFor 3570 true 6 2 1 ivs_3570d6_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_3570d6) (ySt := yStLit) (pSt := pSt_3570d6_6) (mask := mask_3570d6_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_3570d6_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_1.symm)
    (by intro i hi; unfold mask_3570d6_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_3570d6_6_35.symm)
    (by decide +kernel)

theorem group3570d6_ok :
    ∃ ivs : List AQInterval, checkProfileFor 3570 true 6 2 1 ivs = true :=
  ⟨ivs_3570d6_6, hpr_3570d6_6⟩


end Koala7000.Anchor25QCert
