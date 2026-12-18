import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Hi_2_1_a (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 26 => (yB101, yT101)
  | 36 => (yB69, yT69)
  | 37 => (yB35, yT35)
  | 49 => (yB54, yT54)
  | 55 => (yB60, yT60)
  | 57 => (yB61, yT61)
  | 59 => (yB59, yT59)
  | 62 => (yB62, yT62)
  | 66 => (yB69, yT69)
  | 76 => (yB87, yT87)
  | 81 => (yB68, yT68)
  | 82 => (yB74, yT74)
  | 88 => (yB64, yT64)
  | 119 => (yB42, yT42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_2_1_a_1_26 : statsWU 359 89 49 = (653085, 131402910, 37926885, 31968443820) := by decide +kernel
private theorem hst_Hi_2_1_a_1_62 : statsWU 365 123 54 = (1172325, 248727325, 92768060, 62215170325) := by decide +kernel
private def ivs_Hi_2_1_a_1 : List AQInterval := [⟨26,284,23,133620,186539,21888688340,17392163120,0⟩,⟨26,286,22,186540,212549,0,0,0⟩,⟨26,287,21,212550,235508,9408942879,5612273079,0⟩,⟨26,290,21,235509,261782,10029806673,6178898733,0⟩,⟨26,293,21,261783,286808,10656670471,6751524391,0⟩,⟨26,296,21,286809,310598,11315034300,7355654050,0⟩,⟨26,299,21,310599,333154,12031898214,8018302056,0⟩,⟨26,302,21,333155,354030,12834262294,8766493501,0⟩,⟨26,304,21,354031,366631,13429671825,9325829230,0⟩,⟨26,301,19,366632,384447,0,0,1⟩,⟨26,303,19,384448,406205,0,0,1⟩,⟨26,306,19,406206,436020,0,0,1⟩,⟨26,309,19,436021,463750,0,0,1⟩,⟨26,309,18,463751,489072,0,0,1⟩,⟨62,267,0,489073,4770000,0,0,1⟩]
private def mask_Hi_2_1_a_1 (i : Nat) : Bool := (i == 26) || ((i == 62))
private def pSt_Hi_2_1_a_1 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 26 => (653085, 131402910, 37926885, 31968443820)
  | 62 => (1172325, 248727325, 92768060, 62215170325)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_a_1 : checkProfileFor 0 true 1 2 1 ivs_Hi_2_1_a_1 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_a) (ySt := yStLit) (pSt := pSt_Hi_2_1_a_1) (mask := mask_Hi_2_1_a_1) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_a_1 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_101.symm | inr hi => subst hi; exact hyWU_62.symm)
    (by intro i hi; unfold mask_Hi_2_1_a_1 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_2_1_a_1_26.symm | inr hi => subst hi; exact hst_Hi_2_1_a_1_62.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_a_2_26 : statsWU 358 89 49 = (651015, 130659780, 37804410, 31701660150) := by decide +kernel
private theorem hst_Hi_2_1_a_2_62 : statsWU 364 123 54 = (1168475, 247322075, 92455055, 61702254075) := by decide +kernel
private theorem hst_Hi_2_1_a_2_76 : statsWU 356 99 44 = (774900, 156569280, 49654110, 37907069340) := by decide +kernel
private def ivs_Hi_2_1_a_2 : List AQInterval := [⟨26,296,21,264691,308135,11298534300,7339158417,0⟩,⟨26,299,21,308136,330491,11973398214,7959817539,0⟩,⟨26,301,21,330492,344248,12447307576,8397618163,0⟩,⟨26,303,21,344249,357033,12945217042,8859453827,0⟩,⟨26,304,21,357034,362389,13204671825,9100888780,0⟩,⟨26,303,20,362390,373626,0,0,0⟩,⟨26,302,19,373627,391114,0,0,1⟩,⟨26,304,19,391115,412433,0,0,1⟩,⟨26,306,19,412434,432551,0,0,1⟩,⟨76,309,20,432552,452730,0,0,1⟩,⟨76,312,20,452731,479657,0,0,1⟩,⟨76,312,19,479658,505926,0,0,1⟩,⟨76,315,19,505927,532398,0,0,1⟩,⟨76,317,19,532399,548959,0,0,1⟩,⟨76,319,19,548960,564633,0,0,1⟩,⟨76,321,19,564634,578338,0,0,1⟩,⟨76,322,19,578339,592792,0,0,0⟩,⟨62,339,22,592793,604841,0,0,0⟩,⟨62,341,22,604842,625180,3861352156,0,0⟩,⟨62,343,22,625181,642630,8619182271,1543257932,0⟩,⟨62,345,22,642631,658780,13485013163,6340665080,0⟩,⟨62,347,22,658781,674232,18454344891,11241877563,0⟩,⟨62,349,22,674233,689005,23524177514,16243919657,0⟩,⟨62,351,22,689006,703042,28690011090,21342315637,0⟩,⟨62,353,22,703043,715703,33947345678,26532590176,0⟩,⟨62,354,22,715704,721722,36609763370,29161626917,0⟩,⟨62,267,0,721723,4770000,0,0,0⟩]
private def mask_Hi_2_1_a_2 (i : Nat) : Bool := (i == 26) || ((i == 62) || ((i == 76)))
private def pSt_Hi_2_1_a_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 26 => (651015, 130659780, 37804410, 31701660150)
  | 62 => (1168475, 247322075, 92455055, 61702254075)
  | 76 => (774900, 156569280, 49654110, 37907069340)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_a_2 : checkProfileFor 0 true 2 2 1 ivs_Hi_2_1_a_2 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_a) (ySt := yStLit) (pSt := pSt_Hi_2_1_a_2) (mask := mask_Hi_2_1_a_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_a_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_101.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_62.symm | inr hi => subst hi; exact hyWU_87.symm)
    (by intro i hi; unfold mask_Hi_2_1_a_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_2_1_a_2_26.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_2_1_a_2_62.symm | inr hi => subst hi; exact hst_Hi_2_1_a_2_76.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_a_3_36 : statsWU 387 111 52 = (1057350, 233089760, 76228840, 61406852050) := by decide +kernel
private theorem hst_Hi_2_1_a_3_55 : statsWU 393 124 54 = (1296460, 293632570, 103557740, 78846831250) := by decide +kernel
private def ivs_Hi_2_1_a_3 : List AQInterval := [⟨36,340,23,395762,451607,0,0,1⟩,⟨36,342,23,451608,467294,0,0,1⟩,⟨36,339,21,467295,488062,0,0,1⟩,⟨36,341,21,488063,505390,0,0,1⟩,⟨36,343,21,505391,521978,0,0,1⟩,⟨36,345,21,521979,537841,0,0,1⟩,⟨36,347,21,537842,552996,0,0,1⟩,⟨36,349,21,552997,567070,0,0,1⟩,⟨36,351,21,567071,579870,0,0,1⟩,⟨36,352,21,579871,595869,283109230,0,0⟩,⟨36,354,21,595870,615492,2822471217,0,0⟩,⟨36,356,21,615493,633397,5420333364,0,0⟩,⟨36,358,21,633398,649863,8084195715,1807750770,0⟩,⟨36,360,21,649864,665578,10821558319,4489842637,0⟩,⟨55,370,22,665579,679683,53703575228,45580721792,0⟩,⟨55,372,22,679684,693868,58042902879,49850478369,0⟩,⟨55,374,22,693869,707099,62443731307,54182027915,0⟩,⟨55,375,22,707100,713226,64666645831,56370420113,0⟩,⟨55,380,23,713227,717814,8783064744,72437722,0⟩,⟨55,373,21,717815,733587,0,0,0⟩,⟨55,370,20,733588,750982,16782463726,9816116548,0⟩,⟨55,372,20,750983,773535,21537303705,14506169700,0⟩,⟨55,375,20,773536,803627,28893064365,21764965492,0⟩,⟨55,378,20,803628,831465,36505326015,29280587417,0⟩,⟨55,381,20,831466,857531,44360588835,37039610688,0⟩,⟨55,384,20,857532,881901,52445353005,45028610518,0⟩,⟨55,387,20,881902,904656,60746118705,53234162120,0⟩,⟨55,288,0,904657,4770000,0,0,0⟩]
private def mask_Hi_2_1_a_3 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_Hi_2_1_a_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (1057350, 233089760, 76228840, 61406852050)
  | 55 => (1296460, 293632570, 103557740, 78846831250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_a_3 : checkProfileFor 0 true 3 2 1 ivs_Hi_2_1_a_3 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_a) (ySt := yStLit) (pSt := pSt_Hi_2_1_a_3) (mask := mask_Hi_2_1_a_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_a_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_69.symm | inr hi => subst hi; exact hyWU_60.symm)
    (by intro i hi; unfold mask_Hi_2_1_a_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_2_1_a_3_36.symm | inr hi => subst hi; exact hst_Hi_2_1_a_3_55.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_a_4_66 : statsWU 386 111 52 = (1054170, 231859100, 75994474, 60930586630) := by decide +kernel
private theorem hst_Hi_2_1_a_4_81 : statsWU 376 112 49 = (1027200, 220996000, 74246375, 56647676000) := by decide +kernel
private theorem hst_Hi_2_1_a_4_82 : statsWU 316 108 43 = (763752, 140533030, 52409126, 30460242098) := by decide +kernel
private theorem hst_Hi_2_1_a_4_88 : statsWU 394 114 52 = (1128582, 253552530, 83403132, 68026533288) := by decide +kernel
private def ivs_Hi_2_1_a_4 : List AQInterval := [⟨66,350,21,526833,568607,0,0,1⟩,⟨66,351,21,568608,573826,0,0,1⟩,⟨66,352,21,573827,591106,761609230,0,0⟩,⟨66,353,21,591107,601884,0,0,2⟩,⟨66,355,21,601885,620460,0,0,2⟩,⟨66,357,21,620461,637929,0,0,2⟩,⟨88,365,21,637930,657132,0,0,2⟩,⟨88,363,20,657133,673344,0,0,2⟩,⟨88,365,20,673345,690707,0,0,2⟩,⟨66,357,19,690708,707289,0,0,2⟩,⟨66,359,19,707290,724517,0,0,2⟩,⟨66,361,19,724518,740741,0,0,2⟩,⟨66,362,19,740742,746660,0,0,2⟩,⟨81,356,19,746661,756133,0,0,2⟩,⟨81,357,19,756134,773130,0,0,0⟩,⟨66,366,19,773131,791100,39302150038,33722205863,0⟩,⟨81,361,19,791101,816259,0,0,0⟩,⟨81,363,19,816260,835877,7616283828,2091002583,0⟩,⟨81,365,19,835878,852741,20349359285,14773698343,0⟩,⟨81,367,19,852742,868576,33336235122,27710326684,0⟩,⟨81,369,19,868577,883421,46560711390,40884709095,0⟩,⟨82,317,17,883422,901820,45098499603,41322365025,0⟩,⟨82,314,16,901821,931327,0,0,0⟩,⟨82,311,15,931328,971672,36648138400,33523445092,0⟩,⟨88,388,18,971673,1003626,4684600123,0,0⟩,⟨88,390,18,1003627,1022043,25071476406,19304263758,0⟩,⟨82,318,15,1022044,1057072,79835831870,76585159743,0⟩,⟨82,321,15,1057073,1089211,98951702425,95647743370,0⟩,⟨88,290,0,1089212,4770000,0,0,0⟩]
private def mask_Hi_2_1_a_4 (i : Nat) : Bool := (i == 66) || ((i == 81) || ((i == 82) || ((i == 88))))
private def pSt_Hi_2_1_a_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 66 => (1054170, 231859100, 75994474, 60930586630)
  | 81 => (1027200, 220996000, 74246375, 56647676000)
  | 82 => (763752, 140533030, 52409126, 30460242098)
  | 88 => (1128582, 253552530, 83403132, 68026533288)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_a_4 : checkProfileFor 0 true 4 2 1 ivs_Hi_2_1_a_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_a) (ySt := yStLit) (pSt := pSt_Hi_2_1_a_4) (mask := mask_Hi_2_1_a_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_a_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_69.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_68.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_74.symm | inr hi => subst hi; exact hyWU_64.symm)
    (by intro i hi; unfold mask_Hi_2_1_a_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_2_1_a_4_66.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_2_1_a_4_81.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_2_1_a_4_82.symm | inr hi => subst hi; exact hst_Hi_2_1_a_4_88.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_a_5_57 : statsWU 378 123 55 = (1226820, 268322600, 97354740, 69393965620) := by decide +kernel
private theorem hst_Hi_2_1_a_5_59 : statsWU 380 124 55 = (1250480, 275043860, 99959580, 71517361020) := by decide +kernel
private def ivs_Hi_2_1_a_5 : List AQInterval := [⟨59,359,20,657904,717363,0,0,2⟩,⟨59,361,20,717364,733769,0,0,2⟩,⟨57,361,20,733770,743782,0,0,2⟩,⟨57,362,20,743783,750678,0,0,2⟩,⟨57,363,20,750679,754775,0,0,2⟩,⟨57,363,20,754776,767649,3942168965,0,0⟩,⟨57,364,20,767650,779174,14664690236,7950726280,0⟩,⟨57,366,20,779175,799880,36213333135,29435844018,0⟩,⟨57,368,20,799881,818784,57880376554,51039562364,0⟩,⟨57,370,20,818785,836657,79643620546,72739703603,0⟩,⟨57,372,20,836658,853542,101488265165,94521490021,0⟩,⟨57,374,20,853543,869479,123392110464,116362743903,0⟩,⟨57,376,20,869480,884509,145332956496,138241287534,0⟩,⟨59,379,20,884510,895316,202149705205,194875825550,0⟩,⟨59,380,20,895317,901430,213397627786,206092409348,0⟩,⟨59,376,19,901431,919126,0,0,0⟩,⟨57,371,18,919127,946099,45894522729,39906383154,0⟩,⟨57,374,18,946100,980092,85476910110,79402237239,0⟩,⟨57,377,18,980093,1011005,125703098490,119542254387,0⟩,⟨59,382,18,1011006,1045339,212704356021,206323484196,0⟩,⟨59,385,18,1045340,1072424,255017344284,248550142824,0⟩,⟨59,388,18,1072425,1097791,297752134086,291199191345,0⟩,⟨59,384,17,1097792,1134136,0,0,0⟩,⟨59,388,17,1134137,1180495,0,0,0⟩,⟨59,392,17,1180496,1224083,14710947639,8734370292,0⟩,⟨59,396,17,1224084,1261830,78195280380,72109195347,0⟩,⟨59,280,0,1261831,4770000,0,0,0⟩]
private def mask_Hi_2_1_a_5 (i : Nat) : Bool := (i == 57) || ((i == 59))
private def pSt_Hi_2_1_a_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 57 => (1226820, 268322600, 97354740, 69393965620)
  | 59 => (1250480, 275043860, 99959580, 71517361020)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_a_5 : checkProfileFor 0 true 5 2 1 ivs_Hi_2_1_a_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_a) (ySt := yStLit) (pSt := pSt_Hi_2_1_a_5) (mask := mask_Hi_2_1_a_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_a_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_61.symm | inr hi => subst hi; exact hyWU_59.symm)
    (by intro i hi; unfold mask_Hi_2_1_a_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_2_1_a_5_57.symm | inr hi => subst hi; exact hst_Hi_2_1_a_5_59.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_a_6_37 : statsWU 427 147 60 = (1902956, 473650848, 178420974, 138726998124) := by decide +kernel
private theorem hst_Hi_2_1_a_6_119 : statsWU 411 141 58 = (1692474, 405287638, 152364078, 114240380996) := by decide +kernel
private def ivs_Hi_2_1_a_6 : List AQInterval := [⟨37,419,23,788975,823118,17630401628,5478173666,0⟩,⟨37,421,23,823119,839010,23142656995,10891850757,0⟩,⟨37,423,23,839011,853993,28608413435,16259467209,0⟩,⟨37,425,23,853994,868199,34024671010,21578048492,0⟩,⟨37,427,23,868200,881062,39386929781,26843120075,0⟩,⟨37,428,23,881063,887119,42046309634,29454097688,0⟩,⟨37,429,23,887120,892937,44690689809,32050207427,0⟩,⟨37,430,23,892938,896687,47320070314,34631452476,0⟩,⟨37,420,21,896688,908037,0,0,0⟩,⟨119,405,20,908038,932134,0,0,0⟩,⟨37,424,21,932135,954716,0,0,0⟩,⟨37,427,21,954717,984510,0,0,0⟩,⟨37,430,21,984511,1012918,7703173565,0,0⟩,⟨37,434,21,1012919,1046293,21933226755,10702936013,0⟩,⟨37,438,21,1046294,1077488,36139283977,24729450382,0⟩,⟨37,429,19,1077489,1114942,0,0,0⟩,⟨37,433,19,1114943,1158597,10161832965,366324043,0⟩,⟨37,438,19,1158598,1206964,31369823026,21366255138,0⟩,⟨37,443,19,1206965,1252063,52802818154,42593143349,0⟩,⟨37,448,19,1252064,1294180,74397819140,63984320168,0⟩,⟨37,445,18,1294181,1348340,0,0,0⟩,⟨37,451,18,1348341,1409714,0,0,0⟩,⟨37,456,18,1409715,1459366,11431027032,1712226847,0⟩,⟨37,315,0,1459367,4770000,0,0,0⟩]
private def mask_Hi_2_1_a_6 (i : Nat) : Bool := (i == 37) || ((i == 119))
private def pSt_Hi_2_1_a_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 37 => (1902956, 473650848, 178420974, 138726998124)
  | 119 => (1692474, 405287638, 152364078, 114240380996)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_a_6 : checkProfileFor 0 true 6 2 1 ivs_Hi_2_1_a_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_a) (ySt := yStLit) (pSt := pSt_Hi_2_1_a_6) (mask := mask_Hi_2_1_a_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_a_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_35.symm | inr hi => subst hi; exact hyWU_42.symm)
    (by intro i hi; unfold mask_Hi_2_1_a_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_2_1_a_6_37.symm | inr hi => subst hi; exact hst_Hi_2_1_a_6_119.symm)
    (by decide +kernel)

private theorem hst_Hi_2_1_a_7_49 : statsWU 363 128 54 = (1237500, 262719875, 101323750, 65500411625) := by decide +kernel
private def ivs_Hi_2_1_a_7 : List AQInterval := [⟨49,364,18,920046,968159,5553860766,0,0⟩,⟨49,366,18,968160,990410,19942912245,13792386966,0⟩,⟨49,369,18,990411,1021679,41324890761,35084415207,0⟩,⟨49,372,18,1021680,1050444,62429670978,56099946648,0⟩,⟨49,375,18,1050445,1077268,83219453058,76801249338,0⟩,⟨49,371,17,1077269,1103354,0,0,0⟩,⟨49,374,17,1103355,1138692,0,0,0⟩,⟨49,371,16,1138693,1186634,113184632676,107708305104,0⟩,⟨49,375,16,1186635,1231870,148724770445,143140977752,0⟩,⟨49,379,16,1231871,1274012,184105310987,178415169140,0⟩,⟨49,376,15,1274013,1339447,15212309965,10172926945,0⟩,⟨49,381,15,1339448,1400512,65061800465,59894833952,0⟩,⟨49,386,15,1400513,1456797,115259894715,109966800508,0⟩,⟨49,383,14,1456798,1537442,0,0,0⟩,⟨49,389,14,1537443,1614318,53071580919,48215588079,0⟩,⟨49,269,0,1614319,4770000,0,0,0⟩]
private def mask_Hi_2_1_a_7 (i : Nat) : Bool := (i == 49)
private def pSt_Hi_2_1_a_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (1237500, 262719875, 101323750, 65500411625)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_2_1_a_7 : checkProfileFor 0 true 7 2 1 ivs_Hi_2_1_a_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_2_1_a) (ySt := yStLit) (pSt := pSt_Hi_2_1_a_7) (mask := mask_Hi_2_1_a_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_2_1_a_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_54.symm)
    (by intro i hi; unfold mask_Hi_2_1_a_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_2_1_a_7_49.symm)
    (by decide +kernel)

theorem groupHi_2_1_a_ok (d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ 7) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 2 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => exact ⟨ivs_Hi_2_1_a_1, hpr_Hi_2_1_a_1⟩
  | 2 => exact ⟨ivs_Hi_2_1_a_2, hpr_Hi_2_1_a_2⟩
  | 3 => exact ⟨ivs_Hi_2_1_a_3, hpr_Hi_2_1_a_3⟩
  | 4 => exact ⟨ivs_Hi_2_1_a_4, hpr_Hi_2_1_a_4⟩
  | 5 => exact ⟨ivs_Hi_2_1_a_5, hpr_Hi_2_1_a_5⟩
  | 6 => exact ⟨ivs_Hi_2_1_a_6, hpr_Hi_2_1_a_6⟩
  | 7 => exact ⟨ivs_Hi_2_1_a_7, hpr_Hi_2_1_a_7⟩
  | _ + 8 => omega


end Koala7000.Anchor25QCert
