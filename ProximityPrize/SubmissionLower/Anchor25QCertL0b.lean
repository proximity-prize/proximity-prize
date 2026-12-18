import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private def pB_g2_1_b_4 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1239 2507 3812) (quad 6344 8939 11598 15476)) (n (quad 19442 23502 28765 34143) (quad 39638 46321 53140 60099))) (n (n (quad 68226 76509 84951 94539) (quad 104300 114236 125293 136537)) (n (quad 147969 160494 173217 186138) (quad 200121 214310 228704 244126)))) (n (n (n (quad 259760 275604 292442 309496) (quad 326766 344993 363442 382109)) (n (quad 401699 421512 441549 462469) (quad 483618 504990 527211 549659))) (n (n (quad 572336 595819 619535 643477) (quad 668191 693135 718311 744216)) (n (quad 770357 796727 823792 851090) (quad 878623 906808 935232 963888))))) (n (n (n (n (quad 993162 1022672 1052420 1082743) (quad 1113308 1144108 1175449 1207029)) (n (quad 1238850 1271169 1303733 1336535) (quad 1369801 1403309 1437061 1471234))) (n (n (quad 1505655 1540317 1575366 1610660) (quad 1646201 1682086 1718222 1754602)) (n (quad 1791292 1828230 1865418 1902873) (quad 1940582 1978538 2016727 2055168)))) (n (n (n (quad 2093822 2132707 2171811 2211126) (quad 2250639 2290370 2330279 2370385)) (n (quad 2410677 2451146 2491780 2532600) (quad 2573565 2614695 2655980 2697410))) (n (n (quad 2738975 2780666 2822474 2864390) (quad 2906406 2948514 2990706 3032975)) (n (quad 3075314 3117716 3160175 3202685) (quad 3245240 3287835 3330465 3373125)))))) (n (n (n (n (n (quad 3415811 3458519 3501245 3543986) (quad 3586739 3629501 3672270 3715044)) (n (quad 3757821 3800600 3843380 3886160) (quad 3928940 3971720 4014500 4057280))) (n (n (quad 4100060 4142840 4185620 4228400) (quad 4271180 4313960 4356740 4399520)) (n (quad 4442300 4485080 4527860 4570640) (quad 4613420 4656200 4698980 4741760)))) (n (n (n (quad 4784540 4827320 4870100 4912880) (quad 4955660 4998440 5041220 5084000)) (n (quad 5126780 5169560 5212340 5255120) (quad 5297900 5340680 5383460 5426240))) (n (n (quad 5469020 5511800 5554580 5597360) (quad 5640140 5682920 5725700 5768480)) (n (quad 5811260 5854040 5896820 5939600) (quad 5982380 6025160 6067940 6110720))))) (n (n (n (n (quad 6153500 6196280 6239060 6281840) (quad 6324620 6367400 6410180 6452960)) (n (quad 6495740 6538520 6581300 6624080) (quad 6666860 6709640 6752420 6795200))) (n (n (quad 6837980 6880760 6923540 6966320) (quad 7009100 7051880 7094660 7137440)) (n (quad 7180220 7223000 7265780 7308560) (quad 7351340 7394120 7436900 7479680)))) (n (n (n (quad 7522460 7565240 7608020 7650800) (quad 7693580 7736360 7779140 7821920)) (n (quad 7864700 7907480 7950260 7993040) (quad 8035820 8078600 8121380 8164160))) (n (n (quad 8206940 8249720 8292500 8335280) (quad 8378060 8420840 8463620 8506400)) (n (quad 8549180 8591960 8634740 8677520) (quad 8720300 8763080 8805860 8848640))))))) (n (n (n (n (n (n (quad 8891420 8934200 8976980 9019760) (quad 9062540 9105320 9148100 9190880)) (n (quad 9233660 9276440 9319220 9362000) (quad 9404780 9447560 9490340 9533120))) (n (n (quad 9575900 9618680 9661460 9704240) (quad 9747020 9789800 9832580 9875360)) (n (quad 9918140 9960920 10003700 10046480) (quad 10089260 10132040 10174820 10217600)))) (n (n (n (quad 10260380 10303160 10345940 10388720) (quad 10431500 10474280 10517060 10559840)) (n (quad 10602620 10645400 10688180 10730960) (quad 10773740 10816520 10859300 10902080))) (n (n (quad 10944860 10987640 11030420 11073200) (quad 11115980 11158760 11201540 11244320)) (n (quad 11287100 11329880 11372660 11415440) (quad 11458220 11501000 11543780 11586560))))) (n (n (n (n (quad 11629340 11672120 11714900 11757680) (quad 11800460 11843240 11886020 11928800)) (n (quad 11971580 12014360 12057140 12099920) (quad 12142700 12185480 12228260 12271040))) (n (n (quad 12313820 12356600 12399380 12442160) (quad 12484940 12527720 12570500 12613280)) (n (quad 12656060 12698840 12741620 12784400) (quad 12827180 12869960 12912740 12955520)))) (n (n (n (quad 12998300 13041080 13083860 13126640) (quad 13169420 13212200 13254980 13297760)) (n (quad 13340540 13383320 13426100 13468880) (quad 13511660 13554440 13597220 13640000))) (n (n (quad 13682780 13725560 13768340 13811120) (quad 13853900 13896680 13939460 13982240)) (n (quad 14025020 14067800 14110580 14153360) (quad 14196140 14238920 14281700 14324480)))))) (n (n (n (n (n (quad 14367260 14410040 14452820 14495600) (quad 14538380 14581160 14623940 14666720)) (n (quad 14709500 14752280 14795060 14837840) (quad 14880620 14923400 14966180 15008960))) (n (n (quad 15051740 15094520 15137300 15180080) (quad 15222860 15265640 15308420 15351200)) (n (quad 15393980 15436760 15479540 15522320) (quad 15565100 15607880 15650660 15693440)))) (n (n (n (quad 15736220 15779000 15821780 15864560) (quad 15907340 15950120 15992900 16035680)) (n (quad 16078460 16121240 16164020 16206800) (quad 16249580 16292360 16335140 16377920))) (n (n (quad 16420700 16463480 16506260 16549040) (quad 16591820 16634600 16677380 16720160)) (n (quad 16762940 16805720 16848500 16891280) (quad 16934060 16976840 17019620 17062400))))) (n (n (n (n (quad 17105180 17147960 17190740 17233520) (quad 17276300 17319080 17361860 17404640)) (n (quad 17447420 17490200 17532980 17575760) (quad 17618540 17661320 17704100 17746880))) (n (n (quad 17789660 17832440 17875220 17918000) (quad 17960780 18003560 18046340 18089120)) (n (quad 18131900 18174680 18217460 18260240) (quad 18303020 18345800 18388580 18431360)))) (n (n (n (quad 18474140 18516920 18559700 18602480) (quad 18645260 18688040 18730820 18773600)) (n (quad 18816380 18859160 18901940 18944720) (quad 18987500 19030280 19073060 19115840))) (n (n (quad 19158620 19201400 19244180 19286960) (quad 19329740 19372520 19415300 19458080)) (n (quad 19500860 19543640 19586420 19629200) (quad 19671980 19714760 19757540 19800320))))))))
private def pT_g2_1_b_4 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19568 21942 24523 27323) (quad 30351 33620 37139 40921)) (n (quad 44975 49315 53949 58892) (quad 64152 69744 75676 81964))) (n (n (quad 88615 95646 103064 110885) (quad 119117 127776 136869 146413)) (n (quad 156415 166891 177849 189305) (quad 201266 213749 226761 240318))))) (n (n (n (n (quad 254428 269107 284362 300210) (quad 316658 333722 351410 369738)) (n (quad 388713 408352 428662 449659) (quad 471351 493754 516875 540731))) (n (n (quad 565329 590685 616807 643711) (quad 671404 699903 729215 759356)) (n (quad 790334 822165 854856 888424) (quad 922876 958228 994488 1031671)))) (n (n (n (quad 1069785 1108845 1148859 1189841) (quad 1231800 1274749 1318697 1363657)) (n (quad 1409638 1456652 1504709 1553820) (quad 1603995 1655245 1707580 1761010))) (n (n (quad 1815545 1871194 1927966 1985870) (quad 2044914 2105106 2166454 2228965)) (n (quad 2292646 2357504 2423545 2490775) (quad 2559200 2628825 2699655 2771695)))))) (n (n (n (n (n (quad 2844949 2919421 2995115 3072034) (quad 3150181 3229559 3310170 3392016)) (n (quad 3475099 3559420 3644980 3731780) (quad 3819820 3909100 3999620 4091380))) (n (n (quad 4184380 4278620 4374100 4470820) (quad 4568780 4667980 4768420 4870100)) (n (quad 4973020 5077180 5182580 5289220) (quad 5397100 5506220 5616580 5728180)))) (n (n (n (quad 5841020 5955100 6070420 6186980) (quad 6304780 6423820 6544100 6665620)) (n (quad 6788380 6912380 7037620 7164100) (quad 7291820 7420780 7550980 7682420))) (n (n (quad 7815100 7949020 8084180 8220580) (quad 8358220 8497100 8637220 8778580)) (n (quad 8921180 9065020 9210100 9356420) (quad 9503980 9652780 9802820 9954100))))) (n (n (n (n (quad 10106620 10260380 10415380 10571620) (quad 10729100 10887820 11047780 11208980)) (n (quad 11371420 11535100 11700020 11866180) (quad 12033580 12202220 12372100 12543220))) (n (n (quad 12715580 12889180 13064020 13240100) (quad 13417420 13595980 13775780 13956820)) (n (quad 14139100 14322620 14507380 14693380) (quad 14880620 15069100 15258820 15449780)))) (n (n (n (quad 15641980 15835420 16030100 16226020) (quad 16423180 16621580 16821220 17022100)) (n (quad 17224220 17427580 17632180 17838020) (quad 18045100 18253420 18462980 18673780))) (n (n (quad 18885820 19099100 19313620 19529380) (quad 19746380 19964620 20184100 20404820)) (n (quad 20626780 20849980 21074420 21300100) (quad 21527020 21755180 21984580 22215220))))))) (n (n (n (n (n (n (quad 22447100 22680220 22914580 23150180) (quad 23387020 23625100 23864420 24104980)) (n (quad 24346780 24589820 24834100 25079620) (quad 25326380 25574380 25823620 26074100))) (n (n (quad 26325820 26578780 26832980 27088420) (quad 27345100 27603020 27862180 28122580)) (n (quad 28384220 28647100 28911220 29176580) (quad 29443180 29711020 29980100 30250420)))) (n (n (n (quad 30521980 30794780 31068820 31344100) (quad 31620620 31898380 32177380 32457620)) (n (quad 32739100 33021820 33305780 33590980) (quad 33877420 34165100 34454020 34744180))) (n (n (quad 35035580 35328220 35622100 35917220) (quad 36213580 36511180 36810020 37110100)) (n (quad 37411420 37713980 38017780 38322820) (quad 38629100 38936620 39245380 39555380))))) (n (n (n (n (quad 39866620 40179100 40492820 40807780) (quad 41123980 41441420 41760100 42080020)) (n (quad 42401180 42723580 43047220 43372100) (quad 43698220 44025580 44354180 44684020))) (n (n (quad 45015100 45347420 45680980 46015780) (quad 46351820 46689100 47027620 47367380)) (n (quad 47708380 48050620 48394100 48738820) (quad 49084780 49431980 49780420 50130100)))) (n (n (n (quad 50481020 50833180 51186580 51541220) (quad 51897100 52254220 52612580 52972180)) (n (quad 53333020 53695100 54058420 54422980) (quad 54788780 55155820 55524100 55893620))) (n (n (quad 56264380 56636380 57009620 57384100) (quad 57759820 58136780 58514980 58894420)) (n (quad 59275100 59657020 60040180 60424580) (quad 60810220 61197100 61585220 61974580)))))) (n (n (n (n (n (quad 62365180 62757020 63150100 63544420) (quad 63939980 64336780 64734820 65134100)) (n (quad 65534620 65936380 66339380 66743620) (quad 67149100 67555820 67963780 68372980))) (n (n (quad 68783420 69195100 69608020 70022180) (quad 70437580 70854220 71272100 71691220)) (n (quad 72111580 72533180 72956020 73380100) (quad 73805420 74231980 74659780 75088820)))) (n (n (n (quad 75519100 75950620 76383380 76817380) (quad 77252620 77689100 78126820 78565780)) (n (quad 79005980 79447420 79890100 80334020) (quad 80779180 81225580 81673220 82122100))) (n (n (quad 82572220 83023580 83476180 83930020) (quad 84385100 84841420 85298980 85757780)) (n (quad 86217820 86679100 87141620 87605380) (quad 88070380 88536620 89004100 89472820))))) (n (n (n (n (quad 89942780 90413980 90886420 91360100) (quad 91835020 92311180 92788580 93267220)) (n (quad 93747100 94228220 94710580 95194180) (quad 95679020 96165100 96652420 97140980))) (n (n (quad 97630780 98121820 98614100 99107620) (quad 99602380 100098380 100595620 101094100)) (n (quad 101593820 102094780 102596980 103100420) (quad 103605100 104111020 104618180 105126580)))) (n (n (n (quad 105636220 106147100 106659220 107172580) (quad 107687180 108203020 108720100 109238420)) (n (quad 109757980 110278780 110800820 111324100) (quad 111848620 112374380 112901380 113429620))) (n (n (quad 113959100 114489820 115021780 115554980) (quad 116089420 116625100 117162020 117700180)) (n (quad 118239580 118780220 119322100 119865220) (quad 120409580 120955180 121502020 122050100))))))))
private theorem hpT_g2_1_b_4 : buildWUTables 69 30 = (pB_g2_1_b_4, pT_g2_1_b_4) := by decide +kernel
private def pTbl_g2_1_b (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 4 => (pB_g2_1_b_4, pT_g2_1_b_4)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g2_1_b_8_4 : statsWU 202 69 30 = (208940, 24574940, 9242340, 3406969440) := by decide +kernel
private def ivs_g2_1_b_8 : List AQInterval := [⟨4, 212, 10, 1049542, 1105766, 4782403715, 4148203758, 0⟩, ⟨4, 206, 9, 1105767, 1163285, 0, 0, 0⟩, ⟨4, 209, 9, 1163286, 1233463, 594637385, 53620077, 0⟩, ⟨4, 212, 9, 1233464, 1289038, 7518602936, 6963222168, 0⟩, ⟨4, 208, 8, 1289039, 1393529, 10498814526, 10027139223, 0⟩, ⟨4, 213, 8, 1393530, 1501788, 24254763215, 23761352162, 0⟩, ⟨4, 209, 7, 1501789, 1647004, 40602949146, 40181730161, 0⟩, ⟨4, 215, 7, 1647005, 1820851, 0, 0, 0⟩, ⟨4, 150, 0, 1820852, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_8 (i : Nat) : Bool := (i == 4)
private def pSt_g2_1_b_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (208940, 24574940, 9242340, 3406969440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_8 : checkProfileCanon false 8 2 1 ivs_g2_1_b_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_8) (mask := mask_g2_1_b_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_4.symm)
    (by intro i hi; unfold mask_g2_1_b_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_8_4.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_9_4 : statsWU 201 69 30 = (207700, 24324460, 9185920, 3356372480) := by decide +kernel
private def ivs_g2_1_b_9 : List AQInterval := [⟨4, 211, 9, 1180613, 1254895, 3674614375, 3124156407, 0⟩, ⟨4, 213, 9, 1254896, 1291719, 0, 0, 0⟩, ⟨4, 208, 8, 1291720, 1378790, 9922814526, 9451196391, 0⟩, ⟨4, 212, 8, 1378791, 1469354, 20374773405, 19885792872, 0⟩, ⟨4, 216, 8, 1469355, 1561225, 0, 0, 0⟩, ⟨4, 211, 7, 1561226, 1685070, 46082931180, 45654035803, 0⟩, ⟨4, 216, 7, 1685071, 1836673, 922949146, 505668401, 0⟩, ⟨4, 212, 6, 1836674, 2052538, 39815103121, 39455090420, 0⟩, ⟨4, 151, 0, 2052539, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_9 (i : Nat) : Bool := (i == 4)
private def pSt_g2_1_b_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (207700, 24324460, 9185920, 3356372480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_9 : checkProfileCanon false 9 2 1 ivs_g2_1_b_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_9) (mask := mask_g2_1_b_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_4.symm)
    (by intro i hi; unfold mask_g2_1_b_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_9_4.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_10_4 : statsWU 200 69 30 = (206460, 24075220, 9129500, 3306275240) := by decide +kernel
private def ivs_g2_1_b_10 : List AQInterval := [⟨4, 209, 8, 1311684, 1385373, 11722804197, 11246906799, 0⟩, ⟨4, 212, 8, 1385374, 1454599, 19078773405, 18589921500, 0⟩, ⟨4, 215, 8, 1454600, 1525034, 0, 0, 0⟩, ⟨4, 210, 7, 1525035, 1647374, 42274940148, 41849983011, 0⟩, ⟨4, 215, 7, 1647375, 1799008, 0, 0, 0⟩, ⟨4, 220, 7, 1799009, 1921384, 0, 0, 0⟩, ⟨4, 214, 6, 1921385, 2097831, 46231087694, 45864313686, 0⟩, ⟨4, 220, 6, 2097832, 2293109, 12039087694, 11675707242, 0⟩, ⟨4, 151, 0, 2293110, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_10 (i : Nat) : Bool := (i == 4)
private def pSt_g2_1_b_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (206460, 24075220, 9129500, 3306275240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_10 : checkProfileCanon false 10 2 1 ivs_g2_1_b_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_10) (mask := mask_g2_1_b_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_4.symm)
    (by intro i hi; unfold mask_g2_1_b_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_10_4.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_11_4 : statsWU 199 69 30 = (205220, 23827220, 9073080, 3256675240) := by decide +kernel
private def ivs_g2_1_b_11 : List AQInterval := [⟨4, 216, 8, 1442755, 1528965, 0, 0, 0⟩, ⟨4, 210, 7, 1528966, 1632118, 41350940148, 40926074718, 0⟩, ⟨4, 214, 7, 1632119, 1758253, 0, 0, 0⟩, ⟨4, 219, 7, 1758254, 1884091, 8350922245, 7922224574, 0⟩, ⟨4, 213, 6, 1884092, 2058912, 42315095395, 41951767347, 0⟩, ⟨4, 219, 6, 2058913, 2257692, 8123095395, 7763160903, 0⟩, ⟨4, 213, 5, 2257693, 2530139, 65587242941, 65280180909, 0⟩, ⟨4, 151, 0, 2530140, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_11 (i : Nat) : Bool := (i == 4)
private def pSt_g2_1_b_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (205220, 23827220, 9073080, 3256675240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_11 : checkProfileCanon false 11 2 1 ivs_g2_1_b_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_11) (mask := mask_g2_1_b_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_4.symm)
    (by intro i hi; unfold mask_g2_1_b_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_11_4.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_12_4 : statsWU 198 69 30 = (203980, 23580460, 9016660, 3207570000) := by decide +kernel
private def ivs_g2_1_b_12 : List AQInterval := [⟨4, 212, 7, 1573826, 1666072, 45418922245, 44986545575, 0⟩, ⟨4, 215, 7, 1666073, 1772221, 0, 0, 0⟩, ⟨4, 219, 7, 1772222, 1872170, 7126922245, 6698346056, 0⟩, ⟨4, 213, 6, 1872171, 2046980, 41683095395, 41319830073, 0⟩, ⟨4, 219, 6, 2046981, 2247221, 7595095395, 7235213307, 0⟩, ⟨4, 226, 6, 2247222, 2442178, 0, 0, 0⟩, ⟨4, 218, 5, 2442179, 2714938, 35827242941, 35523134589, 0⟩, ⟨4, 151, 0, 2714939, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_12 (i : Nat) : Bool := (i == 4)
private def pSt_g2_1_b_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (203980, 23580460, 9016660, 3207570000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_12 : checkProfileCanon false 12 2 1 ivs_g2_1_b_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_12) (mask := mask_g2_1_b_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_4.symm)
    (by intro i hi; unfold mask_g2_1_b_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_12_4.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_13_4 : statsWU 197 69 30 = (202740, 23334940, 8960240, 3158957040) := by decide +kernel
private def ivs_g2_1_b_13 : List AQInterval := [⟨4, 217, 7, 1704897, 1811901, 602940148, 182118957, 0⟩, ⟨4, 221, 7, 1811902, 1906979, 0, 0, 0⟩, ⟨4, 214, 6, 1906980, 2062190, 43991087694, 43624536006, 0⟩, ⟨4, 219, 6, 2062191, 2236437, 6963095395, 6603276033, 0⟩, ⟨4, 225, 6, 2236438, 2404451, 0, 0, 0⟩, ⟨4, 217, 5, 2404452, 2673112, 31783249370, 31482094698, 0⟩, ⟨4, 224, 5, 2673113, 2928160, 9791236534, 9487168676, 0⟩, ⟨4, 151, 0, 2928161, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_13 (i : Nat) : Bool := (i == 4)
private def pSt_g2_1_b_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (202740, 23334940, 8960240, 3158957040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_13 : checkProfileCanon false 13 2 1 ivs_g2_1_b_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_13) (mask := mask_g2_1_b_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_4.symm)
    (by intro i hi; unfold mask_g2_1_b_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_13_4.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_14_4 : statsWU 196 69 30 = (201500, 23090660, 8903820, 3110833880) := by decide +kernel
private def ivs_g2_1_b_14 : List AQInterval := [⟨4, 211, 6, 1835968, 1954180, 34143110870, 33786737468, 0⟩, ⟨4, 216, 6, 1954181, 2103566, 48739072375, 48365967805, 0⟩, ⟨4, 220, 6, 2103567, 2251361, 9271087694, 8907981966, 0⟩, ⟨4, 226, 6, 2251362, 2419671, 0, 0, 0⟩, ⟨4, 217, 5, 2419672, 2662560, 31375249370, 31074135192, 0⟩, ⟨4, 224, 5, 2662561, 2918849, 9299236534, 8995217507, 0⟩, ⟨4, 150, 0, 2918850, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_14 (i : Nat) : Bool := (i == 4)
private def pSt_g2_1_b_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (201500, 23090660, 8903820, 3110833880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_14 : checkProfileCanon false 14 2 1 ivs_g2_1_b_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_14) (mask := mask_g2_1_b_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_4.symm)
    (by intro i hi; unfold mask_g2_1_b_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_14_4.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_15_4 : statsWU 195 69 30 = (200260, 22847620, 8847400, 3063198040) := by decide +kernel
private def ivs_g2_1_b_15 : List AQInterval := [⟨4, 216, 6, 1967039, 2088276, 47295072375, 46922111122, 0⟩, ⟨4, 220, 6, 2088277, 2238766, 8275087694, 7912080819, 0⟩, ⟨4, 225, 6, 2238767, 2379983, 0, 0, 0⟩, ⟨4, 216, 5, 2379984, 2617756, 27411255819, 27113095321, 0⟩, ⟨4, 223, 5, 2617757, 2879643, 5167242941, 4866177594, 0⟩, ⟨4, 214, 4, 2879644, 3284236, 46535407235, 46295460832, 0⟩, ⟨4, 151, 0, 3284237, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_15 (i : Nat) : Bool := (i == 4)
private def pSt_g2_1_b_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (200260, 22847620, 8847400, 3063198040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_15 : checkProfileCanon false 15 2 1 ivs_g2_1_b_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_15) (mask := mask_g2_1_b_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_4.symm)
    (by intro i hi; unfold mask_g2_1_b_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_15_4.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_16_4 : statsWU 194 69 30 = (199020, 22605820, 8790980, 3016047040) := by decide +kernel
private def ivs_g2_1_b_16 : List AQInterval := [⟨4, 220, 6, 2098110, 2224979, 7139087694, 6776193567, 0⟩, ⟨4, 225, 6, 2224980, 2365760, 0, 0, 0⟩, ⟨4, 216, 5, 2365761, 2605325, 26919255819, 26621144152, 0⟩, ⟨4, 222, 5, 2605326, 2838837, 1123249370, 825137703, 0⟩, ⟨4, 230, 5, 2838838, 3093249, 0, 0, 0⟩, ⟨4, 219, 4, 3093250, 3508817, 25675402068, 25435474721, 0⟩, ⟨4, 151, 0, 3508818, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_16 (i : Nat) : Bool := (i == 4)
private def pSt_g2_1_b_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (199020, 22605820, 8790980, 3016047040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_16 : checkProfileCanon false 16 2 1 ivs_g2_1_b_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_16) (mask := mask_g2_1_b_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_4.symm)
    (by intro i hi; unfold mask_g2_1_b_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_16_4.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_17_4 : statsWU 193 69 30 = (197780, 22365260, 8734560, 2969378400) := by decide +kernel
private def ivs_g2_1_b_17 : List AQInterval := [⟨4, 225, 6, 2229181, 2349652, 0, 0, 0⟩, ⟨4, 215, 5, 2349653, 2556420, 23027262286, 22732104299, 0⟩, ⟨4, 221, 5, 2556421, 2791802, 0, 0, 0⟩, ⟨4, 228, 5, 2791803, 3019782, 0, 0, 0⟩, ⟨4, 217, 4, 3019783, 3372946, 57563391781, 57316215611, 0⟩, ⟨4, 225, 4, 3372947, 3763432, 8779391781, 8537057423, 0⟩, ⟨4, 152, 0, 3763433, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_17 (i : Nat) : Bool := (i == 4)
private def pSt_g2_1_b_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (197780, 22365260, 8734560, 2969378400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_17 : checkProfileCanon false 17 2 1 ivs_g2_1_b_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_17) (mask := mask_g2_1_b_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_4.symm)
    (by intro i hi; unfold mask_g2_1_b_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_17_4.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_18_4 : statsWU 192 69 30 = (196540, 22125940, 8678140, 2923189640) := by decide +kernel
private def ivs_g2_1_b_18 : List AQInterval := [⟨4, 216, 5, 2360252, 2577125, 25651255819, 25353270001, 0⟩, ⟨4, 222, 5, 2577126, 2815392, 0, 0, 0⟩, ⟨4, 229, 5, 2815393, 3038856, 0, 0, 0⟩, ⟨4, 217, 4, 3038857, 3361718, 57039391781, 56792267618, 0⟩, ⟨4, 225, 4, 3361719, 3753778, 8407391781, 8165094344, 0⟩, ⟨4, 151, 0, 3753779, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_18 (i : Nat) : Bool := (i == 4)
private def pSt_g2_1_b_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (196540, 22125940, 8678140, 2923189640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_18 : checkProfileCanon false 18 2 1 ivs_g2_1_b_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_18) (mask := mask_g2_1_b_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_4.symm)
    (by intro i hi; unfold mask_g2_1_b_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_18_4.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_19_4 : statsWU 191 69 30 = (195300, 21887860, 8621720, 2877478280) := by decide +kernel
private def ivs_g2_1_b_19 : List AQInterval := [⟨4, 219, 5, 2491323, 2663229, 33895236534, 33588776354, 0⟩, ⟨4, 224, 5, 2663230, 2864897, 5299236534, 4995614507, 0⟩, ⟨4, 213, 4, 2864898, 3143605, 80523391781, 80273936831, 0⟩, ⟨4, 220, 4, 3143606, 3514192, 28503396916, 28261143546, 0⟩, ⟨4, 228, 4, 3514193, 3868406, 0, 0, 0⟩, ⟨4, 150, 0, 3868407, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_19 (i : Nat) : Bool := (i == 4)
private def pSt_g2_1_b_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (195300, 21887860, 8621720, 2877478280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_19 : checkProfileCanon false 19 2 1 ivs_g2_1_b_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_19) (mask := mask_g2_1_b_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_4.symm)
    (by intro i hi; unfold mask_g2_1_b_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_19_4.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_20_4 : statsWU 190 69 30 = (194060, 21651020, 8565300, 2832241840) := by decide +kernel
private def ivs_g2_1_b_20 : List AQInterval := [⟨4, 223, 5, 2622394, 2821629, 1167242941, 866574594, 0⟩, ⟨4, 229, 5, 2821630, 3011673, 0, 0, 0⟩, ⟨4, 217, 4, 3011674, 3338058, 55723391781, 55476398231, 0⟩, ⟨4, 224, 4, 3338059, 3698869, 3703396916, 3463604946, 0⟩, ⟨4, 211, 3, 3698870, 3930000, 82487549614, 82300559438, 0⟩]
private def mask_g2_1_b_20 (i : Nat) : Bool := (i == 4)
private def pSt_g2_1_b_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (194060, 21651020, 8565300, 2832241840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_20 : checkProfileCanon false 20 2 1 ivs_g2_1_b_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_20) (mask := mask_g2_1_b_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_4.symm)
    (by intro i hi; unfold mask_g2_1_b_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_20_4.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_21_4 : statsWU 189 69 30 = (192820, 21415420, 8508880, 2787477840) := by decide +kernel
private def ivs_g2_1_b_21 : List AQInterval := [⟨4, 227, 5, 2753465, 2935055, 0, 0, 0⟩, ⟨4, 215, 4, 2935056, 3248300, 47975402068, 47733261446, 0⟩, ⟨4, 222, 4, 3248301, 3607607, 0, 0, 0⟩, ⟨4, 231, 4, 3607608, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_21 (i : Nat) : Bool := (i == 4)
private def pSt_g2_1_b_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (192820, 21415420, 8508880, 2787477840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_21 : checkProfileCanon false 21 2 1 ivs_g2_1_b_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_21) (mask := mask_g2_1_b_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_4.symm)
    (by intro i hi; unfold mask_g2_1_b_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_21_4.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_22_4 : statsWU 188 69 30 = (191580, 21181060, 8452460, 2743183800) := by decide +kernel
private def ivs_g2_1_b_22 : List AQInterval := [⟨4, 214, 4, 2884536, 3192481, 43843407235, 43603728013, 0⟩, ⟨4, 221, 4, 3192482, 3516347, 30119391781, 29874939428, 0⟩, ⟨4, 229, 4, 3516348, 3873298, 0, 0, 0⟩, ⟨4, 214, 3, 3873299, 3930000, 62379549614, 62194555157, 0⟩]
private def mask_g2_1_b_22 (i : Nat) : Bool := (i == 4)
private def pSt_g2_1_b_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (191580, 21181060, 8452460, 2743183800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_22 : checkProfileCanon false 22 2 1 ivs_g2_1_b_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_22) (mask := mask_g2_1_b_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_4.symm)
    (by intro i hi; unfold mask_g2_1_b_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_22_4.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_23_4 : statsWU 187 69 30 = (190340, 20947940, 8396040, 2699357240) := by decide +kernel
private def ivs_g2_1_b_23 : List AQInterval := [⟨4, 217, 4, 3015607, 3298319, 52983391781, 52736670176, 0⟩, ⟨4, 223, 4, 3298320, 3625826, 0, 0, 0⟩, ⟨4, 231, 4, 3625827, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_23 (i : Nat) : Bool := (i == 4)
private def pSt_g2_1_b_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (190340, 20947940, 8396040, 2699357240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_23 : checkProfileCanon false 23 2 1 ivs_g2_1_b_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_23) (mask := mask_g2_1_b_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_4.symm)
    (by intro i hi; unfold mask_g2_1_b_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_23_4.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_24_4 : statsWU 186 69 30 = (189100, 20716060, 8339620, 2655995680) := by decide +kernel
private def ivs_g2_1_b_24 : List AQInterval := [⟨4, 220, 4, 3146678, 3453011, 24947396916, 24705496479, 0⟩, ⟨4, 227, 4, 3453012, 3771943, 0, 0, 0⟩, ⟨4, 212, 3, 3771944, 3930000, 53703557365, 53522501148, 0⟩]
private def mask_g2_1_b_24 (i : Nat) : Bool := (i == 4)
private def pSt_g2_1_b_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (189100, 20716060, 8339620, 2655995680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_24 : checkProfileCanon false 24 2 1 ivs_g2_1_b_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_24) (mask := mask_g2_1_b_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_4.symm)
    (by intro i hi; unfold mask_g2_1_b_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_24_4.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_25_4 : statsWU 185 69 30 = (187860, 20485420, 8283200, 2613096640) := by decide +kernel
private def ivs_g2_1_b_25 : List AQInterval := [⟨4, 223, 4, 3277749, 3597820, 0, 0, 0⟩, ⟨4, 230, 4, 3597821, 3872335, 0, 0, 0⟩, ⟨4, 214, 3, 3872336, 3930000, 61219549614, 61034670287, 0⟩]
private def mask_g2_1_b_25 (i : Nat) : Bool := (i == 4)
private def pSt_g2_1_b_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (187860, 20485420, 8283200, 2613096640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_25 : checkProfileCanon false 25 2 1 ivs_g2_1_b_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_25) (mask := mask_g2_1_b_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_4.symm)
    (by intro i hi; unfold mask_g2_1_b_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_25_4.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_26_4 : statsWU 184 69 30 = (186620, 20256020, 8226780, 2570657640) := by decide +kernel
private def ivs_g2_1_b_26 : List AQInterval := [⟨4, 226, 4, 3408820, 3705721, 0, 0, 0⟩, ⟨4, 211, 3, 3705722, 3930000, 79935549614, 79748812724, 0⟩]
private def mask_g2_1_b_26 (i : Nat) : Bool := (i == 4)
private def pSt_g2_1_b_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (186620, 20256020, 8226780, 2570657640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_26 : checkProfileCanon false 26 2 1 ivs_g2_1_b_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_26) (mask := mask_g2_1_b_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_4.symm)
    (by intro i hi; unfold mask_g2_1_b_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_26_4.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_27_4 : statsWU 183 69 30 = (185380, 20027860, 8170360, 2528676200) := by decide +kernel
private def ivs_g2_1_b_27 : List AQInterval := [⟨4, 229, 4, 3539891, 3804652, 0, 0, 0⟩, ⟨4, 213, 3, 3804653, 3930000, 56335553484, 56152695284, 0⟩]
private def mask_g2_1_b_27 (i : Nat) : Bool := (i == 4)
private def pSt_g2_1_b_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (185380, 20027860, 8170360, 2528676200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_27 : checkProfileCanon false 27 2 1 ivs_g2_1_b_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_27) (mask := mask_g2_1_b_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_4.symm)
    (by intro i hi; unfold mask_g2_1_b_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_27_4.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_28_4 : statsWU 182 69 30 = (184140, 19800940, 8113940, 2487149840) := by decide +kernel
private def ivs_g2_1_b_28 : List AQInterval := [⟨4, 210, 3, 3670962, 3930000, 74891553484, 74706853601, 0⟩]
private def mask_g2_1_b_28 (i : Nat) : Bool := (i == 4)
private def pSt_g2_1_b_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (184140, 19800940, 8113940, 2487149840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_28 : checkProfileCanon false 28 2 1 ivs_g2_1_b_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_28) (mask := mask_g2_1_b_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_4.symm)
    (by intro i hi; unfold mask_g2_1_b_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_28_4.symm)
    (by decide +kernel)

theorem groupLo_2_1_b_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 2 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g2_1_b_8, hpr_g2_1_b_8⟩
  | 9 => exact ⟨ivs_g2_1_b_9, hpr_g2_1_b_9⟩
  | 10 => exact ⟨ivs_g2_1_b_10, hpr_g2_1_b_10⟩
  | 11 => exact ⟨ivs_g2_1_b_11, hpr_g2_1_b_11⟩
  | 12 => exact ⟨ivs_g2_1_b_12, hpr_g2_1_b_12⟩
  | 13 => exact ⟨ivs_g2_1_b_13, hpr_g2_1_b_13⟩
  | 14 => exact ⟨ivs_g2_1_b_14, hpr_g2_1_b_14⟩
  | 15 => exact ⟨ivs_g2_1_b_15, hpr_g2_1_b_15⟩
  | 16 => exact ⟨ivs_g2_1_b_16, hpr_g2_1_b_16⟩
  | 17 => exact ⟨ivs_g2_1_b_17, hpr_g2_1_b_17⟩
  | 18 => exact ⟨ivs_g2_1_b_18, hpr_g2_1_b_18⟩
  | 19 => exact ⟨ivs_g2_1_b_19, hpr_g2_1_b_19⟩
  | 20 => exact ⟨ivs_g2_1_b_20, hpr_g2_1_b_20⟩
  | 21 => exact ⟨ivs_g2_1_b_21, hpr_g2_1_b_21⟩
  | 22 => exact ⟨ivs_g2_1_b_22, hpr_g2_1_b_22⟩
  | 23 => exact ⟨ivs_g2_1_b_23, hpr_g2_1_b_23⟩
  | 24 => exact ⟨ivs_g2_1_b_24, hpr_g2_1_b_24⟩
  | 25 => exact ⟨ivs_g2_1_b_25, hpr_g2_1_b_25⟩
  | 26 => exact ⟨ivs_g2_1_b_26, hpr_g2_1_b_26⟩
  | 27 => exact ⟨ivs_g2_1_b_27, hpr_g2_1_b_27⟩
  | 28 => exact ⟨ivs_g2_1_b_28, hpr_g2_1_b_28⟩
  | _ + 29 => omega

end Koala7000.Anchor25QCert
