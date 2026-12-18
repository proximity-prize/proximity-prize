import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def pB_g2_1_b_4 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1239)) (.node (.leaf 2507) (.leaf 3812))) (.node (.node (.leaf 6344) (.leaf 8939)) (.node (.leaf 11598) (.leaf 15476)))) (.node (.node (.node (.leaf 19442) (.leaf 23502)) (.node (.leaf 28765) (.leaf 34143))) (.node (.node (.leaf 39638) (.leaf 46321)) (.node (.leaf 53140) (.leaf 60099))))) (.node (.node (.node (.node (.leaf 68226) (.leaf 76509)) (.node (.leaf 84951) (.leaf 94539))) (.node (.node (.leaf 104300) (.leaf 114236)) (.node (.leaf 125293) (.leaf 136537)))) (.node (.node (.node (.leaf 147969) (.leaf 160494)) (.node (.leaf 173217) (.leaf 186138))) (.node (.node (.leaf 200121) (.leaf 214310)) (.node (.leaf 228704) (.leaf 244126)))))) (.node (.node (.node (.node (.node (.leaf 259760) (.leaf 275604)) (.node (.leaf 292442) (.leaf 309496))) (.node (.node (.leaf 326766) (.leaf 344993)) (.node (.leaf 363442) (.leaf 382109)))) (.node (.node (.node (.leaf 401699) (.leaf 421512)) (.node (.leaf 441549) (.leaf 462469))) (.node (.node (.leaf 483618) (.leaf 504990)) (.node (.leaf 527211) (.leaf 549659))))) (.node (.node (.node (.node (.leaf 572336) (.leaf 595819)) (.node (.leaf 619535) (.leaf 643477))) (.node (.node (.leaf 668191) (.leaf 693135)) (.node (.leaf 718311) (.leaf 744216)))) (.node (.node (.node (.leaf 770357) (.leaf 796727)) (.node (.leaf 823792) (.leaf 851090))) (.node (.node (.leaf 878623) (.leaf 906808)) (.node (.leaf 935232) (.leaf 963888))))))) (.node (.node (.node (.node (.node (.node (.leaf 993162) (.leaf 1022672)) (.node (.leaf 1052420) (.leaf 1082743))) (.node (.node (.leaf 1113308) (.leaf 1144108)) (.node (.leaf 1175449) (.leaf 1207029)))) (.node (.node (.node (.leaf 1238850) (.leaf 1271169)) (.node (.leaf 1303733) (.leaf 1336535))) (.node (.node (.leaf 1369801) (.leaf 1403309)) (.node (.leaf 1437061) (.leaf 1471234))))) (.node (.node (.node (.node (.leaf 1505655) (.leaf 1540317)) (.node (.leaf 1575366) (.leaf 1610660))) (.node (.node (.leaf 1646201) (.leaf 1682086)) (.node (.leaf 1718222) (.leaf 1754602)))) (.node (.node (.node (.leaf 1791292) (.leaf 1828230)) (.node (.leaf 1865418) (.leaf 1902873))) (.node (.node (.leaf 1940582) (.leaf 1978538)) (.node (.leaf 2016727) (.leaf 2055168)))))) (.node (.node (.node (.node (.node (.leaf 2093822) (.leaf 2132707)) (.node (.leaf 2171811) (.leaf 2211126))) (.node (.node (.leaf 2250639) (.leaf 2290370)) (.node (.leaf 2330279) (.leaf 2370385)))) (.node (.node (.node (.leaf 2410677) (.leaf 2451146)) (.node (.leaf 2491780) (.leaf 2532600))) (.node (.node (.leaf 2573565) (.leaf 2614695)) (.node (.leaf 2655980) (.leaf 2697410))))) (.node (.node (.node (.node (.leaf 2738975) (.leaf 2780666)) (.node (.leaf 2822474) (.leaf 2864390))) (.node (.node (.leaf 2906406) (.leaf 2948514)) (.node (.leaf 2990706) (.leaf 3032975)))) (.node (.node (.node (.leaf 3075314) (.leaf 3117716)) (.node (.leaf 3160175) (.leaf 3202685))) (.node (.node (.leaf 3245240) (.leaf 3287835)) (.node (.leaf 3330465) (.leaf 3373125)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3415811) (.leaf 3458519)) (.node (.leaf 3501245) (.leaf 3543986))) (.node (.node (.leaf 3586739) (.leaf 3629501)) (.node (.leaf 3672270) (.leaf 3715044)))) (.node (.node (.node (.leaf 3757821) (.leaf 3800600)) (.node (.leaf 3843380) (.leaf 3886160))) (.node (.node (.leaf 3928940) (.leaf 3971720)) (.node (.leaf 4014500) (.leaf 4057280))))) (.node (.node (.node (.node (.leaf 4100060) (.leaf 4142840)) (.node (.leaf 4185620) (.leaf 4228400))) (.node (.node (.leaf 4271180) (.leaf 4313960)) (.node (.leaf 4356740) (.leaf 4399520)))) (.node (.node (.node (.leaf 4442300) (.leaf 4485080)) (.node (.leaf 4527860) (.leaf 4570640))) (.node (.node (.leaf 4613420) (.leaf 4656200)) (.node (.leaf 4698980) (.leaf 4741760)))))) (.node (.node (.node (.node (.node (.leaf 4784540) (.leaf 4827320)) (.node (.leaf 4870100) (.leaf 4912880))) (.node (.node (.leaf 4955660) (.leaf 4998440)) (.node (.leaf 5041220) (.leaf 5084000)))) (.node (.node (.node (.leaf 5126780) (.leaf 5169560)) (.node (.leaf 5212340) (.leaf 5255120))) (.node (.node (.leaf 5297900) (.leaf 5340680)) (.node (.leaf 5383460) (.leaf 5426240))))) (.node (.node (.node (.node (.leaf 5469020) (.leaf 5511800)) (.node (.leaf 5554580) (.leaf 5597360))) (.node (.node (.leaf 5640140) (.leaf 5682920)) (.node (.leaf 5725700) (.leaf 5768480)))) (.node (.node (.node (.leaf 5811260) (.leaf 5854040)) (.node (.leaf 5896820) (.leaf 5939600))) (.node (.node (.leaf 5982380) (.leaf 6025160)) (.node (.leaf 6067940) (.leaf 6110720))))))) (.node (.node (.node (.node (.node (.node (.leaf 6153500) (.leaf 6196280)) (.node (.leaf 6239060) (.leaf 6281840))) (.node (.node (.leaf 6324620) (.leaf 6367400)) (.node (.leaf 6410180) (.leaf 6452960)))) (.node (.node (.node (.leaf 6495740) (.leaf 6538520)) (.node (.leaf 6581300) (.leaf 6624080))) (.node (.node (.leaf 6666860) (.leaf 6709640)) (.node (.leaf 6752420) (.leaf 6795200))))) (.node (.node (.node (.node (.leaf 6837980) (.leaf 6880760)) (.node (.leaf 6923540) (.leaf 6966320))) (.node (.node (.leaf 7009100) (.leaf 7051880)) (.node (.leaf 7094660) (.leaf 7137440)))) (.node (.node (.node (.leaf 7180220) (.leaf 7223000)) (.node (.leaf 7265780) (.leaf 7308560))) (.node (.node (.leaf 7351340) (.leaf 7394120)) (.node (.leaf 7436900) (.leaf 7479680)))))) (.node (.node (.node (.node (.node (.leaf 7522460) (.leaf 7565240)) (.node (.leaf 7608020) (.leaf 7650800))) (.node (.node (.leaf 7693580) (.leaf 7736360)) (.node (.leaf 7779140) (.leaf 7821920)))) (.node (.node (.node (.leaf 7864700) (.leaf 7907480)) (.node (.leaf 7950260) (.leaf 7993040))) (.node (.node (.leaf 8035820) (.leaf 8078600)) (.node (.leaf 8121380) (.leaf 8164160))))) (.node (.node (.node (.node (.leaf 8206940) (.leaf 8249720)) (.node (.leaf 8292500) (.leaf 8335280))) (.node (.node (.leaf 8378060) (.leaf 8420840)) (.node (.leaf 8463620) (.leaf 8506400)))) (.node (.node (.node (.leaf 8549180) (.leaf 8591960)) (.node (.leaf 8634740) (.leaf 8677520))) (.node (.node (.leaf 8720300) (.leaf 8763080)) (.node (.leaf 8805860) (.leaf 8848640))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 8891420) (.leaf 8934200)) (.node (.leaf 8976980) (.leaf 9019760))) (.node (.node (.leaf 9062540) (.leaf 9105320)) (.node (.leaf 9148100) (.leaf 9190880)))) (.node (.node (.node (.leaf 9233660) (.leaf 9276440)) (.node (.leaf 9319220) (.leaf 9362000))) (.node (.node (.leaf 9404780) (.leaf 9447560)) (.node (.leaf 9490340) (.leaf 9533120))))) (.node (.node (.node (.node (.leaf 9575900) (.leaf 9618680)) (.node (.leaf 9661460) (.leaf 9704240))) (.node (.node (.leaf 9747020) (.leaf 9789800)) (.node (.leaf 9832580) (.leaf 9875360)))) (.node (.node (.node (.leaf 9918140) (.leaf 9960920)) (.node (.leaf 10003700) (.leaf 10046480))) (.node (.node (.leaf 10089260) (.leaf 10132040)) (.node (.leaf 10174820) (.leaf 10217600)))))) (.node (.node (.node (.node (.node (.leaf 10260380) (.leaf 10303160)) (.node (.leaf 10345940) (.leaf 10388720))) (.node (.node (.leaf 10431500) (.leaf 10474280)) (.node (.leaf 10517060) (.leaf 10559840)))) (.node (.node (.node (.leaf 10602620) (.leaf 10645400)) (.node (.leaf 10688180) (.leaf 10730960))) (.node (.node (.leaf 10773740) (.leaf 10816520)) (.node (.leaf 10859300) (.leaf 10902080))))) (.node (.node (.node (.node (.leaf 10944860) (.leaf 10987640)) (.node (.leaf 11030420) (.leaf 11073200))) (.node (.node (.leaf 11115980) (.leaf 11158760)) (.node (.leaf 11201540) (.leaf 11244320)))) (.node (.node (.node (.leaf 11287100) (.leaf 11329880)) (.node (.leaf 11372660) (.leaf 11415440))) (.node (.node (.leaf 11458220) (.leaf 11501000)) (.node (.leaf 11543780) (.leaf 11586560))))))) (.node (.node (.node (.node (.node (.node (.leaf 11629340) (.leaf 11672120)) (.node (.leaf 11714900) (.leaf 11757680))) (.node (.node (.leaf 11800460) (.leaf 11843240)) (.node (.leaf 11886020) (.leaf 11928800)))) (.node (.node (.node (.leaf 11971580) (.leaf 12014360)) (.node (.leaf 12057140) (.leaf 12099920))) (.node (.node (.leaf 12142700) (.leaf 12185480)) (.node (.leaf 12228260) (.leaf 12271040))))) (.node (.node (.node (.node (.leaf 12313820) (.leaf 12356600)) (.node (.leaf 12399380) (.leaf 12442160))) (.node (.node (.leaf 12484940) (.leaf 12527720)) (.node (.leaf 12570500) (.leaf 12613280)))) (.node (.node (.node (.leaf 12656060) (.leaf 12698840)) (.node (.leaf 12741620) (.leaf 12784400))) (.node (.node (.leaf 12827180) (.leaf 12869960)) (.node (.leaf 12912740) (.leaf 12955520)))))) (.node (.node (.node (.node (.node (.leaf 12998300) (.leaf 13041080)) (.node (.leaf 13083860) (.leaf 13126640))) (.node (.node (.leaf 13169420) (.leaf 13212200)) (.node (.leaf 13254980) (.leaf 13297760)))) (.node (.node (.node (.leaf 13340540) (.leaf 13383320)) (.node (.leaf 13426100) (.leaf 13468880))) (.node (.node (.leaf 13511660) (.leaf 13554440)) (.node (.leaf 13597220) (.leaf 13640000))))) (.node (.node (.node (.node (.leaf 13682780) (.leaf 13725560)) (.node (.leaf 13768340) (.leaf 13811120))) (.node (.node (.leaf 13853900) (.leaf 13896680)) (.node (.leaf 13939460) (.leaf 13982240)))) (.node (.node (.node (.leaf 14025020) (.leaf 14067800)) (.node (.leaf 14110580) (.leaf 14153360))) (.node (.node (.leaf 14196140) (.leaf 14238920)) (.node (.leaf 14281700) (.leaf 14324480)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 14367260) (.leaf 14410040)) (.node (.leaf 14452820) (.leaf 14495600))) (.node (.node (.leaf 14538380) (.leaf 14581160)) (.node (.leaf 14623940) (.leaf 14666720)))) (.node (.node (.node (.leaf 14709500) (.leaf 14752280)) (.node (.leaf 14795060) (.leaf 14837840))) (.node (.node (.leaf 14880620) (.leaf 14923400)) (.node (.leaf 14966180) (.leaf 15008960))))) (.node (.node (.node (.node (.leaf 15051740) (.leaf 15094520)) (.node (.leaf 15137300) (.leaf 15180080))) (.node (.node (.leaf 15222860) (.leaf 15265640)) (.node (.leaf 15308420) (.leaf 15351200)))) (.node (.node (.node (.leaf 15393980) (.leaf 15436760)) (.node (.leaf 15479540) (.leaf 15522320))) (.node (.node (.leaf 15565100) (.leaf 15607880)) (.node (.leaf 15650660) (.leaf 15693440)))))) (.node (.node (.node (.node (.node (.leaf 15736220) (.leaf 15779000)) (.node (.leaf 15821780) (.leaf 15864560))) (.node (.node (.leaf 15907340) (.leaf 15950120)) (.node (.leaf 15992900) (.leaf 16035680)))) (.node (.node (.node (.leaf 16078460) (.leaf 16121240)) (.node (.leaf 16164020) (.leaf 16206800))) (.node (.node (.leaf 16249580) (.leaf 16292360)) (.node (.leaf 16335140) (.leaf 16377920))))) (.node (.node (.node (.node (.leaf 16420700) (.leaf 16463480)) (.node (.leaf 16506260) (.leaf 16549040))) (.node (.node (.leaf 16591820) (.leaf 16634600)) (.node (.leaf 16677380) (.leaf 16720160)))) (.node (.node (.node (.leaf 16762940) (.leaf 16805720)) (.node (.leaf 16848500) (.leaf 16891280))) (.node (.node (.leaf 16934060) (.leaf 16976840)) (.node (.leaf 17019620) (.leaf 17062400))))))) (.node (.node (.node (.node (.node (.node (.leaf 17105180) (.leaf 17147960)) (.node (.leaf 17190740) (.leaf 17233520))) (.node (.node (.leaf 17276300) (.leaf 17319080)) (.node (.leaf 17361860) (.leaf 17404640)))) (.node (.node (.node (.leaf 17447420) (.leaf 17490200)) (.node (.leaf 17532980) (.leaf 17575760))) (.node (.node (.leaf 17618540) (.leaf 17661320)) (.node (.leaf 17704100) (.leaf 17746880))))) (.node (.node (.node (.node (.leaf 17789660) (.leaf 17832440)) (.node (.leaf 17875220) (.leaf 17918000))) (.node (.node (.leaf 17960780) (.leaf 18003560)) (.node (.leaf 18046340) (.leaf 18089120)))) (.node (.node (.node (.leaf 18131900) (.leaf 18174680)) (.node (.leaf 18217460) (.leaf 18260240))) (.node (.node (.leaf 18303020) (.leaf 18345800)) (.node (.leaf 18388580) (.leaf 18431360)))))) (.node (.node (.node (.node (.node (.leaf 18474140) (.leaf 18516920)) (.node (.leaf 18559700) (.leaf 18602480))) (.node (.node (.leaf 18645260) (.leaf 18688040)) (.node (.leaf 18730820) (.leaf 18773600)))) (.node (.node (.node (.leaf 18816380) (.leaf 18859160)) (.node (.leaf 18901940) (.leaf 18944720))) (.node (.node (.leaf 18987500) (.leaf 19030280)) (.node (.leaf 19073060) (.leaf 19115840))))) (.node (.node (.node (.node (.leaf 19158620) (.leaf 19201400)) (.node (.leaf 19244180) (.leaf 19286960))) (.node (.node (.leaf 19329740) (.leaf 19372520)) (.node (.leaf 19415300) (.leaf 19458080)))) (.node (.node (.node (.leaf 19500860) (.leaf 19543640)) (.node (.leaf 19586420) (.leaf 19629200))) (.node (.node (.leaf 19671980) (.leaf 19714760)) (.node (.leaf 19757540) (.leaf 19800320))))))))))
private def pT_g2_1_b_4 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19568) (.leaf 21942)) (.node (.leaf 24523) (.leaf 27323))) (.node (.node (.leaf 30351) (.leaf 33620)) (.node (.leaf 37139) (.leaf 40921)))) (.node (.node (.node (.leaf 44975) (.leaf 49315)) (.node (.leaf 53949) (.leaf 58892))) (.node (.node (.leaf 64152) (.leaf 69744)) (.node (.leaf 75676) (.leaf 81964))))) (.node (.node (.node (.node (.leaf 88615) (.leaf 95646)) (.node (.leaf 103064) (.leaf 110885))) (.node (.node (.leaf 119117) (.leaf 127776)) (.node (.leaf 136869) (.leaf 146413)))) (.node (.node (.node (.leaf 156415) (.leaf 166891)) (.node (.leaf 177849) (.leaf 189305))) (.node (.node (.leaf 201266) (.leaf 213749)) (.node (.leaf 226761) (.leaf 240318))))))) (.node (.node (.node (.node (.node (.node (.leaf 254428) (.leaf 269107)) (.node (.leaf 284362) (.leaf 300210))) (.node (.node (.leaf 316658) (.leaf 333722)) (.node (.leaf 351410) (.leaf 369738)))) (.node (.node (.node (.leaf 388713) (.leaf 408352)) (.node (.leaf 428662) (.leaf 449659))) (.node (.node (.leaf 471351) (.leaf 493754)) (.node (.leaf 516875) (.leaf 540731))))) (.node (.node (.node (.node (.leaf 565329) (.leaf 590685)) (.node (.leaf 616807) (.leaf 643711))) (.node (.node (.leaf 671404) (.leaf 699903)) (.node (.leaf 729215) (.leaf 759356)))) (.node (.node (.node (.leaf 790334) (.leaf 822165)) (.node (.leaf 854856) (.leaf 888424))) (.node (.node (.leaf 922876) (.leaf 958228)) (.node (.leaf 994488) (.leaf 1031671)))))) (.node (.node (.node (.node (.node (.leaf 1069785) (.leaf 1108845)) (.node (.leaf 1148859) (.leaf 1189841))) (.node (.node (.leaf 1231800) (.leaf 1274749)) (.node (.leaf 1318697) (.leaf 1363657)))) (.node (.node (.node (.leaf 1409638) (.leaf 1456652)) (.node (.leaf 1504709) (.leaf 1553820))) (.node (.node (.leaf 1603995) (.leaf 1655245)) (.node (.leaf 1707580) (.leaf 1761010))))) (.node (.node (.node (.node (.leaf 1815545) (.leaf 1871194)) (.node (.leaf 1927966) (.leaf 1985870))) (.node (.node (.leaf 2044914) (.leaf 2105106)) (.node (.leaf 2166454) (.leaf 2228965)))) (.node (.node (.node (.leaf 2292646) (.leaf 2357504)) (.node (.leaf 2423545) (.leaf 2490775))) (.node (.node (.leaf 2559200) (.leaf 2628825)) (.node (.leaf 2699655) (.leaf 2771695)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2844949) (.leaf 2919421)) (.node (.leaf 2995115) (.leaf 3072034))) (.node (.node (.leaf 3150181) (.leaf 3229559)) (.node (.leaf 3310170) (.leaf 3392016)))) (.node (.node (.node (.leaf 3475099) (.leaf 3559420)) (.node (.leaf 3644980) (.leaf 3731780))) (.node (.node (.leaf 3819820) (.leaf 3909100)) (.node (.leaf 3999620) (.leaf 4091380))))) (.node (.node (.node (.node (.leaf 4184380) (.leaf 4278620)) (.node (.leaf 4374100) (.leaf 4470820))) (.node (.node (.leaf 4568780) (.leaf 4667980)) (.node (.leaf 4768420) (.leaf 4870100)))) (.node (.node (.node (.leaf 4973020) (.leaf 5077180)) (.node (.leaf 5182580) (.leaf 5289220))) (.node (.node (.leaf 5397100) (.leaf 5506220)) (.node (.leaf 5616580) (.leaf 5728180)))))) (.node (.node (.node (.node (.node (.leaf 5841020) (.leaf 5955100)) (.node (.leaf 6070420) (.leaf 6186980))) (.node (.node (.leaf 6304780) (.leaf 6423820)) (.node (.leaf 6544100) (.leaf 6665620)))) (.node (.node (.node (.leaf 6788380) (.leaf 6912380)) (.node (.leaf 7037620) (.leaf 7164100))) (.node (.node (.leaf 7291820) (.leaf 7420780)) (.node (.leaf 7550980) (.leaf 7682420))))) (.node (.node (.node (.node (.leaf 7815100) (.leaf 7949020)) (.node (.leaf 8084180) (.leaf 8220580))) (.node (.node (.leaf 8358220) (.leaf 8497100)) (.node (.leaf 8637220) (.leaf 8778580)))) (.node (.node (.node (.leaf 8921180) (.leaf 9065020)) (.node (.leaf 9210100) (.leaf 9356420))) (.node (.node (.leaf 9503980) (.leaf 9652780)) (.node (.leaf 9802820) (.leaf 9954100))))))) (.node (.node (.node (.node (.node (.node (.leaf 10106620) (.leaf 10260380)) (.node (.leaf 10415380) (.leaf 10571620))) (.node (.node (.leaf 10729100) (.leaf 10887820)) (.node (.leaf 11047780) (.leaf 11208980)))) (.node (.node (.node (.leaf 11371420) (.leaf 11535100)) (.node (.leaf 11700020) (.leaf 11866180))) (.node (.node (.leaf 12033580) (.leaf 12202220)) (.node (.leaf 12372100) (.leaf 12543220))))) (.node (.node (.node (.node (.leaf 12715580) (.leaf 12889180)) (.node (.leaf 13064020) (.leaf 13240100))) (.node (.node (.leaf 13417420) (.leaf 13595980)) (.node (.leaf 13775780) (.leaf 13956820)))) (.node (.node (.node (.leaf 14139100) (.leaf 14322620)) (.node (.leaf 14507380) (.leaf 14693380))) (.node (.node (.leaf 14880620) (.leaf 15069100)) (.node (.leaf 15258820) (.leaf 15449780)))))) (.node (.node (.node (.node (.node (.leaf 15641980) (.leaf 15835420)) (.node (.leaf 16030100) (.leaf 16226020))) (.node (.node (.leaf 16423180) (.leaf 16621580)) (.node (.leaf 16821220) (.leaf 17022100)))) (.node (.node (.node (.leaf 17224220) (.leaf 17427580)) (.node (.leaf 17632180) (.leaf 17838020))) (.node (.node (.leaf 18045100) (.leaf 18253420)) (.node (.leaf 18462980) (.leaf 18673780))))) (.node (.node (.node (.node (.leaf 18885820) (.leaf 19099100)) (.node (.leaf 19313620) (.leaf 19529380))) (.node (.node (.leaf 19746380) (.leaf 19964620)) (.node (.leaf 20184100) (.leaf 20404820)))) (.node (.node (.node (.leaf 20626780) (.leaf 20849980)) (.node (.leaf 21074420) (.leaf 21300100))) (.node (.node (.leaf 21527020) (.leaf 21755180)) (.node (.leaf 21984580) (.leaf 22215220))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 22447100) (.leaf 22680220)) (.node (.leaf 22914580) (.leaf 23150180))) (.node (.node (.leaf 23387020) (.leaf 23625100)) (.node (.leaf 23864420) (.leaf 24104980)))) (.node (.node (.node (.leaf 24346780) (.leaf 24589820)) (.node (.leaf 24834100) (.leaf 25079620))) (.node (.node (.leaf 25326380) (.leaf 25574380)) (.node (.leaf 25823620) (.leaf 26074100))))) (.node (.node (.node (.node (.leaf 26325820) (.leaf 26578780)) (.node (.leaf 26832980) (.leaf 27088420))) (.node (.node (.leaf 27345100) (.leaf 27603020)) (.node (.leaf 27862180) (.leaf 28122580)))) (.node (.node (.node (.leaf 28384220) (.leaf 28647100)) (.node (.leaf 28911220) (.leaf 29176580))) (.node (.node (.leaf 29443180) (.leaf 29711020)) (.node (.leaf 29980100) (.leaf 30250420)))))) (.node (.node (.node (.node (.node (.leaf 30521980) (.leaf 30794780)) (.node (.leaf 31068820) (.leaf 31344100))) (.node (.node (.leaf 31620620) (.leaf 31898380)) (.node (.leaf 32177380) (.leaf 32457620)))) (.node (.node (.node (.leaf 32739100) (.leaf 33021820)) (.node (.leaf 33305780) (.leaf 33590980))) (.node (.node (.leaf 33877420) (.leaf 34165100)) (.node (.leaf 34454020) (.leaf 34744180))))) (.node (.node (.node (.node (.leaf 35035580) (.leaf 35328220)) (.node (.leaf 35622100) (.leaf 35917220))) (.node (.node (.leaf 36213580) (.leaf 36511180)) (.node (.leaf 36810020) (.leaf 37110100)))) (.node (.node (.node (.leaf 37411420) (.leaf 37713980)) (.node (.leaf 38017780) (.leaf 38322820))) (.node (.node (.leaf 38629100) (.leaf 38936620)) (.node (.leaf 39245380) (.leaf 39555380))))))) (.node (.node (.node (.node (.node (.node (.leaf 39866620) (.leaf 40179100)) (.node (.leaf 40492820) (.leaf 40807780))) (.node (.node (.leaf 41123980) (.leaf 41441420)) (.node (.leaf 41760100) (.leaf 42080020)))) (.node (.node (.node (.leaf 42401180) (.leaf 42723580)) (.node (.leaf 43047220) (.leaf 43372100))) (.node (.node (.leaf 43698220) (.leaf 44025580)) (.node (.leaf 44354180) (.leaf 44684020))))) (.node (.node (.node (.node (.leaf 45015100) (.leaf 45347420)) (.node (.leaf 45680980) (.leaf 46015780))) (.node (.node (.leaf 46351820) (.leaf 46689100)) (.node (.leaf 47027620) (.leaf 47367380)))) (.node (.node (.node (.leaf 47708380) (.leaf 48050620)) (.node (.leaf 48394100) (.leaf 48738820))) (.node (.node (.leaf 49084780) (.leaf 49431980)) (.node (.leaf 49780420) (.leaf 50130100)))))) (.node (.node (.node (.node (.node (.leaf 50481020) (.leaf 50833180)) (.node (.leaf 51186580) (.leaf 51541220))) (.node (.node (.leaf 51897100) (.leaf 52254220)) (.node (.leaf 52612580) (.leaf 52972180)))) (.node (.node (.node (.leaf 53333020) (.leaf 53695100)) (.node (.leaf 54058420) (.leaf 54422980))) (.node (.node (.leaf 54788780) (.leaf 55155820)) (.node (.leaf 55524100) (.leaf 55893620))))) (.node (.node (.node (.node (.leaf 56264380) (.leaf 56636380)) (.node (.leaf 57009620) (.leaf 57384100))) (.node (.node (.leaf 57759820) (.leaf 58136780)) (.node (.leaf 58514980) (.leaf 58894420)))) (.node (.node (.node (.leaf 59275100) (.leaf 59657020)) (.node (.leaf 60040180) (.leaf 60424580))) (.node (.node (.leaf 60810220) (.leaf 61197100)) (.node (.leaf 61585220) (.leaf 61974580)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 62365180) (.leaf 62757020)) (.node (.leaf 63150100) (.leaf 63544420))) (.node (.node (.leaf 63939980) (.leaf 64336780)) (.node (.leaf 64734820) (.leaf 65134100)))) (.node (.node (.node (.leaf 65534620) (.leaf 65936380)) (.node (.leaf 66339380) (.leaf 66743620))) (.node (.node (.leaf 67149100) (.leaf 67555820)) (.node (.leaf 67963780) (.leaf 68372980))))) (.node (.node (.node (.node (.leaf 68783420) (.leaf 69195100)) (.node (.leaf 69608020) (.leaf 70022180))) (.node (.node (.leaf 70437580) (.leaf 70854220)) (.node (.leaf 71272100) (.leaf 71691220)))) (.node (.node (.node (.leaf 72111580) (.leaf 72533180)) (.node (.leaf 72956020) (.leaf 73380100))) (.node (.node (.leaf 73805420) (.leaf 74231980)) (.node (.leaf 74659780) (.leaf 75088820)))))) (.node (.node (.node (.node (.node (.leaf 75519100) (.leaf 75950620)) (.node (.leaf 76383380) (.leaf 76817380))) (.node (.node (.leaf 77252620) (.leaf 77689100)) (.node (.leaf 78126820) (.leaf 78565780)))) (.node (.node (.node (.leaf 79005980) (.leaf 79447420)) (.node (.leaf 79890100) (.leaf 80334020))) (.node (.node (.leaf 80779180) (.leaf 81225580)) (.node (.leaf 81673220) (.leaf 82122100))))) (.node (.node (.node (.node (.leaf 82572220) (.leaf 83023580)) (.node (.leaf 83476180) (.leaf 83930020))) (.node (.node (.leaf 84385100) (.leaf 84841420)) (.node (.leaf 85298980) (.leaf 85757780)))) (.node (.node (.node (.leaf 86217820) (.leaf 86679100)) (.node (.leaf 87141620) (.leaf 87605380))) (.node (.node (.leaf 88070380) (.leaf 88536620)) (.node (.leaf 89004100) (.leaf 89472820))))))) (.node (.node (.node (.node (.node (.node (.leaf 89942780) (.leaf 90413980)) (.node (.leaf 90886420) (.leaf 91360100))) (.node (.node (.leaf 91835020) (.leaf 92311180)) (.node (.leaf 92788580) (.leaf 93267220)))) (.node (.node (.node (.leaf 93747100) (.leaf 94228220)) (.node (.leaf 94710580) (.leaf 95194180))) (.node (.node (.leaf 95679020) (.leaf 96165100)) (.node (.leaf 96652420) (.leaf 97140980))))) (.node (.node (.node (.node (.leaf 97630780) (.leaf 98121820)) (.node (.leaf 98614100) (.leaf 99107620))) (.node (.node (.leaf 99602380) (.leaf 100098380)) (.node (.leaf 100595620) (.leaf 101094100)))) (.node (.node (.node (.leaf 101593820) (.leaf 102094780)) (.node (.leaf 102596980) (.leaf 103100420))) (.node (.node (.leaf 103605100) (.leaf 104111020)) (.node (.leaf 104618180) (.leaf 105126580)))))) (.node (.node (.node (.node (.node (.leaf 105636220) (.leaf 106147100)) (.node (.leaf 106659220) (.leaf 107172580))) (.node (.node (.leaf 107687180) (.leaf 108203020)) (.node (.leaf 108720100) (.leaf 109238420)))) (.node (.node (.node (.leaf 109757980) (.leaf 110278780)) (.node (.leaf 110800820) (.leaf 111324100))) (.node (.node (.leaf 111848620) (.leaf 112374380)) (.node (.leaf 112901380) (.leaf 113429620))))) (.node (.node (.node (.node (.leaf 113959100) (.leaf 114489820)) (.node (.leaf 115021780) (.leaf 115554980))) (.node (.node (.leaf 116089420) (.leaf 116625100)) (.node (.leaf 117162020) (.leaf 117700180)))) (.node (.node (.node (.leaf 118239580) (.leaf 118780220)) (.node (.leaf 119322100) (.leaf 119865220))) (.node (.node (.leaf 120409580) (.leaf 120955180)) (.node (.leaf 121502020) (.leaf 122050100))))))))))
private theorem hpT_g2_1_b_4 : buildWUTables 69 30 = (pB_g2_1_b_4, pT_g2_1_b_4) := by decide +kernel
private def pTbl_g2_1_b (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 4 => (pB_g2_1_b_4, pT_g2_1_b_4)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g2_1_b_8_4 : statsWU 202 69 30 = (208940, 24574940, 9242340, 3406969440) := by decide +kernel
private def ivs_g2_1_b_8 : List AQInterval := [⟨4, 208, 9, 1049542, 1152307, 65358546521, 64775028378, 0⟩, ⟨4, 214, 9, 1152308, 1321673, 12062580205, 11497724238, 0⟩, ⟨4, 215, 8, 1321674, 1539465, 29746742961, 29244745989, 0⟩, ⟨4, 216, 7, 1539466, 1805983, 62670886878, 62222757248, 0⟩, ⟨4, 143, 0, 1805984, 3930000, 0, 0, 0⟩]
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
private def ivs_g2_1_b_9 : List AQInterval := [⟨4, 219, 9, 1180613, 1361899, 19522524375, 18934763493, 0⟩, ⟨4, 217, 8, 1361900, 1563607, 33130722894, 32620423461, 0⟩, ⟨4, 217, 7, 1563608, 1815223, 64086878141, 63635139384, 0⟩, ⟨4, 182, 3, 1815224, 2544493, 285295545756, 285086895260, 0⟩, ⟨4, 126, 0, 2544494, 3930000, 0, 0, 0⟩]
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
private def ivs_g2_1_b_10 : List AQInterval := [⟨4, 217, 8, 1311684, 1549023, 30814722894, 30304653324, 0⟩, ⟨4, 217, 7, 1549024, 1803720, 62138878141, 61687332723, 0⟩, ⟨4, 216, 6, 1803721, 2150061, 53019072375, 52645543015, 0⟩, ⟨4, 143, 0, 2150062, 3930000, 483600000000, 483552002700, 0⟩]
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
private def ivs_g2_1_b_11 : List AQInterval := [⟨4, 225, 8, 1442755, 1706103, 0, 0, 0⟩, ⟨4, 224, 7, 1706104, 1985095, 22458878141, 22011270963, 0⟩, ⟨4, 210, 5, 1985096, 2383647, 102219230150, 101903454365, 0⟩, ⟨4, 140, 0, 2383648, 3930000, 0, 0, 0⟩]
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
private def ivs_g2_1_b_12 : List AQInterval := [⟨4, 221, 7, 1573826, 1838771, 66598843684, 66133176182, 0⟩, ⟨4, 218, 6, 1838772, 2177721, 57399057180, 57019060690, 0⟩, ⟨4, 202, 4, 2177722, 2660488, 161095386664, 160835903494, 0⟩, ⟨4, 136, 0, 2660489, 3930000, 0, 0, 0⟩]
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
private def ivs_g2_1_b_13 : List AQInterval := [⟨4, 228, 7, 1704897, 2020731, 26918843684, 26457114422, 0⟩, ⟨4, 225, 6, 2020732, 2383378, 25771049634, 25391196461, 0⟩, ⟨4, 192, 3, 2383379, 3048516, 229643541911, 229438888411, 0⟩, ⟨4, 130, 0, 3048517, 3930000, 0, 0, 0⟩]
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
private def ivs_g2_1_b_14 : List AQInterval := [⟨4, 220, 6, 1835968, 2198394, 59799042125, 59412830600, 0⟩, ⟨4, 217, 5, 2198395, 2611162, 77799217459, 77480827032, 0⟩, ⟨4, 181, 2, 2611163, 3851272, 312243693327, 312090953929, 0⟩, ⟨4, 120, 0, 3851273, 3930000, 0, 0, 0⟩]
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
private def ivs_g2_1_b_15 : List AQInterval := [⟨4, 226, 6, 1967039, 2288118, 71618997960, 71214079795, 0⟩, ⟨4, 221, 5, 2288119, 2704983, 89423192430, 89093711808, 0⟩, ⟨4, 199, 3, 2704984, 3474139, 194095538080, 193892891812, 0⟩, ⟨4, 128, 0, 3474140, 3930000, 0, 0, 0⟩]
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
private def ivs_g2_1_b_16 : List AQInterval := [⟨4, 233, 6, 2098110, 2481961, 39038990766, 38634450148, 0⟩, ⟨4, 227, 5, 2481962, 2913172, 62783186256, 62453898576, 0⟩, ⟨4, 182, 2, 2913173, 3930000, 269319701030, 269174279930, 0⟩]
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
private def ivs_g2_1_b_17 : List AQInterval := [⟨4, 221, 5, 2229181, 2679850, 85355192430, 85026115557, 0⟩, ⟨4, 215, 4, 2679851, 3160338, 127423361395, 127157188378, 0⟩, ⟨4, 163, 1, 3160339, 3930000, 352615855051, 352523313160, 0⟩]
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
private def ivs_g2_1_b_18 : List AQInterval := [⟨4, 226, 5, 2360252, 2867616, 55595192430, 55269069237, 0⟩, ⟨4, 221, 4, 2867617, 3413678, 109535351460, 109267009632, 0⟩, ⟨4, 144, 0, 3413679, 3930000, 448876000000, 448831449057, 0⟩]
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
private def ivs_g2_1_b_19 : List AQInterval := [⟨4, 232, 5, 2491323, 2961699, 67735155970, 67393353262, 0⟩, ⟨4, 224, 4, 2961700, 3576153, 81295356414, 81031784144, 0⟩, ⟨4, 144, 0, 3576154, 3930000, 448868000000, 448823449851, 0⟩]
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
private def ivs_g2_1_b_20 : List AQInterval := [⟨4, 237, 5, 2622394, 3142503, 37975155970, 37636306942, 0⟩, ⟨4, 229, 4, 3142504, 3786251, 59935351460, 59671932432, 0⟩, ⟨4, 142, 0, 3786252, 3930000, 429040000000, 428997417780, 0⟩]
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
private def ivs_g2_1_b_21 : List AQInterval := [⟨4, 219, 4, 2753465, 3320299, 97983361395, 97720110298, 0⟩, ⟨4, 208, 3, 3320300, 3930000, 132999538080, 132802955590, 0⟩]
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
private def ivs_g2_1_b_22 : List AQInterval := [⟨4, 224, 4, 2884536, 3543094, 76215356414, 75952288334, 0⟩, ⟨4, 207, 3, 3543095, 3930000, 97375553484, 97188622064, 0⟩]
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
private def ivs_g2_1_b_23 : List AQInterval := [⟨4, 229, 4, 3015607, 3650391, 87679331945, 87405411870, 0⟩, ⟨4, 206, 3, 3650392, 3930000, 61475569064, 61298385979, 0⟩]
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
private def ivs_g2_1_b_24 : List AQInterval := [⟨4, 234, 4, 3146678, 3854794, 65387327148, 65113715145, 0⟩, ⟨4, 189, 2, 3854795, 3930000, 181367708802, 181234102422, 0⟩]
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
private def ivs_g2_1_b_25 : List AQInterval := [⟨4, 234, 4, 3277749, 3930000, 30179346535, 29916925565, 0⟩]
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
private def ivs_g2_1_b_26 : List AQInterval := [⟨4, 208, 3, 3408820, 3930000, 99091549614, 98902911491, 0⟩]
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
private def ivs_g2_1_b_27 : List AQInterval := [⟨4, 208, 3, 3539891, 3930000, 98319549614, 98130988112, 0⟩]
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
private def ivs_g2_1_b_28 : List AQInterval := [⟨4, 208, 3, 3670962, 3930000, 67583561256, 67402672176, 0⟩]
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
