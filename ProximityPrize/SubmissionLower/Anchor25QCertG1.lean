import ProximityPrize.SubmissionLower.Anchor25QCertG0

-- Quotient interpolation for agreement 179400, based on RKursatV's 70.03 checker.
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def pB_4 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1529)) (.node (.leaf 3090) (.leaf 4693))) (.node (.node (.leaf 7811) (.leaf 11000)) (.node (.leaf 14261) (.leaf 19029)))) (.node (.node (.node (.leaf 23896) (.leaf 28870)) (.node (.leaf 35333) (.leaf 41927))) (.node (.node (.leaf 48654) (.leaf 56855)) (.node (.leaf 65211) (.leaf 73728))))) (.node (.node (.node (.node (.leaf 83697) (.leaf 93846)) (.node (.leaf 104178) (.leaf 115940))) (.node (.node (.leaf 127902) (.leaf 140068)) (.node (.leaf 153638) (.leaf 167426)))) (.node (.node (.node (.leaf 181436) (.leaf 196821)) (.node (.leaf 212439) (.leaf 228294))) (.node (.node (.leaf 245492) (.leaf 262935)) (.node (.leaf 280627) (.leaf 299627)))))) (.node (.node (.node (.node (.node (.leaf 318881) (.leaf 338393)) (.node (.leaf 359175) (.leaf 380218))) (.node (.node (.leaf 401526) (.leaf 424066)) (.node (.leaf 446872) (.leaf 469951)))) (.node (.node (.node (.leaf 494221) (.leaf 518764)) (.node (.leaf 543584) (.leaf 569557))) (.node (.node (.leaf 595805) (.leaf 622338)) (.node (.leaf 649980) (.leaf 677904))))) (.node (.node (.node (.node (.leaf 706114) (.leaf 735395)) (.node (.leaf 764957) (.leaf 794813))) (.node (.node (.leaf 825693) (.leaf 856861)) (.node (.leaf 888321) (.leaf 920767)))) (.node (.node (.node (.leaf 953497) (.leaf 986527)) (.node (.leaf 1020494) (.leaf 1054752))) (.node (.node (.leaf 1089307) (.leaf 1124761)) (.node (.leaf 1160502) (.leaf 1196548))))))) (.node (.node (.node (.node (.node (.node (.leaf 1233444) (.leaf 1270634)) (.node (.leaf 1308126) (.leaf 1346430))) (.node (.node (.leaf 1385024) (.leaf 1423928)) (.node (.leaf 1463595) (.leaf 1503559)))) (.node (.node (.node (.leaf 1543830) (.leaf 1584826)) (.node (.leaf 1626115) (.leaf 1667719))) (.node (.node (.leaf 1709999) (.leaf 1752579)) (.node (.leaf 1795471) (.leaf 1839001))))) (.node (.node (.node (.node (.leaf 1882827) (.leaf 1926973)) (.node (.leaf 1971708) (.leaf 2016746))) (.node (.node (.leaf 2062101) (.leaf 2108007)) (.node (.leaf 2154212) (.leaf 2200742)))) (.node (.node (.node (.leaf 2247774) (.leaf 2295112)) (.node (.leaf 2342772) (.leaf 2390896))) (.node (.node (.leaf 2439322) (.leaf 2488078)) (.node (.leaf 2537249) (.leaf 2586729)))))) (.node (.node (.node (.node (.node (.leaf 2636536) (.leaf 2686720)) (.node (.leaf 2737209) (.leaf 2788033))) (.node (.node (.leaf 2839185) (.leaf 2890649)) (.node (.leaf 2942445) (.leaf 2994531)))) (.node (.node (.node (.leaf 3046926) (.leaf 3099616)) (.node (.leaf 3152593) (.leaf 3205842))) (.node (.node (.leaf 3259384) (.leaf 3313176)) (.node (.leaf 3367238) (.leaf 3421557))))) (.node (.node (.node (.node (.leaf 3476124) (.leaf 3530925)) (.node (.leaf 3585982) (.leaf 3641251))) (.node (.node (.leaf 3696753) (.leaf 3752476)) (.node (.leaf 3808410) (.leaf 3864542)))) (.node (.node (.node (.leaf 3920895) (.leaf 3977424)) (.node (.leaf 4034151) (.leaf 4091065))) (.node (.node (.leaf 4148155) (.leaf 4205410)) (.node (.leaf 4262820) (.leaf 4320375)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 4378065) (.leaf 4435881)) (.node (.leaf 4493814) (.leaf 4551855))) (.node (.node (.leaf 4609996) (.leaf 4668229)) (.node (.leaf 4726546) (.leaf 4784940)))) (.node (.node (.node (.leaf 4843404) (.leaf 4901931)) (.node (.leaf 4960515) (.leaf 5019150))) (.node (.node (.leaf 5077830) (.leaf 5136550)) (.node (.leaf 5195305) (.leaf 5254090))))) (.node (.node (.node (.node (.leaf 5312901) (.leaf 5371734)) (.node (.leaf 5430585) (.leaf 5489451))) (.node (.node (.leaf 5548329) (.leaf 5607216)) (.node (.leaf 5666110) (.leaf 5725009)))) (.node (.node (.node (.leaf 5783911) (.leaf 5842815)) (.node (.leaf 5901720) (.leaf 5960625))) (.node (.node (.leaf 6019530) (.leaf 6078435)) (.node (.leaf 6137340) (.leaf 6196245)))))) (.node (.node (.node (.node (.node (.leaf 6255150) (.leaf 6314055)) (.node (.leaf 6372960) (.leaf 6431865))) (.node (.node (.leaf 6490770) (.leaf 6549675)) (.node (.leaf 6608580) (.leaf 6667485)))) (.node (.node (.node (.leaf 6726390) (.leaf 6785295)) (.node (.leaf 6844200) (.leaf 6903105))) (.node (.node (.leaf 6962010) (.leaf 7020915)) (.node (.leaf 7079820) (.leaf 7138725))))) (.node (.node (.node (.node (.leaf 7197630) (.leaf 7256535)) (.node (.leaf 7315440) (.leaf 7374345))) (.node (.node (.leaf 7433250) (.leaf 7492155)) (.node (.leaf 7551060) (.leaf 7609965)))) (.node (.node (.node (.leaf 7668870) (.leaf 7727775)) (.node (.leaf 7786680) (.leaf 7845585))) (.node (.node (.leaf 7904490) (.leaf 7963395)) (.node (.leaf 8022300) (.leaf 8081205))))))) (.node (.node (.node (.node (.node (.node (.leaf 8140110) (.leaf 8199015)) (.node (.leaf 8257920) (.leaf 8316825))) (.node (.node (.leaf 8375730) (.leaf 8434635)) (.node (.leaf 8493540) (.leaf 8552445)))) (.node (.node (.node (.leaf 8611350) (.leaf 8670255)) (.node (.leaf 8729160) (.leaf 8788065))) (.node (.node (.leaf 8846970) (.leaf 8905875)) (.node (.leaf 8964780) (.leaf 9023685))))) (.node (.node (.node (.node (.leaf 9082590) (.leaf 9141495)) (.node (.leaf 9200400) (.leaf 9259305))) (.node (.node (.leaf 9318210) (.leaf 9377115)) (.node (.leaf 9436020) (.leaf 9494925)))) (.node (.node (.node (.leaf 9553830) (.leaf 9612735)) (.node (.leaf 9671640) (.leaf 9730545))) (.node (.node (.leaf 9789450) (.leaf 9848355)) (.node (.leaf 9907260) (.leaf 9966165)))))) (.node (.node (.node (.node (.node (.leaf 10025070) (.leaf 10083975)) (.node (.leaf 10142880) (.leaf 10201785))) (.node (.node (.leaf 10260690) (.leaf 10319595)) (.node (.leaf 10378500) (.leaf 10437405)))) (.node (.node (.node (.leaf 10496310) (.leaf 10555215)) (.node (.leaf 10614120) (.leaf 10673025))) (.node (.node (.leaf 10731930) (.leaf 10790835)) (.node (.leaf 10849740) (.leaf 10908645))))) (.node (.node (.node (.node (.leaf 10967550) (.leaf 11026455)) (.node (.leaf 11085360) (.leaf 11144265))) (.node (.node (.leaf 11203170) (.leaf 11262075)) (.node (.leaf 11320980) (.leaf 11379885)))) (.node (.node (.node (.leaf 11438790) (.leaf 11497695)) (.node (.leaf 11556600) (.leaf 11615505))) (.node (.node (.leaf 11674410) (.leaf 11733315)) (.node (.leaf 11792220) (.leaf 11851125))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 11910030) (.leaf 11968935)) (.node (.leaf 12027840) (.leaf 12086745))) (.node (.node (.leaf 12145650) (.leaf 12204555)) (.node (.leaf 12263460) (.leaf 12322365)))) (.node (.node (.node (.leaf 12381270) (.leaf 12440175)) (.node (.leaf 12499080) (.leaf 12557985))) (.node (.node (.leaf 12616890) (.leaf 12675795)) (.node (.leaf 12734700) (.leaf 12793605))))) (.node (.node (.node (.node (.leaf 12852510) (.leaf 12911415)) (.node (.leaf 12970320) (.leaf 13029225))) (.node (.node (.leaf 13088130) (.leaf 13147035)) (.node (.leaf 13205940) (.leaf 13264845)))) (.node (.node (.node (.leaf 13323750) (.leaf 13382655)) (.node (.leaf 13441560) (.leaf 13500465))) (.node (.node (.leaf 13559370) (.leaf 13618275)) (.node (.leaf 13677180) (.leaf 13736085)))))) (.node (.node (.node (.node (.node (.leaf 13794990) (.leaf 13853895)) (.node (.leaf 13912800) (.leaf 13971705))) (.node (.node (.leaf 14030610) (.leaf 14089515)) (.node (.leaf 14148420) (.leaf 14207325)))) (.node (.node (.node (.leaf 14266230) (.leaf 14325135)) (.node (.leaf 14384040) (.leaf 14442945))) (.node (.node (.leaf 14501850) (.leaf 14560755)) (.node (.leaf 14619660) (.leaf 14678565))))) (.node (.node (.node (.node (.leaf 14737470) (.leaf 14796375)) (.node (.leaf 14855280) (.leaf 14914185))) (.node (.node (.leaf 14973090) (.leaf 15031995)) (.node (.leaf 15090900) (.leaf 15149805)))) (.node (.node (.node (.leaf 15208710) (.leaf 15267615)) (.node (.leaf 15326520) (.leaf 15385425))) (.node (.node (.leaf 15444330) (.leaf 15503235)) (.node (.leaf 15562140) (.leaf 15621045))))))) (.node (.node (.node (.node (.node (.node (.leaf 15679950) (.leaf 15738855)) (.node (.leaf 15797760) (.leaf 15856665))) (.node (.node (.leaf 15915570) (.leaf 15974475)) (.node (.leaf 16033380) (.leaf 16092285)))) (.node (.node (.node (.leaf 16151190) (.leaf 16210095)) (.node (.leaf 16269000) (.leaf 16327905))) (.node (.node (.leaf 16386810) (.leaf 16445715)) (.node (.leaf 16504620) (.leaf 16563525))))) (.node (.node (.node (.node (.leaf 16622430) (.leaf 16681335)) (.node (.leaf 16740240) (.leaf 16799145))) (.node (.node (.leaf 16858050) (.leaf 16916955)) (.node (.leaf 16975860) (.leaf 17034765)))) (.node (.node (.node (.leaf 17093670) (.leaf 17152575)) (.node (.leaf 17211480) (.leaf 17270385))) (.node (.node (.leaf 17329290) (.leaf 17388195)) (.node (.leaf 17447100) (.leaf 17506005)))))) (.node (.node (.node (.node (.node (.leaf 17564910) (.leaf 17623815)) (.node (.leaf 17682720) (.leaf 17741625))) (.node (.node (.leaf 17800530) (.leaf 17859435)) (.node (.leaf 17918340) (.leaf 17977245)))) (.node (.node (.node (.leaf 18036150) (.leaf 18095055)) (.node (.leaf 18153960) (.leaf 18212865))) (.node (.node (.leaf 18271770) (.leaf 18330675)) (.node (.leaf 18389580) (.leaf 18448485))))) (.node (.node (.node (.node (.leaf 18507390) (.leaf 18566295)) (.node (.leaf 18625200) (.leaf 18684105))) (.node (.node (.leaf 18743010) (.leaf 18801915)) (.node (.leaf 18860820) (.leaf 18919725)))) (.node (.node (.node (.leaf 18978630) (.leaf 19037535)) (.node (.leaf 19096440) (.leaf 19155345))) (.node (.node (.leaf 19214250) (.leaf 19273155)) (.node (.leaf 19332060) (.leaf 19390965)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 19449870) (.leaf 19508775)) (.node (.leaf 19567680) (.leaf 19626585))) (.node (.node (.leaf 19685490) (.leaf 19744395)) (.node (.leaf 19803300) (.leaf 19862205)))) (.node (.node (.node (.leaf 19921110) (.leaf 19980015)) (.node (.leaf 20038920) (.leaf 20097825))) (.node (.node (.leaf 20156730) (.leaf 20215635)) (.node (.leaf 20274540) (.leaf 20333445))))) (.node (.node (.node (.node (.leaf 20392350) (.leaf 20451255)) (.node (.leaf 20510160) (.leaf 20569065))) (.node (.node (.leaf 20627970) (.leaf 20686875)) (.node (.leaf 20745780) (.leaf 20804685)))) (.node (.node (.node (.leaf 20863590) (.leaf 20922495)) (.node (.leaf 20981400) (.leaf 21040305))) (.node (.node (.leaf 21099210) (.leaf 21158115)) (.node (.leaf 21217020) (.leaf 21275925)))))) (.node (.node (.node (.node (.node (.leaf 21334830) (.leaf 21393735)) (.node (.leaf 21452640) (.leaf 21511545))) (.node (.node (.leaf 21570450) (.leaf 21629355)) (.node (.leaf 21688260) (.leaf 21747165)))) (.node (.node (.node (.leaf 21806070) (.leaf 21864975)) (.node (.leaf 21923880) (.leaf 21982785))) (.node (.node (.leaf 22041690) (.leaf 22100595)) (.node (.leaf 22159500) (.leaf 22218405))))) (.node (.node (.node (.node (.leaf 22277310) (.leaf 22336215)) (.node (.leaf 22395120) (.leaf 22454025))) (.node (.node (.leaf 22512930) (.leaf 22571835)) (.node (.leaf 22630740) (.leaf 22689645)))) (.node (.node (.node (.leaf 22748550) (.leaf 22807455)) (.node (.leaf 22866360) (.leaf 22925265))) (.node (.node (.leaf 22984170) (.leaf 23043075)) (.node (.leaf 23101980) (.leaf 23160885))))))) (.node (.node (.node (.node (.node (.node (.leaf 23219790) (.leaf 23278695)) (.node (.leaf 23337600) (.leaf 23396505))) (.node (.node (.leaf 23455410) (.leaf 23514315)) (.node (.leaf 23573220) (.leaf 23632125)))) (.node (.node (.node (.leaf 23691030) (.leaf 23749935)) (.node (.leaf 23808840) (.leaf 23867745))) (.node (.node (.leaf 23926650) (.leaf 23985555)) (.node (.leaf 24044460) (.leaf 24103365))))) (.node (.node (.node (.node (.leaf 24162270) (.leaf 24221175)) (.node (.leaf 24280080) (.leaf 24338985))) (.node (.node (.leaf 24397890) (.leaf 24456795)) (.node (.leaf 24515700) (.leaf 24574605)))) (.node (.node (.node (.leaf 24633510) (.leaf 24692415)) (.node (.leaf 24751320) (.leaf 24810225))) (.node (.node (.leaf 24869130) (.leaf 24928035)) (.node (.leaf 24986940) (.leaf 25045845)))))) (.node (.node (.node (.node (.node (.leaf 25104750) (.leaf 25163655)) (.node (.leaf 25222560) (.leaf 25281465))) (.node (.node (.leaf 25340370) (.leaf 25399275)) (.node (.leaf 25458180) (.leaf 25517085)))) (.node (.node (.node (.leaf 25575990) (.leaf 25634895)) (.node (.leaf 25693800) (.leaf 25752705))) (.node (.node (.leaf 25811610) (.leaf 25870515)) (.node (.leaf 25929420) (.leaf 25988325))))) (.node (.node (.node (.node (.leaf 26047230) (.leaf 26106135)) (.node (.leaf 26165040) (.leaf 26223945))) (.node (.node (.leaf 26282850) (.leaf 26341755)) (.node (.leaf 26400660) (.leaf 26459565)))) (.node (.node (.node (.leaf 26518470) (.leaf 26577375)) (.node (.leaf 26636280) (.leaf 26695185))) (.node (.node (.leaf 26754090) (.leaf 26812995)) (.node (.leaf 26871900) (.leaf 26930805))))))))))
private def pT_4 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24531) (.leaf 27338))) (.node (.node (.leaf 30378) (.leaf 33662)) (.node (.leaf 37203) (.leaf 41011)))) (.node (.node (.node (.leaf 45100) (.leaf 49480)) (.node (.leaf 54165) (.leaf 59165))) (.node (.node (.leaf 64495) (.leaf 70164)) (.node (.leaf 76188) (.leaf 82576))))) (.node (.node (.node (.node (.leaf 89344) (.leaf 96501)) (.node (.leaf 104064) (.leaf 112041))) (.node (.node (.leaf 120450) (.leaf 129299)) (.node (.leaf 138606) (.leaf 148379)))) (.node (.node (.node (.leaf 158637) (.leaf 169387)) (.node (.leaf 180648) (.leaf 192428))) (.node (.node (.leaf 204745) (.leaf 217607)) (.node (.leaf 231033) (.leaf 245030))))))) (.node (.node (.node (.node (.node (.node (.leaf 259617) (.leaf 274802)) (.node (.leaf 290603) (.leaf 307028))) (.node (.node (.leaf 324096) (.leaf 341814)) (.node (.leaf 360201) (.leaf 379265)))) (.node (.node (.node (.leaf 399024) (.leaf 419486)) (.node (.leaf 440670) (.leaf 462583))) (.node (.node (.leaf 485244) (.leaf 508661)) (.node (.leaf 532852) (.leaf 557825))))) (.node (.node (.node (.node (.leaf 583599) (.leaf 610181)) (.node (.leaf 637590) (.leaf 665834))) (.node (.node (.leaf 694931) (.leaf 724889)) (.node (.leaf 755727) (.leaf 787452)))) (.node (.node (.node (.leaf 820083) (.leaf 853628)) (.node (.leaf 888105) (.leaf 923522))) (.node (.node (.leaf 959898) (.leaf 997240)) (.node (.leaf 1035567) (.leaf 1074887)))))) (.node (.node (.node (.node (.node (.leaf 1115218) (.leaf 1156568)) (.node (.leaf 1198956) (.leaf 1242389))) (.node (.node (.leaf 1286886) (.leaf 1332455)) (.node (.leaf 1379114) (.leaf 1426871)))) (.node (.node (.node (.leaf 1475744) (.leaf 1525741)) (.node (.leaf 1576879) (.leaf 1629167))) (.node (.node (.leaf 1682621) (.leaf 1737250)) (.node (.leaf 1793070) (.leaf 1850090))))) (.node (.node (.node (.node (.leaf 1908325) (.leaf 1967785)) (.node (.leaf 2028484) (.leaf 2090432))) (.node (.node (.leaf 2153643) (.leaf 2218127)) (.node (.leaf 2283897) (.leaf 2350964)))) (.node (.node (.node (.leaf 2419340) (.leaf 2489036)) (.node (.leaf 2560064) (.leaf 2632435))) (.node (.node (.leaf 2706160) (.leaf 2781250)) (.node (.leaf 2857715) (.leaf 2935565)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3014810) (.leaf 3095459)) (.node (.leaf 3177521) (.leaf 3261005))) (.node (.node (.leaf 3345919) (.leaf 3432271)) (.node (.leaf 3520069) (.leaf 3609320)))) (.node (.node (.node (.leaf 3700031) (.leaf 3792209)) (.node (.leaf 3885860) (.leaf 3980990))) (.node (.node (.leaf 4077605) (.leaf 4175710)) (.node (.leaf 4275310) (.leaf 4376410))))) (.node (.node (.node (.node (.leaf 4479014) (.leaf 4583126)) (.node (.leaf 4688750) (.leaf 4795889))) (.node (.node (.leaf 4904546) (.leaf 5014724)) (.node (.leaf 5126425) (.leaf 5239651)))) (.node (.node (.node (.leaf 5354404) (.leaf 5470685)) (.node (.leaf 5588495) (.leaf 5707835))) (.node (.node (.leaf 5828705) (.leaf 5951105)) (.node (.leaf 6075035) (.leaf 6200495)))))) (.node (.node (.node (.node (.node (.leaf 6327485) (.leaf 6456005)) (.node (.leaf 6586055) (.leaf 6717635))) (.node (.node (.leaf 6850745) (.leaf 6985385)) (.node (.leaf 7121555) (.leaf 7259255)))) (.node (.node (.node (.leaf 7398485) (.leaf 7539245)) (.node (.leaf 7681535) (.leaf 7825355))) (.node (.node (.leaf 7970705) (.leaf 8117585)) (.node (.leaf 8265995) (.leaf 8415935))))) (.node (.node (.node (.node (.leaf 8567405) (.leaf 8720405)) (.node (.leaf 8874935) (.leaf 9030995))) (.node (.node (.leaf 9188585) (.leaf 9347705)) (.node (.leaf 9508355) (.leaf 9670535)))) (.node (.node (.node (.leaf 9834245) (.leaf 9999485)) (.node (.leaf 10166255) (.leaf 10334555))) (.node (.node (.leaf 10504385) (.leaf 10675745)) (.node (.leaf 10848635) (.leaf 11023055))))))) (.node (.node (.node (.node (.node (.node (.leaf 11199005) (.leaf 11376485)) (.node (.leaf 11555495) (.leaf 11736035))) (.node (.node (.leaf 11918105) (.leaf 12101705)) (.node (.leaf 12286835) (.leaf 12473495)))) (.node (.node (.node (.leaf 12661685) (.leaf 12851405)) (.node (.leaf 13042655) (.leaf 13235435))) (.node (.node (.leaf 13429745) (.leaf 13625585)) (.node (.leaf 13822955) (.leaf 14021855))))) (.node (.node (.node (.node (.leaf 14222285) (.leaf 14424245)) (.node (.leaf 14627735) (.leaf 14832755))) (.node (.node (.leaf 15039305) (.leaf 15247385)) (.node (.leaf 15456995) (.leaf 15668135)))) (.node (.node (.node (.leaf 15880805) (.leaf 16095005)) (.node (.leaf 16310735) (.leaf 16527995))) (.node (.node (.leaf 16746785) (.leaf 16967105)) (.node (.leaf 17188955) (.leaf 17412335)))))) (.node (.node (.node (.node (.node (.leaf 17637245) (.leaf 17863685)) (.node (.leaf 18091655) (.leaf 18321155))) (.node (.node (.leaf 18552185) (.leaf 18784745)) (.node (.leaf 19018835) (.leaf 19254455)))) (.node (.node (.node (.leaf 19491605) (.leaf 19730285)) (.node (.leaf 19970495) (.leaf 20212235))) (.node (.node (.leaf 20455505) (.leaf 20700305)) (.node (.leaf 20946635) (.leaf 21194495))))) (.node (.node (.node (.node (.leaf 21443885) (.leaf 21694805)) (.node (.leaf 21947255) (.leaf 22201235))) (.node (.node (.leaf 22456745) (.leaf 22713785)) (.node (.leaf 22972355) (.leaf 23232455)))) (.node (.node (.node (.leaf 23494085) (.leaf 23757245)) (.node (.leaf 24021935) (.leaf 24288155))) (.node (.node (.leaf 24555905) (.leaf 24825185)) (.node (.leaf 25095995) (.leaf 25368335))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 25642205) (.leaf 25917605)) (.node (.leaf 26194535) (.leaf 26472995))) (.node (.node (.leaf 26752985) (.leaf 27034505)) (.node (.leaf 27317555) (.leaf 27602135)))) (.node (.node (.node (.leaf 27888245) (.leaf 28175885)) (.node (.leaf 28465055) (.leaf 28755755))) (.node (.node (.leaf 29047985) (.leaf 29341745)) (.node (.leaf 29637035) (.leaf 29933855))))) (.node (.node (.node (.node (.leaf 30232205) (.leaf 30532085)) (.node (.leaf 30833495) (.leaf 31136435))) (.node (.node (.leaf 31440905) (.leaf 31746905)) (.node (.leaf 32054435) (.leaf 32363495)))) (.node (.node (.node (.leaf 32674085) (.leaf 32986205)) (.node (.leaf 33299855) (.leaf 33615035))) (.node (.node (.leaf 33931745) (.leaf 34249985)) (.node (.leaf 34569755) (.leaf 34891055)))))) (.node (.node (.node (.node (.node (.leaf 35213885) (.leaf 35538245)) (.node (.leaf 35864135) (.leaf 36191555))) (.node (.node (.leaf 36520505) (.leaf 36850985)) (.node (.leaf 37182995) (.leaf 37516535)))) (.node (.node (.node (.leaf 37851605) (.leaf 38188205)) (.node (.leaf 38526335) (.leaf 38865995))) (.node (.node (.leaf 39207185) (.leaf 39549905)) (.node (.leaf 39894155) (.leaf 40239935))))) (.node (.node (.node (.node (.leaf 40587245) (.leaf 40936085)) (.node (.leaf 41286455) (.leaf 41638355))) (.node (.node (.leaf 41991785) (.leaf 42346745)) (.node (.leaf 42703235) (.leaf 43061255)))) (.node (.node (.node (.leaf 43420805) (.leaf 43781885)) (.node (.leaf 44144495) (.leaf 44508635))) (.node (.node (.leaf 44874305) (.leaf 45241505)) (.node (.leaf 45610235) (.leaf 45980495))))))) (.node (.node (.node (.node (.node (.node (.leaf 46352285) (.leaf 46725605)) (.node (.leaf 47100455) (.leaf 47476835))) (.node (.node (.leaf 47854745) (.leaf 48234185)) (.node (.leaf 48615155) (.leaf 48997655)))) (.node (.node (.node (.leaf 49381685) (.leaf 49767245)) (.node (.leaf 50154335) (.leaf 50542955))) (.node (.node (.leaf 50933105) (.leaf 51324785)) (.node (.leaf 51717995) (.leaf 52112735))))) (.node (.node (.node (.node (.leaf 52509005) (.leaf 52906805)) (.node (.leaf 53306135) (.leaf 53706995))) (.node (.node (.leaf 54109385) (.leaf 54513305)) (.node (.leaf 54918755) (.leaf 55325735)))) (.node (.node (.node (.leaf 55734245) (.leaf 56144285)) (.node (.leaf 56555855) (.leaf 56968955))) (.node (.node (.leaf 57383585) (.leaf 57799745)) (.node (.leaf 58217435) (.leaf 58636655)))))) (.node (.node (.node (.node (.node (.leaf 59057405) (.leaf 59479685)) (.node (.leaf 59903495) (.leaf 60328835))) (.node (.node (.leaf 60755705) (.leaf 61184105)) (.node (.leaf 61614035) (.leaf 62045495)))) (.node (.node (.node (.leaf 62478485) (.leaf 62913005)) (.node (.leaf 63349055) (.leaf 63786635))) (.node (.node (.leaf 64225745) (.leaf 64666385)) (.node (.leaf 65108555) (.leaf 65552255))))) (.node (.node (.node (.node (.leaf 65997485) (.leaf 66444245)) (.node (.leaf 66892535) (.leaf 67342355))) (.node (.node (.leaf 67793705) (.leaf 68246585)) (.node (.leaf 68700995) (.leaf 69156935)))) (.node (.node (.node (.leaf 69614405) (.leaf 70073405)) (.node (.leaf 70533935) (.leaf 70995995))) (.node (.node (.leaf 71459585) (.leaf 71924705)) (.node (.leaf 72391355) (.leaf 72859535)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 73329245) (.leaf 73800485)) (.node (.leaf 74273255) (.leaf 74747555))) (.node (.node (.leaf 75223385) (.leaf 75700745)) (.node (.leaf 76179635) (.leaf 76660055)))) (.node (.node (.node (.leaf 77142005) (.leaf 77625485)) (.node (.leaf 78110495) (.leaf 78597035))) (.node (.node (.leaf 79085105) (.leaf 79574705)) (.node (.leaf 80065835) (.leaf 80558495))))) (.node (.node (.node (.node (.leaf 81052685) (.leaf 81548405)) (.node (.leaf 82045655) (.leaf 82544435))) (.node (.node (.leaf 83044745) (.leaf 83546585)) (.node (.leaf 84049955) (.leaf 84554855)))) (.node (.node (.node (.leaf 85061285) (.leaf 85569245)) (.node (.leaf 86078735) (.leaf 86589755))) (.node (.node (.leaf 87102305) (.leaf 87616385)) (.node (.leaf 88131995) (.leaf 88649135)))))) (.node (.node (.node (.node (.node (.leaf 89167805) (.leaf 89688005)) (.node (.leaf 90209735) (.leaf 90732995))) (.node (.node (.leaf 91257785) (.leaf 91784105)) (.node (.leaf 92311955) (.leaf 92841335)))) (.node (.node (.node (.leaf 93372245) (.leaf 93904685)) (.node (.leaf 94438655) (.leaf 94974155))) (.node (.node (.leaf 95511185) (.leaf 96049745)) (.node (.leaf 96589835) (.leaf 97131455))))) (.node (.node (.node (.node (.leaf 97674605) (.leaf 98219285)) (.node (.leaf 98765495) (.leaf 99313235))) (.node (.node (.leaf 99862505) (.leaf 100413305)) (.node (.leaf 100965635) (.leaf 101519495)))) (.node (.node (.node (.leaf 102074885) (.leaf 102631805)) (.node (.leaf 103190255) (.leaf 103750235))) (.node (.node (.leaf 104311745) (.leaf 104874785)) (.node (.leaf 105439355) (.leaf 106005455))))))) (.node (.node (.node (.node (.node (.node (.leaf 106573085) (.leaf 107142245)) (.node (.leaf 107712935) (.leaf 108285155))) (.node (.node (.leaf 108858905) (.leaf 109434185)) (.node (.leaf 110010995) (.leaf 110589335)))) (.node (.node (.node (.leaf 111169205) (.leaf 111750605)) (.node (.leaf 112333535) (.leaf 112917995))) (.node (.node (.leaf 113503985) (.leaf 114091505)) (.node (.leaf 114680555) (.leaf 115271135))))) (.node (.node (.node (.node (.leaf 115863245) (.leaf 116456885)) (.node (.leaf 117052055) (.leaf 117648755))) (.node (.node (.leaf 118246985) (.leaf 118846745)) (.node (.leaf 119448035) (.leaf 120050855)))) (.node (.node (.node (.leaf 120655205) (.leaf 121261085)) (.node (.leaf 121868495) (.leaf 122477435))) (.node (.node (.leaf 123087905) (.leaf 123699905)) (.node (.leaf 124313435) (.leaf 124928495)))))) (.node (.node (.node (.node (.node (.leaf 125545085) (.leaf 126163205)) (.node (.leaf 126782855) (.leaf 127404035))) (.node (.node (.leaf 128026745) (.leaf 128650985)) (.node (.leaf 129276755) (.leaf 129904055)))) (.node (.node (.node (.leaf 130532885) (.leaf 131163245)) (.node (.leaf 131795135) (.leaf 132428555))) (.node (.node (.leaf 133063505) (.leaf 133699985)) (.node (.leaf 134337995) (.leaf 134977535))))) (.node (.node (.node (.node (.leaf 135618605) (.leaf 136261205)) (.node (.leaf 136905335) (.leaf 137550995))) (.node (.node (.leaf 138198185) (.leaf 138846905)) (.node (.leaf 139497155) (.leaf 140148935)))) (.node (.node (.node (.leaf 140802245) (.leaf 141457085)) (.node (.leaf 142113455) (.leaf 142771355))) (.node (.node (.leaf 143430785) (.leaf 144091745)) (.node (.leaf 144754235) (.leaf 145418255))))))))))

private theorem hpT_4 : buildWUTables (W_BIG - 5) (U_BIG - 1) = (pB_4, pT_4) := by decide +kernel

private def row_4_4 : List AQInterval := [
  ⟨232, 8, 494669, 736397, 78373650426, 70778835177⟩,
  ⟨231, 7, 736398, 876996, 104262091363, 98076235633⟩,
  ⟨236, 7, 876997, 994189, 116918031894, 110535652995⟩,
  ⟨241, 7, 994190, 1128646, 13878055614, 7613492115⟩,
  ⟨244, 7, 1128647, 1192855, 0, 0⟩,
  ⟨241, 6, 1192856, 1315056, 202270338469, 196840480984⟩,
  ⟨245, 6, 1315057, 1452440, 108758358900, 103431895695⟩,
  ⟨250, 6, 1452441, 1607953, 19310369139, 14052856914⟩,
  ⟨210, 1, 1607954, 3480227, 1585791723924, 1584264952224⟩]

private theorem hst_4_4 : statsWU 272 77 33 = (358785, 55498710, 17793050, 10276345470) := by decide +kernel
private theorem hpr_4_4 : checkProfile yB_lit yT_lit pB_4 pT_4 4 5 1 row_4_4 = true :=
  checkProfile_of_stats yStats_276 hst_4_4 (by decide +kernel)

private def row_4_5 : List AQInterval := [
  ⟨239, 8, 622450, 853846, 0, 0⟩,
  ⟨235, 7, 853847, 969993, 113774043741, 107431065402⟩,
  ⟨240, 7, 969994, 1104401, 11126067510, 4900904571⟩,
  ⟨245, 7, 1104402, 1210683, 0, 0⟩,
  ⟨241, 6, 1210684, 1312155, 202182338469, 196752516393⟩,
  ⟨245, 6, 1312156, 1449757, 108750358900, 103423898914⟩,
  ⟨250, 6, 1449758, 1605286, 19310369139, 14052856914⟩,
  ⟨255, 6, 1605287, 1732271, 39342318114, 33912496038⟩,
  ⟨249, 5, 1732272, 1901229, 266838619635, 262287854955⟩,
  ⟨202, 0, 1901230, 3480227, 0, 0⟩]

private theorem hst_4_5 : statsWU 271 77 33 = (357255, 55082550, 17715445, 10163149950) := by decide +kernel
private theorem hpr_4_5 : checkProfile yB_lit yT_lit pB_4 pT_4 5 5 1 row_4_5 = true :=
  checkProfile_of_stats yStats_276 hst_4_5 (by decide +kernel)

private def row_4_6 : List AQInterval := [
  ⟨237, 7, 750231, 1011075, 118078020075, 111657129060⟩,
  ⟨241, 7, 1011076, 1124114, 13350055614, 7085704569⟩,
  ⟨246, 7, 1124115, 1227993, 0, 0⟩,
  ⟨243, 6, 1227994, 1363411, 210030318114, 204531815454⟩,
  ⟨247, 6, 1363412, 1501348, 116502338469, 111106991883⟩,
  ⟨252, 6, 1501349, 1656275, 26934348676, 21607898347⟩,
  ⟨257, 6, 1656276, 1785180, 0, 0⟩,
  ⟨251, 5, 1785181, 1936216, 277790602654, 273180769324⟩,
  ⟨212, 1, 1936217, 3480227, 1536831723924, 1535324652504⟩]

private theorem hst_4_6 : statsWU 270 77 33 = (355725, 54667920, 17637840, 10050785220) := by decide +kernel
private theorem hpr_4_6 : checkProfile yB_lit yT_lit pB_4 pT_4 6 5 1 row_4_6 = true :=
  checkProfile_of_stats yStats_276 hst_4_6 (by decide +kernel)

private def row_4_7 : List AQInterval := [
  ⟨242, 7, 878012, 1103333, 128461961481, 121848278118⟩,
  ⟨245, 7, 1103334, 1206072, 0, 0⟩,
  ⟨242, 6, 1206073, 1333946, 205686328281, 200222301111⟩,
  ⟨246, 6, 1333947, 1471726, 112478348676, 107117477580⟩,
  ⟨251, 6, 1471727, 1627342, 23046358900, 17754384061⟩,
  ⟨256, 6, 1627343, 1758192, 0, 0⟩,
  ⟨258, 6, 1758193, 1806292, 0, 0⟩,
  ⟨261, 6, 1806293, 1873571, 0, 0⟩,
  ⟨254, 5, 1873572, 2058347, 193390619635, 188869408594⟩,
  ⟨259, 5, 2058348, 2253443, 119958619635, 115466955795⟩,
  ⟨202, 0, 2253444, 3480227, 0, 0⟩]

private theorem hst_4_7 : statsWU 269 77 33 = (354195, 54254820, 17560235, 9939248220) := by decide +kernel
private theorem hpr_4_7 : checkProfile yB_lit yT_lit pB_4 pT_4 7 5 1 row_4_7 = true :=
  checkProfile_of_stats yStats_276 hst_4_7 (by decide +kernel)

private def row_4_8 : List AQInterval := [
  ⟨245, 7, 1005793, 1200951, 21318008286, 14898102285⟩,
  ⟨242, 6, 1200952, 1330771, 205262328281, 199798471718⟩,
  ⟨246, 6, 1330772, 1468876, 112334348676, 106973535522⟩,
  ⟨251, 6, 1468877, 1624785, 22998358900, 17706403375⟩,
  ⟨256, 6, 1624786, 1755569, 0, 0⟩,
  ⟨260, 6, 1755570, 1848941, 0, 0⟩,
  ⟨252, 5, 1848942, 1985370, 182846636676, 178384523256⟩,
  ⟨257, 5, 1985371, 2183708, 109406636676, 104974073676⟩,
  ⟨259, 5, 2183709, 2267454, 20806662321, 16492301001⟩,
  ⟨262, 5, 2267455, 2369469, 35966636676, 31563624096⟩,
  ⟨241, 3, 2369470, 3480227, 0, 0⟩]

private theorem hst_4_8 : statsWU 268 77 33 = (352665, 53843250, 17482630, 9828535890) := by decide +kernel
private theorem hpr_4_8 : checkProfile yB_lit yT_lit pB_4 pT_4 8 5 1 row_4_8 = true :=
  checkProfile_of_stats yStats_276 hst_4_8 (by decide +kernel)

private def row_4_9 : List AQInterval := [
  ⟨252, 7, 1133574, 1315705, 0, 0⟩,
  ⟨246, 6, 1315706, 1466063, 112118348676, 106757622435⟩,
  ⟨251, 6, 1466064, 1622259, 22910358900, 17618438784⟩,
  ⟨256, 6, 1622260, 1752971, 0, 0⟩,
  ⟨260, 6, 1752972, 1845877, 0, 0⟩,
  ⟨253, 5, 1845878, 2017459, 188038628149, 183546977185⟩,
  ⟨257, 5, 2017460, 2180263, 109406636676, 104974073676⟩,
  ⟨262, 5, 2180264, 2366270, 35966636676, 31563624096⟩,
  ⟨267, 5, 2366271, 2529734, 0, 0⟩,
  ⟨228, 2, 2529735, 3480227, 0, 0⟩]

private theorem hst_4_9 : statsWU 267 77 33 = (351135, 53433210, 17405025, 9718645170) := by decide +kernel
private theorem hpr_4_9 : checkProfile yB_lit yT_lit pB_4 pT_4 9 5 1 row_4_9 = true :=
  checkProfile_of_stats yStats_276 hst_4_9 (by decide +kernel)

private def row_4_10 : List AQInterval := [
  ⟨248, 6, 1261355, 1516059, 119030328281, 113601169319⟩,
  ⟨252, 6, 1516060, 1646029, 26438348676, 21112097925⟩,
  ⟨257, 6, 1646030, 1774557, 0, 0⟩,
  ⟨259, 6, 1774558, 1820720, 0, 0⟩,
  ⟨262, 6, 1820721, 1885003, 0, 0⟩,
  ⟨254, 5, 1885004, 2047854, 193230619635, 188709472974⟩,
  ⟨258, 5, 2047855, 2209686, 114598628149, 110136527605⟩,
  ⟨263, 5, 2209687, 2394441, 41182628149, 36750068368⟩,
  ⟨268, 5, 2394442, 2556994, 0, 0⟩,
  ⟨272, 5, 2556995, 2671580, 0, 0⟩,
  ⟨261, 4, 2671581, 2937673, 294662885509, 290956773553⟩,
  ⟨202, 0, 2937674, 3480227, 0, 0⟩]

private theorem hst_4_10 : statsWU 266 77 33 = (349605, 53024700, 17327420, 9609573000) := by decide +kernel
private theorem hpr_4_10 : checkProfile yB_lit yT_lit pB_4 pT_4 10 5 1 row_4_10 = true :=
  checkProfile_of_stats yStats_276 hst_4_10 (by decide +kernel)

private def row_4_11 : List AQInterval := [
  ⟨252, 6, 1389136, 1607225, 132190287759, 126625393224⟩,
  ⟨255, 6, 1607226, 1716845, 36990318114, 31561442424⟩,
  ⟨259, 6, 1716846, 1817684, 0, 0⟩,
  ⟨263, 6, 1817685, 1900213, 0, 0⟩,
  ⟨254, 5, 1900214, 2043908, 193086619635, 188565530916⟩,
  ⟨258, 5, 2043909, 2206203, 114550628149, 110088546919⟩,
  ⟨263, 5, 2206204, 2391359, 41158628149, 36726078025⟩,
  ⟨268, 5, 2391360, 2553937, 0, 0⟩,
  ⟨270, 5, 2553938, 2612407, 0, 0⟩,
  ⟨259, 4, 2612408, 2812210, 281062899108, 277406034633⟩,
  ⟨264, 4, 2812211, 3071392, 226614892302, 222958027827⟩,
  ⟨202, 0, 3071393, 3480227, 0, 0⟩]

private theorem hst_4_11 : statsWU 265 77 33 = (348075, 52617720, 17249815, 9501316320) := by decide +kernel
private theorem hpr_4_11 : checkProfile yB_lit yT_lit pB_4 pT_4 11 5 1 row_4_11 = true :=
  checkProfile_of_stats yStats_276 hst_4_11 (by decide +kernel)

private def row_4_12 : List AQInterval := [
  ⟨257, 6, 1516917, 1758679, 43054297851, 37557755562⟩,
  ⟨261, 6, 1758680, 1857705, 0, 0⟩,
  ⟨253, 5, 1857706, 2005415, 187758628149, 183267089850⟩,
  ⟨257, 5, 2005416, 2169687, 109326636676, 104894105866⟩,
  ⟨262, 5, 2169688, 2356894, 35934636676, 31531636972⟩,
  ⟨267, 5, 2356895, 2520407, 0, 0⟩,
  ⟨272, 5, 2520408, 2664829, 0, 0⟩,
  ⟨276, 5, 2664830, 2763494, 0, 0⟩,
  ⟨263, 4, 2763495, 3002733, 219862899108, 216230659983⟩,
  ⟨268, 4, 3002734, 3245987, 165414892302, 161782653177⟩,
  ⟨202, 0, 3245988, 3480227, 0, 0⟩]

private theorem hst_4_12 : statsWU 264 77 33 = (346545, 52212270, 17172210, 9393872070) := by decide +kernel
private theorem hpr_4_12 : checkProfile yB_lit yT_lit pB_4 pT_4 12 5 1 row_4_12 = true :=
  checkProfile_of_stats yStats_276 hst_4_12 (by decide +kernel)

private def row_4_13 : List AQInterval := [
  ⟨253, 6, 1644698, 1665524, 0, 0⟩,
  ⟨254, 6, 1665525, 1691627, 0, 0⟩,
  ⟨255, 6, 1691628, 1717020, 0, 0⟩,
  ⟨256, 6, 1717021, 1741707, 0, 0⟩,
  ⟨257, 6, 1741708, 1765688, 0, 0⟩,
  ⟨251, 5, 1765689, 1889483, 275438602654, 270829715710⟩,
  ⟨254, 5, 1889484, 2036186, 192566619635, 188045740151⟩,
  ⟨258, 5, 2036187, 2199375, 114318628149, 109856640270⟩,
  ⟨263, 5, 2199376, 2385312, 41022628149, 36590132748⟩,
  ⟨268, 5, 2385313, 2547410, 0, 0⟩,
  ⟨273, 5, 2547411, 2688255, 0, 0⟩,
  ⟨277, 5, 2688256, 2779593, 0, 0⟩,
  ⟨263, 4, 2779594, 2988732, 219854899108, 216222663202⟩,
  ⟨268, 4, 2988733, 3229273, 165406892302, 161774656396⟩,
  ⟨219, 1, 3229274, 3480227, 0, 0⟩]

private theorem hst_4_13 : statsWU 263 77 33 = (345015, 51808350, 17094605, 9287237190) := by decide +kernel
private theorem hpr_4_13 : checkProfile yB_lit yT_lit pB_4 pT_4 13 5 1 row_4_13 = true :=
  checkProfile_of_stats yStats_276 hst_4_13 (by decide +kernel)

private def row_4_14 : List AQInterval := [
  ⟨259, 6, 1772479, 1808400, 0, 0⟩,
  ⟨261, 6, 1808401, 1849923, 0, 0⟩,
  ⟨253, 5, 1849924, 1997642, 187238628149, 182747299085⟩,
  ⟨257, 5, 1997643, 2162851, 109094636676, 104662199217⟩,
  ⟨262, 5, 2162852, 2350554, 35798636676, 31395691695⟩,
  ⟨267, 5, 2350555, 2513957, 0, 0⟩,
  ⟨272, 5, 2513958, 2658038, 0, 0⟩,
  ⟨276, 5, 2658039, 2755896, 0, 0⟩,
  ⟨262, 4, 2755897, 2941732, 213190905925, 209583295369⟩,
  ⟨266, 4, 2941733, 3148926, 151998905925, 148415917500⟩,
  ⟨271, 4, 3148927, 3380461, 97462899108, 93879910683⟩,
  ⟨218, 1, 3380462, 3480227, 1319303727333, 1317895157313⟩]

private theorem hst_4_14 : statsWU 262 77 33 = (343485, 51405960, 17017000, 9181408620) := by decide +kernel
private theorem hpr_4_14 : checkProfile yB_lit yT_lit pB_4 pT_4 14 5 1 row_4_14 = true :=
  checkProfile_of_stats yStats_276 hst_4_14 (by decide +kernel)

private def row_4_15 : List AQInterval := [
  ⟨256, 5, 1900260, 2092000, 201182602654, 196603594468⟩,
  ⟨260, 5, 2092001, 2254824, 123638611136, 119118108275⟩,
  ⟨264, 5, 2254825, 2409283, 45686619635, 41224840991⟩,
  ⟨269, 5, 2409284, 2570433, 0, 0⟩,
  ⟨273, 5, 2570434, 2681245, 0, 0⟩,
  ⟨276, 5, 2681246, 2752086, 0, 0⟩,
  ⟨262, 4, 2752087, 2936767, 213166905925, 209559305026⟩,
  ⟨266, 4, 2936768, 3144610, 151990905925, 148407920719⟩,
  ⟨271, 4, 3144611, 3376681, 97454899108, 93871913902⟩,
  ⟨276, 4, 3376682, 3480227, 43006892302, 39423907096⟩]

private theorem hst_4_15 : statsWU 261 77 33 = (341955, 51005100, 16939395, 9076383300) := by decide +kernel
private theorem hpr_4_15 : checkProfile yB_lit yT_lit pB_4 pT_4 15 5 1 row_4_15 = true :=
  checkProfile_of_stats yStats_276 hst_4_15 (by decide +kernel)

private def row_4_16 : List AQInterval := [
  ⟨260, 5, 2028041, 2251710, 122974611136, 118454375452⟩,
  ⟨264, 5, 2251711, 2406058, 45278619635, 40817005160⟩,
  ⟨269, 5, 2406059, 2567165, 0, 0⟩,
  ⟨273, 5, 2567166, 2677100, 0, 0⟩,
  ⟨276, 5, 2677101, 2748193, 0, 0⟩,
  ⟨262, 4, 2748194, 2931864, 213118905925, 209511324340⟩,
  ⟨266, 4, 2931865, 3140348, 151966905925, 148383930376⟩,
  ⟨271, 4, 3140349, 3372948, 97430899108, 93847923559⟩,
  ⟨276, 4, 3372949, 3480227, 42982892302, 39399916753⟩]

private theorem hst_4_16 : statsWU 260 77 33 = (340425, 50605770, 16861790, 8972158170) := by decide +kernel
private theorem hpr_4_16 : checkProfile yB_lit yT_lit pB_4 pT_4 16 5 1 row_4_16 = true :=
  checkProfile_of_stats yStats_276 hst_4_16 (by decide +kernel)

private def row_4_17 : List AQInterval := [
  ⟨264, 5, 2155822, 2402873, 44750619635, 40289217614⟩,
  ⟨268, 5, 2402874, 2534509, 0, 0⟩,
  ⟨272, 5, 2534510, 2647012, 0, 0⟩,
  ⟨274, 5, 2647013, 2697845, 0, 0⟩,
  ⟨276, 5, 2697846, 2743603, 0, 0⟩,
  ⟨262, 4, 2743604, 2926744, 213030905925, 209423359749⟩,
  ⟨266, 4, 2926745, 3136140, 151918905925, 148335949690⟩,
  ⟨271, 4, 3136141, 3369265, 97382899108, 93799942873⟩,
  ⟨276, 4, 3369266, 3480227, 42934892302, 39351936067⟩]

private theorem hst_4_17 : statsWU 259 77 33 = (338895, 50207970, 16784185, 8868730170) := by decide +kernel
private theorem hpr_4_17 : checkProfile yB_lit yT_lit pB_4 pT_4 17 5 1 row_4_17 = true :=
  checkProfile_of_stats yStats_276 hst_4_17 (by decide +kernel)

private def row_4_18 : List AQInterval := [
  ⟨268, 5, 2283603, 2508248, 62398585746, 57820993920⟩,
  ⟨272, 5, 2508249, 2642814, 0, 0⟩,
  ⟨274, 5, 2642815, 2693292, 0, 0⟩,
  ⟨276, 5, 2693293, 2738719, 0, 0⟩,
  ⟨262, 4, 2738720, 2921004, 212886905925, 209279417691⟩,
  ⟨266, 4, 2921005, 3131988, 151830905925, 148247985099⟩,
  ⟨271, 4, 3131989, 3365635, 97294899108, 93711978282⟩,
  ⟨276, 4, 3365636, 3480227, 42846892302, 39263971476⟩]

private theorem hst_4_18 : statsWU 258 77 33 = (337365, 49811700, 16706580, 8766096240) := by decide +kernel
private theorem hpr_4_18 : checkProfile yB_lit yT_lit pB_4 pT_4 18 5 1 row_4_18 = true :=
  checkProfile_of_stats yStats_276 hst_4_18 (by decide +kernel)

private def row_4_19 : List AQInterval := [
  ⟨273, 5, 2411384, 2663984, 0, 0⟩,
  ⟨276, 5, 2663985, 2732502, 0, 0⟩,
  ⟨260, 4, 2732503, 2812711, 199934919588, 196376624112⟩,
  ⟨264, 4, 2812712, 3000236, 225422892302, 221766507458⟩,
  ⟨268, 4, 3000237, 3205609, 164606892302, 160974978296⟩,
  ⟨272, 4, 3205610, 3397246, 103694892302, 100087487762⟩,
  ⟨277, 4, 3397247, 3480227, 49350885509, 45743480969⟩]

private theorem hst_4_19 : statsWU 257 77 33 = (335835, 49416960, 16628975, 8664253320) := by decide +kernel
private theorem hpr_4_19 : checkProfile yB_lit yT_lit pB_4 pT_4 19 5 1 row_4_19 = true :=
  checkProfile_of_stats yStats_276 hst_4_19 (by decide +kernel)

private def row_4_20 : List AQInterval := [
  ⟨277, 5, 2539165, 2743533, 0, 0⟩,
  ⟨262, 4, 2743534, 2909729, 212390905925, 208783617269⟩,
  ⟨266, 4, 2909730, 3123843, 151478905925, 147896126735⟩,
  ⟨270, 4, 3123844, 3321477, 90486905925, 86928668391⟩,
  ⟨275, 4, 3321478, 3480227, 35950899108, 32392661574⟩]

private theorem hst_4_20 : statsWU 256 77 33 = (334305, 49023750, 16551370, 8563198350) := by decide +kernel
private theorem hpr_4_20 : checkProfile yB_lit yT_lit pB_4 pT_4 20 5 1 row_4_20 = true :=
  checkProfile_of_stats yStats_276 hst_4_20 (by decide +kernel)

private def row_4_21 : List AQInterval := [
  ⟨260, 4, 2666946, 2750521, 284782892302, 281102622478⟩,
  ⟨262, 4, 2750522, 2904179, 212006905925, 208399771781⟩,
  ⟨266, 4, 2904180, 3119204, 151190905925, 147608242619⟩,
  ⟨270, 4, 3119205, 3317588, 90278905925, 86720752085⟩,
  ⟨275, 4, 3317589, 3480227, 35742899108, 32184745268⟩]

private theorem hst_4_21 : statsWU 255 77 33 = (332775, 48632070, 16473765, 8462928270) := by decide +kernel
private theorem hpr_4_21 : checkProfile yB_lit yT_lit pB_4 pT_4 21 5 1 row_4_21 = true :=
  checkProfile_of_stats yStats_276 hst_4_21 (by decide +kernel)

private def row_4_22 : List AQInterval := [
  ⟨263, 4, 2794727, 2943364, 217574899108, 213943580617⟩,
  ⟨267, 4, 2943365, 3155655, 156982899108, 153375961323⟩,
  ⟨271, 4, 3155656, 3351060, 96270899108, 92688390314⟩,
  ⟨276, 4, 3351061, 3480227, 41822892302, 38240383508⟩]

private theorem hst_4_22 : statsWU 254 77 33 = (331245, 48241920, 16396160, 8363440020) := by decide +kernel
private theorem hpr_4_22 : checkProfile yB_lit yT_lit pB_4 pT_4 22 5 1 row_4_22 = true :=
  checkProfile_of_stats yStats_276 hst_4_22 (by decide +kernel)

private def row_4_23 : List AQInterval := [
  ⟨267, 4, 2922508, 3151263, 156374899108, 152768205967⟩,
  ⟨271, 4, 3151264, 3347245, 95782899108, 92200586673⟩,
  ⟨276, 4, 3347246, 3480227, 41334892302, 37752579867⟩]

private theorem hst_4_23 : statsWU 253 77 33 = (329715, 47853300, 16318555, 8264730540) := by decide +kernel
private theorem hpr_4_23 : checkProfile yB_lit yT_lit pB_4 pT_4 23 5 1 row_4_23 = true :=
  checkProfile_of_stats yStats_276 hst_4_23 (by decide +kernel)

private def row_4_24 : List AQInterval := [
  ⟨270, 4, 3050289, 3305812, 89118905925, 85561218840⟩,
  ⟨275, 4, 3305813, 3480227, 34582899108, 31025212023⟩]

private theorem hst_4_24 : statsWU 252 77 33 = (328185, 47466210, 16240950, 8166796770) := by decide +kernel
private theorem hpr_4_24 : checkProfile yB_lit yT_lit pB_4 pT_4 24 5 1 row_4_24 = true :=
  checkProfile_of_stats yStats_276 hst_4_24 (by decide +kernel)

private def row_4_25 : List AQInterval := [
  ⟨272, 4, 3178070, 3375522, 100294892302, 96688855837⟩,
  ⟨276, 4, 3375523, 3480227, 39982892302, 36401123878⟩]

private theorem hst_4_25 : statsWU 251 77 33 = (326655, 47080650, 16163345, 8069635650) := by decide +kernel
private theorem hpr_4_25 : checkProfile yB_lit yT_lit pB_4 pT_4 25 5 1 row_4_25 = true :=
  checkProfile_of_stats yStats_276 hst_4_25 (by decide +kernel)

private def group4 : List (ℕ × List AQInterval) := [(4, row_4_4), (5, row_4_5), (6, row_4_6), (7, row_4_7), (8, row_4_8), (9, row_4_9), (10, row_4_10), (11, row_4_11), (12, row_4_12), (13, row_4_13), (14, row_4_14), (15, row_4_15), (16, row_4_16), (17, row_4_17), (18, row_4_18), (19, row_4_19), (20, row_4_20), (21, row_4_21), (22, row_4_22), (23, row_4_23), (24, row_4_24), (25, row_4_25)]

theorem group4_ok : checkGroup 5 1 group4 = true := by
  apply checkGroup_of_tables yTables_eq_lit hpT_4
  unfold group4
  refine checkGroup_go_cons rfl hpr_4_4 ?_
  refine checkGroup_go_cons rfl hpr_4_5 ?_
  refine checkGroup_go_cons rfl hpr_4_6 ?_
  refine checkGroup_go_cons rfl hpr_4_7 ?_
  refine checkGroup_go_cons rfl hpr_4_8 ?_
  refine checkGroup_go_cons rfl hpr_4_9 ?_
  refine checkGroup_go_cons rfl hpr_4_10 ?_
  refine checkGroup_go_cons rfl hpr_4_11 ?_
  refine checkGroup_go_cons rfl hpr_4_12 ?_
  refine checkGroup_go_cons rfl hpr_4_13 ?_
  refine checkGroup_go_cons rfl hpr_4_14 ?_
  refine checkGroup_go_cons rfl hpr_4_15 ?_
  refine checkGroup_go_cons rfl hpr_4_16 ?_
  refine checkGroup_go_cons rfl hpr_4_17 ?_
  refine checkGroup_go_cons rfl hpr_4_18 ?_
  refine checkGroup_go_cons rfl hpr_4_19 ?_
  refine checkGroup_go_cons rfl hpr_4_20 ?_
  refine checkGroup_go_cons rfl hpr_4_21 ?_
  refine checkGroup_go_cons rfl hpr_4_22 ?_
  refine checkGroup_go_cons rfl hpr_4_23 ?_
  refine checkGroup_go_cons rfl hpr_4_24 ?_
  refine checkGroup_go_cons rfl hpr_4_25 ?_
  exact checkGroup_go_nil

private def pB_5 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1517)) (.node (.leaf 3065) (.leaf 4656))) (.node (.node (.leaf 7748) (.leaf 10911)) (.node (.leaf 14146) (.leaf 18874)))) (.node (.node (.node (.leaf 23700) (.leaf 28634)) (.node (.leaf 35041) (.leaf 41579))) (.node (.node (.leaf 48250) (.leaf 56379)) (.node (.leaf 64662) (.leaf 73107))))) (.node (.node (.node (.node (.leaf 82986) (.leaf 93045)) (.node (.leaf 103287) (.leaf 114941))) (.node (.node (.leaf 126794) (.leaf 138852)) (.node (.leaf 152294) (.leaf 165954)))) (.node (.node (.node (.leaf 179836) (.leaf 195073)) (.node (.leaf 210543) (.leaf 226250))) (.node (.node (.leaf 243280) (.leaf 260555)) (.node (.leaf 278079) (.leaf 296891)))))) (.node (.node (.node (.node (.node (.leaf 315957) (.leaf 335281)) (.node (.leaf 355856) (.leaf 376692))) (.node (.node (.leaf 397795) (.leaf 420110)) (.node (.leaf 442694) (.leaf 465551)))) (.node (.node (.node (.leaf 489583) (.leaf 513888)) (.node (.leaf 538475) (.leaf 564195))) (.node (.node (.leaf 590196) (.leaf 616482)) (.node (.leaf 643864) (.leaf 671528))))) (.node (.node (.node (.node (.leaf 699486) (.leaf 728495)) (.node (.leaf 757794) (.leaf 787387))) (.node (.node (.leaf 817994) (.leaf 848889)) (.node (.leaf 880087) (.leaf 912251)))) (.node (.node (.node (.leaf 944711) (.leaf 977471)) (.node (.leaf 1011160) (.leaf 1045140))) (.node (.node (.leaf 1079429) (.leaf 1114597)) (.node (.leaf 1150064) (.leaf 1185836))))))) (.node (.node (.node (.node (.node (.node (.leaf 1222450) (.leaf 1259358)) (.node (.leaf 1296580) (.leaf 1334594))) (.node (.node (.leaf 1372910) (.leaf 1411536)) (.node (.leaf 1450917) (.leaf 1490595)))) (.node (.node (.node (.leaf 1530592) (.leaf 1571294)) (.node (.leaf 1612301) (.leaf 1653623))) (.node (.node (.leaf 1695613) (.leaf 1737903)) (.node (.leaf 1780517) (.leaf 1823749))))) (.node (.node (.node (.node (.leaf 1867289) (.leaf 1911149)) (.node (.leaf 1955590) (.leaf 2000334))) (.node (.node (.leaf 2045407) (.leaf 2091011)) (.node (.leaf 2136926) (.leaf 2183166)))) (.node (.node (.node (.leaf 2229900) (.leaf 2276940)) (.node (.leaf 2324314) (.leaf 2372132))) (.node (.node (.leaf 2420264) (.leaf 2468726)) (.node (.leaf 2517595) (.leaf 2566773)))))) (.node (.node (.node (.node (.node (.leaf 2616290) (.leaf 2666164)) (.node (.leaf 2716355) (.leaf 2766881))) (.node (.node (.leaf 2817727) (.leaf 2868886)) (.node (.leaf 2920343) (.leaf 2972117)))) (.node (.node (.node (.leaf 3024167) (.leaf 3076512)) (.node (.leaf 3129138) (.leaf 3182037))) (.node (.node (.leaf 3235195) (.leaf 3288632)) (.node (.leaf 3342306) (.leaf 3396237))))) (.node (.node (.node (.node (.leaf 3450412) (.leaf 3504822)) (.node (.leaf 3559454) (.leaf 3614329))) (.node (.node (.leaf 3669404) (.leaf 3724700)) (.node (.leaf 3780205) (.leaf 3835909)))) (.node (.node (.node (.leaf 3891800) (.leaf 3947900)) (.node (.leaf 4004165) (.leaf 4060617))) (.node (.node (.leaf 4117245) (.leaf 4174038)) (.node (.leaf 4230986) (.leaf 4288079)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 4345307) (.leaf 4402661)) (.node (.leaf 4460132) (.leaf 4517711))) (.node (.node (.leaf 4575390) (.leaf 4633161)) (.node (.leaf 4691016) (.leaf 4748948)))) (.node (.node (.node (.leaf 4806950) (.leaf 4865015)) (.node (.leaf 4923137) (.leaf 4981310))) (.node (.node (.leaf 5039528) (.leaf 5097786)) (.node (.leaf 5156079) (.leaf 5214402))))) (.node (.node (.node (.node (.leaf 5272751) (.leaf 5331122)) (.node (.leaf 5389511) (.leaf 5447915))) (.node (.node (.leaf 5506331) (.leaf 5564756)) (.node (.leaf 5623188) (.leaf 5681625)))) (.node (.node (.node (.leaf 5740065) (.leaf 5798507)) (.node (.leaf 5856950) (.leaf 5915393))) (.node (.node (.leaf 5973836) (.leaf 6032279)) (.node (.leaf 6090722) (.leaf 6149165)))))) (.node (.node (.node (.node (.node (.leaf 6207608) (.leaf 6266051)) (.node (.leaf 6324494) (.leaf 6382937))) (.node (.node (.leaf 6441380) (.leaf 6499823)) (.node (.leaf 6558266) (.leaf 6616709)))) (.node (.node (.node (.leaf 6675152) (.leaf 6733595)) (.node (.leaf 6792038) (.leaf 6850481))) (.node (.node (.leaf 6908924) (.leaf 6967367)) (.node (.leaf 7025810) (.leaf 7084253))))) (.node (.node (.node (.node (.leaf 7142696) (.leaf 7201139)) (.node (.leaf 7259582) (.leaf 7318025))) (.node (.node (.leaf 7376468) (.leaf 7434911)) (.node (.leaf 7493354) (.leaf 7551797)))) (.node (.node (.node (.leaf 7610240) (.leaf 7668683)) (.node (.leaf 7727126) (.leaf 7785569))) (.node (.node (.leaf 7844012) (.leaf 7902455)) (.node (.leaf 7960898) (.leaf 8019341))))))) (.node (.node (.node (.node (.node (.node (.leaf 8077784) (.leaf 8136227)) (.node (.leaf 8194670) (.leaf 8253113))) (.node (.node (.leaf 8311556) (.leaf 8369999)) (.node (.leaf 8428442) (.leaf 8486885)))) (.node (.node (.node (.leaf 8545328) (.leaf 8603771)) (.node (.leaf 8662214) (.leaf 8720657))) (.node (.node (.leaf 8779100) (.leaf 8837543)) (.node (.leaf 8895986) (.leaf 8954429))))) (.node (.node (.node (.node (.leaf 9012872) (.leaf 9071315)) (.node (.leaf 9129758) (.leaf 9188201))) (.node (.node (.leaf 9246644) (.leaf 9305087)) (.node (.leaf 9363530) (.leaf 9421973)))) (.node (.node (.node (.leaf 9480416) (.leaf 9538859)) (.node (.leaf 9597302) (.leaf 9655745))) (.node (.node (.leaf 9714188) (.leaf 9772631)) (.node (.leaf 9831074) (.leaf 9889517)))))) (.node (.node (.node (.node (.node (.leaf 9947960) (.leaf 10006403)) (.node (.leaf 10064846) (.leaf 10123289))) (.node (.node (.leaf 10181732) (.leaf 10240175)) (.node (.leaf 10298618) (.leaf 10357061)))) (.node (.node (.node (.leaf 10415504) (.leaf 10473947)) (.node (.leaf 10532390) (.leaf 10590833))) (.node (.node (.leaf 10649276) (.leaf 10707719)) (.node (.leaf 10766162) (.leaf 10824605))))) (.node (.node (.node (.node (.leaf 10883048) (.leaf 10941491)) (.node (.leaf 10999934) (.leaf 11058377))) (.node (.node (.leaf 11116820) (.leaf 11175263)) (.node (.leaf 11233706) (.leaf 11292149)))) (.node (.node (.node (.leaf 11350592) (.leaf 11409035)) (.node (.leaf 11467478) (.leaf 11525921))) (.node (.node (.leaf 11584364) (.leaf 11642807)) (.node (.leaf 11701250) (.leaf 11759693))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 11818136) (.leaf 11876579)) (.node (.leaf 11935022) (.leaf 11993465))) (.node (.node (.leaf 12051908) (.leaf 12110351)) (.node (.leaf 12168794) (.leaf 12227237)))) (.node (.node (.node (.leaf 12285680) (.leaf 12344123)) (.node (.leaf 12402566) (.leaf 12461009))) (.node (.node (.leaf 12519452) (.leaf 12577895)) (.node (.leaf 12636338) (.leaf 12694781))))) (.node (.node (.node (.node (.leaf 12753224) (.leaf 12811667)) (.node (.leaf 12870110) (.leaf 12928553))) (.node (.node (.leaf 12986996) (.leaf 13045439)) (.node (.leaf 13103882) (.leaf 13162325)))) (.node (.node (.node (.leaf 13220768) (.leaf 13279211)) (.node (.leaf 13337654) (.leaf 13396097))) (.node (.node (.leaf 13454540) (.leaf 13512983)) (.node (.leaf 13571426) (.leaf 13629869)))))) (.node (.node (.node (.node (.node (.leaf 13688312) (.leaf 13746755)) (.node (.leaf 13805198) (.leaf 13863641))) (.node (.node (.leaf 13922084) (.leaf 13980527)) (.node (.leaf 14038970) (.leaf 14097413)))) (.node (.node (.node (.leaf 14155856) (.leaf 14214299)) (.node (.leaf 14272742) (.leaf 14331185))) (.node (.node (.leaf 14389628) (.leaf 14448071)) (.node (.leaf 14506514) (.leaf 14564957))))) (.node (.node (.node (.node (.leaf 14623400) (.leaf 14681843)) (.node (.leaf 14740286) (.leaf 14798729))) (.node (.node (.leaf 14857172) (.leaf 14915615)) (.node (.leaf 14974058) (.leaf 15032501)))) (.node (.node (.node (.leaf 15090944) (.leaf 15149387)) (.node (.leaf 15207830) (.leaf 15266273))) (.node (.node (.leaf 15324716) (.leaf 15383159)) (.node (.leaf 15441602) (.leaf 15500045))))))) (.node (.node (.node (.node (.node (.node (.leaf 15558488) (.leaf 15616931)) (.node (.leaf 15675374) (.leaf 15733817))) (.node (.node (.leaf 15792260) (.leaf 15850703)) (.node (.leaf 15909146) (.leaf 15967589)))) (.node (.node (.node (.leaf 16026032) (.leaf 16084475)) (.node (.leaf 16142918) (.leaf 16201361))) (.node (.node (.leaf 16259804) (.leaf 16318247)) (.node (.leaf 16376690) (.leaf 16435133))))) (.node (.node (.node (.node (.leaf 16493576) (.leaf 16552019)) (.node (.leaf 16610462) (.leaf 16668905))) (.node (.node (.leaf 16727348) (.leaf 16785791)) (.node (.leaf 16844234) (.leaf 16902677)))) (.node (.node (.node (.leaf 16961120) (.leaf 17019563)) (.node (.leaf 17078006) (.leaf 17136449))) (.node (.node (.leaf 17194892) (.leaf 17253335)) (.node (.leaf 17311778) (.leaf 17370221)))))) (.node (.node (.node (.node (.node (.leaf 17428664) (.leaf 17487107)) (.node (.leaf 17545550) (.leaf 17603993))) (.node (.node (.leaf 17662436) (.leaf 17720879)) (.node (.leaf 17779322) (.leaf 17837765)))) (.node (.node (.node (.leaf 17896208) (.leaf 17954651)) (.node (.leaf 18013094) (.leaf 18071537))) (.node (.node (.leaf 18129980) (.leaf 18188423)) (.node (.leaf 18246866) (.leaf 18305309))))) (.node (.node (.node (.node (.leaf 18363752) (.leaf 18422195)) (.node (.leaf 18480638) (.leaf 18539081))) (.node (.node (.leaf 18597524) (.leaf 18655967)) (.node (.leaf 18714410) (.leaf 18772853)))) (.node (.node (.node (.leaf 18831296) (.leaf 18889739)) (.node (.leaf 18948182) (.leaf 19006625))) (.node (.node (.leaf 19065068) (.leaf 19123511)) (.node (.leaf 19181954) (.leaf 19240397)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 19298840) (.leaf 19357283)) (.node (.leaf 19415726) (.leaf 19474169))) (.node (.node (.leaf 19532612) (.leaf 19591055)) (.node (.leaf 19649498) (.leaf 19707941)))) (.node (.node (.node (.leaf 19766384) (.leaf 19824827)) (.node (.leaf 19883270) (.leaf 19941713))) (.node (.node (.leaf 20000156) (.leaf 20058599)) (.node (.leaf 20117042) (.leaf 20175485))))) (.node (.node (.node (.node (.leaf 20233928) (.leaf 20292371)) (.node (.leaf 20350814) (.leaf 20409257))) (.node (.node (.leaf 20467700) (.leaf 20526143)) (.node (.leaf 20584586) (.leaf 20643029)))) (.node (.node (.node (.leaf 20701472) (.leaf 20759915)) (.node (.leaf 20818358) (.leaf 20876801))) (.node (.node (.leaf 20935244) (.leaf 20993687)) (.node (.leaf 21052130) (.leaf 21110573)))))) (.node (.node (.node (.node (.node (.leaf 21169016) (.leaf 21227459)) (.node (.leaf 21285902) (.leaf 21344345))) (.node (.node (.leaf 21402788) (.leaf 21461231)) (.node (.leaf 21519674) (.leaf 21578117)))) (.node (.node (.node (.leaf 21636560) (.leaf 21695003)) (.node (.leaf 21753446) (.leaf 21811889))) (.node (.node (.leaf 21870332) (.leaf 21928775)) (.node (.leaf 21987218) (.leaf 22045661))))) (.node (.node (.node (.node (.leaf 22104104) (.leaf 22162547)) (.node (.leaf 22220990) (.leaf 22279433))) (.node (.node (.leaf 22337876) (.leaf 22396319)) (.node (.leaf 22454762) (.leaf 22513205)))) (.node (.node (.node (.leaf 22571648) (.leaf 22630091)) (.node (.leaf 22688534) (.leaf 22746977))) (.node (.node (.leaf 22805420) (.leaf 22863863)) (.node (.leaf 22922306) (.leaf 22980749))))))) (.node (.node (.node (.node (.node (.node (.leaf 23039192) (.leaf 23097635)) (.node (.leaf 23156078) (.leaf 23214521))) (.node (.node (.leaf 23272964) (.leaf 23331407)) (.node (.leaf 23389850) (.leaf 23448293)))) (.node (.node (.node (.leaf 23506736) (.leaf 23565179)) (.node (.leaf 23623622) (.leaf 23682065))) (.node (.node (.leaf 23740508) (.leaf 23798951)) (.node (.leaf 23857394) (.leaf 23915837))))) (.node (.node (.node (.node (.leaf 23974280) (.leaf 24032723)) (.node (.leaf 24091166) (.leaf 24149609))) (.node (.node (.leaf 24208052) (.leaf 24266495)) (.node (.leaf 24324938) (.leaf 24383381)))) (.node (.node (.node (.leaf 24441824) (.leaf 24500267)) (.node (.leaf 24558710) (.leaf 24617153))) (.node (.node (.leaf 24675596) (.leaf 24734039)) (.node (.leaf 24792482) (.leaf 24850925)))))) (.node (.node (.node (.node (.node (.leaf 24909368) (.leaf 24967811)) (.node (.leaf 25026254) (.leaf 25084697))) (.node (.node (.leaf 25143140) (.leaf 25201583)) (.node (.leaf 25260026) (.leaf 25318469)))) (.node (.node (.node (.leaf 25376912) (.leaf 25435355)) (.node (.leaf 25493798) (.leaf 25552241))) (.node (.node (.leaf 25610684) (.leaf 25669127)) (.node (.leaf 25727570) (.leaf 25786013))))) (.node (.node (.node (.node (.leaf 25844456) (.leaf 25902899)) (.node (.leaf 25961342) (.leaf 26019785))) (.node (.node (.leaf 26078228) (.leaf 26136671)) (.node (.leaf 26195114) (.leaf 26253557)))) (.node (.node (.node (.leaf 26312000) (.leaf 26370443)) (.node (.leaf 26428886) (.leaf 26487329))) (.node (.node (.leaf 26545772) (.leaf 26604215)) (.node (.leaf 26662658) (.leaf 26721101))))))))))
private def pT_5 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24530) (.leaf 27336))) (.node (.node (.leaf 30373) (.leaf 33654)) (.node (.leaf 37189) (.leaf 40991)))) (.node (.node (.node (.leaf 45070) (.leaf 49440)) (.node (.leaf 54110) (.leaf 59095))) (.node (.node (.leaf 64404) (.leaf 70052)) (.node (.leaf 76048) (.leaf 82408))))) (.node (.node (.node (.node (.leaf 89140) (.leaf 96261)) (.node (.leaf 103779) (.leaf 111711))) (.node (.node (.leaf 120065) (.leaf 128859)) (.node (.leaf 138100) (.leaf 147807)))) (.node (.node (.node (.leaf 157987) (.leaf 168659)) (.node (.leaf 179830) (.leaf 191520))) (.node (.node (.leaf 203735) (.leaf 216495)) (.node (.leaf 229807) (.leaf 243690))))))) (.node (.node (.node (.node (.node (.node (.leaf 258151) (.leaf 273210)) (.node (.leaf 288873) (.leaf 305160))) (.node (.node (.leaf 322078) (.leaf 339646)) (.node (.leaf 357871) (.leaf 376773)))) (.node (.node (.node (.leaf 396358) (.leaf 416646)) (.node (.leaf 437644) (.leaf 459371))) (.node (.node (.leaf 481834) (.leaf 505053)) (.node (.leaf 529034) (.leaf 553797))))) (.node (.node (.node (.node (.leaf 579349) (.leaf 605709)) (.node (.leaf 632884) (.leaf 660894))) (.node (.node (.leaf 689745) (.leaf 719457)) (.node (.leaf 750037) (.leaf 781504)))) (.node (.node (.node (.leaf 813865) (.leaf 847140)) (.node (.leaf 881335) (.leaf 916470))) (.node (.node (.leaf 952552) (.leaf 989600)) (.node (.leaf 1027621) (.leaf 1066635)))))) (.node (.node (.node (.node (.node (.leaf 1106648) (.leaf 1147680)) (.node (.leaf 1189738) (.leaf 1232841))) (.node (.node (.leaf 1276996) (.leaf 1322222)) (.node (.leaf 1368526) (.leaf 1415926)))) (.node (.node (.node (.leaf 1464430) (.leaf 1514055)) (.node (.leaf 1564809) (.leaf 1616709))) (.node (.node (.leaf 1669763) (.leaf 1723987)) (.node (.leaf 1779390) (.leaf 1835987))))) (.node (.node (.node (.node (.leaf 1893787) (.leaf 1952805)) (.node (.leaf 2013050) (.leaf 2074536))) (.node (.node (.leaf 2137273) (.leaf 2201274)) (.node (.leaf 2266549) (.leaf 2333111)))) (.node (.node (.node (.leaf 2400970) (.leaf 2470138)) (.node (.leaf 2540626) (.leaf 2612445))) (.node (.node (.leaf 2685606) (.leaf 2760120)) (.node (.leaf 2835997) (.leaf 2913247)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2991880) (.leaf 3071905)) (.node (.leaf 3153331) (.leaf 3236167))) (.node (.node (.leaf 3320421) (.leaf 3406101)) (.node (.leaf 3493215) (.leaf 3581770)))) (.node (.node (.node (.leaf 3671773) (.leaf 3763231)) (.node (.leaf 3856150) (.leaf 3950536))) (.node (.node (.leaf 4046395) (.leaf 4143732)) (.node (.leaf 4242552) (.leaf 4342860))))) (.node (.node (.node (.node (.leaf 4444660) (.leaf 4547956)) (.node (.leaf 4652752) (.leaf 4759051))) (.node (.node (.leaf 4866856) (.leaf 4976170)) (.node (.leaf 5086995) (.leaf 5199333)))) (.node (.node (.node (.leaf 5313186) (.leaf 5428555)) (.node (.leaf 5545441) (.leaf 5663845))) (.node (.node (.leaf 5783767) (.leaf 5905207)) (.node (.leaf 6028165) (.leaf 6152641)))))) (.node (.node (.node (.node (.node (.leaf 6278635) (.leaf 6406147)) (.node (.leaf 6535177) (.leaf 6665725))) (.node (.node (.leaf 6797791) (.leaf 6931375)) (.node (.leaf 7066477) (.leaf 7203097)))) (.node (.node (.node (.leaf 7341235) (.leaf 7480891)) (.node (.leaf 7622065) (.leaf 7764757))) (.node (.node (.leaf 7908967) (.leaf 8054695)) (.node (.leaf 8201941) (.leaf 8350705))))) (.node (.node (.node (.node (.leaf 8500987) (.leaf 8652787)) (.node (.leaf 8806105) (.leaf 8960941))) (.node (.node (.leaf 9117295) (.leaf 9275167)) (.node (.leaf 9434557) (.leaf 9595465)))) (.node (.node (.node (.leaf 9757891) (.leaf 9921835)) (.node (.leaf 10087297) (.leaf 10254277))) (.node (.node (.leaf 10422775) (.leaf 10592791)) (.node (.leaf 10764325) (.leaf 10937377))))))) (.node (.node (.node (.node (.node (.node (.leaf 11111947) (.leaf 11288035)) (.node (.leaf 11465641) (.leaf 11644765))) (.node (.node (.leaf 11825407) (.leaf 12007567)) (.node (.leaf 12191245) (.leaf 12376441)))) (.node (.node (.node (.leaf 12563155) (.leaf 12751387)) (.node (.leaf 12941137) (.leaf 13132405))) (.node (.node (.leaf 13325191) (.leaf 13519495)) (.node (.leaf 13715317) (.leaf 13912657))))) (.node (.node (.node (.node (.leaf 14111515) (.leaf 14311891)) (.node (.leaf 14513785) (.leaf 14717197))) (.node (.node (.leaf 14922127) (.leaf 15128575)) (.node (.leaf 15336541) (.leaf 15546025)))) (.node (.node (.node (.leaf 15757027) (.leaf 15969547)) (.node (.leaf 16183585) (.leaf 16399141))) (.node (.node (.leaf 16616215) (.leaf 16834807)) (.node (.leaf 17054917) (.leaf 17276545)))))) (.node (.node (.node (.node (.node (.leaf 17499691) (.leaf 17724355)) (.node (.leaf 17950537) (.leaf 18178237))) (.node (.node (.leaf 18407455) (.leaf 18638191)) (.node (.leaf 18870445) (.leaf 19104217)))) (.node (.node (.node (.leaf 19339507) (.leaf 19576315)) (.node (.leaf 19814641) (.leaf 20054485))) (.node (.node (.leaf 20295847) (.leaf 20538727)) (.node (.leaf 20783125) (.leaf 21029041))))) (.node (.node (.node (.node (.leaf 21276475) (.leaf 21525427)) (.node (.leaf 21775897) (.leaf 22027885))) (.node (.node (.leaf 22281391) (.leaf 22536415)) (.node (.leaf 22792957) (.leaf 23051017)))) (.node (.node (.node (.leaf 23310595) (.leaf 23571691)) (.node (.leaf 23834305) (.leaf 24098437))) (.node (.node (.leaf 24364087) (.leaf 24631255)) (.node (.leaf 24899941) (.leaf 25170145))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 25441867) (.leaf 25715107)) (.node (.leaf 25989865) (.leaf 26266141))) (.node (.node (.leaf 26543935) (.leaf 26823247)) (.node (.leaf 27104077) (.leaf 27386425)))) (.node (.node (.node (.leaf 27670291) (.leaf 27955675)) (.node (.leaf 28242577) (.leaf 28530997))) (.node (.node (.leaf 28820935) (.leaf 29112391)) (.node (.leaf 29405365) (.leaf 29699857))))) (.node (.node (.node (.node (.leaf 29995867) (.leaf 30293395)) (.node (.leaf 30592441) (.leaf 30893005))) (.node (.node (.leaf 31195087) (.leaf 31498687)) (.node (.leaf 31803805) (.leaf 32110441)))) (.node (.node (.node (.leaf 32418595) (.leaf 32728267)) (.node (.leaf 33039457) (.leaf 33352165))) (.node (.node (.leaf 33666391) (.leaf 33982135)) (.node (.leaf 34299397) (.leaf 34618177)))))) (.node (.node (.node (.node (.node (.leaf 34938475) (.leaf 35260291)) (.node (.leaf 35583625) (.leaf 35908477))) (.node (.node (.leaf 36234847) (.leaf 36562735)) (.node (.leaf 36892141) (.leaf 37223065)))) (.node (.node (.node (.leaf 37555507) (.leaf 37889467)) (.node (.leaf 38224945) (.leaf 38561941))) (.node (.node (.leaf 38900455) (.leaf 39240487)) (.node (.leaf 39582037) (.leaf 39925105))))) (.node (.node (.node (.node (.leaf 40269691) (.leaf 40615795)) (.node (.leaf 40963417) (.leaf 41312557))) (.node (.node (.leaf 41663215) (.leaf 42015391)) (.node (.leaf 42369085) (.leaf 42724297)))) (.node (.node (.node (.leaf 43081027) (.leaf 43439275)) (.node (.leaf 43799041) (.leaf 44160325))) (.node (.node (.leaf 44523127) (.leaf 44887447)) (.node (.leaf 45253285) (.leaf 45620641))))))) (.node (.node (.node (.node (.node (.node (.leaf 45989515) (.leaf 46359907)) (.node (.leaf 46731817) (.leaf 47105245))) (.node (.node (.leaf 47480191) (.leaf 47856655)) (.node (.leaf 48234637) (.leaf 48614137)))) (.node (.node (.node (.leaf 48995155) (.leaf 49377691)) (.node (.leaf 49761745) (.leaf 50147317))) (.node (.node (.leaf 50534407) (.leaf 50923015)) (.node (.leaf 51313141) (.leaf 51704785))))) (.node (.node (.node (.node (.leaf 52097947) (.leaf 52492627)) (.node (.leaf 52888825) (.leaf 53286541))) (.node (.node (.leaf 53685775) (.leaf 54086527)) (.node (.leaf 54488797) (.leaf 54892585)))) (.node (.node (.node (.leaf 55297891) (.leaf 55704715)) (.node (.leaf 56113057) (.leaf 56522917))) (.node (.node (.leaf 56934295) (.leaf 57347191)) (.node (.leaf 57761605) (.leaf 58177537)))))) (.node (.node (.node (.node (.node (.leaf 58594987) (.leaf 59013955)) (.node (.leaf 59434441) (.leaf 59856445))) (.node (.node (.leaf 60279967) (.leaf 60705007)) (.node (.leaf 61131565) (.leaf 61559641)))) (.node (.node (.node (.leaf 61989235) (.leaf 62420347)) (.node (.leaf 62852977) (.leaf 63287125))) (.node (.node (.leaf 63722791) (.leaf 64159975)) (.node (.leaf 64598677) (.leaf 65038897))))) (.node (.node (.node (.node (.leaf 65480635) (.leaf 65923891)) (.node (.leaf 66368665) (.leaf 66814957))) (.node (.node (.leaf 67262767) (.leaf 67712095)) (.node (.leaf 68162941) (.leaf 68615305)))) (.node (.node (.node (.leaf 69069187) (.leaf 69524587)) (.node (.leaf 69981505) (.leaf 70439941))) (.node (.node (.leaf 70899895) (.leaf 71361367)) (.node (.leaf 71824357) (.leaf 72288865)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 72754891) (.leaf 73222435)) (.node (.leaf 73691497) (.leaf 74162077))) (.node (.node (.leaf 74634175) (.leaf 75107791)) (.node (.leaf 75582925) (.leaf 76059577)))) (.node (.node (.node (.leaf 76537747) (.leaf 77017435)) (.node (.leaf 77498641) (.leaf 77981365))) (.node (.node (.leaf 78465607) (.leaf 78951367)) (.node (.leaf 79438645) (.leaf 79927441))))) (.node (.node (.node (.node (.leaf 80417755) (.leaf 80909587)) (.node (.leaf 81402937) (.leaf 81897805))) (.node (.node (.leaf 82394191) (.leaf 82892095)) (.node (.leaf 83391517) (.leaf 83892457)))) (.node (.node (.node (.leaf 84394915) (.leaf 84898891)) (.node (.leaf 85404385) (.leaf 85911397))) (.node (.node (.leaf 86419927) (.leaf 86929975)) (.node (.leaf 87441541) (.leaf 87954625)))))) (.node (.node (.node (.node (.node (.leaf 88469227) (.leaf 88985347)) (.node (.leaf 89502985) (.leaf 90022141))) (.node (.node (.leaf 90542815) (.leaf 91065007)) (.node (.leaf 91588717) (.leaf 92113945)))) (.node (.node (.node (.leaf 92640691) (.leaf 93168955)) (.node (.leaf 93698737) (.leaf 94230037))) (.node (.node (.leaf 94762855) (.leaf 95297191)) (.node (.leaf 95833045) (.leaf 96370417))))) (.node (.node (.node (.node (.leaf 96909307) (.leaf 97449715)) (.node (.leaf 97991641) (.leaf 98535085))) (.node (.node (.leaf 99080047) (.leaf 99626527)) (.node (.leaf 100174525) (.leaf 100724041)))) (.node (.node (.node (.leaf 101275075) (.leaf 101827627)) (.node (.leaf 102381697) (.leaf 102937285))) (.node (.node (.leaf 103494391) (.leaf 104053015)) (.node (.leaf 104613157) (.leaf 105174817))))))) (.node (.node (.node (.node (.node (.node (.leaf 105737995) (.leaf 106302691)) (.node (.leaf 106868905) (.leaf 107436637))) (.node (.node (.leaf 108005887) (.leaf 108576655)) (.node (.leaf 109148941) (.leaf 109722745)))) (.node (.node (.node (.leaf 110298067) (.leaf 110874907)) (.node (.leaf 111453265) (.leaf 112033141))) (.node (.node (.leaf 112614535) (.leaf 113197447)) (.node (.leaf 113781877) (.leaf 114367825))))) (.node (.node (.node (.node (.leaf 114955291) (.leaf 115544275)) (.node (.leaf 116134777) (.leaf 116726797))) (.node (.node (.leaf 117320335) (.leaf 117915391)) (.node (.leaf 118511965) (.leaf 119110057)))) (.node (.node (.node (.leaf 119709667) (.leaf 120310795)) (.node (.leaf 120913441) (.leaf 121517605))) (.node (.node (.leaf 122123287) (.leaf 122730487)) (.node (.leaf 123339205) (.leaf 123949441)))))) (.node (.node (.node (.node (.node (.leaf 124561195) (.leaf 125174467)) (.node (.leaf 125789257) (.leaf 126405565))) (.node (.node (.leaf 127023391) (.leaf 127642735)) (.node (.leaf 128263597) (.leaf 128885977)))) (.node (.node (.node (.leaf 129509875) (.leaf 130135291)) (.node (.leaf 130762225) (.leaf 131390677))) (.node (.node (.leaf 132020647) (.leaf 132652135)) (.node (.leaf 133285141) (.leaf 133919665))))) (.node (.node (.node (.node (.leaf 134555707) (.leaf 135193267)) (.node (.leaf 135832345) (.leaf 136472941))) (.node (.node (.leaf 137115055) (.leaf 137758687)) (.node (.leaf 138403837) (.leaf 139050505)))) (.node (.node (.node (.leaf 139698691) (.leaf 140348395)) (.node (.leaf 140999617) (.leaf 141652357))) (.node (.node (.leaf 142306615) (.leaf 142962391)) (.node (.leaf 143619685) (.leaf 144278497))))))))))

private theorem hpT_5 : buildWUTables (W_BIG - 5) (U_BIG - 2) = (pB_5, pT_5) := by decide +kernel

private def row_5_3 : List AQInterval := [
  ⟨233, 8, 366888, 633149, 0, 0⟩,
  ⟨227, 7, 633150, 775918, 85854055614, 79560530772⟩,
  ⟨232, 7, 775919, 902788, 0, 0⟩,
  ⟨237, 7, 902789, 1010382, 0, 0⟩,
  ⟨234, 6, 1010383, 1116368, 178134348676, 172747059247⟩,
  ⟨239, 6, 1116369, 1279204, 89942358900, 84623466783⟩,
  ⟨244, 6, 1279205, 1432790, 1838369139, 0⟩,
  ⟨210, 1, 1432791, 3480227, 1591007722224, 1589473379436⟩]

private theorem hst_5_3 : statsWU 273 77 32 = (357489, 55476322, 17668739, 10308766336) := by decide +kernel
private theorem hpr_5_3 : checkProfile yB_lit yT_lit pB_5 pT_5 3 5 2 row_5_3 = true :=
  checkProfile_of_stats yStats_276 hst_5_3 (by decide +kernel)

private def row_5_4 : List AQInterval := [
  ⟨227, 7, 494669, 739885, 194325973125, 187723269771⟩,
  ⟨231, 7, 739886, 877713, 0, 0⟩,
  ⟨236, 7, 877714, 987592, 0, 0⟩,
  ⟨234, 6, 987593, 1113677, 178086348676, 172699078561⟩,
  ⟨239, 6, 1113678, 1276636, 89934358900, 84615470002⟩,
  ⟨244, 6, 1276637, 1430339, 1838369139, 0⟩,
  ⟨246, 6, 1430340, 1484525, 8142348676, 2823459778⟩,
  ⟨243, 5, 1484526, 1691462, 246246628149, 241731555741⟩,
  ⟨202, 0, 1691463, 3480227, 0, 0⟩]

private theorem hst_5_4 : statsWU 272 77 32 = (355971, 55061908, 17591992, 10195631314) := by decide +kernel
private theorem hpr_5_4 : checkProfile yB_lit yT_lit pB_5 pT_5 4 5 2 row_5_4 = true :=
  checkProfile_of_stats yStats_276 hst_5_4 (by decide +kernel)

private def row_5_5 : List AQInterval := [
  ⟨232, 7, 622450, 878274, 93541996530, 87055186833⟩,
  ⟨236, 7, 878275, 985343, 0, 0⟩,
  ⟨234, 6, 985344, 1110950, 177998348676, 172611113970⟩,
  ⟨239, 6, 1110951, 1273928, 89910358900, 84591479659⟩,
  ⟨244, 6, 1273929, 1427917, 1838369139, 0⟩,
  ⟨249, 6, 1427918, 1555322, 18366318114, 12944936256⟩,
  ⟨254, 6, 1555323, 1670591, 0, 0⟩,
  ⟨248, 5, 1670592, 1869197, 173382628149, 168896874393⟩,
  ⟨202, 0, 1869198, 3480227, 0, 0⟩]

private theorem hst_5_5 : statsWU 271 77 32 = (354453, 54649012, 17515245, 10083323602) := by decide +kernel
private theorem hpr_5_5 : checkProfile yB_lit yT_lit pB_5 pT_5 5 5 2 row_5_5 = true :=
  checkProfile_of_stats yStats_276 hst_5_5 (by decide +kernel)

private def row_5_6 : List AQInterval := [
  ⟨238, 7, 750231, 1022526, 0, 0⟩,
  ⟨236, 6, 1022527, 1164016, 184182328281, 178726953783⟩,
  ⟨241, 6, 1164017, 1325965, 96198338469, 90811161705⟩,
  ⟨246, 6, 1325966, 1479734, 8070348676, 2751488749⟩,
  ⟨251, 6, 1479735, 1602349, 0, 0⟩,
  ⟨254, 6, 1602350, 1667857, 0, 0⟩,
  ⟨248, 5, 1667858, 1853458, 173382628149, 168896874393⟩,
  ⟨253, 5, 1853459, 2046966, 100518628149, 96062193045⟩,
  ⟨244, 4, 2046967, 2500990, 0, 0⟩,
  ⟨204, 0, 2500991, 3480227, 0, 0⟩]

private theorem hst_5_6 : statsWU 270 77 32 = (352935, 54237634, 17438498, 9971840164) := by decide +kernel
private theorem hpr_5_6 : checkProfile yB_lit yT_lit pB_5 pT_5 6 5 2 row_5_6 = true :=
  checkProfile_of_stats yStats_276 hst_5_6 (by decide +kernel)

private def row_5_7 : List AQInterval := [
  ⟨241, 7, 878012, 1073568, 0, 0⟩,
  ⟨238, 6, 1073569, 1213445, 190030307970, 184507199274⟩,
  ⟨242, 6, 1213446, 1349325, 99174328281, 93753158877⟩,
  ⟨247, 6, 1349326, 1502643, 11190338469, 5837366799⟩,
  ⟨252, 6, 1502644, 1622117, 0, 0⟩,
  ⟨247, 5, 1622118, 1815181, 168734636676, 164278201572⟩,
  ⟨252, 5, 1815182, 2011151, 95870636676, 91443520224⟩,
  ⟨257, 5, 2011152, 2194335, 23006636676, 18608838876⟩,
  ⟨214, 1, 2194336, 3480227, 0, 0⟩]

private theorem hst_5_7 : statsWU 269 77 32 = (351417, 53827774, 17361751, 9861177964) := by decide +kernel
private theorem hpr_5_7 : checkProfile yB_lit yT_lit pB_5 pT_5 7 5 2 row_5_7 = true :=
  checkProfile_of_stats yStats_276 hst_5_7 (by decide +kernel)

private def row_5_8 : List AQInterval := [
  ⟨240, 6, 1005793, 1258818, 195166287759, 189576053256⟩,
  ⟨244, 6, 1258819, 1420358, 1758369139, 0⟩,
  ⟨249, 6, 1420359, 1548023, 17414318114, 11993319317⟩,
  ⟨254, 6, 1548024, 1662408, 0, 0⟩,
  ⟨246, 5, 1662409, 1774224, 164182645215, 159755528763⟩,
  ⟨251, 5, 1774225, 1942615, 187702602654, 183129018483⟩,
  ⟨255, 5, 1942616, 2101377, 110062611136, 105547570918⟩,
  ⟨260, 5, 2101378, 2280911, 37246611136, 32760870256⟩,
  ⟨265, 5, 2280912, 2433992, 0, 0⟩,
  ⟨202, 0, 2433993, 3480227, 0, 0⟩]

private theorem hst_5_8 : statsWU 268 77 32 = (349899, 53419432, 17285004, 9751333966) := by decide +kernel
private theorem hpr_5_8 : checkProfile yB_lit yT_lit pB_5 pT_5 8 5 2 row_5_8 = true :=
  checkProfile_of_stats yStats_276 hst_5_8 (by decide +kernel)

private def row_5_9 : List AQInterval := [
  ⟨244, 6, 1133574, 1393720, 104150307970, 98661755239⟩,
  ⟨248, 6, 1393721, 1522102, 13742328281, 8355534578⟩,
  ⟨253, 6, 1522103, 1638551, 0, 0⟩,
  ⟨247, 5, 1638552, 1807668, 168702636676, 164246214448⟩,
  ⟨252, 5, 1807669, 2004554, 95862636676, 91435523443⟩,
  ⟨257, 5, 2004555, 2188433, 23006636676, 18608838876⟩,
  ⟨262, 5, 2188434, 2345582, 0, 0⟩,
  ⟨267, 5, 2345583, 2484622, 0, 0⟩,
  ⟨228, 2, 2484623, 3480227, 1042991449551, 1040799880314⟩]

private theorem hst_5_9 : statsWU 267 77 32 = (348381, 53012608, 17208257, 9642305134) := by decide +kernel
private theorem hpr_5_9 : checkProfile yB_lit yT_lit pB_5 pT_5 9 5 2 row_5_9 = true :=
  checkProfile_of_stats yStats_276 hst_5_9 (by decide +kernel)

private def row_5_10 : List AQInterval := [
  ⟨249, 6, 1261355, 1543151, 16158318114, 10737824700⟩,
  ⟨253, 6, 1543152, 1635851, 0, 0⟩,
  ⟨247, 5, 1635852, 1803981, 168654636676, 164198233762⟩,
  ⟨252, 5, 1803982, 2001315, 95838636676, 91411533100⟩,
  ⟨257, 5, 2001316, 2185530, 22998636676, 18600842095⟩,
  ⟨262, 5, 2185531, 2342594, 0, 0⟩,
  ⟨264, 5, 2342595, 2400161, 0, 0⟩,
  ⟨255, 4, 2400162, 2639743, 270502899108, 266850283713⟩,
  ⟨260, 4, 2639744, 2894754, 216054892302, 212402276907⟩,
  ⟨202, 0, 2894755, 3480227, 0, 0⟩]

private theorem hst_5_10 : statsWU 266 77 32 = (346863, 52607302, 17131510, 9534088432) := by decide +kernel
private theorem hpr_5_10 : checkProfile yB_lit yT_lit pB_5 pT_5 10 5 2 row_5_10 = true :=
  checkProfile_of_stats yStats_276 hst_5_10 (by decide +kernel)

private def row_5_11 : List AQInterval := [
  ⟨253, 6, 1389136, 1625226, 26438277696, 20883542325⟩,
  ⟨247, 5, 1625227, 1800338, 168566636676, 164110269171⟩,
  ⟨252, 5, 1800339, 1998116, 95790636676, 91363552414⟩,
  ⟨257, 5, 1998117, 2182662, 22974636676, 18576851752⟩,
  ⟨262, 5, 2182663, 2339637, 0, 0⟩,
  ⟨267, 5, 2339638, 2478175, 0, 0⟩,
  ⟨270, 5, 2478176, 2551593, 0, 0⟩,
  ⟨258, 4, 2551594, 2787280, 203598905925, 199995154950⟩,
  ⟨262, 4, 2787281, 2991705, 142878905925, 139299587160⟩,
  ⟨236, 2, 2991706, 3480227, 0, 0⟩]

private theorem hst_5_11 : statsWU 265 77 32 = (345345, 52203514, 17054763, 9426680824) := by decide +kernel
private theorem hpr_5_11 : checkProfile yB_lit yT_lit pB_5 pT_5 11 5 2 row_5_11 = true :=
  checkProfile_of_stats yStats_276 hst_5_11 (by decide +kernel)

private def row_5_12 : List AQInterval := [
  ⟨253, 6, 1516917, 1629687, 0, 0⟩,
  ⟨247, 5, 1629688, 1796741, 168422636676, 163966327113⟩,
  ⟨251, 5, 1796742, 1960290, 91238645215, 86840879605⟩,
  ⟨256, 5, 1960291, 2117856, 113910602654, 109366710539⟩,
  ⟨260, 5, 2117857, 2269572, 36750611136, 32265069834⟩,
  ⟨265, 5, 2269573, 2421970, 0, 0⟩,
  ⟨269, 5, 2421971, 2524234, 0, 0⟩,
  ⟨258, 4, 2524235, 2775047, 203598905925, 199995154950⟩,
  ⟨263, 4, 2775048, 3017137, 149062899108, 145459148133⟩,
  ⟨268, 4, 3017138, 3243730, 94614892302, 91011141327⟩,
  ⟨239, 2, 3243731, 3480227, 0, 0⟩]

private theorem hst_5_12 : statsWU 264 77 32 = (343827, 51801244, 16978016, 9320079274) := by decide +kernel
private theorem hpr_5_12 : checkProfile yB_lit yT_lit pB_5 pT_5 12 5 2 row_5_12 = true :=
  checkProfile_of_stats yStats_276 hst_5_12 (by decide +kernel)

private def row_5_13 : List AQInterval := [
  ⟨250, 5, 1644698, 1895587, 181238611136, 176694931475⟩,
  ⟨254, 5, 1895588, 2056028, 104438619635, 99953200655⟩,
  ⟨259, 5, 2056029, 2237838, 31878619635, 27422396985⟩,
  ⟨264, 5, 2237839, 2391278, 0, 0⟩,
  ⟨268, 5, 2391279, 2496267, 0, 0⟩,
  ⟨272, 5, 2496268, 2585709, 0, 0⟩,
  ⟨259, 4, 2585710, 2811980, 209750899108, 206122728799⟩,
  ⟨264, 4, 2811981, 3050359, 155302892302, 151674721993⟩,
  ⟨269, 4, 3050360, 3313021, 15334912752, 11828890617⟩,
  ⟨205, 0, 3313022, 3480227, 0, 0⟩]

private theorem hst_5_13 : statsWU 263 77 32 = (342309, 51400492, 16901269, 9214280746) := by decide +kernel
private theorem hpr_5_13 : checkProfile yB_lit yT_lit pB_5 pT_5 13 5 2 row_5_13 = true :=
  checkProfile_of_stats yStats_276 hst_5_13 (by decide +kernel)

private def row_5_14 : List AQInterval := [
  ⟨253, 5, 1772479, 1980443, 193078585746, 188448411555⟩,
  ⟨257, 5, 1980444, 2173308, 22694636676, 18296964417⟩,
  ⟨262, 5, 2173309, 2330915, 0, 0⟩,
  ⟨267, 5, 2330916, 2467672, 0, 0⟩,
  ⟨270, 5, 2467673, 2538977, 0, 0⟩,
  ⟨257, 4, 2538978, 2721537, 197486912752, 193907597206⟩,
  ⟨262, 4, 2721538, 2969959, 142870905925, 139291590379⟩,
  ⟨267, 4, 2969960, 3200672, 88334899108, 84755583562⟩,
  ⟨268, 4, 3200673, 3270344, 9302919588, 5821329663⟩,
  ⟨272, 4, 3270345, 3426972, 0, 0⟩,
  ⟨241, 2, 3426973, 3480227, 0, 0⟩]

private theorem hst_5_14 : statsWU 262 77 32 = (340791, 51001258, 16824522, 9109282204) := by decide +kernel
private theorem hpr_5_14 : checkProfile yB_lit yT_lit pB_5 pT_5 14 5 2 row_5_14 = true :=
  checkProfile_of_stats yStats_276 hst_5_14 (by decide +kernel)

private def row_5_15 : List AQInterval := [
  ⟨257, 5, 1900260, 2137109, 116070594190, 111498587329⟩,
  ⟨261, 5, 2137110, 2288306, 39854602654, 35340508822⟩,
  ⟨265, 5, 2288307, 2411960, 0, 0⟩,
  ⟨269, 5, 2411961, 2512247, 0, 0⟩,
  ⟨256, 4, 2512248, 2667139, 191454919588, 187900036252⟩,
  ⟨260, 4, 2667140, 2842470, 215742892302, 212090402448⟩,
  ⟨264, 4, 2842471, 3042698, 155166892302, 151538776716⟩,
  ⟨269, 4, 3042699, 3265560, 100822885509, 97194769923⟩,
  ⟨274, 4, 3265561, 3480227, 0, 0⟩]

private theorem hst_5_15 : statsWU 261 77 32 = (339273, 50603542, 16747775, 9005080612) := by decide +kernel
private theorem hpr_5_15 : checkProfile yB_lit yT_lit pB_5 pT_5 15 5 2 row_5_15 = true :=
  checkProfile_of_stats yStats_276 hst_5_15 (by decide +kernel)

private def row_5_16 : List AQInterval := [
  ⟨261, 5, 2028041, 2285503, 39038602654, 34524837160⟩,
  ⟨265, 5, 2285504, 2408508, 0, 0⟩,
  ⟨269, 5, 2408509, 2507682, 0, 0⟩,
  ⟨257, 4, 2507683, 2660997, 281958885509, 278257885325⟩,
  ⟨260, 4, 2660998, 2838260, 215534892302, 211882486142⟩,
  ⟨264, 4, 2838261, 3038961, 155022892302, 151394834658⟩,
  ⟨269, 4, 3038962, 3262246, 100678885509, 97050827865⟩,
  ⟨274, 4, 3262247, 3480227, 0, 0⟩]

private theorem hst_5_16 : statsWU 260 77 32 = (337755, 50207344, 16671028, 8901672934) := by decide +kernel
private theorem hpr_5_16 : checkProfile yB_lit yT_lit pB_5 pT_5 16 5 2 row_5_16 = true :=
  checkProfile_of_stats yStats_276 hst_5_16 (by decide +kernel)

private def row_5_17 : List AQInterval := [
  ⟨265, 5, 2155822, 2405003, 0, 0⟩,
  ⟨269, 5, 2405004, 2502965, 0, 0⟩,
  ⟨256, 4, 2502966, 2614542, 275582892302, 271906324328⟩,
  ⟨259, 4, 2614543, 2794591, 209262899108, 205634925158⟩,
  ⟨263, 4, 2794592, 2997783, 148750899108, 145147273674⟩,
  ⟨268, 4, 2997784, 3225485, 94302892302, 90699266868⟩,
  ⟨273, 4, 3225486, 3438047, 39958885509, 36355260075⟩,
  ⟨278, 4, 3438048, 3480227, 0, 0⟩]

private theorem hst_5_17 : statsWU 259 77 32 = (336237, 49812664, 16594281, 8799056134) := by decide +kernel
private theorem hpr_5_17 : checkProfile yB_lit yT_lit pB_5 pT_5 17 5 2 row_5_17 = true :=
  checkProfile_of_stats yStats_276 hst_5_17 (by decide +kernel)

private def row_5_18 : List AQInterval := [
  ⟨270, 5, 2283603, 2518496, 0, 0⟩,
  ⟨256, 4, 2518497, 2648849, 191294919588, 187740100632⟩,
  ⟨260, 4, 2648850, 2830048, 214862892302, 211210756538⟩,
  ⟨264, 4, 2830049, 3031677, 154526892302, 150899034236⟩,
  ⟨269, 4, 3031678, 3255401, 100182885509, 96555027443⟩,
  ⟨274, 4, 3255402, 3480227, 0, 0⟩]

private theorem hst_5_18 : statsWU 258 77 32 = (334719, 49419502, 16517534, 8697227176) := by decide +kernel
private theorem hpr_5_18 : checkProfile yB_lit yT_lit pB_5 pT_5 18 5 2 row_5_18 = true :=
  checkProfile_of_stats yStats_276 hst_5_18 (by decide +kernel)

private def row_5_19 : List AQInterval := [
  ⟨266, 5, 2411384, 2423257, 0, 0⟩,
  ⟨267, 5, 2423258, 2447531, 0, 0⟩,
  ⟨268, 5, 2447532, 2470771, 0, 0⟩,
  ⟨256, 4, 2470772, 2602093, 274486892302, 270810765331⟩,
  ⟨259, 4, 2602094, 2784893, 208590899108, 204963195554⟩,
  ⟨263, 4, 2784894, 2990439, 148254899108, 144651473252⟩,
  ⟨268, 4, 2990440, 3218516, 93806892302, 90203466446⟩,
  ⟨273, 4, 3218517, 3431614, 39462885509, 35859459653⟩,
  ⟨278, 4, 3431615, 3480227, 0, 0⟩]

private theorem hst_5_19 : statsWU 257 77 32 = (333201, 49027858, 16440787, 8596183024) := by decide +kernel
private theorem hpr_5_19 : checkProfile yB_lit yT_lit pB_5 pT_5 19 5 2 row_5_19 = true :=
  checkProfile_of_stats yStats_276 hst_5_19 (by decide +kernel)

private def row_5_20 : List AQInterval := [
  ⟨258, 4, 2539165, 2736610, 202406905925, 198803634581⟩,
  ⟨262, 4, 2736611, 2946007, 142070905925, 138491912279⟩,
  ⟨267, 4, 2946008, 3179669, 87534899108, 83955905462⟩,
  ⟨272, 4, 3179670, 3395870, 33086892302, 29507898656⟩,
  ⟨277, 4, 3395871, 3480227, 0, 0⟩]

private theorem hst_5_20 : statsWU 256 77 32 = (331683, 48637732, 16364040, 8495920642) := by decide +kernel
private theorem hpr_5_20 : checkProfile yB_lit yT_lit pB_5 pT_5 20 5 2 row_5_20 = true :=
  checkProfile_of_stats yStats_276 hst_5_20 (by decide +kernel)

private def row_5_21 : List AQInterval := [
  ⟨261, 4, 2666946, 2854427, 218510885509, 214835415214⟩,
  ⟨265, 4, 2854428, 3056639, 158678885509, 155027490115⟩,
  ⟨269, 4, 3056640, 3284962, 15022912752, 11517016158⟩,
  ⟨274, 4, 3284963, 3475999, 0, 0⟩,
  ⟨279, 4, 3476000, 3480227, 0, 0⟩]

private theorem hst_5_21 : statsWU 255 77 32 = (330165, 48249124, 16287293, 8396436994) := by decide +kernel
private theorem hpr_5_21 : checkProfile yB_lit yT_lit pB_5 pT_5 21 5 2 row_5_21 = true :=
  checkProfile_of_stats yStats_276 hst_5_21 (by decide +kernel)

private def row_5_22 : List AQInterval := [
  ⟨265, 4, 2794727, 3052916, 157790885509, 154139847424⟩,
  ⟨269, 4, 3052917, 3281315, 14814912752, 11309099852⟩,
  ⟨274, 4, 3281316, 3472469, 0, 0⟩,
  ⟨279, 4, 3472470, 3480227, 0, 0⟩]

private theorem hst_5_22 : statsWU 254 77 32 = (328647, 47862034, 16210546, 8297729044) := by decide +kernel
private theorem hpr_5_22 : checkProfile yB_lit yT_lit pB_5 pT_5 22 5 2 row_5_22 = true :=
  checkProfile_of_stats yStats_276 hst_5_22 (by decide +kernel)

private def row_5_23 : List AQInterval := [
  ⟨267, 4, 2922508, 3169084, 86054899108, 82476500977⟩,
  ⟨272, 4, 3169085, 3385894, 31606892302, 28028494171⟩,
  ⟨277, 4, 3385895, 3480227, 0, 0⟩]

private theorem hst_5_23 : statsWU 253 77 32 = (327129, 47476462, 16133799, 8199793756) := by decide +kernel
private theorem hpr_5_23 : checkProfile yB_lit yT_lit pB_5 pT_5 23 5 2 row_5_23 = true :=
  checkProfile_of_stats yStats_276 hst_5_23 (by decide +kernel)

private def row_5_24 : List AQInterval := [
  ⟨270, 4, 3050289, 3312023, 19758905925, 16229127570⟩,
  ⟨275, 4, 3312024, 3480227, 0, 0⟩]

private theorem hst_5_24 : statsWU 252 77 32 = (325611, 47092408, 16057052, 8102628094) := by decide +kernel
private theorem hpr_5_24 : checkProfile yB_lit yT_lit pB_5 pT_5 24 5 2 row_5_24 = true :=
  checkProfile_of_stats yStats_276 hst_5_24 (by decide +kernel)

private def row_5_25 : List AQInterval := [
  ⟨274, 4, 3178070, 3442792, 40566878730, 36941187051⟩,
  ⟨278, 4, 3442793, 3480227, 0, 0⟩]

private theorem hst_5_25 : statsWU 251 77 32 = (324093, 46709872, 15980305, 8006229022) := by decide +kernel
private theorem hpr_5_25 : checkProfile yB_lit yT_lit pB_5 pT_5 25 5 2 row_5_25 = true :=
  checkProfile_of_stats yStats_276 hst_5_25 (by decide +kernel)

private def group5 : List (ℕ × List AQInterval) := [(3, row_5_3), (4, row_5_4), (5, row_5_5), (6, row_5_6), (7, row_5_7), (8, row_5_8), (9, row_5_9), (10, row_5_10), (11, row_5_11), (12, row_5_12), (13, row_5_13), (14, row_5_14), (15, row_5_15), (16, row_5_16), (17, row_5_17), (18, row_5_18), (19, row_5_19), (20, row_5_20), (21, row_5_21), (22, row_5_22), (23, row_5_23), (24, row_5_24), (25, row_5_25)]

theorem group5_ok : checkGroup 5 2 group5 = true := by
  apply checkGroup_of_tables yTables_eq_lit hpT_5
  unfold group5
  refine checkGroup_go_cons rfl hpr_5_3 ?_
  refine checkGroup_go_cons rfl hpr_5_4 ?_
  refine checkGroup_go_cons rfl hpr_5_5 ?_
  refine checkGroup_go_cons rfl hpr_5_6 ?_
  refine checkGroup_go_cons rfl hpr_5_7 ?_
  refine checkGroup_go_cons rfl hpr_5_8 ?_
  refine checkGroup_go_cons rfl hpr_5_9 ?_
  refine checkGroup_go_cons rfl hpr_5_10 ?_
  refine checkGroup_go_cons rfl hpr_5_11 ?_
  refine checkGroup_go_cons rfl hpr_5_12 ?_
  refine checkGroup_go_cons rfl hpr_5_13 ?_
  refine checkGroup_go_cons rfl hpr_5_14 ?_
  refine checkGroup_go_cons rfl hpr_5_15 ?_
  refine checkGroup_go_cons rfl hpr_5_16 ?_
  refine checkGroup_go_cons rfl hpr_5_17 ?_
  refine checkGroup_go_cons rfl hpr_5_18 ?_
  refine checkGroup_go_cons rfl hpr_5_19 ?_
  refine checkGroup_go_cons rfl hpr_5_20 ?_
  refine checkGroup_go_cons rfl hpr_5_21 ?_
  refine checkGroup_go_cons rfl hpr_5_22 ?_
  refine checkGroup_go_cons rfl hpr_5_23 ?_
  refine checkGroup_go_cons rfl hpr_5_24 ?_
  refine checkGroup_go_cons rfl hpr_5_25 ?_
  exact checkGroup_go_nil

private def pB_6 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1495)) (.node (.leaf 3022) (.leaf 4590))) (.node (.node (.leaf 7640) (.leaf 10760)) (.node (.leaf 13951) (.leaf 18616)))) (.node (.node (.node (.leaf 23379) (.leaf 28247)) (.node (.leaf 34572) (.leaf 41026))) (.node (.node (.leaf 47611) (.leaf 55638)) (.node (.leaf 63818) (.leaf 72156))))) (.node (.node (.node (.node (.leaf 81915) (.leaf 91851)) (.node (.leaf 101967) (.leaf 113482))) (.node (.node (.leaf 125194) (.leaf 137106)) (.node (.leaf 150392) (.leaf 163892)))) (.node (.node (.node (.leaf 177609) (.leaf 192672)) (.node (.leaf 207963) (.leaf 223485))) (.node (.node (.leaf 240322) (.leaf 257398)) (.node (.leaf 274716) (.leaf 293315)))))) (.node (.node (.node (.node (.node (.leaf 312161) (.leaf 331257)) (.node (.leaf 351597) (.leaf 372190))) (.node (.node (.leaf 393039) (.leaf 415095)) (.node (.leaf 437408) (.leaf 459984)))) (.node (.node (.node (.leaf 483727) (.leaf 507733)) (.node (.leaf 532005) (.leaf 557407))) (.node (.node (.leaf 583073) (.leaf 609012)) (.node (.leaf 636038) (.leaf 663334))))) (.node (.node (.node (.node (.leaf 690903) (.leaf 719522)) (.node (.leaf 748409) (.leaf 777576))) (.node (.node (.leaf 807747) (.leaf 838192)) (.node (.leaf 868914) (.leaf 900603)))) (.node (.node (.node (.leaf 932562) (.leaf 964805)) (.node (.leaf 997968) (.leaf 1031407))) (.node (.node (.leaf 1065127) (.leaf 1099730)) (.node (.leaf 1134605) (.leaf 1169768))))))) (.node (.node (.node (.node (.node (.node (.leaf 1205767) (.leaf 1242044)) (.node (.leaf 1278606) (.leaf 1315967))) (.node (.node (.leaf 1353602) (.leaf 1391529)) (.node (.leaf 1430208) (.leaf 1469167)))) (.node (.node (.node (.leaf 1508415) (.leaf 1548378)) (.node (.leaf 1588617) (.leaf 1629152))) (.node (.node (.leaf 1670355) (.leaf 1711840)) (.node (.leaf 1753618) (.leaf 1796027))))) (.node (.node (.node (.node (.leaf 1838714) (.leaf 1881701)) (.node (.leaf 1925272) (.leaf 1969127))) (.node (.node (.leaf 2013279) (.leaf 2057978)) (.node (.leaf 2102957) (.leaf 2148240)))) (.node (.node (.node (.leaf 2194023) (.leaf 2240092)) (.node (.leaf 2286462) (.leaf 2333295))) (.node (.node (.leaf 2380410) (.leaf 2427833)) (.node (.leaf 2475672) (.leaf 2523799)))))) (.node (.node (.node (.node (.node (.leaf 2572231) (.leaf 2621042)) (.node (.leaf 2670137) (.leaf 2719544))) (.node (.node (.leaf 2769283) (.leaf 2819312)) (.node (.leaf 2869650) (.leaf 2920283)))) (.node (.node (.node (.leaf 2971203) (.leaf 3022395)) (.node (.leaf 3073880) (.leaf 3125615))) (.node (.node (.leaf 3177620) (.leaf 3229882)) (.node (.leaf 3282392) (.leaf 3335136))))) (.node (.node (.node (.node (.leaf 3388136) (.leaf 3441348)) (.node (.leaf 3494793) (.leaf 3548459))) (.node (.node (.leaf 3602336) (.leaf 3656411)) (.node (.leaf 3710707) (.leaf 3765179)))) (.node (.node (.node (.leaf 3819849) (.leaf 3874706)) (.node (.leaf 3929739) (.leaf 3984937))) (.node (.node (.leaf 4040290) (.leaf 4095788)) (.node (.leaf 4151421) (.leaf 4207180)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 4263056) (.leaf 4319040)) (.node (.leaf 4375124) (.leaf 4431300))) (.node (.node (.leaf 4487560) (.leaf 4543897)) (.node (.leaf 4600304) (.leaf 4656774)))) (.node (.node (.node (.leaf 4713301) (.leaf 4769879)) (.node (.leaf 4826502) (.leaf 4883165))) (.node (.node (.leaf 4939863) (.leaf 4996591)) (.node (.leaf 5053345) (.leaf 5110121))))) (.node (.node (.node (.node (.leaf 5166915) (.leaf 5223724)) (.node (.leaf 5280545) (.leaf 5337375))) (.node (.node (.leaf 5394212) (.leaf 5451054)) (.node (.leaf 5507899) (.leaf 5564746)))) (.node (.node (.node (.leaf 5621594) (.leaf 5678442)) (.node (.leaf 5735290) (.leaf 5792138))) (.node (.node (.leaf 5848986) (.leaf 5905834)) (.node (.leaf 5962682) (.leaf 6019530)))))) (.node (.node (.node (.node (.node (.leaf 6076378) (.leaf 6133226)) (.node (.leaf 6190074) (.leaf 6246922))) (.node (.node (.leaf 6303770) (.leaf 6360618)) (.node (.leaf 6417466) (.leaf 6474314)))) (.node (.node (.node (.leaf 6531162) (.leaf 6588010)) (.node (.leaf 6644858) (.leaf 6701706))) (.node (.node (.leaf 6758554) (.leaf 6815402)) (.node (.leaf 6872250) (.leaf 6929098))))) (.node (.node (.node (.node (.leaf 6985946) (.leaf 7042794)) (.node (.leaf 7099642) (.leaf 7156490))) (.node (.node (.leaf 7213338) (.leaf 7270186)) (.node (.leaf 7327034) (.leaf 7383882)))) (.node (.node (.node (.leaf 7440730) (.leaf 7497578)) (.node (.leaf 7554426) (.leaf 7611274))) (.node (.node (.leaf 7668122) (.leaf 7724970)) (.node (.leaf 7781818) (.leaf 7838666))))))) (.node (.node (.node (.node (.node (.node (.leaf 7895514) (.leaf 7952362)) (.node (.leaf 8009210) (.leaf 8066058))) (.node (.node (.leaf 8122906) (.leaf 8179754)) (.node (.leaf 8236602) (.leaf 8293450)))) (.node (.node (.node (.leaf 8350298) (.leaf 8407146)) (.node (.leaf 8463994) (.leaf 8520842))) (.node (.node (.leaf 8577690) (.leaf 8634538)) (.node (.leaf 8691386) (.leaf 8748234))))) (.node (.node (.node (.node (.leaf 8805082) (.leaf 8861930)) (.node (.leaf 8918778) (.leaf 8975626))) (.node (.node (.leaf 9032474) (.leaf 9089322)) (.node (.leaf 9146170) (.leaf 9203018)))) (.node (.node (.node (.leaf 9259866) (.leaf 9316714)) (.node (.leaf 9373562) (.leaf 9430410))) (.node (.node (.leaf 9487258) (.leaf 9544106)) (.node (.leaf 9600954) (.leaf 9657802)))))) (.node (.node (.node (.node (.node (.leaf 9714650) (.leaf 9771498)) (.node (.leaf 9828346) (.leaf 9885194))) (.node (.node (.leaf 9942042) (.leaf 9998890)) (.node (.leaf 10055738) (.leaf 10112586)))) (.node (.node (.node (.leaf 10169434) (.leaf 10226282)) (.node (.leaf 10283130) (.leaf 10339978))) (.node (.node (.leaf 10396826) (.leaf 10453674)) (.node (.leaf 10510522) (.leaf 10567370))))) (.node (.node (.node (.node (.leaf 10624218) (.leaf 10681066)) (.node (.leaf 10737914) (.leaf 10794762))) (.node (.node (.leaf 10851610) (.leaf 10908458)) (.node (.leaf 10965306) (.leaf 11022154)))) (.node (.node (.node (.leaf 11079002) (.leaf 11135850)) (.node (.leaf 11192698) (.leaf 11249546))) (.node (.node (.leaf 11306394) (.leaf 11363242)) (.node (.leaf 11420090) (.leaf 11476938))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 11533786) (.leaf 11590634)) (.node (.leaf 11647482) (.leaf 11704330))) (.node (.node (.leaf 11761178) (.leaf 11818026)) (.node (.leaf 11874874) (.leaf 11931722)))) (.node (.node (.node (.leaf 11988570) (.leaf 12045418)) (.node (.leaf 12102266) (.leaf 12159114))) (.node (.node (.leaf 12215962) (.leaf 12272810)) (.node (.leaf 12329658) (.leaf 12386506))))) (.node (.node (.node (.node (.leaf 12443354) (.leaf 12500202)) (.node (.leaf 12557050) (.leaf 12613898))) (.node (.node (.leaf 12670746) (.leaf 12727594)) (.node (.leaf 12784442) (.leaf 12841290)))) (.node (.node (.node (.leaf 12898138) (.leaf 12954986)) (.node (.leaf 13011834) (.leaf 13068682))) (.node (.node (.leaf 13125530) (.leaf 13182378)) (.node (.leaf 13239226) (.leaf 13296074)))))) (.node (.node (.node (.node (.node (.leaf 13352922) (.leaf 13409770)) (.node (.leaf 13466618) (.leaf 13523466))) (.node (.node (.leaf 13580314) (.leaf 13637162)) (.node (.leaf 13694010) (.leaf 13750858)))) (.node (.node (.node (.leaf 13807706) (.leaf 13864554)) (.node (.leaf 13921402) (.leaf 13978250))) (.node (.node (.leaf 14035098) (.leaf 14091946)) (.node (.leaf 14148794) (.leaf 14205642))))) (.node (.node (.node (.node (.leaf 14262490) (.leaf 14319338)) (.node (.leaf 14376186) (.leaf 14433034))) (.node (.node (.leaf 14489882) (.leaf 14546730)) (.node (.leaf 14603578) (.leaf 14660426)))) (.node (.node (.node (.leaf 14717274) (.leaf 14774122)) (.node (.leaf 14830970) (.leaf 14887818))) (.node (.node (.leaf 14944666) (.leaf 15001514)) (.node (.leaf 15058362) (.leaf 15115210))))))) (.node (.node (.node (.node (.node (.node (.leaf 15172058) (.leaf 15228906)) (.node (.leaf 15285754) (.leaf 15342602))) (.node (.node (.leaf 15399450) (.leaf 15456298)) (.node (.leaf 15513146) (.leaf 15569994)))) (.node (.node (.node (.leaf 15626842) (.leaf 15683690)) (.node (.leaf 15740538) (.leaf 15797386))) (.node (.node (.leaf 15854234) (.leaf 15911082)) (.node (.leaf 15967930) (.leaf 16024778))))) (.node (.node (.node (.node (.leaf 16081626) (.leaf 16138474)) (.node (.leaf 16195322) (.leaf 16252170))) (.node (.node (.leaf 16309018) (.leaf 16365866)) (.node (.leaf 16422714) (.leaf 16479562)))) (.node (.node (.node (.leaf 16536410) (.leaf 16593258)) (.node (.leaf 16650106) (.leaf 16706954))) (.node (.node (.leaf 16763802) (.leaf 16820650)) (.node (.leaf 16877498) (.leaf 16934346)))))) (.node (.node (.node (.node (.node (.leaf 16991194) (.leaf 17048042)) (.node (.leaf 17104890) (.leaf 17161738))) (.node (.node (.leaf 17218586) (.leaf 17275434)) (.node (.leaf 17332282) (.leaf 17389130)))) (.node (.node (.node (.leaf 17445978) (.leaf 17502826)) (.node (.leaf 17559674) (.leaf 17616522))) (.node (.node (.leaf 17673370) (.leaf 17730218)) (.node (.leaf 17787066) (.leaf 17843914))))) (.node (.node (.node (.node (.leaf 17900762) (.leaf 17957610)) (.node (.leaf 18014458) (.leaf 18071306))) (.node (.node (.leaf 18128154) (.leaf 18185002)) (.node (.leaf 18241850) (.leaf 18298698)))) (.node (.node (.node (.leaf 18355546) (.leaf 18412394)) (.node (.leaf 18469242) (.leaf 18526090))) (.node (.node (.leaf 18582938) (.leaf 18639786)) (.node (.leaf 18696634) (.leaf 18753482)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 18810330) (.leaf 18867178)) (.node (.leaf 18924026) (.leaf 18980874))) (.node (.node (.leaf 19037722) (.leaf 19094570)) (.node (.leaf 19151418) (.leaf 19208266)))) (.node (.node (.node (.leaf 19265114) (.leaf 19321962)) (.node (.leaf 19378810) (.leaf 19435658))) (.node (.node (.leaf 19492506) (.leaf 19549354)) (.node (.leaf 19606202) (.leaf 19663050))))) (.node (.node (.node (.node (.leaf 19719898) (.leaf 19776746)) (.node (.leaf 19833594) (.leaf 19890442))) (.node (.node (.leaf 19947290) (.leaf 20004138)) (.node (.leaf 20060986) (.leaf 20117834)))) (.node (.node (.node (.leaf 20174682) (.leaf 20231530)) (.node (.leaf 20288378) (.leaf 20345226))) (.node (.node (.leaf 20402074) (.leaf 20458922)) (.node (.leaf 20515770) (.leaf 20572618)))))) (.node (.node (.node (.node (.node (.leaf 20629466) (.leaf 20686314)) (.node (.leaf 20743162) (.leaf 20800010))) (.node (.node (.leaf 20856858) (.leaf 20913706)) (.node (.leaf 20970554) (.leaf 21027402)))) (.node (.node (.node (.leaf 21084250) (.leaf 21141098)) (.node (.leaf 21197946) (.leaf 21254794))) (.node (.node (.leaf 21311642) (.leaf 21368490)) (.node (.leaf 21425338) (.leaf 21482186))))) (.node (.node (.node (.node (.leaf 21539034) (.leaf 21595882)) (.node (.leaf 21652730) (.leaf 21709578))) (.node (.node (.leaf 21766426) (.leaf 21823274)) (.node (.leaf 21880122) (.leaf 21936970)))) (.node (.node (.node (.leaf 21993818) (.leaf 22050666)) (.node (.leaf 22107514) (.leaf 22164362))) (.node (.node (.leaf 22221210) (.leaf 22278058)) (.node (.leaf 22334906) (.leaf 22391754))))))) (.node (.node (.node (.node (.node (.node (.leaf 22448602) (.leaf 22505450)) (.node (.leaf 22562298) (.leaf 22619146))) (.node (.node (.leaf 22675994) (.leaf 22732842)) (.node (.leaf 22789690) (.leaf 22846538)))) (.node (.node (.node (.leaf 22903386) (.leaf 22960234)) (.node (.leaf 23017082) (.leaf 23073930))) (.node (.node (.leaf 23130778) (.leaf 23187626)) (.node (.leaf 23244474) (.leaf 23301322))))) (.node (.node (.node (.node (.leaf 23358170) (.leaf 23415018)) (.node (.leaf 23471866) (.leaf 23528714))) (.node (.node (.leaf 23585562) (.leaf 23642410)) (.node (.leaf 23699258) (.leaf 23756106)))) (.node (.node (.node (.leaf 23812954) (.leaf 23869802)) (.node (.leaf 23926650) (.leaf 23983498))) (.node (.node (.leaf 24040346) (.leaf 24097194)) (.node (.leaf 24154042) (.leaf 24210890)))))) (.node (.node (.node (.node (.node (.leaf 24267738) (.leaf 24324586)) (.node (.leaf 24381434) (.leaf 24438282))) (.node (.node (.leaf 24495130) (.leaf 24551978)) (.node (.leaf 24608826) (.leaf 24665674)))) (.node (.node (.node (.leaf 24722522) (.leaf 24779370)) (.node (.leaf 24836218) (.leaf 24893066))) (.node (.node (.leaf 24949914) (.leaf 25006762)) (.node (.leaf 25063610) (.leaf 25120458))))) (.node (.node (.node (.node (.leaf 25177306) (.leaf 25234154)) (.node (.leaf 25291002) (.leaf 25347850))) (.node (.node (.leaf 25404698) (.leaf 25461546)) (.node (.leaf 25518394) (.leaf 25575242)))) (.node (.node (.node (.leaf 25632090) (.leaf 25688938)) (.node (.leaf 25745786) (.leaf 25802634))) (.node (.node (.leaf 25859482) (.leaf 25916330)) (.node (.leaf 25973178) (.leaf 26030026))))))))))
private def pT_6 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24531) (.leaf 27338))) (.node (.node (.leaf 30378) (.leaf 33662)) (.node (.leaf 37203) (.leaf 41011)))) (.node (.node (.node (.leaf 45100) (.leaf 49480)) (.node (.leaf 54165) (.leaf 59165))) (.node (.node (.leaf 64495) (.leaf 70164)) (.node (.leaf 76188) (.leaf 82576))))) (.node (.node (.node (.node (.leaf 89344) (.leaf 96501)) (.node (.leaf 104064) (.leaf 112041))) (.node (.node (.leaf 120450) (.leaf 129299)) (.node (.leaf 138606) (.leaf 148379)))) (.node (.node (.node (.leaf 158636) (.leaf 169385)) (.node (.leaf 180644) (.leaf 192421))) (.node (.node (.leaf 204734) (.leaf 217591)) (.node (.leaf 231010) (.leaf 244999))))))) (.node (.node (.node (.node (.node (.node (.leaf 259576) (.leaf 274749)) (.node (.leaf 290536) (.leaf 306945))) (.node (.node (.leaf 323994) (.leaf 341691)) (.node (.leaf 360054) (.leaf 379091)))) (.node (.node (.node (.leaf 398820) (.leaf 419249)) (.node (.leaf 440396) (.leaf 462269))) (.node (.node (.leaf 484886) (.leaf 508255)) (.node (.leaf 532394) (.leaf 557311))))) (.node (.node (.node (.node (.leaf 583024) (.leaf 609541)) (.node (.leaf 636880) (.leaf 665049))) (.node (.node (.leaf 694066) (.leaf 723939)) (.node (.leaf 754686) (.leaf 786315)))) (.node (.node (.node (.leaf 818844) (.leaf 852281)) (.node (.leaf 886644) (.leaf 921941))) (.node (.node (.leaf 958190) (.leaf 995399)) (.node (.leaf 1033586) (.leaf 1072759)))))) (.node (.node (.node (.node (.node (.leaf 1112936) (.leaf 1154125)) (.node (.leaf 1196344) (.leaf 1239601))) (.node (.node (.leaf 1283914) (.leaf 1329291)) (.node (.leaf 1375750) (.leaf 1423299)))) (.node (.node (.node (.leaf 1471955) (.leaf 1521727)) (.node (.leaf 1572631) (.leaf 1624676))) (.node (.node (.leaf 1677878) (.leaf 1732246)) (.node (.leaf 1787795) (.leaf 1844535))))) (.node (.node (.node (.node (.leaf 1902480) (.leaf 1961640)) (.node (.leaf 2022029) (.leaf 2083657))) (.node (.node (.leaf 2146537) (.leaf 2210680)) (.node (.leaf 2276098) (.leaf 2342802)))) (.node (.node (.node (.leaf 2410804) (.leaf 2480115)) (.node (.leaf 2550746) (.leaf 2622708))) (.node (.node (.leaf 2696011) (.leaf 2770665)) (.node (.leaf 2846680) (.leaf 2924065)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3002829) (.leaf 3082981)) (.node (.leaf 3164529) (.leaf 3247481))) (.node (.node (.leaf 3331845) (.leaf 3417628)) (.node (.leaf 3504837) (.leaf 3593479)))) (.node (.node (.node (.leaf 3683560) (.leaf 3775086)) (.node (.leaf 3868063) (.leaf 3962496))) (.node (.node (.leaf 4058390) (.leaf 4155750)) (.node (.leaf 4254580) (.leaf 4354884))))) (.node (.node (.node (.node (.leaf 4456666) (.leaf 4559929)) (.node (.leaf 4664676) (.leaf 4770910))) (.node (.node (.leaf 4878633) (.leaf 4987847)) (.node (.leaf 5098554) (.leaf 5210755)))) (.node (.node (.node (.leaf 5324451) (.leaf 5439643)) (.node (.leaf 5556331) (.leaf 5674515))) (.node (.node (.leaf 5794195) (.leaf 5915371)) (.node (.leaf 6038043) (.leaf 6162211)))))) (.node (.node (.node (.node (.node (.leaf 6287875) (.leaf 6415035)) (.node (.leaf 6543691) (.leaf 6673843))) (.node (.node (.leaf 6805491) (.leaf 6938635)) (.node (.leaf 7073275) (.leaf 7209411)))) (.node (.node (.node (.leaf 7347043) (.leaf 7486171)) (.node (.leaf 7626795) (.leaf 7768915))) (.node (.node (.leaf 7912531) (.leaf 8057643)) (.node (.leaf 8204251) (.leaf 8352355))))) (.node (.node (.node (.node (.leaf 8501955) (.leaf 8653051)) (.node (.leaf 8805643) (.leaf 8959731))) (.node (.node (.leaf 9115315) (.leaf 9272395)) (.node (.leaf 9430971) (.leaf 9591043)))) (.node (.node (.node (.leaf 9752611) (.leaf 9915675)) (.node (.leaf 10080235) (.leaf 10246291))) (.node (.node (.leaf 10413843) (.leaf 10582891)) (.node (.leaf 10753435) (.leaf 10925475))))))) (.node (.node (.node (.node (.node (.node (.leaf 11099011) (.leaf 11274043)) (.node (.leaf 11450571) (.leaf 11628595))) (.node (.node (.leaf 11808115) (.leaf 11989131)) (.node (.leaf 12171643) (.leaf 12355651)))) (.node (.node (.node (.leaf 12541155) (.leaf 12728155)) (.node (.leaf 12916651) (.leaf 13106643))) (.node (.node (.leaf 13298131) (.leaf 13491115)) (.node (.leaf 13685595) (.leaf 13881571))))) (.node (.node (.node (.node (.leaf 14079043) (.leaf 14278011)) (.node (.leaf 14478475) (.leaf 14680435))) (.node (.node (.leaf 14883891) (.leaf 15088843)) (.node (.leaf 15295291) (.leaf 15503235)))) (.node (.node (.node (.leaf 15712675) (.leaf 15923611)) (.node (.leaf 16136043) (.leaf 16349971))) (.node (.node (.leaf 16565395) (.leaf 16782315)) (.node (.leaf 17000731) (.leaf 17220643)))))) (.node (.node (.node (.node (.node (.leaf 17442051) (.leaf 17664955)) (.node (.leaf 17889355) (.leaf 18115251))) (.node (.node (.leaf 18342643) (.leaf 18571531)) (.node (.leaf 18801915) (.leaf 19033795)))) (.node (.node (.node (.leaf 19267171) (.leaf 19502043)) (.node (.leaf 19738411) (.leaf 19976275))) (.node (.node (.leaf 20215635) (.leaf 20456491)) (.node (.leaf 20698843) (.leaf 20942691))))) (.node (.node (.node (.node (.leaf 21188035) (.leaf 21434875)) (.node (.leaf 21683211) (.leaf 21933043))) (.node (.node (.leaf 22184371) (.leaf 22437195)) (.node (.leaf 22691515) (.leaf 22947331)))) (.node (.node (.node (.leaf 23204643) (.leaf 23463451)) (.node (.leaf 23723755) (.leaf 23985555))) (.node (.node (.leaf 24248851) (.leaf 24513643)) (.node (.leaf 24779931) (.leaf 25047715))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 25316995) (.leaf 25587771)) (.node (.leaf 25860043) (.leaf 26133811))) (.node (.node (.leaf 26409075) (.leaf 26685835)) (.node (.leaf 26964091) (.leaf 27243843)))) (.node (.node (.node (.leaf 27525091) (.leaf 27807835)) (.node (.leaf 28092075) (.leaf 28377811))) (.node (.node (.leaf 28665043) (.leaf 28953771)) (.node (.leaf 29243995) (.leaf 29535715))))) (.node (.node (.node (.node (.leaf 29828931) (.leaf 30123643)) (.node (.leaf 30419851) (.leaf 30717555))) (.node (.node (.leaf 31016755) (.leaf 31317451)) (.node (.leaf 31619643) (.leaf 31923331)))) (.node (.node (.node (.leaf 32228515) (.leaf 32535195)) (.node (.leaf 32843371) (.leaf 33153043))) (.node (.node (.leaf 33464211) (.leaf 33776875)) (.node (.leaf 34091035) (.leaf 34406691)))))) (.node (.node (.node (.node (.node (.leaf 34723843) (.leaf 35042491)) (.node (.leaf 35362635) (.leaf 35684275))) (.node (.node (.leaf 36007411) (.leaf 36332043)) (.node (.leaf 36658171) (.leaf 36985795)))) (.node (.node (.node (.leaf 37314915) (.leaf 37645531)) (.node (.leaf 37977643) (.leaf 38311251))) (.node (.node (.leaf 38646355) (.leaf 38982955)) (.node (.leaf 39321051) (.leaf 39660643))))) (.node (.node (.node (.node (.leaf 40001731) (.leaf 40344315)) (.node (.leaf 40688395) (.leaf 41033971))) (.node (.node (.leaf 41381043) (.leaf 41729611)) (.node (.leaf 42079675) (.leaf 42431235)))) (.node (.node (.node (.leaf 42784291) (.leaf 43138843)) (.node (.leaf 43494891) (.leaf 43852435))) (.node (.node (.leaf 44211475) (.leaf 44572011)) (.node (.leaf 44934043) (.leaf 45297571))))))) (.node (.node (.node (.node (.node (.node (.leaf 45662595) (.leaf 46029115)) (.node (.leaf 46397131) (.leaf 46766643))) (.node (.node (.leaf 47137651) (.leaf 47510155)) (.node (.leaf 47884155) (.leaf 48259651)))) (.node (.node (.node (.leaf 48636643) (.leaf 49015131)) (.node (.leaf 49395115) (.leaf 49776595))) (.node (.node (.leaf 50159571) (.leaf 50544043)) (.node (.leaf 50930011) (.leaf 51317475))))) (.node (.node (.node (.node (.leaf 51706435) (.leaf 52096891)) (.node (.leaf 52488843) (.leaf 52882291))) (.node (.node (.leaf 53277235) (.leaf 53673675)) (.node (.leaf 54071611) (.leaf 54471043)))) (.node (.node (.node (.leaf 54871971) (.leaf 55274395)) (.node (.leaf 55678315) (.leaf 56083731))) (.node (.node (.leaf 56490643) (.leaf 56899051)) (.node (.leaf 57308955) (.leaf 57720355)))))) (.node (.node (.node (.node (.node (.leaf 58133251) (.leaf 58547643)) (.node (.leaf 58963531) (.leaf 59380915))) (.node (.node (.leaf 59799795) (.leaf 60220171)) (.node (.leaf 60642043) (.leaf 61065411)))) (.node (.node (.node (.leaf 61490275) (.leaf 61916635)) (.node (.leaf 62344491) (.leaf 62773843))) (.node (.node (.leaf 63204691) (.leaf 63637035)) (.node (.leaf 64070875) (.leaf 64506211))))) (.node (.node (.node (.node (.leaf 64943043) (.leaf 65381371)) (.node (.leaf 65821195) (.leaf 66262515))) (.node (.node (.leaf 66705331) (.leaf 67149643)) (.node (.leaf 67595451) (.leaf 68042755)))) (.node (.node (.node (.leaf 68491555) (.leaf 68941851)) (.node (.leaf 69393643) (.leaf 69846931))) (.node (.node (.leaf 70301715) (.leaf 70757995)) (.node (.leaf 71215771) (.leaf 71675043)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 72135811) (.leaf 72598075)) (.node (.leaf 73061835) (.leaf 73527091))) (.node (.node (.leaf 73993843) (.leaf 74462091)) (.node (.leaf 74931835) (.leaf 75403075)))) (.node (.node (.node (.leaf 75875811) (.leaf 76350043)) (.node (.leaf 76825771) (.leaf 77302995))) (.node (.node (.leaf 77781715) (.leaf 78261931)) (.node (.leaf 78743643) (.leaf 79226851))))) (.node (.node (.node (.node (.leaf 79711555) (.leaf 80197755)) (.node (.leaf 80685451) (.leaf 81174643))) (.node (.node (.leaf 81665331) (.leaf 82157515)) (.node (.leaf 82651195) (.leaf 83146371)))) (.node (.node (.node (.leaf 83643043) (.leaf 84141211)) (.node (.leaf 84640875) (.leaf 85142035))) (.node (.node (.leaf 85644691) (.leaf 86148843)) (.node (.leaf 86654491) (.leaf 87161635)))))) (.node (.node (.node (.node (.node (.leaf 87670275) (.leaf 88180411)) (.node (.leaf 88692043) (.leaf 89205171))) (.node (.node (.leaf 89719795) (.leaf 90235915)) (.node (.leaf 90753531) (.leaf 91272643)))) (.node (.node (.node (.leaf 91793251) (.leaf 92315355)) (.node (.leaf 92838955) (.leaf 93364051))) (.node (.node (.leaf 93890643) (.leaf 94418731)) (.node (.leaf 94948315) (.leaf 95479395))))) (.node (.node (.node (.node (.leaf 96011971) (.leaf 96546043)) (.node (.leaf 97081611) (.leaf 97618675))) (.node (.node (.leaf 98157235) (.leaf 98697291)) (.node (.leaf 99238843) (.leaf 99781891)))) (.node (.node (.node (.leaf 100326435) (.leaf 100872475)) (.node (.leaf 101420011) (.leaf 101969043))) (.node (.node (.leaf 102519571) (.leaf 103071595)) (.node (.leaf 103625115) (.leaf 104180131))))))) (.node (.node (.node (.node (.node (.node (.leaf 104736643) (.leaf 105294651)) (.node (.leaf 105854155) (.leaf 106415155))) (.node (.node (.leaf 106977651) (.leaf 107541643)) (.node (.leaf 108107131) (.leaf 108674115)))) (.node (.node (.node (.leaf 109242595) (.leaf 109812571)) (.node (.leaf 110384043) (.leaf 110957011))) (.node (.node (.leaf 111531475) (.leaf 112107435)) (.node (.leaf 112684891) (.leaf 113263843))))) (.node (.node (.node (.node (.leaf 113844291) (.leaf 114426235)) (.node (.leaf 115009675) (.leaf 115594611))) (.node (.node (.leaf 116181043) (.leaf 116768971)) (.node (.leaf 117358395) (.leaf 117949315)))) (.node (.node (.node (.leaf 118541731) (.leaf 119135643)) (.node (.leaf 119731051) (.leaf 120327955))) (.node (.node (.leaf 120926355) (.leaf 121526251)) (.node (.leaf 122127643) (.leaf 122730531)))))) (.node (.node (.node (.node (.node (.leaf 123334915) (.leaf 123940795)) (.node (.leaf 124548171) (.leaf 125157043))) (.node (.node (.leaf 125767411) (.leaf 126379275)) (.node (.leaf 126992635) (.leaf 127607491)))) (.node (.node (.node (.leaf 128223843) (.leaf 128841691)) (.node (.leaf 129461035) (.leaf 130081875))) (.node (.node (.leaf 130704211) (.leaf 131328043)) (.node (.leaf 131953371) (.leaf 132580195))))) (.node (.node (.node (.node (.leaf 133208515) (.leaf 133838331)) (.node (.leaf 134469643) (.leaf 135102451))) (.node (.node (.leaf 135736755) (.leaf 136372555)) (.node (.leaf 137009851) (.leaf 137648643)))) (.node (.node (.node (.leaf 138288931) (.leaf 138930715)) (.node (.leaf 139573995) (.leaf 140218771))) (.node (.node (.leaf 140865043) (.leaf 141512811)) (.node (.leaf 142162075) (.leaf 142812835))))))))))

private theorem hpT_6 : buildWUTables (W_BIG - 6) (U_BIG - 1) = (pB_6, pT_6) := by decide +kernel

private def row_6_5 : List AQInterval := [
  ⟨237, 7, 619159, 828480, 0, 0⟩,
  ⟨230, 6, 828481, 999372, 113654328281, 108227332487⟩,
  ⟨235, 6, 999373, 1152451, 27966338469, 22606616556⟩,
  ⟨241, 6, 1152452, 1302522, 0, 0⟩,
  ⟨237, 5, 1302523, 1456740, 187742636676, 183278553228⟩,
  ⟨242, 5, 1456741, 1651733, 115934636676, 111499446972⟩,
  ⟨248, 5, 1651734, 1869104, 47718628149, 43283438445⟩,
  ⟨251, 5, 1869105, 1972378, 0, 0⟩,
  ⟨246, 4, 1972379, 2278914, 364878878730, 361122692010⟩,
  ⟨203, 0, 2278915, 3480227, 0, 0⟩]

private theorem hst_6_5 : statsWU 271 76 33 = (350064, 53892278, 17161738, 9938982306) := by decide +kernel
private theorem hpr_6_5 : checkProfile yB_lit yT_lit pB_6 pT_6 5 6 1 row_6_5 = true :=
  checkProfile_of_stats yStats_276 hst_6_5 (by decide +kernel)

private def row_6_6 : List AQInterval := [
  ⟨233, 6, 746940, 1071622, 119550297851, 114022975484⟩,
  ⟨238, 6, 1071623, 1223051, 34206307970, 28745898956⟩,
  ⟨243, 6, 1223052, 1344231, 0, 0⟩,
  ⟨239, 5, 1344232, 1522593, 194998619635, 190476761575⟩,
  ⟨244, 5, 1522594, 1714111, 123214619635, 118721645662⟩,
  ⟨249, 5, 1714112, 1896917, 51414619635, 46950536187⟩,
  ⟨251, 5, 1896918, 1969626, 0, 0⟩,
  ⟨254, 5, 1969627, 2061132, 0, 0⟩,
  ⟨247, 4, 2061133, 2323519, 288542899108, 284883024868⟩,
  ⟨202, 0, 2323520, 3480227, 0, 0⟩]

private theorem hst_6_6 : statsWU 270 76 33 = (348568, 53486862, 17086751, 9829114570) := by decide +kernel
private theorem hpr_6_6 : checkProfile yB_lit yT_lit pB_6 pT_6 6 6 1 row_6_6 = true :=
  checkProfile_of_stats yStats_276 hst_6_6 (by decide +kernel)

private def row_6_7 : List AQInterval := [
  ⟨237, 6, 874721, 1156826, 126758257665, 121098676245⟩,
  ⟨241, 6, 1156827, 1297826, 0, 0⟩,
  ⟨238, 5, 1297827, 1485664, 191302628149, 186809663833⟩,
  ⟨243, 5, 1485665, 1679302, 119518628149, 115054547920⟩,
  ⟨249, 5, 1679303, 1894118, 51406619635, 46942539406⟩,
  ⟨255, 5, 1894119, 2087543, 0, 0⟩,
  ⟨260, 5, 2087544, 2222746, 0, 0⟩,
  ⟨236, 3, 2222747, 2526594, 605991187125, 603130706469⟩,
  ⟨215, 1, 2526595, 3480227, 0, 0⟩]

private theorem hst_6_7 : statsWU 269 76 33 = (347072, 53082942, 17011764, 9720056170) := by decide +kernel
private theorem hpr_6_7 : checkProfile yB_lit yT_lit pB_6 pT_6 7 6 1 row_6_7 = true :=
  checkProfile_of_stats yStats_276 hst_6_7 (by decide +kernel)

private def row_6_8 : List AQInterval := [
  ⟨242, 6, 1002502, 1304323, 40926267664, 35333409676⟩,
  ⟨237, 5, 1304324, 1446635, 187710636676, 183246566104⟩,
  ⟨242, 5, 1446636, 1643002, 115926636676, 111491450191⟩,
  ⟨247, 5, 1643003, 1828765, 44126636676, 39720340716⟩,
  ⟨253, 5, 1828766, 2025916, 0, 0⟩,
  ⟨258, 5, 2025917, 2168215, 0, 0⟩,
  ⟨262, 5, 2168216, 2263920, 0, 0⟩,
  ⟨252, 4, 2263921, 2508359, 234094892302, 230435018062⟩,
  ⟨244, 3, 2508360, 3041632, 593159161585, 590221630945⟩,
  ⟨237, 2, 3041633, 3480227, 0, 0⟩]

private theorem hst_6_8 : statsWU 268 76 33 = (345576, 52680518, 16936777, 9611804114) := by decide +kernel
private theorem hpr_6_8 : checkProfile yB_lit yT_lit pB_6 pT_6 8 6 1 row_6_8 = true :=
  checkProfile_of_stats yStats_276 hst_6_8 (by decide +kernel)

private def row_6_9 : List AQInterval := [
  ⟨245, 6, 1130283, 1376149, 0, 0⟩,
  ⟨240, 5, 1376150, 1546058, 198318611136, 193768058910⟩,
  ⟨245, 5, 1546059, 1736823, 126726611136, 122204865741⟩,
  ⟨250, 5, 1736824, 1918209, 55062611136, 50569701543⟩,
  ⟨255, 5, 1918210, 2082170, 0, 0⟩,
  ⟨260, 5, 2082171, 2216408, 0, 0⟩,
  ⟨252, 4, 2216409, 2490470, 234094892302, 230435018062⟩,
  ⟨257, 4, 2490471, 2728735, 179750885509, 176091011269⟩,
  ⟨202, 0, 2728736, 3480227, 0, 0⟩]

private theorem hst_6_9 : statsWU 267 76 33 = (344080, 52279590, 16861790, 9504355410) := by decide +kernel
private theorem hpr_6_9 : checkProfile yB_lit yT_lit pB_6 pT_6 9 6 1 row_6_9 = true :=
  checkProfile_of_stats yStats_276 hst_6_9 (by decide +kernel)

private def row_6_10 : List AQInterval := [
  ⟨251, 6, 1258064, 1441382, 0, 0⟩,
  ⟨242, 5, 1441383, 1636857, 115854636676, 111419479162⟩,
  ⟨247, 5, 1636858, 1823244, 44094636676, 39688353592⟩,
  ⟨253, 5, 1823245, 2020624, 0, 0⟩,
  ⟨258, 5, 2020625, 2162080, 0, 0⟩,
  ⟨262, 5, 2162081, 2257066, 0, 0⟩,
  ⟨252, 4, 2257067, 2486081, 234086892302, 230427021281⟩,
  ⟨257, 4, 2486082, 2722039, 179742885509, 176083014488⟩,
  ⟨262, 4, 2722040, 2986190, 43878905925, 40339422285⟩,
  ⟨202, 0, 2986191, 3480227, 0, 0⟩]

private theorem hst_6_10 : statsWU 266 76 33 = (342584, 51880158, 16786803, 9397707066) := by decide +kernel
private theorem hpr_6_10 : checkProfile yB_lit yT_lit pB_6 pT_6 10 6 1 row_6_10 = true :=
  checkProfile_of_stats yStats_276 hst_6_10 (by decide +kernel)

private def row_6_11 : List AQInterval := [
  ⟨245, 5, 1385845, 1683984, 214798568925, 210105508350⟩,
  ⟨249, 5, 1683985, 1883294, 51102619635, 46638661728⟩,
  ⟨254, 5, 1883295, 2047783, 0, 0⟩,
  ⟨259, 5, 2047784, 2184833, 0, 0⟩,
  ⟨263, 5, 2184834, 2273166, 0, 0⟩,
  ⟨252, 4, 2273167, 2481750, 234062892302, 230403030938⟩,
  ⟨257, 4, 2481751, 2718258, 179718885509, 176059024145⟩,
  ⟨262, 4, 2718259, 2982971, 43878905925, 40339422285⟩,
  ⟨268, 4, 2982972, 3225538, 0, 0⟩,
  ⟨202, 0, 3225539, 3480227, 0, 0⟩]

private theorem hst_6_11 : statsWU 265 76 33 = (341088, 51482222, 16711816, 9291856090) := by decide +kernel
private theorem hpr_6_11 : checkProfile yB_lit yT_lit pB_6 pT_6 11 6 1 row_6_11 = true :=
  checkProfile_of_stats yStats_276 hst_6_11 (by decide +kernel)

private def row_6_12 : List AQInterval := [
  ⟨248, 5, 1513626, 1814518, 136094585746, 131487340492⟩,
  ⟨252, 5, 1814519, 1984613, 0, 0⟩,
  ⟨257, 5, 1984614, 2129276, 0, 0⟩,
  ⟨261, 5, 2129277, 2229872, 0, 0⟩,
  ⟨253, 4, 2229873, 2516371, 239422885509, 235739000748⟩,
  ⟨257, 4, 2516372, 2754132, 98494912752, 94955429112⟩,
  ⟨263, 4, 2754133, 3016243, 49182899108, 45619337348⟩,
  ⟨269, 4, 3016244, 3258220, 230885509, 0⟩,
  ⟨241, 2, 3258221, 3480227, 0, 0⟩]

private theorem hst_6_12 : statsWU 264 76 33 = (339592, 51085782, 16636829, 9186799490) := by decide +kernel
private theorem hpr_6_12 : checkProfile yB_lit yT_lit pB_6 pT_6 12 6 1 row_6_12 = true :=
  checkProfile_of_stats yStats_276 hst_6_12 (by decide +kernel)

private def row_6_13 : List AQInterval := [
  ⟨252, 5, 1641407, 1963926, 60846594190, 56296808086⟩,
  ⟨257, 5, 1963927, 2126171, 0, 0⟩,
  ⟨261, 5, 2126172, 2226234, 0, 0⟩,
  ⟨251, 4, 2226235, 2431969, 228622899108, 224987135178⟩,
  ⟨255, 4, 2431970, 2636834, 168830899108, 165219193984⟩,
  ⟨260, 4, 2636835, 2865183, 114382892302, 110771187178⟩,
  ⟨265, 4, 2865184, 3081419, 60038885509, 56427180385⟩,
  ⟨270, 4, 3081420, 3288922, 0, 0⟩,
  ⟨256, 3, 3288923, 3480227, 332575176884, 329791746212⟩]

private theorem hst_6_13 : statsWU 263 76 33 = (338096, 50690838, 16561842, 9082534274) := by decide +kernel
private theorem hpr_6_13 : checkProfile yB_lit yT_lit pB_6 pT_6 13 6 1 row_6_13 = true :=
  checkProfile_of_stats yStats_276 hst_6_13 (by decide +kernel)

private def row_6_14 : List AQInterval := [
  ⟨256, 5, 1769188, 2058496, 73046560551, 68383581531⟩,
  ⟨259, 5, 2058497, 2174947, 0, 0⟩,
  ⟨262, 5, 2174948, 2243263, 0, 0⟩,
  ⟨251, 4, 2243264, 2427672, 228534899108, 224899170587⟩,
  ⟨255, 4, 2427673, 2633096, 168782899108, 165171213298⟩,
  ⟨260, 4, 2633097, 2861859, 114334892302, 110723206492⟩,
  ⟨265, 4, 2861860, 3078106, 59990885509, 56379199699⟩,
  ⟨270, 4, 3078107, 3285573, 0, 0⟩,
  ⟨272, 4, 3285574, 3347788, 0, 0⟩,
  ⟨257, 3, 3347789, 3480227, 339575171775, 336772478607⟩]

private theorem hst_6_14 : statsWU 262 76 33 = (336600, 50297390, 16486855, 8979057450) := by decide +kernel
private theorem hpr_6_14 : checkProfile yB_lit yT_lit pB_6 pT_6 14 6 1 row_6_14 = true :=
  checkProfile_of_stats yStats_276 hst_6_14 (by decide +kernel)

private def row_6_15 : List AQInterval := [
  ⟨260, 5, 1896969, 2194891, 0, 0⟩,
  ⟨250, 4, 2194892, 2377348, 223230905925, 219619255524⟩,
  ⟨254, 4, 2377349, 2589303, 163478905925, 159891298235⟩,
  ⟨259, 4, 2589304, 2822055, 108942899108, 105355291418⟩,
  ⟨264, 4, 2822056, 3041262, 54494892302, 50907284612⟩,
  ⟨269, 4, 3041263, 3248134, 150885509, 0⟩,
  ⟨274, 4, 3248135, 3402219, 0, 0⟩,
  ⟨278, 4, 3402220, 3480227, 0, 0⟩]

private theorem hst_6_15 : statsWU 261 76 33 = (335104, 49905438, 16411868, 8876366026) := by decide +kernel
private theorem hpr_6_15 : checkProfile yB_lit yT_lit pB_6 pT_6 15 6 1 row_6_15 = true :=
  checkProfile_of_stats yStats_276 hst_6_15 (by decide +kernel)

private def row_6_16 : List AQInterval := [
  ⟨254, 5, 2024750, 2033046, 0, 0⟩,
  ⟨248, 4, 2033047, 2229174, 292742892302, 289059419573⟩,
  ⟨251, 4, 2229175, 2417965, 228182899108, 224547312223⟩,
  ⟨255, 4, 2417966, 2625789, 168550899108, 164939306649⟩,
  ⟨260, 4, 2625790, 2855210, 114102892302, 110491299843⟩,
  ⟨265, 4, 2855211, 3071650, 59758885509, 56147293050⟩,
  ⟨270, 4, 3071651, 3278992, 0, 0⟩,
  ⟨275, 4, 3278993, 3425719, 0, 0⟩,
  ⟨278, 4, 3425720, 3480227, 0, 0⟩]

private theorem hst_6_16 : statsWU 260 76 33 = (333608, 49514982, 16336881, 8774457010) := by decide +kernel
private theorem hpr_6_16 : checkProfile yB_lit yT_lit pB_6 pT_6 16 6 1 row_6_16 = true :=
  checkProfile_of_stats yStats_276 hst_6_16 (by decide +kernel)

private def row_6_17 : List AQInterval := [
  ⟨260, 5, 2152531, 2186116, 0, 0⟩,
  ⟨251, 4, 2186117, 2413215, 227894899108, 224259428107⟩,
  ⟨255, 4, 2413216, 2621976, 168342899108, 164731390343⟩,
  ⟨260, 4, 2621977, 2851664, 113894892302, 110283383537⟩,
  ⟨265, 4, 2851665, 3068509, 59550885509, 55939376744⟩,
  ⟨270, 4, 3068510, 3275755, 0, 0⟩,
  ⟨275, 4, 3275756, 3421974, 0, 0⟩,
  ⟨276, 4, 3421975, 3446909, 0, 0⟩,
  ⟨278, 4, 3446910, 3480227, 0, 0⟩]

private theorem hst_6_17 : statsWU 259 76 33 = (332112, 49126022, 16261894, 8673327410) := by decide +kernel
private theorem hpr_6_17 : checkProfile yB_lit yT_lit pB_6 pT_6 17 6 1 row_6_17 = true :=
  checkProfile_of_stats yStats_276 hst_6_17 (by decide +kernel)

private def row_6_18 : List AQInterval := [
  ⟨254, 4, 2280312, 2528550, 242166878730, 238460068251⟩,
  ⟨258, 4, 2528551, 2772555, 103406905925, 99843469706⟩,
  ⟨263, 4, 2772556, 2996250, 48870899108, 45307462889⟩,
  ⟨268, 4, 2996251, 3202286, 0, 0⟩,
  ⟨273, 4, 3202287, 3363046, 0, 0⟩,
  ⟨277, 4, 3363047, 3466185, 0, 0⟩,
  ⟨258, 3, 3466186, 3480227, 277767182001, 275022276321⟩]

private theorem hst_6_18 : statsWU 258 76 33 = (330616, 48738558, 16186907, 8572974234) := by decide +kernel
private theorem hpr_6_18 : checkProfile yB_lit yT_lit pB_6 pT_6 18 6 1 row_6_18 = true :=
  checkProfile_of_stats yStats_276 hst_6_18 (by decide +kernel)

private def row_6_19 : List AQInterval := [
  ⟨257, 4, 2408093, 2689576, 177462885509, 173803931903⟩,
  ⟨261, 4, 2689577, 2879847, 118230885509, 114595765379⟩,
  ⟨266, 4, 2879848, 3124690, 0, 0⟩,
  ⟨271, 4, 3124691, 3300512, 0, 0⟩,
  ⟨275, 4, 3300513, 3413532, 0, 0⟩,
  ⟨276, 4, 3413533, 3438136, 0, 0⟩,
  ⟨278, 4, 3438137, 3480227, 0, 0⟩]

private theorem hst_6_19 : statsWU 257 76 33 = (329120, 48352590, 16111920, 8473394490) := by decide +kernel
private theorem hpr_6_19 : checkProfile yB_lit yT_lit pB_6 pT_6 19 6 1 row_6_19 = true :=
  checkProfile_of_stats yStats_276 hst_6_19 (by decide +kernel)

private def row_6_20 : List AQInterval := [
  ⟨260, 4, 2535874, 2841403, 112734892302, 109123850292⟩,
  ⟨265, 4, 2841404, 3059200, 58390885509, 54779843499⟩,
  ⟨270, 4, 3059201, 3266081, 0, 0⟩,
  ⟨275, 4, 3266082, 3409173, 0, 0⟩,
  ⟨278, 4, 3409174, 3475384, 0, 0⟩,
  ⟨258, 3, 3475385, 3480227, 277759182001, 275014279540⟩]

private theorem hst_6_20 : statsWU 256 76 33 = (327624, 47968118, 16036933, 8374585186) := by decide +kernel
private theorem hpr_6_20 : checkProfile yB_lit yT_lit pB_6 pT_6 20 6 1 row_6_20 = true :=
  checkProfile_of_stats yStats_276 hst_6_20 (by decide +kernel)

private def row_6_21 : List AQInterval := [
  ⟨264, 4, 2663655, 2968454, 130918865219, 127213326245⟩,
  ⟨268, 4, 2968455, 3192094, 0, 0⟩,
  ⟨273, 4, 3192095, 3352023, 0, 0⟩,
  ⟨277, 4, 3352024, 3450039, 0, 0⟩,
  ⟨279, 4, 3450040, 3480227, 0, 0⟩]

private theorem hst_6_21 : statsWU 255 76 33 = (326128, 47585142, 15961946, 8276543330) := by decide +kernel
private theorem hpr_6_21 : checkProfile yB_lit yT_lit pB_6 pT_6 21 6 1 row_6_21 = true :=
  checkProfile_of_stats yStats_276 hst_6_21 (by decide +kernel)

private def row_6_22 : List AQInterval := [
  ⟨267, 4, 2791436, 3115310, 66438871966, 62780996725⟩,
  ⟨271, 4, 3115311, 3289787, 0, 0⟩,
  ⟨275, 4, 3289788, 3400230, 0, 0⟩,
  ⟨278, 4, 3400231, 3461446, 0, 0⟩,
  ⟨258, 3, 3461447, 3480227, 277687182001, 274942308511⟩]

private theorem hst_6_22 : statsWU 254 76 33 = (324632, 47203662, 15886959, 8179265930) := by decide +kernel
private theorem hpr_6_22 : checkProfile yB_lit yT_lit pB_6 pT_6 22 6 1 row_6_22 = true :=
  checkProfile_of_stats yStats_276 hst_6_22 (by decide +kernel)

private def row_6_23 : List AQInterval := [
  ⟨270, 4, 2919217, 3254502, 1918878730, 0⟩,
  ⟨274, 4, 3254503, 3370426, 0, 0⟩,
  ⟨277, 4, 3370427, 3438471, 0, 0⟩,
  ⟨279, 4, 3438472, 3463302, 0, 0⟩,
  ⟨258, 3, 3463303, 3480227, 277599182001, 274854343920⟩]

private theorem hst_6_23 : statsWU 253 76 33 = (323136, 46823678, 15811972, 8082749994) := by decide +kernel
private theorem hpr_6_23 : checkProfile yB_lit yT_lit pB_6 pT_6 23 6 1 row_6_23 = true :=
  checkProfile_of_stats yStats_276 hst_6_23 (by decide +kernel)

private def row_6_24 : List AQInterval := [
  ⟨271, 4, 3046998, 3352586, 3006872531, 0⟩,
  ⟨274, 4, 3352587, 3411115, 0, 0⟩,
  ⟨255, 3, 3411116, 3480227, 257359197464, 254672278850⟩]

private theorem hst_6_24 : statsWU 248 76 33 = (315656, 44946198, 15437037, 7611487554) := by decide +kernel
private theorem hpr_6_24 : checkProfile yB_lit yT_lit pB_6 pT_6 24 6 1 row_6_24 = true :=
  checkProfile_of_stats yStats_272 hst_6_24 (by decide +kernel)

private def row_6_25 : List AQInterval := [
  ⟨274, 4, 3174779, 3402439, 0, 0⟩,
  ⟨275, 4, 3402440, 3408315, 0, 0⟩,
  ⟨255, 3, 3408316, 3480227, 324231182165, 321468108449⟩]

private theorem hst_6_25 : statsWU 247 76 33 = (314160, 44575190, 15362050, 7519477570) := by decide +kernel
private theorem hpr_6_25 : checkProfile yB_lit yT_lit pB_6 pT_6 25 6 1 row_6_25 = true :=
  checkProfile_of_stats yStats_272 hst_6_25 (by decide +kernel)

private def group6 : List (ℕ × List AQInterval) := [(5, row_6_5), (6, row_6_6), (7, row_6_7), (8, row_6_8), (9, row_6_9), (10, row_6_10), (11, row_6_11), (12, row_6_12), (13, row_6_13), (14, row_6_14), (15, row_6_15), (16, row_6_16), (17, row_6_17), (18, row_6_18), (19, row_6_19), (20, row_6_20), (21, row_6_21), (22, row_6_22), (23, row_6_23), (24, row_6_24), (25, row_6_25)]

theorem group6_ok : checkGroup 6 1 group6 = true := by
  apply checkGroup_of_tables yTables_eq_lit hpT_6
  unfold group6
  refine checkGroup_go_cons rfl hpr_6_5 ?_
  refine checkGroup_go_cons rfl hpr_6_6 ?_
  refine checkGroup_go_cons rfl hpr_6_7 ?_
  refine checkGroup_go_cons rfl hpr_6_8 ?_
  refine checkGroup_go_cons rfl hpr_6_9 ?_
  refine checkGroup_go_cons rfl hpr_6_10 ?_
  refine checkGroup_go_cons rfl hpr_6_11 ?_
  refine checkGroup_go_cons rfl hpr_6_12 ?_
  refine checkGroup_go_cons rfl hpr_6_13 ?_
  refine checkGroup_go_cons rfl hpr_6_14 ?_
  refine checkGroup_go_cons rfl hpr_6_15 ?_
  refine checkGroup_go_cons rfl hpr_6_16 ?_
  refine checkGroup_go_cons rfl hpr_6_17 ?_
  refine checkGroup_go_cons rfl hpr_6_18 ?_
  refine checkGroup_go_cons rfl hpr_6_19 ?_
  refine checkGroup_go_cons rfl hpr_6_20 ?_
  refine checkGroup_go_cons rfl hpr_6_21 ?_
  refine checkGroup_go_cons rfl hpr_6_22 ?_
  refine checkGroup_go_cons rfl hpr_6_23 ?_
  refine checkGroup_go_cons rfl hpr_6_24 ?_
  refine checkGroup_go_cons rfl hpr_6_25 ?_
  exact checkGroup_go_nil

private def pB_7 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1484)) (.node (.leaf 2999) (.leaf 4556))) (.node (.node (.leaf 7582) (.leaf 10678)) (.node (.leaf 13845) (.leaf 18473)))) (.node (.node (.node (.leaf 23198) (.leaf 28029)) (.node (.leaf 34302) (.leaf 40704))) (.node (.node (.leaf 47237) (.leaf 55197)) (.node (.leaf 63309) (.leaf 71580))))) (.node (.node (.node (.node (.leaf 81255) (.leaf 91107)) (.node (.leaf 101139) (.leaf 112553))) (.node (.node (.leaf 124163) (.leaf 135974)) (.node (.leaf 149140) (.leaf 162520)))) (.node (.node (.node (.leaf 176118) (.leaf 191042)) (.node (.leaf 206195) (.leaf 221580))) (.node (.node (.leaf 238259) (.leaf 255179)) (.node (.leaf 272342) (.leaf 290764)))))) (.node (.node (.node (.node (.node (.leaf 309436) (.leaf 328359)) (.node (.leaf 348504) (.leaf 368906))) (.node (.node (.leaf 389567) (.leaf 411411)) (.node (.leaf 433520) (.leaf 455893)))) (.node (.node (.node (.leaf 479412) (.leaf 503200)) (.node (.leaf 527260) (.leaf 552424))) (.node (.node (.leaf 577865) (.leaf 603580)) (.node (.leaf 630362) (.leaf 657422))))) (.node (.node (.node (.node (.leaf 684764) (.leaf 713128)) (.node (.leaf 741778) (.leaf 770709))) (.node (.node (.leaf 800625) (.leaf 830825)) (.node (.leaf 861314) (.leaf 892740)))) (.node (.node (.node (.leaf 924458) (.leaf 956461)) (.node (.leaf 989364) (.leaf 1022555))) (.node (.node (.leaf 1056039) (.leaf 1090374)) (.node (.leaf 1125005) (.leaf 1159925))))))) (.node (.node (.node (.node (.node (.node (.leaf 1195659) (.leaf 1231685)) (.node (.leaf 1268008) (.leaf 1305096))) (.node (.node (.leaf 1342484) (.leaf 1380165)) (.node (.leaf 1418574) (.leaf 1457279)))) (.node (.node (.node (.leaf 1496285) (.leaf 1535970)) (.node (.leaf 1575959) (.leaf 1616245))) (.node (.node (.leaf 1657173) (.leaf 1698401)) (.node (.leaf 1739934) (.leaf 1782060))))) (.node (.node (.node (.node (.leaf 1824494) (.leaf 1867229)) (.node (.leaf 1910520) (.leaf 1954115))) (.node (.node (.leaf 1998019) (.leaf 2042430)) (.node (.leaf 2087153) (.leaf 2132181)))) (.node (.node (.node (.leaf 2177679) (.leaf 2223485)) (.node (.leaf 2269604) (.leaf 2316144))) (.node (.node (.leaf 2363000) (.leaf 2410165)) (.node (.leaf 2457714) (.leaf 2505575)))))) (.node (.node (.node (.node (.node (.leaf 2553753) (.leaf 2602266)) (.node (.leaf 2651099) (.leaf 2700245))) (.node (.node (.leaf 2749689) (.leaf 2799450)) (.node (.leaf 2849487) (.leaf 2899819)))) (.node (.node (.node (.leaf 2950432) (.leaf 3001318)) (.node (.leaf 3052463) (.leaf 3103887))) (.node (.node (.leaf 3155548) (.leaf 3207466)) (.node (.leaf 3259628) (.leaf 3312025))))) (.node (.node (.node (.node (.leaf 3364644) (.leaf 3417506)) (.node (.leaf 3470568) (.leaf 3523851))) (.node (.node (.leaf 3577343) (.leaf 3631034)) (.node (.leaf 3684912) (.leaf 3738999)))) (.node (.node (.node (.leaf 3793251) (.leaf 3847690)) (.node (.leaf 3902305) (.leaf 3957085))) (.node (.node (.leaf 4012020) (.leaf 4067100)) (.node (.leaf 4122315) (.leaf 4177656)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 4233114) (.leaf 4288680)) (.node (.leaf 4344346) (.leaf 4400104))) (.node (.node (.leaf 4455946) (.leaf 4511865)) (.node (.leaf 4567854) (.leaf 4623906)))) (.node (.node (.node (.leaf 4680015) (.leaf 4736175)) (.node (.leaf 4792380) (.leaf 4848625))) (.node (.node (.leaf 4904905) (.leaf 4961215)) (.node (.leaf 5017551) (.leaf 5073909))))) (.node (.node (.node (.node (.leaf 5130285) (.leaf 5186676)) (.node (.leaf 5243079) (.leaf 5299491))) (.node (.node (.leaf 5355910) (.leaf 5412334)) (.node (.leaf 5468761) (.leaf 5525190)))) (.node (.node (.node (.leaf 5581620) (.leaf 5638050)) (.node (.leaf 5694480) (.leaf 5750910))) (.node (.node (.leaf 5807340) (.leaf 5863770)) (.node (.leaf 5920200) (.leaf 5976630)))))) (.node (.node (.node (.node (.node (.leaf 6033060) (.leaf 6089490)) (.node (.leaf 6145920) (.leaf 6202350))) (.node (.node (.leaf 6258780) (.leaf 6315210)) (.node (.leaf 6371640) (.leaf 6428070)))) (.node (.node (.node (.leaf 6484500) (.leaf 6540930)) (.node (.leaf 6597360) (.leaf 6653790))) (.node (.node (.leaf 6710220) (.leaf 6766650)) (.node (.leaf 6823080) (.leaf 6879510))))) (.node (.node (.node (.node (.leaf 6935940) (.leaf 6992370)) (.node (.leaf 7048800) (.leaf 7105230))) (.node (.node (.leaf 7161660) (.leaf 7218090)) (.node (.leaf 7274520) (.leaf 7330950)))) (.node (.node (.node (.leaf 7387380) (.leaf 7443810)) (.node (.leaf 7500240) (.leaf 7556670))) (.node (.node (.leaf 7613100) (.leaf 7669530)) (.node (.leaf 7725960) (.leaf 7782390))))))) (.node (.node (.node (.node (.node (.node (.leaf 7838820) (.leaf 7895250)) (.node (.leaf 7951680) (.leaf 8008110))) (.node (.node (.leaf 8064540) (.leaf 8120970)) (.node (.leaf 8177400) (.leaf 8233830)))) (.node (.node (.node (.leaf 8290260) (.leaf 8346690)) (.node (.leaf 8403120) (.leaf 8459550))) (.node (.node (.leaf 8515980) (.leaf 8572410)) (.node (.leaf 8628840) (.leaf 8685270))))) (.node (.node (.node (.node (.leaf 8741700) (.leaf 8798130)) (.node (.leaf 8854560) (.leaf 8910990))) (.node (.node (.leaf 8967420) (.leaf 9023850)) (.node (.leaf 9080280) (.leaf 9136710)))) (.node (.node (.node (.leaf 9193140) (.leaf 9249570)) (.node (.leaf 9306000) (.leaf 9362430))) (.node (.node (.leaf 9418860) (.leaf 9475290)) (.node (.leaf 9531720) (.leaf 9588150)))))) (.node (.node (.node (.node (.node (.leaf 9644580) (.leaf 9701010)) (.node (.leaf 9757440) (.leaf 9813870))) (.node (.node (.leaf 9870300) (.leaf 9926730)) (.node (.leaf 9983160) (.leaf 10039590)))) (.node (.node (.node (.leaf 10096020) (.leaf 10152450)) (.node (.leaf 10208880) (.leaf 10265310))) (.node (.node (.leaf 10321740) (.leaf 10378170)) (.node (.leaf 10434600) (.leaf 10491030))))) (.node (.node (.node (.node (.leaf 10547460) (.leaf 10603890)) (.node (.leaf 10660320) (.leaf 10716750))) (.node (.node (.leaf 10773180) (.leaf 10829610)) (.node (.leaf 10886040) (.leaf 10942470)))) (.node (.node (.node (.leaf 10998900) (.leaf 11055330)) (.node (.leaf 11111760) (.leaf 11168190))) (.node (.node (.leaf 11224620) (.leaf 11281050)) (.node (.leaf 11337480) (.leaf 11393910))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 11450340) (.leaf 11506770)) (.node (.leaf 11563200) (.leaf 11619630))) (.node (.node (.leaf 11676060) (.leaf 11732490)) (.node (.leaf 11788920) (.leaf 11845350)))) (.node (.node (.node (.leaf 11901780) (.leaf 11958210)) (.node (.leaf 12014640) (.leaf 12071070))) (.node (.node (.leaf 12127500) (.leaf 12183930)) (.node (.leaf 12240360) (.leaf 12296790))))) (.node (.node (.node (.node (.leaf 12353220) (.leaf 12409650)) (.node (.leaf 12466080) (.leaf 12522510))) (.node (.node (.leaf 12578940) (.leaf 12635370)) (.node (.leaf 12691800) (.leaf 12748230)))) (.node (.node (.node (.leaf 12804660) (.leaf 12861090)) (.node (.leaf 12917520) (.leaf 12973950))) (.node (.node (.leaf 13030380) (.leaf 13086810)) (.node (.leaf 13143240) (.leaf 13199670)))))) (.node (.node (.node (.node (.node (.leaf 13256100) (.leaf 13312530)) (.node (.leaf 13368960) (.leaf 13425390))) (.node (.node (.leaf 13481820) (.leaf 13538250)) (.node (.leaf 13594680) (.leaf 13651110)))) (.node (.node (.node (.leaf 13707540) (.leaf 13763970)) (.node (.leaf 13820400) (.leaf 13876830))) (.node (.node (.leaf 13933260) (.leaf 13989690)) (.node (.leaf 14046120) (.leaf 14102550))))) (.node (.node (.node (.node (.leaf 14158980) (.leaf 14215410)) (.node (.leaf 14271840) (.leaf 14328270))) (.node (.node (.leaf 14384700) (.leaf 14441130)) (.node (.leaf 14497560) (.leaf 14553990)))) (.node (.node (.node (.leaf 14610420) (.leaf 14666850)) (.node (.leaf 14723280) (.leaf 14779710))) (.node (.node (.leaf 14836140) (.leaf 14892570)) (.node (.leaf 14949000) (.leaf 15005430))))))) (.node (.node (.node (.node (.node (.node (.leaf 15061860) (.leaf 15118290)) (.node (.leaf 15174720) (.leaf 15231150))) (.node (.node (.leaf 15287580) (.leaf 15344010)) (.node (.leaf 15400440) (.leaf 15456870)))) (.node (.node (.node (.leaf 15513300) (.leaf 15569730)) (.node (.leaf 15626160) (.leaf 15682590))) (.node (.node (.leaf 15739020) (.leaf 15795450)) (.node (.leaf 15851880) (.leaf 15908310))))) (.node (.node (.node (.node (.leaf 15964740) (.leaf 16021170)) (.node (.leaf 16077600) (.leaf 16134030))) (.node (.node (.leaf 16190460) (.leaf 16246890)) (.node (.leaf 16303320) (.leaf 16359750)))) (.node (.node (.node (.leaf 16416180) (.leaf 16472610)) (.node (.leaf 16529040) (.leaf 16585470))) (.node (.node (.leaf 16641900) (.leaf 16698330)) (.node (.leaf 16754760) (.leaf 16811190)))))) (.node (.node (.node (.node (.node (.leaf 16867620) (.leaf 16924050)) (.node (.leaf 16980480) (.leaf 17036910))) (.node (.node (.leaf 17093340) (.leaf 17149770)) (.node (.leaf 17206200) (.leaf 17262630)))) (.node (.node (.node (.leaf 17319060) (.leaf 17375490)) (.node (.leaf 17431920) (.leaf 17488350))) (.node (.node (.leaf 17544780) (.leaf 17601210)) (.node (.leaf 17657640) (.leaf 17714070))))) (.node (.node (.node (.node (.leaf 17770500) (.leaf 17826930)) (.node (.leaf 17883360) (.leaf 17939790))) (.node (.node (.leaf 17996220) (.leaf 18052650)) (.node (.leaf 18109080) (.leaf 18165510)))) (.node (.node (.node (.leaf 18221940) (.leaf 18278370)) (.node (.leaf 18334800) (.leaf 18391230))) (.node (.node (.leaf 18447660) (.leaf 18504090)) (.node (.leaf 18560520) (.leaf 18616950)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 18673380) (.leaf 18729810)) (.node (.leaf 18786240) (.leaf 18842670))) (.node (.node (.leaf 18899100) (.leaf 18955530)) (.node (.leaf 19011960) (.leaf 19068390)))) (.node (.node (.node (.leaf 19124820) (.leaf 19181250)) (.node (.leaf 19237680) (.leaf 19294110))) (.node (.node (.leaf 19350540) (.leaf 19406970)) (.node (.leaf 19463400) (.leaf 19519830))))) (.node (.node (.node (.node (.leaf 19576260) (.leaf 19632690)) (.node (.leaf 19689120) (.leaf 19745550))) (.node (.node (.leaf 19801980) (.leaf 19858410)) (.node (.leaf 19914840) (.leaf 19971270)))) (.node (.node (.node (.leaf 20027700) (.leaf 20084130)) (.node (.leaf 20140560) (.leaf 20196990))) (.node (.node (.leaf 20253420) (.leaf 20309850)) (.node (.leaf 20366280) (.leaf 20422710)))))) (.node (.node (.node (.node (.node (.leaf 20479140) (.leaf 20535570)) (.node (.leaf 20592000) (.leaf 20648430))) (.node (.node (.leaf 20704860) (.leaf 20761290)) (.node (.leaf 20817720) (.leaf 20874150)))) (.node (.node (.node (.leaf 20930580) (.leaf 20987010)) (.node (.leaf 21043440) (.leaf 21099870))) (.node (.node (.leaf 21156300) (.leaf 21212730)) (.node (.leaf 21269160) (.leaf 21325590))))) (.node (.node (.node (.node (.leaf 21382020) (.leaf 21438450)) (.node (.leaf 21494880) (.leaf 21551310))) (.node (.node (.leaf 21607740) (.leaf 21664170)) (.node (.leaf 21720600) (.leaf 21777030)))) (.node (.node (.node (.leaf 21833460) (.leaf 21889890)) (.node (.leaf 21946320) (.leaf 22002750))) (.node (.node (.leaf 22059180) (.leaf 22115610)) (.node (.leaf 22172040) (.leaf 22228470))))))) (.node (.node (.node (.node (.node (.node (.leaf 22284900) (.leaf 22341330)) (.node (.leaf 22397760) (.leaf 22454190))) (.node (.node (.leaf 22510620) (.leaf 22567050)) (.node (.leaf 22623480) (.leaf 22679910)))) (.node (.node (.node (.leaf 22736340) (.leaf 22792770)) (.node (.leaf 22849200) (.leaf 22905630))) (.node (.node (.leaf 22962060) (.leaf 23018490)) (.node (.leaf 23074920) (.leaf 23131350))))) (.node (.node (.node (.node (.leaf 23187780) (.leaf 23244210)) (.node (.leaf 23300640) (.leaf 23357070))) (.node (.node (.leaf 23413500) (.leaf 23469930)) (.node (.leaf 23526360) (.leaf 23582790)))) (.node (.node (.node (.leaf 23639220) (.leaf 23695650)) (.node (.leaf 23752080) (.leaf 23808510))) (.node (.node (.leaf 23864940) (.leaf 23921370)) (.node (.leaf 23977800) (.leaf 24034230)))))) (.node (.node (.node (.node (.node (.leaf 24090660) (.leaf 24147090)) (.node (.leaf 24203520) (.leaf 24259950))) (.node (.node (.leaf 24316380) (.leaf 24372810)) (.node (.leaf 24429240) (.leaf 24485670)))) (.node (.node (.node (.leaf 24542100) (.leaf 24598530)) (.node (.leaf 24654960) (.leaf 24711390))) (.node (.node (.leaf 24767820) (.leaf 24824250)) (.node (.leaf 24880680) (.leaf 24937110))))) (.node (.node (.node (.node (.leaf 24993540) (.leaf 25049970)) (.node (.leaf 25106400) (.leaf 25162830))) (.node (.node (.leaf 25219260) (.leaf 25275690)) (.node (.leaf 25332120) (.leaf 25388550)))) (.node (.node (.node (.leaf 25444980) (.leaf 25501410)) (.node (.leaf 25557840) (.leaf 25614270))) (.node (.node (.leaf 25670700) (.leaf 25727130)) (.node (.leaf 25783560) (.leaf 25839990))))))))))
private def pT_7 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24530) (.leaf 27336))) (.node (.node (.leaf 30373) (.leaf 33654)) (.node (.leaf 37189) (.leaf 40991)))) (.node (.node (.node (.leaf 45070) (.leaf 49440)) (.node (.leaf 54110) (.leaf 59095))) (.node (.node (.leaf 64404) (.leaf 70052)) (.node (.leaf 76048) (.leaf 82408))))) (.node (.node (.node (.node (.leaf 89140) (.leaf 96261)) (.node (.leaf 103779) (.leaf 111711))) (.node (.node (.leaf 120065) (.leaf 128859)) (.node (.leaf 138100) (.leaf 147807)))) (.node (.node (.node (.leaf 157987) (.leaf 168659)) (.node (.leaf 179830) (.leaf 191519))) (.node (.node (.leaf 203733) (.leaf 216491)) (.node (.leaf 229800) (.leaf 243679))))))) (.node (.node (.node (.node (.node (.node (.leaf 258135) (.leaf 273187)) (.node (.leaf 288842) (.leaf 305119))) (.node (.node (.leaf 322025) (.leaf 339579)) (.node (.leaf 357788) (.leaf 376671)))) (.node (.node (.node (.leaf 396235) (.leaf 416499)) (.node (.leaf 437470) (.leaf 459167))) (.node (.node (.leaf 481597) (.leaf 504779)) (.node (.leaf 528720) (.leaf 553439))))) (.node (.node (.node (.node (.leaf 578943) (.leaf 605251)) (.node (.leaf 632370) (.leaf 660319))) (.node (.node (.leaf 689105) (.leaf 718747)) (.node (.leaf 749252) (.leaf 780639)))) (.node (.node (.node (.leaf 812915) (.leaf 846099)) (.node (.leaf 880198) (.leaf 915231))) (.node (.node (.leaf 951205) (.leaf 988139)) (.node (.leaf 1026040) (.leaf 1064927)))))) (.node (.node (.node (.node (.node (.leaf 1104807) (.leaf 1145699)) (.node (.leaf 1187610) (.leaf 1230559))) (.node (.node (.leaf 1274553) (.leaf 1319610)) (.node (.leaf 1365738) (.leaf 1412954)))) (.node (.node (.node (.leaf 1461266) (.leaf 1510691)) (.node (.leaf 1561237) (.leaf 1612920))) (.node (.node (.leaf 1665749) (.leaf 1719739)) (.node (.leaf 1774899) (.leaf 1831244))))) (.node (.node (.node (.node (.leaf 1888783) (.leaf 1947530)) (.node (.leaf 2007495) (.leaf 2068691))) (.node (.node (.leaf 2131128) (.leaf 2194819)) (.node (.leaf 2259774) (.leaf 2326005)))) (.node (.node (.node (.leaf 2393523) (.leaf 2462339)) (.node (.leaf 2532464) (.leaf 2603909))) (.node (.node (.leaf 2676684) (.leaf 2750799)) (.node (.leaf 2826264) (.leaf 2903088)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2981280) (.leaf 3060849)) (.node (.leaf 3141803) (.leaf 3224150))) (.node (.node (.leaf 3307898) (.leaf 3393054)) (.node (.leaf 3479625) (.leaf 3567618)))) (.node (.node (.node (.leaf 3657039) (.leaf 3747894)) (.node (.leaf 3840189) (.leaf 3933929))) (.node (.node (.leaf 4029119) (.leaf 4125764)) (.node (.leaf 4223868) (.leaf 4323435))))) (.node (.node (.node (.node (.leaf 4424469) (.leaf 4526973)) (.node (.leaf 4630950) (.leaf 4736403))) (.node (.node (.leaf 4843334) (.leaf 4951745)) (.node (.leaf 5061638) (.leaf 5173014)))) (.node (.node (.node (.leaf 5285874) (.leaf 5400219)) (.node (.leaf 5516049) (.leaf 5633364))) (.node (.node (.leaf 5752164) (.leaf 5872449)) (.node (.leaf 5994219) (.leaf 6117474)))))) (.node (.node (.node (.node (.node (.leaf 6242214) (.leaf 6368439)) (.node (.leaf 6496149) (.leaf 6625344))) (.node (.node (.leaf 6756024) (.leaf 6888189)) (.node (.leaf 7021839) (.leaf 7156974)))) (.node (.node (.node (.leaf 7293594) (.leaf 7431699)) (.node (.leaf 7571289) (.leaf 7712364))) (.node (.node (.leaf 7854924) (.leaf 7998969)) (.node (.leaf 8144499) (.leaf 8291514))))) (.node (.node (.node (.node (.leaf 8440014) (.leaf 8589999)) (.node (.leaf 8741469) (.leaf 8894424))) (.node (.node (.leaf 9048864) (.leaf 9204789)) (.node (.leaf 9362199) (.leaf 9521094)))) (.node (.node (.node (.leaf 9681474) (.leaf 9843339)) (.node (.leaf 10006689) (.leaf 10171524))) (.node (.node (.leaf 10337844) (.leaf 10505649)) (.node (.leaf 10674939) (.leaf 10845714))))))) (.node (.node (.node (.node (.node (.node (.leaf 11017974) (.leaf 11191719)) (.node (.leaf 11366949) (.leaf 11543664))) (.node (.node (.leaf 11721864) (.leaf 11901549)) (.node (.leaf 12082719) (.leaf 12265374)))) (.node (.node (.node (.leaf 12449514) (.leaf 12635139)) (.node (.leaf 12822249) (.leaf 13010844))) (.node (.node (.leaf 13200924) (.leaf 13392489)) (.node (.leaf 13585539) (.leaf 13780074))))) (.node (.node (.node (.node (.leaf 13976094) (.leaf 14173599)) (.node (.leaf 14372589) (.leaf 14573064))) (.node (.node (.leaf 14775024) (.leaf 14978469)) (.node (.leaf 15183399) (.leaf 15389814)))) (.node (.node (.node (.leaf 15597714) (.leaf 15807099)) (.node (.leaf 16017969) (.leaf 16230324))) (.node (.node (.leaf 16444164) (.leaf 16659489)) (.node (.leaf 16876299) (.leaf 17094594)))))) (.node (.node (.node (.node (.node (.leaf 17314374) (.leaf 17535639)) (.node (.leaf 17758389) (.leaf 17982624))) (.node (.node (.leaf 18208344) (.leaf 18435549)) (.node (.leaf 18664239) (.leaf 18894414)))) (.node (.node (.node (.leaf 19126074) (.leaf 19359219)) (.node (.leaf 19593849) (.leaf 19829964))) (.node (.node (.leaf 20067564) (.leaf 20306649)) (.node (.leaf 20547219) (.leaf 20789274))))) (.node (.node (.node (.node (.leaf 21032814) (.leaf 21277839)) (.node (.leaf 21524349) (.leaf 21772344))) (.node (.node (.leaf 22021824) (.leaf 22272789)) (.node (.leaf 22525239) (.leaf 22779174)))) (.node (.node (.node (.leaf 23034594) (.leaf 23291499)) (.node (.leaf 23549889) (.leaf 23809764))) (.node (.node (.leaf 24071124) (.leaf 24333969)) (.node (.leaf 24598299) (.leaf 24864114))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 25131414) (.leaf 25400199)) (.node (.leaf 25670469) (.leaf 25942224))) (.node (.node (.leaf 26215464) (.leaf 26490189)) (.node (.leaf 26766399) (.leaf 27044094)))) (.node (.node (.node (.leaf 27323274) (.leaf 27603939)) (.node (.leaf 27886089) (.leaf 28169724))) (.node (.node (.leaf 28454844) (.leaf 28741449)) (.node (.leaf 29029539) (.leaf 29319114))))) (.node (.node (.node (.node (.leaf 29610174) (.leaf 29902719)) (.node (.leaf 30196749) (.leaf 30492264))) (.node (.node (.leaf 30789264) (.leaf 31087749)) (.node (.leaf 31387719) (.leaf 31689174)))) (.node (.node (.node (.leaf 31992114) (.leaf 32296539)) (.node (.leaf 32602449) (.leaf 32909844))) (.node (.node (.leaf 33218724) (.leaf 33529089)) (.node (.leaf 33840939) (.leaf 34154274)))))) (.node (.node (.node (.node (.node (.leaf 34469094) (.leaf 34785399)) (.node (.leaf 35103189) (.leaf 35422464))) (.node (.node (.leaf 35743224) (.leaf 36065469)) (.node (.leaf 36389199) (.leaf 36714414)))) (.node (.node (.node (.leaf 37041114) (.leaf 37369299)) (.node (.leaf 37698969) (.leaf 38030124))) (.node (.node (.leaf 38362764) (.leaf 38696889)) (.node (.leaf 39032499) (.leaf 39369594))))) (.node (.node (.node (.node (.leaf 39708174) (.leaf 40048239)) (.node (.leaf 40389789) (.leaf 40732824))) (.node (.node (.leaf 41077344) (.leaf 41423349)) (.node (.leaf 41770839) (.leaf 42119814)))) (.node (.node (.node (.leaf 42470274) (.leaf 42822219)) (.node (.leaf 43175649) (.leaf 43530564))) (.node (.node (.leaf 43886964) (.leaf 44244849)) (.node (.leaf 44604219) (.leaf 44965074))))))) (.node (.node (.node (.node (.node (.node (.leaf 45327414) (.leaf 45691239)) (.node (.leaf 46056549) (.leaf 46423344))) (.node (.node (.leaf 46791624) (.leaf 47161389)) (.node (.leaf 47532639) (.leaf 47905374)))) (.node (.node (.node (.leaf 48279594) (.leaf 48655299)) (.node (.leaf 49032489) (.leaf 49411164))) (.node (.node (.leaf 49791324) (.leaf 50172969)) (.node (.leaf 50556099) (.leaf 50940714))))) (.node (.node (.node (.node (.leaf 51326814) (.leaf 51714399)) (.node (.leaf 52103469) (.leaf 52494024))) (.node (.node (.leaf 52886064) (.leaf 53279589)) (.node (.leaf 53674599) (.leaf 54071094)))) (.node (.node (.node (.leaf 54469074) (.leaf 54868539)) (.node (.leaf 55269489) (.leaf 55671924))) (.node (.node (.leaf 56075844) (.leaf 56481249)) (.node (.leaf 56888139) (.leaf 57296514)))))) (.node (.node (.node (.node (.node (.leaf 57706374) (.leaf 58117719)) (.node (.leaf 58530549) (.leaf 58944864))) (.node (.node (.leaf 59360664) (.leaf 59777949)) (.node (.leaf 60196719) (.leaf 60616974)))) (.node (.node (.node (.leaf 61038714) (.leaf 61461939)) (.node (.leaf 61886649) (.leaf 62312844))) (.node (.node (.leaf 62740524) (.leaf 63169689)) (.node (.leaf 63600339) (.leaf 64032474))))) (.node (.node (.node (.node (.leaf 64466094) (.leaf 64901199)) (.node (.leaf 65337789) (.leaf 65775864))) (.node (.node (.leaf 66215424) (.leaf 66656469)) (.node (.leaf 67098999) (.leaf 67543014)))) (.node (.node (.node (.leaf 67988514) (.leaf 68435499)) (.node (.leaf 68883969) (.leaf 69333924))) (.node (.node (.leaf 69785364) (.leaf 70238289)) (.node (.leaf 70692699) (.leaf 71148594)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 71605974) (.leaf 72064839)) (.node (.leaf 72525189) (.leaf 72987024))) (.node (.node (.leaf 73450344) (.leaf 73915149)) (.node (.leaf 74381439) (.leaf 74849214)))) (.node (.node (.node (.leaf 75318474) (.leaf 75789219)) (.node (.leaf 76261449) (.leaf 76735164))) (.node (.node (.leaf 77210364) (.leaf 77687049)) (.node (.leaf 78165219) (.leaf 78644874))))) (.node (.node (.node (.node (.leaf 79126014) (.leaf 79608639)) (.node (.leaf 80092749) (.leaf 80578344))) (.node (.node (.leaf 81065424) (.leaf 81553989)) (.node (.leaf 82044039) (.leaf 82535574)))) (.node (.node (.node (.leaf 83028594) (.leaf 83523099)) (.node (.leaf 84019089) (.leaf 84516564))) (.node (.node (.leaf 85015524) (.leaf 85515969)) (.node (.leaf 86017899) (.leaf 86521314)))))) (.node (.node (.node (.node (.node (.leaf 87026214) (.leaf 87532599)) (.node (.leaf 88040469) (.leaf 88549824))) (.node (.node (.leaf 89060664) (.leaf 89572989)) (.node (.leaf 90086799) (.leaf 90602094)))) (.node (.node (.node (.leaf 91118874) (.leaf 91637139)) (.node (.leaf 92156889) (.leaf 92678124))) (.node (.node (.leaf 93200844) (.leaf 93725049)) (.node (.leaf 94250739) (.leaf 94777914))))) (.node (.node (.node (.node (.leaf 95306574) (.leaf 95836719)) (.node (.leaf 96368349) (.leaf 96901464))) (.node (.node (.leaf 97436064) (.leaf 97972149)) (.node (.leaf 98509719) (.leaf 99048774)))) (.node (.node (.node (.leaf 99589314) (.leaf 100131339)) (.node (.leaf 100674849) (.leaf 101219844))) (.node (.node (.leaf 101766324) (.leaf 102314289)) (.node (.leaf 102863739) (.leaf 103414674))))))) (.node (.node (.node (.node (.node (.node (.leaf 103967094) (.leaf 104520999)) (.node (.leaf 105076389) (.leaf 105633264))) (.node (.node (.leaf 106191624) (.leaf 106751469)) (.node (.leaf 107312799) (.leaf 107875614)))) (.node (.node (.node (.leaf 108439914) (.leaf 109005699)) (.node (.leaf 109572969) (.leaf 110141724))) (.node (.node (.leaf 110711964) (.leaf 111283689)) (.node (.leaf 111856899) (.leaf 112431594))))) (.node (.node (.node (.node (.leaf 113007774) (.leaf 113585439)) (.node (.leaf 114164589) (.leaf 114745224))) (.node (.node (.leaf 115327344) (.leaf 115910949)) (.node (.leaf 116496039) (.leaf 117082614)))) (.node (.node (.node (.leaf 117670674) (.leaf 118260219)) (.node (.leaf 118851249) (.leaf 119443764))) (.node (.node (.leaf 120037764) (.leaf 120633249)) (.node (.leaf 121230219) (.leaf 121828674)))))) (.node (.node (.node (.node (.node (.leaf 122428614) (.leaf 123030039)) (.node (.leaf 123632949) (.leaf 124237344))) (.node (.node (.leaf 124843224) (.leaf 125450589)) (.node (.leaf 126059439) (.leaf 126669774)))) (.node (.node (.node (.leaf 127281594) (.leaf 127894899)) (.node (.leaf 128509689) (.leaf 129125964))) (.node (.node (.leaf 129743724) (.leaf 130362969)) (.node (.leaf 130983699) (.leaf 131605914))))) (.node (.node (.node (.node (.leaf 132229614) (.leaf 132854799)) (.node (.leaf 133481469) (.leaf 134109624))) (.node (.node (.leaf 134739264) (.leaf 135370389)) (.node (.leaf 136002999) (.leaf 136637094)))) (.node (.node (.node (.leaf 137272674) (.leaf 137909739)) (.node (.leaf 138548289) (.leaf 139188324))) (.node (.node (.leaf 139829844) (.leaf 140472849)) (.node (.leaf 141117339) (.leaf 141763314))))))))))

private theorem hpT_7 : buildWUTables (W_BIG - 6) (U_BIG - 2) = (pB_7, pT_7) := by decide +kernel

private def row_7_4 : List AQInterval := [
  ⟨225, 6, 491378, 813239, 191318257665, 185632698915⟩,
  ⟨229, 6, 813240, 978158, 13182338469, 7828565268⟩,
  ⟨231, 6, 978159, 1029382, 0, 0⟩,
  ⟨234, 6, 1029383, 1100164, 0, 0⟩,
  ⟨232, 5, 1100165, 1286112, 177446636676, 172986696081⟩,
  ⟨238, 5, 1286113, 1511828, 109230628149, 104770687554⟩,
  ⟨244, 5, 1511829, 1724657, 41118619635, 36658679040⟩,
  ⟨238, 4, 1724658, 1929229, 335598905925, 331942041450⟩,
  ⟨230, 2, 1929230, 3480227, 0, 0⟩]

private theorem hst_7_4 : statsWU 272 76 32 = (348975, 53898570, 17053300, 9975665700) := by decide +kernel
private theorem hpr_7_4 : checkProfile yB_lit yT_lit pB_7 pT_7 4 6 2 row_7_4 = true :=
  checkProfile_of_stats yStats_276 hst_7_4 (by decide +kernel)

private def row_7_5 : List AQInterval := [
  ⟨229, 6, 619159, 945411, 104838277696, 99251996125⟩,
  ⟨234, 6, 945412, 1098020, 0, 0⟩,
  ⟨232, 5, 1098021, 1283168, 177446636676, 172986696081⟩,
  ⟨238, 5, 1283169, 1509176, 109230628149, 104770687554⟩,
  ⟨244, 5, 1509177, 1721996, 41118619635, 36658679040⟩,
  ⟨250, 5, 1721997, 1909341, 0, 0⟩,
  ⟨231, 3, 1909342, 2268560, 655287182001, 652390371711⟩,
  ⟨222, 1, 2268561, 3480227, 0, 0⟩]

private theorem hst_7_5 : statsWU 271 76 32 = (347490, 53494650, 16979094, 9865799460) := by decide +kernel
private theorem hpr_7_5 : checkProfile yB_lit yT_lit pB_7 pT_7 5 6 2 row_7_5 = true :=
  checkProfile_of_stats yStats_276 hst_7_5 (by decide +kernel)

private def row_7_6 : List AQInterval := [
  ⟨233, 6, 746940, 1069830, 18526297851, 13039625016⟩,
  ⟨238, 6, 1069831, 1179791, 0, 0⟩,
  ⟨231, 5, 1179792, 1243095, 174478645215, 170047385910⟩,
  ⟨236, 5, 1243096, 1412267, 190078602654, 185504062440⟩,
  ⟨241, 5, 1412268, 1598970, 118942602654, 114396685788⟩,
  ⟨246, 5, 1598971, 1777295, 47750602654, 43233331669⟩,
  ⟨251, 5, 1777296, 1934251, 0, 0⟩,
  ⟨245, 4, 1934252, 2193569, 291070885509, 287366218884⟩,
  ⟨237, 3, 2193570, 3404460, 0, 0⟩,
  ⟨208, 0, 3404461, 3480227, 0, 0⟩]

private theorem hst_7_6 : statsWU 270 76 32 = (346005, 53092215, 16904888, 9756739575) := by decide +kernel
private theorem hpr_7_6 : checkProfile yB_lit yT_lit pB_7 pT_7 6 6 2 row_7_6 = true :=
  checkProfile_of_stats yStats_276 hst_7_6 (by decide +kernel)

private def row_7_7 : List AQInterval := [
  ⟨235, 6, 874721, 1110927, 20414277696, 14861966232⟩,
  ⟨233, 5, 1110928, 1312297, 180430628149, 175942038454⟩,
  ⟨238, 5, 1312298, 1503969, 109198628149, 104738700430⟩,
  ⟨244, 5, 1503970, 1716772, 41086619635, 36626691916⟩,
  ⟨250, 5, 1716773, 1903991, 0, 0⟩,
  ⟨255, 5, 1903992, 2034081, 0, 0⟩,
  ⟨247, 4, 2034082, 2293986, 221662899108, 218029935708⟩,
  ⟨253, 4, 2293987, 2571808, 172270885509, 168614021034⟩,
  ⟨203, 0, 2571809, 3480227, 0, 0⟩]

private theorem hst_7_7 : statsWU 269 76 32 = (344520, 52691265, 16830682, 9648483075) := by decide +kernel
private theorem hpr_7_7 : checkProfile yB_lit yT_lit pB_7 pT_7 7 6 2 row_7_7 = true :=
  checkProfile_of_stats yStats_276 hst_7_7 (by decide +kernel)

private def row_7_8 : List AQInterval := [
  ⟨241, 6, 1002502, 1224886, 0, 0⟩,
  ⟨236, 5, 1224887, 1406827, 189558602654, 184984271675⟩,
  ⟨241, 5, 1406828, 1593993, 118582602654, 114036830643⟩,
  ⟨246, 5, 1593994, 1772240, 47518602654, 43001425020⟩,
  ⟨251, 5, 1772241, 1928700, 0, 0⟩,
  ⟨253, 5, 1928701, 1981398, 0, 0⟩,
  ⟨256, 5, 1981399, 2053783, 0, 0⟩,
  ⟨247, 4, 2053784, 2277374, 221662899108, 218029935708⟩,
  ⟨252, 4, 2277375, 2517775, 167214892302, 163581928902⟩,
  ⟨244, 3, 2517776, 3480227, 0, 0⟩]

private theorem hst_7_8 : statsWU 268 76 32 = (343035, 52291800, 16756476, 9541026990) := by decide +kernel
private theorem hpr_7_8 : checkProfile yB_lit yT_lit pB_7 pT_7 8 6 2 row_7_8 = true :=
  checkProfile_of_stats yStats_276 hst_7_8 (by decide +kernel)

private def row_7_9 : List AQInterval := [
  ⟨238, 5, 1130283, 1463197, 195254585746, 190623535987⟩,
  ⟨243, 5, 1463198, 1681055, 37870628149, 33439401034⟩,
  ⟨249, 5, 1681056, 1870315, 0, 0⟩,
  ⟨254, 5, 1870316, 2003746, 0, 0⟩,
  ⟨245, 4, 2003747, 2184381, 212014912752, 208429751502⟩,
  ⟨250, 4, 2184382, 2434684, 157398905925, 153813744675⟩,
  ⟨256, 4, 2434685, 2700225, 107814892302, 104205829977⟩,
  ⟨246, 3, 2700226, 3480227, 0, 0⟩]

private theorem hst_7_9 : statsWU 267 76 32 = (341550, 51893820, 16682270, 9434368350) := by decide +kernel
private theorem hpr_7_9 : checkProfile yB_lit yT_lit pB_7 pT_7 9 6 2 row_7_9 = true :=
  checkProfile_of_stats yStats_276 hst_7_9 (by decide +kernel)

private def row_7_10 : List AQInterval := [
  ⟨241, 5, 1258064, 1588749, 117870602654, 113325117134⟩,
  ⟨246, 5, 1588750, 1767372, 46998602654, 42481634255⟩,
  ⟨251, 5, 1767373, 1923182, 0, 0⟩,
  ⟨253, 5, 1923183, 1975708, 0, 0⟩,
  ⟨256, 5, 1975709, 2046887, 0, 0⟩,
  ⟨247, 4, 2046888, 2269189, 221654899108, 218021938927⟩,
  ⟨252, 4, 2269190, 2508651, 167206892302, 163573932121⟩,
  ⟨257, 4, 2508652, 2731764, 112862885509, 109229925328⟩,
  ⟨262, 4, 2731765, 2970833, 0, 0⟩,
  ⟨202, 0, 2970834, 3480227, 0, 0⟩]

private theorem hst_7_10 : statsWU 266 76 32 = (340065, 51497325, 16608064, 9328504185) := by decide +kernel
private theorem hpr_7_10 : checkProfile yB_lit yT_lit pB_7 pT_7 10 6 2 row_7_10 = true :=
  checkProfile_of_stats yStats_276 hst_7_10 (by decide +kernel)

private def row_7_11 : List AQInterval := [
  ⟨245, 5, 1385845, 1694460, 128998568925, 124340032125⟩,
  ⟨249, 5, 1694461, 1864920, 0, 0⟩,
  ⟨254, 5, 1864921, 1997122, 0, 0⟩,
  ⟨246, 4, 1997123, 2221843, 216790905925, 213181846819⟩,
  ⟨251, 4, 2221844, 2467183, 162254899108, 158645840002⟩,
  ⟨256, 4, 2467184, 2693744, 107806892302, 104197833196⟩,
  ⟨261, 4, 2693745, 2929831, 0, 0⟩,
  ⟨266, 4, 2929832, 3110636, 0, 0⟩,
  ⟨241, 2, 3110637, 3480227, 0, 0⟩]

private theorem hst_7_11 : statsWU 265 76 32 = (338580, 51102315, 16533858, 9223431525) := by decide +kernel
private theorem hpr_7_11 : checkProfile yB_lit yT_lit pB_7 pT_7 11 6 2 row_7_11 = true :=
  checkProfile_of_stats yStats_276 hst_7_11 (by decide +kernel)

private def row_7_12 : List AQInterval := [
  ⟨249, 5, 1513626, 1841299, 54798577324, 50196933130⟩,
  ⟨253, 5, 1841300, 1969432, 0, 0⟩,
  ⟨257, 5, 1969433, 2059803, 0, 0⟩,
  ⟨247, 4, 2059804, 2261215, 221582899108, 217949967898⟩,
  ⟨252, 4, 2261216, 2501618, 167134892302, 163501961092⟩,
  ⟨257, 4, 2501619, 2725444, 112790885509, 109157954299⟩,
  ⟨262, 4, 2725445, 2964471, 0, 0⟩,
  ⟨268, 4, 2964472, 3171193, 0, 0⟩,
  ⟨252, 3, 3171194, 3465879, 322647182001, 319884217731⟩,
  ⟨222, 1, 3465880, 3480227, 0, 0⟩]

private theorem hst_7_12 : statsWU 264 76 32 = (337095, 50708790, 16459652, 9119147400) := by decide +kernel
private theorem hpr_7_12 : checkProfile yB_lit yT_lit pB_7 pT_7 12 6 2 row_7_12 = true :=
  checkProfile_of_stats yStats_276 hst_7_12 (by decide +kernel)

private def row_7_13 : List AQInterval := [
  ⟨253, 5, 1641407, 1966064, 0, 0⟩,
  ⟨257, 5, 1966065, 2055227, 0, 0⟩,
  ⟨249, 4, 2055228, 2337325, 231150885509, 227470329194⟩,
  ⟨253, 4, 2337326, 2572113, 93214912752, 89677553652⟩,
  ⟨259, 4, 2572114, 2833278, 43454899108, 39893642152⟩,
  ⟨265, 4, 2833279, 3069786, 0, 0⟩,
  ⟨270, 4, 3069787, 3224464, 0, 0⟩,
  ⟨250, 3, 3224465, 3250103, 309639192255, 306914469705⟩,
  ⟨252, 3, 3250104, 3444335, 255679197390, 252992716560⟩,
  ⟨224, 1, 3444336, 3480227, 0, 0⟩]

private theorem hst_7_13 : statsWU 263 76 32 = (335610, 50316750, 16385446, 9015648840) := by decide +kernel
private theorem hpr_7_13 : checkProfile yB_lit yT_lit pB_7 pT_7 13 6 2 row_7_13 = true :=
  checkProfile_of_stats yStats_276 hst_7_13 (by decide +kernel)

private def row_7_14 : List AQInterval := [
  ⟨257, 5, 1769188, 2050454, 0, 0⟩,
  ⟨248, 4, 2050455, 2294617, 226094892302, 222438237062⟩,
  ⟨252, 4, 2294618, 2494807, 166902892302, 163270054443⟩,
  ⟨257, 4, 2494808, 2718866, 112558885509, 108926047650⟩,
  ⟨262, 4, 2718867, 2958253, 0, 0⟩,
  ⟨267, 4, 2958254, 3134560, 0, 0⟩,
  ⟨272, 4, 3134561, 3272250, 0, 0⟩,
  ⟨256, 3, 3272251, 3480227, 281711176884, 278948212614⟩]

private theorem hst_7_14 : statsWU 262 76 32 = (334125, 49926195, 16311240, 8912932875) := by decide +kernel
private theorem hpr_7_14 : checkProfile yB_lit yT_lit pB_7 pT_7 14 6 2 row_7_14 = true :=
  checkProfile_of_stats yStats_276 hst_7_14 (by decide +kernel)

private def row_7_15 : List AQInterval := [
  ⟨252, 5, 1896969, 1934258, 0, 0⟩,
  ⟨254, 5, 1934259, 1982910, 0, 0⟩,
  ⟨246, 4, 1982911, 2203555, 216486905925, 212877969141⟩,
  ⟨250, 4, 2203556, 2412575, 157230905925, 153645812274⟩,
  ⟨255, 4, 2412576, 2643911, 102694899108, 99109805457⟩,
  ⟨260, 4, 2643912, 2862317, 48246892302, 44661798651⟩,
  ⟨266, 4, 2862318, 3097972, 0, 0⟩,
  ⟨271, 4, 3097973, 3243571, 0, 0⟩,
  ⟨274, 4, 3243572, 3311821, 0, 0⟩,
  ⟨256, 3, 3311822, 3480227, 281711176884, 278948212614⟩]

private theorem hst_7_15 : statsWU 261 76 32 = (332640, 49537125, 16237034, 8810996535) := by decide +kernel
private theorem hpr_7_15 : checkProfile yB_lit yT_lit pB_7 pT_7 15 6 2 row_7_15 = true :=
  checkProfile_of_stats yStats_276 hst_7_15 (by decide +kernel)

private def row_7_16 : List AQInterval := [
  ⟨249, 4, 2024750, 2326082, 229990885509, 226310795949⟩,
  ⟨253, 4, 2326083, 2524537, 171078885509, 167422500665⟩,
  ⟨258, 4, 2524538, 2786985, 38518905925, 34981579015⟩,
  ⟨264, 4, 2786986, 3025041, 0, 0⟩,
  ⟨269, 4, 3025042, 3186283, 0, 0⟩,
  ⟨273, 4, 3186284, 3286592, 0, 0⟩,
  ⟨256, 3, 3286593, 3480227, 281711176884, 278948212614⟩]

private theorem hst_7_16 : statsWU 260 76 32 = (331155, 49149540, 16162828, 8709836850) := by decide +kernel
private theorem hpr_7_16 : checkProfile yB_lit yT_lit pB_7 pT_7 16 6 2 row_7_16 = true :=
  checkProfile_of_stats yStats_276 hst_7_16 (by decide +kernel)

private def row_7_17 : List AQInterval := [
  ⟨251, 4, 2152531, 2393680, 238206871966, 234479881576⟩,
  ⟨255, 4, 2393681, 2637205, 102342899108, 98757947093⟩,
  ⟨260, 4, 2637206, 2856328, 47894892302, 44309940287⟩,
  ⟨265, 4, 2856329, 3056810, 0, 0⟩,
  ⟨270, 4, 3056811, 3210108, 0, 0⟩,
  ⟨274, 4, 3210109, 3301618, 0, 0⟩,
  ⟨256, 3, 3301619, 3480227, 281711176884, 278948212614⟩]

private theorem hst_7_17 : statsWU 259 76 32 = (329670, 48763440, 16088622, 8609450850) := by decide +kernel
private theorem hpr_7_17 : checkProfile yB_lit yT_lit pB_7 pT_7 17 6 2 row_7_17 = true :=
  checkProfile_of_stats yStats_276 hst_7_17 (by decide +kernel)

private def row_7_18 : List AQInterval := [
  ⟨255, 4, 2280312, 2585393, 178806871966, 175103782651⟩,
  ⟨259, 4, 2585394, 2817657, 42942899108, 39381848168⟩,
  ⟨264, 4, 2817658, 3018266, 0, 0⟩,
  ⟨269, 4, 3018267, 3179508, 0, 0⟩,
  ⟨273, 4, 3179509, 3277124, 0, 0⟩,
  ⟨255, 3, 3277125, 3480227, 275127182001, 272383338591⟩]

private theorem hst_7_18 : statsWU 258 76 32 = (328185, 48378825, 16014416, 8509835565) := by decide +kernel
private theorem hpr_7_18 : checkProfile yB_lit yT_lit pB_7 pT_7 18 6 2 row_7_18 = true :=
  checkProfile_of_stats yStats_276 hst_7_18 (by decide +kernel)

private def row_7_19 : List AQInterval := [
  ⟨258, 4, 2408093, 2736645, 115006878730, 111351234256⟩,
  ⟨262, 4, 2736646, 2941871, 0, 0⟩,
  ⟨267, 4, 2941872, 3117084, 0, 0⟩,
  ⟨271, 4, 3117085, 3227800, 0, 0⟩,
  ⟨274, 4, 3227801, 3289845, 0, 0⟩,
  ⟨256, 3, 3289846, 3480227, 281679176884, 278916225490⟩]

private theorem hst_7_19 : statsWU 257 76 32 = (326700, 47995695, 15940210, 8410988025) := by decide +kernel
private theorem hpr_7_19 : checkProfile yB_lit yT_lit pB_7 pT_7 19 6 2 row_7_19 = true :=
  checkProfile_of_stats yStats_276 hst_7_19 (by decide +kernel)

private def row_7_20 : List AQInterval := [
  ⟨261, 4, 2535874, 2880662, 51182885509, 47574743818⟩,
  ⟨266, 4, 2880663, 3080382, 0, 0⟩,
  ⟨270, 4, 3080383, 3198383, 0, 0⟩,
  ⟨273, 4, 3198384, 3267012, 0, 0⟩,
  ⟨275, 4, 3267013, 3295282, 0, 0⟩,
  ⟨256, 3, 3295283, 3480227, 281631176884, 278868244804⟩]

private theorem hst_7_20 : statsWU 256 76 32 = (325215, 47614050, 15866004, 8312905260) := by decide +kernel
private theorem hpr_7_20 : checkProfile yB_lit yT_lit pB_7 pT_7 20 6 2 row_7_20 = true :=
  checkProfile_of_stats yStats_276 hst_7_20 (by decide +kernel)

private def row_7_21 : List AQInterval := [
  ⟨264, 4, 2663655, 2969855, 63158865219, 59480591175⟩,
  ⟨268, 4, 2969856, 3140539, 0, 0⟩,
  ⟨272, 4, 3140540, 3241241, 0, 0⟩,
  ⟨274, 4, 3241242, 3277304, 0, 0⟩,
  ⟨255, 3, 3277305, 3467721, 275047182001, 272303370781⟩,
  ⟨259, 3, 3467722, 3480227, 234111176884, 231367365664⟩]

private theorem hst_7_21 : statsWU 255 76 32 = (323730, 47233890, 15791798, 8215584300) := by decide +kernel
private theorem hpr_7_21 : checkProfile yB_lit yT_lit pB_7 pT_7 21 6 2 row_7_21 = true :=
  checkProfile_of_stats yStats_276 hst_7_21 (by decide +kernel)

private def row_7_22 : List AQInterval := [
  ⟨268, 4, 2791436, 3136619, 3758865219, 104492250⟩,
  ⟨272, 4, 3136620, 3236160, 0, 0⟩,
  ⟨274, 4, 3236161, 3269195, 0, 0⟩,
  ⟨255, 3, 3269196, 3457502, 274959182001, 272215406190⟩,
  ⟨258, 3, 3457503, 3480227, 227527182001, 224802491641⟩]

private theorem hst_7_22 : statsWU 254 76 32 = (322245, 46855215, 15717592, 8119022175) := by decide +kernel
private theorem hpr_7_22 : checkProfile yB_lit yT_lit pB_7 pT_7 22 6 2 row_7_22 = true :=
  checkProfile_of_stats yStats_276 hst_7_22 (by decide +kernel)

private def row_7_23 : List AQInterval := [
  ⟨270, 4, 2919217, 3186016, 0, 0⟩,
  ⟨273, 4, 3186017, 3248131, 0, 0⟩,
  ⟨274, 4, 3248132, 3260729, 0, 0⟩,
  ⟨255, 3, 3260730, 3447403, 274823182001, 272079460913⟩,
  ⟨258, 3, 3447404, 3480227, 227439182001, 224714527050⟩]

private theorem hst_7_23 : statsWU 253 76 32 = (320760, 46478025, 15643386, 8023215915) := by decide +kernel
private theorem hpr_7_23 : checkProfile yB_lit yT_lit pB_7 pT_7 23 6 2 row_7_23 = true :=
  checkProfile_of_stats yStats_276 hst_7_23 (by decide +kernel)

private def row_7_24 : List AQInterval := [
  ⟨272, 4, 3046998, 3225482, 0, 0⟩,
  ⟨252, 3, 3225483, 3392315, 321239182165, 318477312355⟩,
  ⟨254, 3, 3392316, 3480227, 268103187255, 265379082753⟩]

private theorem hst_7_24 : statsWU 248 76 32 = (313335, 44614350, 15272356, 7555418640) := by decide +kernel
private theorem hpr_7_24 : checkProfile yB_lit yT_lit pB_7 pT_7 24 6 2 row_7_24 = true :=
  checkProfile_of_stats yStats_272 hst_7_24 (by decide +kernel)

private def row_7_25 : List AQInterval := [
  ⟨275, 4, 3174779, 3239149, 0, 0⟩,
  ⟨252, 3, 3239150, 3468906, 255167197464, 252481160856⟩,
  ⟨256, 3, 3468907, 3480227, 214295192355, 211609155747⟩]

private theorem hst_7_25 : statsWU 247 76 32 = (311850, 44246070, 15198150, 7464085200) := by decide +kernel
private theorem hpr_7_25 : checkProfile yB_lit yT_lit pB_7 pT_7 25 6 2 row_7_25 = true :=
  checkProfile_of_stats yStats_272 hst_7_25 (by decide +kernel)

private def group7 : List (ℕ × List AQInterval) := [(4, row_7_4), (5, row_7_5), (6, row_7_6), (7, row_7_7), (8, row_7_8), (9, row_7_9), (10, row_7_10), (11, row_7_11), (12, row_7_12), (13, row_7_13), (14, row_7_14), (15, row_7_15), (16, row_7_16), (17, row_7_17), (18, row_7_18), (19, row_7_19), (20, row_7_20), (21, row_7_21), (22, row_7_22), (23, row_7_23), (24, row_7_24), (25, row_7_25)]

theorem group7_ok : checkGroup 6 2 group7 = true := by
  apply checkGroup_of_tables yTables_eq_lit hpT_7
  unfold group7
  refine checkGroup_go_cons rfl hpr_7_4 ?_
  refine checkGroup_go_cons rfl hpr_7_5 ?_
  refine checkGroup_go_cons rfl hpr_7_6 ?_
  refine checkGroup_go_cons rfl hpr_7_7 ?_
  refine checkGroup_go_cons rfl hpr_7_8 ?_
  refine checkGroup_go_cons rfl hpr_7_9 ?_
  refine checkGroup_go_cons rfl hpr_7_10 ?_
  refine checkGroup_go_cons rfl hpr_7_11 ?_
  refine checkGroup_go_cons rfl hpr_7_12 ?_
  refine checkGroup_go_cons rfl hpr_7_13 ?_
  refine checkGroup_go_cons rfl hpr_7_14 ?_
  refine checkGroup_go_cons rfl hpr_7_15 ?_
  refine checkGroup_go_cons rfl hpr_7_16 ?_
  refine checkGroup_go_cons rfl hpr_7_17 ?_
  refine checkGroup_go_cons rfl hpr_7_18 ?_
  refine checkGroup_go_cons rfl hpr_7_19 ?_
  refine checkGroup_go_cons rfl hpr_7_20 ?_
  refine checkGroup_go_cons rfl hpr_7_21 ?_
  refine checkGroup_go_cons rfl hpr_7_22 ?_
  refine checkGroup_go_cons rfl hpr_7_23 ?_
  refine checkGroup_go_cons rfl hpr_7_24 ?_
  refine checkGroup_go_cons rfl hpr_7_25 ?_
  exact checkGroup_go_nil


end Koala7000.Anchor25QCert
