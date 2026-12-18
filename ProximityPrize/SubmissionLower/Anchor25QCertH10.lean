import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def pB_g9_4_6 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1084)) (.node (.leaf 2197) (.leaf 3342))) (.node (.node (.leaf 5564) (.leaf 7844)) (.node (.leaf 10183) (.leaf 13591)))) (.node (.node (.node (.leaf 17082) (.leaf 20657)) (.node (.leaf 25290) (.leaf 30028))) (.node (.node (.leaf 34872) (.leaf 40760)) (.node (.leaf 46772) (.leaf 52909))))) (.node (.node (.node (.node (.leaf 60073) (.leaf 67377)) (.node (.leaf 74822) (.leaf 83274))) (.node (.node (.leaf 91879) (.leaf 100638)) (.node (.leaf 110381) (.leaf 120287)))) (.node (.node (.node (.leaf 130357) (.leaf 141385)) (.node (.leaf 152583) (.leaf 163952))) (.node (.node (.leaf 176250) (.leaf 188722)) (.node (.leaf 201369) (.leaf 214913)))))) (.node (.node (.node (.node (.node (.leaf 228633) (.leaf 242530)) (.node (.leaf 257292) (.leaf 272230))) (.node (.node (.leaf 287348) (.leaf 303296)) (.node (.leaf 319422) (.leaf 335727)))) (.node (.node (.node (.leaf 352830) (.leaf 370109)) (.node (.leaf 387570) (.leaf 405793))) (.node (.node (.leaf 424194) (.leaf 442776)) (.node (.leaf 462088) (.leaf 481576))))) (.node (.node (.node (.node (.leaf 501248) (.leaf 521614)) (.node (.leaf 542158) (.leaf 562885))) (.node (.node (.leaf 584274) (.leaf 605839)) (.node (.leaf 627590) (.leaf 649967)))) (.node (.node (.node (.leaf 672522) (.leaf 695262)) (.node (.leaf 718596) (.leaf 742106))) (.node (.node (.leaf 765804) (.leaf 790060)) (.node (.leaf 814494) (.leaf 839115))))))) (.node (.node (.node (.node (.node (.node (.leaf 864262) (.leaf 889585)) (.node (.leaf 915098) (.leaf 941101))) (.node (.node (.leaf 967282) (.leaf 993652)) (.node (.leaf 1020480) (.leaf 1047484)))) (.node (.node (.node (.leaf 1074680) (.leaf 1102298)) (.node (.leaf 1130094) (.leaf 1158081))) (.node (.node (.leaf 1186458) (.leaf 1215011)) (.node (.leaf 1243758) (.leaf 1272859))))) (.node (.node (.node (.node (.leaf 1302138) (.leaf 1331610)) (.node (.leaf 1361404) (.leaf 1391374))) (.node (.node (.leaf 1421540) (.leaf 1451992)) (.node (.leaf 1482622) (.leaf 1513447)))) (.node (.node (.node (.leaf 1544526) (.leaf 1575781)) (.node (.leaf 1607234) (.leaf 1638905))) (.node (.node (.leaf 1670754) (.leaf 1702800)) (.node (.leaf 1735032) (.leaf 1767441)))))) (.node (.node (.node (.node (.node (.leaf 1800015) (.leaf 1832775)) (.node (.leaf 1865680) (.leaf 1898750))) (.node (.node (.leaf 1931975) (.leaf 1965345)) (.node (.leaf 1998850) (.leaf 2032481)))) (.node (.node (.node (.leaf 2066229) (.leaf 2100085)) (.node (.leaf 2134041) (.leaf 2168089))) (.node (.node (.leaf 2202221) (.leaf 2236430)) (.node (.leaf 2270709) (.leaf 2305051))))) (.node (.node (.node (.node (.leaf 2339450) (.leaf 2373900)) (.node (.leaf 2408395) (.leaf 2442930))) (.node (.node (.leaf 2477500) (.leaf 2512100)) (.node (.leaf 2546726) (.leaf 2581374)))) (.node (.node (.node (.leaf 2616040) (.leaf 2650721)) (.node (.leaf 2685414) (.leaf 2720116))) (.node (.node (.leaf 2754825) (.leaf 2789539)) (.node (.leaf 2824256) (.leaf 2858975)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2893695) (.leaf 2928415)) (.node (.leaf 2963135) (.leaf 2997855))) (.node (.node (.leaf 3032575) (.leaf 3067295)) (.node (.leaf 3102015) (.leaf 3136735)))) (.node (.node (.node (.leaf 3171455) (.leaf 3206175)) (.node (.leaf 3240895) (.leaf 3275615))) (.node (.node (.leaf 3310335) (.leaf 3345055)) (.node (.leaf 3379775) (.leaf 3414495))))) (.node (.node (.node (.node (.leaf 3449215) (.leaf 3483935)) (.node (.leaf 3518655) (.leaf 3553375))) (.node (.node (.leaf 3588095) (.leaf 3622815)) (.node (.leaf 3657535) (.leaf 3692255)))) (.node (.node (.node (.leaf 3726975) (.leaf 3761695)) (.node (.leaf 3796415) (.leaf 3831135))) (.node (.node (.leaf 3865855) (.leaf 3900575)) (.node (.leaf 3935295) (.leaf 3970015)))))) (.node (.node (.node (.node (.node (.leaf 4004735) (.leaf 4039455)) (.node (.leaf 4074175) (.leaf 4108895))) (.node (.node (.leaf 4143615) (.leaf 4178335)) (.node (.leaf 4213055) (.leaf 4247775)))) (.node (.node (.node (.leaf 4282495) (.leaf 4317215)) (.node (.leaf 4351935) (.leaf 4386655))) (.node (.node (.leaf 4421375) (.leaf 4456095)) (.node (.leaf 4490815) (.leaf 4525535))))) (.node (.node (.node (.node (.leaf 4560255) (.leaf 4594975)) (.node (.leaf 4629695) (.leaf 4664415))) (.node (.node (.leaf 4699135) (.leaf 4733855)) (.node (.leaf 4768575) (.leaf 4803295)))) (.node (.node (.node (.leaf 4838015) (.leaf 4872735)) (.node (.leaf 4907455) (.leaf 4942175))) (.node (.node (.leaf 4976895) (.leaf 5011615)) (.node (.leaf 5046335) (.leaf 5081055))))))) (.node (.node (.node (.node (.node (.node (.leaf 5115775) (.leaf 5150495)) (.node (.leaf 5185215) (.leaf 5219935))) (.node (.node (.leaf 5254655) (.leaf 5289375)) (.node (.leaf 5324095) (.leaf 5358815)))) (.node (.node (.node (.leaf 5393535) (.leaf 5428255)) (.node (.leaf 5462975) (.leaf 5497695))) (.node (.node (.leaf 5532415) (.leaf 5567135)) (.node (.leaf 5601855) (.leaf 5636575))))) (.node (.node (.node (.node (.leaf 5671295) (.leaf 5706015)) (.node (.leaf 5740735) (.leaf 5775455))) (.node (.node (.leaf 5810175) (.leaf 5844895)) (.node (.leaf 5879615) (.leaf 5914335)))) (.node (.node (.node (.leaf 5949055) (.leaf 5983775)) (.node (.leaf 6018495) (.leaf 6053215))) (.node (.node (.leaf 6087935) (.leaf 6122655)) (.node (.leaf 6157375) (.leaf 6192095)))))) (.node (.node (.node (.node (.node (.leaf 6226815) (.leaf 6261535)) (.node (.leaf 6296255) (.leaf 6330975))) (.node (.node (.leaf 6365695) (.leaf 6400415)) (.node (.leaf 6435135) (.leaf 6469855)))) (.node (.node (.node (.leaf 6504575) (.leaf 6539295)) (.node (.leaf 6574015) (.leaf 6608735))) (.node (.node (.leaf 6643455) (.leaf 6678175)) (.node (.leaf 6712895) (.leaf 6747615))))) (.node (.node (.node (.node (.leaf 6782335) (.leaf 6817055)) (.node (.leaf 6851775) (.leaf 6886495))) (.node (.node (.leaf 6921215) (.leaf 6955935)) (.node (.leaf 6990655) (.leaf 7025375)))) (.node (.node (.node (.leaf 7060095) (.leaf 7094815)) (.node (.leaf 7129535) (.leaf 7164255))) (.node (.node (.leaf 7198975) (.leaf 7233695)) (.node (.leaf 7268415) (.leaf 7303135))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 7337855) (.leaf 7372575)) (.node (.leaf 7407295) (.leaf 7442015))) (.node (.node (.leaf 7476735) (.leaf 7511455)) (.node (.leaf 7546175) (.leaf 7580895)))) (.node (.node (.node (.leaf 7615615) (.leaf 7650335)) (.node (.leaf 7685055) (.leaf 7719775))) (.node (.node (.leaf 7754495) (.leaf 7789215)) (.node (.leaf 7823935) (.leaf 7858655))))) (.node (.node (.node (.node (.leaf 7893375) (.leaf 7928095)) (.node (.leaf 7962815) (.leaf 7997535))) (.node (.node (.leaf 8032255) (.leaf 8066975)) (.node (.leaf 8101695) (.leaf 8136415)))) (.node (.node (.node (.leaf 8171135) (.leaf 8205855)) (.node (.leaf 8240575) (.leaf 8275295))) (.node (.node (.leaf 8310015) (.leaf 8344735)) (.node (.leaf 8379455) (.leaf 8414175)))))) (.node (.node (.node (.node (.node (.leaf 8448895) (.leaf 8483615)) (.node (.leaf 8518335) (.leaf 8553055))) (.node (.node (.leaf 8587775) (.leaf 8622495)) (.node (.leaf 8657215) (.leaf 8691935)))) (.node (.node (.node (.leaf 8726655) (.leaf 8761375)) (.node (.leaf 8796095) (.leaf 8830815))) (.node (.node (.leaf 8865535) (.leaf 8900255)) (.node (.leaf 8934975) (.leaf 8969695))))) (.node (.node (.node (.node (.leaf 9004415) (.leaf 9039135)) (.node (.leaf 9073855) (.leaf 9108575))) (.node (.node (.leaf 9143295) (.leaf 9178015)) (.node (.leaf 9212735) (.leaf 9247455)))) (.node (.node (.node (.leaf 9282175) (.leaf 9316895)) (.node (.leaf 9351615) (.leaf 9386335))) (.node (.node (.leaf 9421055) (.leaf 9455775)) (.node (.leaf 9490495) (.leaf 9525215))))))) (.node (.node (.node (.node (.node (.node (.leaf 9559935) (.leaf 9594655)) (.node (.leaf 9629375) (.leaf 9664095))) (.node (.node (.leaf 9698815) (.leaf 9733535)) (.node (.leaf 9768255) (.leaf 9802975)))) (.node (.node (.node (.leaf 9837695) (.leaf 9872415)) (.node (.leaf 9907135) (.leaf 9941855))) (.node (.node (.leaf 9976575) (.leaf 10011295)) (.node (.leaf 10046015) (.leaf 10080735))))) (.node (.node (.node (.node (.leaf 10115455) (.leaf 10150175)) (.node (.leaf 10184895) (.leaf 10219615))) (.node (.node (.leaf 10254335) (.leaf 10289055)) (.node (.leaf 10323775) (.leaf 10358495)))) (.node (.node (.node (.leaf 10393215) (.leaf 10427935)) (.node (.leaf 10462655) (.leaf 10497375))) (.node (.node (.leaf 10532095) (.leaf 10566815)) (.node (.leaf 10601535) (.leaf 10636255)))))) (.node (.node (.node (.node (.node (.leaf 10670975) (.leaf 10705695)) (.node (.leaf 10740415) (.leaf 10775135))) (.node (.node (.leaf 10809855) (.leaf 10844575)) (.node (.leaf 10879295) (.leaf 10914015)))) (.node (.node (.node (.leaf 10948735) (.leaf 10983455)) (.node (.leaf 11018175) (.leaf 11052895))) (.node (.node (.leaf 11087615) (.leaf 11122335)) (.node (.leaf 11157055) (.leaf 11191775))))) (.node (.node (.node (.node (.leaf 11226495) (.leaf 11261215)) (.node (.leaf 11295935) (.leaf 11330655))) (.node (.node (.leaf 11365375) (.leaf 11400095)) (.node (.leaf 11434815) (.leaf 11469535)))) (.node (.node (.node (.leaf 11504255) (.leaf 11538975)) (.node (.leaf 11573695) (.leaf 11608415))) (.node (.node (.leaf 11643135) (.leaf 11677855)) (.node (.leaf 11712575) (.leaf 11747295)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 11782015) (.leaf 11816735)) (.node (.leaf 11851455) (.leaf 11886175))) (.node (.node (.leaf 11920895) (.leaf 11955615)) (.node (.leaf 11990335) (.leaf 12025055)))) (.node (.node (.node (.leaf 12059775) (.leaf 12094495)) (.node (.leaf 12129215) (.leaf 12163935))) (.node (.node (.leaf 12198655) (.leaf 12233375)) (.node (.leaf 12268095) (.leaf 12302815))))) (.node (.node (.node (.node (.leaf 12337535) (.leaf 12372255)) (.node (.leaf 12406975) (.leaf 12441695))) (.node (.node (.leaf 12476415) (.leaf 12511135)) (.node (.leaf 12545855) (.leaf 12580575)))) (.node (.node (.node (.leaf 12615295) (.leaf 12650015)) (.node (.leaf 12684735) (.leaf 12719455))) (.node (.node (.leaf 12754175) (.leaf 12788895)) (.node (.leaf 12823615) (.leaf 12858335)))))) (.node (.node (.node (.node (.node (.leaf 12893055) (.leaf 12927775)) (.node (.leaf 12962495) (.leaf 12997215))) (.node (.node (.leaf 13031935) (.leaf 13066655)) (.node (.leaf 13101375) (.leaf 13136095)))) (.node (.node (.node (.leaf 13170815) (.leaf 13205535)) (.node (.leaf 13240255) (.leaf 13274975))) (.node (.node (.leaf 13309695) (.leaf 13344415)) (.node (.leaf 13379135) (.leaf 13413855))))) (.node (.node (.node (.node (.leaf 13448575) (.leaf 13483295)) (.node (.leaf 13518015) (.leaf 13552735))) (.node (.node (.leaf 13587455) (.leaf 13622175)) (.node (.leaf 13656895) (.leaf 13691615)))) (.node (.node (.node (.leaf 13726335) (.leaf 13761055)) (.node (.leaf 13795775) (.leaf 13830495))) (.node (.node (.leaf 13865215) (.leaf 13899935)) (.node (.leaf 13934655) (.leaf 13969375))))))) (.node (.node (.node (.node (.node (.node (.leaf 14004095) (.leaf 14038815)) (.node (.leaf 14073535) (.leaf 14108255))) (.node (.node (.leaf 14142975) (.leaf 14177695)) (.node (.leaf 14212415) (.leaf 14247135)))) (.node (.node (.node (.leaf 14281855) (.leaf 14316575)) (.node (.leaf 14351295) (.leaf 14386015))) (.node (.node (.leaf 14420735) (.leaf 14455455)) (.node (.leaf 14490175) (.leaf 14524895))))) (.node (.node (.node (.node (.leaf 14559615) (.leaf 14594335)) (.node (.leaf 14629055) (.leaf 14663775))) (.node (.node (.leaf 14698495) (.leaf 14733215)) (.node (.leaf 14767935) (.leaf 14802655)))) (.node (.node (.node (.leaf 14837375) (.leaf 14872095)) (.node (.leaf 14906815) (.leaf 14941535))) (.node (.node (.leaf 14976255) (.leaf 15010975)) (.node (.leaf 15045695) (.leaf 15080415)))))) (.node (.node (.node (.node (.node (.leaf 15115135) (.leaf 15149855)) (.node (.leaf 15184575) (.leaf 15219295))) (.node (.node (.leaf 15254015) (.leaf 15288735)) (.node (.leaf 15323455) (.leaf 15358175)))) (.node (.node (.node (.leaf 15392895) (.leaf 15427615)) (.node (.leaf 15462335) (.leaf 15497055))) (.node (.node (.leaf 15531775) (.leaf 15566495)) (.node (.leaf 15601215) (.leaf 15635935))))) (.node (.node (.node (.node (.leaf 15670655) (.leaf 15705375)) (.node (.leaf 15740095) (.leaf 15774815))) (.node (.node (.leaf 15809535) (.leaf 15844255)) (.node (.leaf 15878975) (.leaf 15913695)))) (.node (.node (.node (.leaf 15948415) (.leaf 15983135)) (.node (.leaf 16017855) (.leaf 16052575))) (.node (.node (.leaf 16087295) (.leaf 16122015)) (.node (.leaf 16156735) (.leaf 16191455))))))))))
private def pT_g9_4_6 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19568) (.leaf 21942)) (.node (.leaf 24523) (.leaf 27323))) (.node (.node (.leaf 30351) (.leaf 33620)) (.node (.leaf 37139) (.leaf 40921)))) (.node (.node (.node (.leaf 44975) (.leaf 49314)) (.node (.leaf 53947) (.leaf 58887))) (.node (.node (.leaf 64143) (.leaf 69728)) (.node (.leaf 75651) (.leaf 81925))))) (.node (.node (.node (.node (.leaf 88559) (.leaf 95566)) (.node (.leaf 102955) (.leaf 110739))) (.node (.node (.leaf 118927) (.leaf 127532)) (.node (.leaf 136563) (.leaf 146033)))) (.node (.node (.node (.leaf 155951) (.leaf 166330)) (.node (.leaf 177179) (.leaf 188511))) (.node (.node (.leaf 200335) (.leaf 212664)) (.node (.leaf 225507) (.leaf 238877))))))) (.node (.node (.node (.node (.node (.node (.leaf 252783) (.leaf 267238)) (.node (.leaf 282251) (.leaf 297835))) (.node (.node (.leaf 313999) (.leaf 330756)) (.node (.leaf 348115) (.leaf 366089)))) (.node (.node (.node (.leaf 384687) (.leaf 403922)) (.node (.leaf 423803) (.leaf 444343))) (.node (.node (.leaf 465551) (.leaf 487440)) (.node (.leaf 510019) (.leaf 533301))))) (.node (.node (.node (.node (.leaf 557295) (.leaf 582014)) (.node (.leaf 607467) (.leaf 633667))) (.node (.node (.leaf 660623) (.leaf 688348)) (.node (.leaf 716851) (.leaf 746145)))) (.node (.node (.node (.leaf 776239) (.leaf 807146)) (.node (.leaf 838875) (.leaf 871439))) (.node (.node (.leaf 904847) (.leaf 939112)) (.node (.leaf 974243) (.leaf 1010252)))))) (.node (.node (.node (.node (.node (.leaf 1047149) (.leaf 1084945)) (.node (.leaf 1123650) (.leaf 1163275))) (.node (.node (.leaf 1203830) (.leaf 1245325)) (.node (.leaf 1287770) (.leaf 1331174)))) (.node (.node (.node (.leaf 1375546) (.leaf 1420895)) (.node (.leaf 1467229) (.leaf 1514556))) (.node (.node (.leaf 1562884) (.leaf 1612220)) (.node (.leaf 1662571) (.leaf 1713944))))) (.node (.node (.node (.node (.leaf 1766345) (.leaf 1819780)) (.node (.leaf 1874255) (.leaf 1929775))) (.node (.node (.leaf 1986345) (.leaf 2043970)) (.node (.leaf 2102654) (.leaf 2162401)))) (.node (.node (.node (.leaf 2223215) (.leaf 2285099)) (.node (.leaf 2348056) (.leaf 2412089))) (.node (.node (.leaf 2477200) (.leaf 2543391)) (.node (.leaf 2610664) (.leaf 2679020)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2748460) (.leaf 2818985)) (.node (.leaf 2890595) (.leaf 2963290))) (.node (.node (.leaf 3037070) (.leaf 3111935)) (.node (.leaf 3187885) (.leaf 3264920)))) (.node (.node (.node (.leaf 3343040) (.leaf 3422245)) (.node (.leaf 3502535) (.leaf 3583910))) (.node (.node (.leaf 3666370) (.leaf 3749915)) (.node (.leaf 3834545) (.leaf 3920260))))) (.node (.node (.node (.node (.leaf 4007060) (.leaf 4094945)) (.node (.leaf 4183915) (.leaf 4273970))) (.node (.node (.leaf 4365110) (.leaf 4457335)) (.node (.leaf 4550645) (.leaf 4645040)))) (.node (.node (.node (.leaf 4740520) (.leaf 4837085)) (.node (.leaf 4934735) (.leaf 5033470))) (.node (.node (.leaf 5133290) (.leaf 5234195)) (.node (.leaf 5336185) (.leaf 5439260)))))) (.node (.node (.node (.node (.node (.leaf 5543420) (.leaf 5648665)) (.node (.leaf 5754995) (.leaf 5862410))) (.node (.node (.leaf 5970910) (.leaf 6080495)) (.node (.leaf 6191165) (.leaf 6302920)))) (.node (.node (.node (.leaf 6415760) (.leaf 6529685)) (.node (.leaf 6644695) (.leaf 6760790))) (.node (.node (.leaf 6877970) (.leaf 6996235)) (.node (.leaf 7115585) (.leaf 7236020))))) (.node (.node (.node (.node (.leaf 7357540) (.leaf 7480145)) (.node (.leaf 7603835) (.leaf 7728610))) (.node (.node (.leaf 7854470) (.leaf 7981415)) (.node (.leaf 8109445) (.leaf 8238560)))) (.node (.node (.node (.leaf 8368760) (.leaf 8500045)) (.node (.leaf 8632415) (.leaf 8765870))) (.node (.node (.leaf 8900410) (.leaf 9036035)) (.node (.leaf 9172745) (.leaf 9310540))))))) (.node (.node (.node (.node (.node (.node (.leaf 9449420) (.leaf 9589385)) (.node (.leaf 9730435) (.leaf 9872570))) (.node (.node (.leaf 10015790) (.leaf 10160095)) (.node (.leaf 10305485) (.leaf 10451960)))) (.node (.node (.node (.leaf 10599520) (.leaf 10748165)) (.node (.leaf 10897895) (.leaf 11048710))) (.node (.node (.leaf 11200610) (.leaf 11353595)) (.node (.leaf 11507665) (.leaf 11662820))))) (.node (.node (.node (.node (.leaf 11819060) (.leaf 11976385)) (.node (.leaf 12134795) (.leaf 12294290))) (.node (.node (.leaf 12454870) (.leaf 12616535)) (.node (.leaf 12779285) (.leaf 12943120)))) (.node (.node (.node (.leaf 13108040) (.leaf 13274045)) (.node (.leaf 13441135) (.leaf 13609310))) (.node (.node (.leaf 13778570) (.leaf 13948915)) (.node (.leaf 14120345) (.leaf 14292860)))))) (.node (.node (.node (.node (.node (.leaf 14466460) (.leaf 14641145)) (.node (.leaf 14816915) (.leaf 14993770))) (.node (.node (.leaf 15171710) (.leaf 15350735)) (.node (.leaf 15530845) (.leaf 15712040)))) (.node (.node (.node (.leaf 15894320) (.leaf 16077685)) (.node (.leaf 16262135) (.leaf 16447670))) (.node (.node (.leaf 16634290) (.leaf 16821995)) (.node (.leaf 17010785) (.leaf 17200660))))) (.node (.node (.node (.node (.leaf 17391620) (.leaf 17583665)) (.node (.leaf 17776795) (.leaf 17971010))) (.node (.node (.leaf 18166310) (.leaf 18362695)) (.node (.leaf 18560165) (.leaf 18758720)))) (.node (.node (.node (.leaf 18958360) (.leaf 19159085)) (.node (.leaf 19360895) (.leaf 19563790))) (.node (.node (.leaf 19767770) (.leaf 19972835)) (.node (.leaf 20178985) (.leaf 20386220))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 20594540) (.leaf 20803945)) (.node (.leaf 21014435) (.leaf 21226010))) (.node (.node (.leaf 21438670) (.leaf 21652415)) (.node (.leaf 21867245) (.leaf 22083160)))) (.node (.node (.node (.leaf 22300160) (.leaf 22518245)) (.node (.leaf 22737415) (.leaf 22957670))) (.node (.node (.leaf 23179010) (.leaf 23401435)) (.node (.leaf 23624945) (.leaf 23849540))))) (.node (.node (.node (.node (.leaf 24075220) (.leaf 24301985)) (.node (.leaf 24529835) (.leaf 24758770))) (.node (.node (.leaf 24988790) (.leaf 25219895)) (.node (.leaf 25452085) (.leaf 25685360)))) (.node (.node (.node (.leaf 25919720) (.leaf 26155165)) (.node (.leaf 26391695) (.leaf 26629310))) (.node (.node (.leaf 26868010) (.leaf 27107795)) (.node (.leaf 27348665) (.leaf 27590620)))))) (.node (.node (.node (.node (.node (.leaf 27833660) (.leaf 28077785)) (.node (.leaf 28322995) (.leaf 28569290))) (.node (.node (.leaf 28816670) (.leaf 29065135)) (.node (.leaf 29314685) (.leaf 29565320)))) (.node (.node (.node (.leaf 29817040) (.leaf 30069845)) (.node (.leaf 30323735) (.leaf 30578710))) (.node (.node (.leaf 30834770) (.leaf 31091915)) (.node (.leaf 31350145) (.leaf 31609460))))) (.node (.node (.node (.node (.leaf 31869860) (.leaf 32131345)) (.node (.leaf 32393915) (.leaf 32657570))) (.node (.node (.leaf 32922310) (.leaf 33188135)) (.node (.leaf 33455045) (.leaf 33723040)))) (.node (.node (.node (.leaf 33992120) (.leaf 34262285)) (.node (.leaf 34533535) (.leaf 34805870))) (.node (.node (.leaf 35079290) (.leaf 35353795)) (.node (.leaf 35629385) (.leaf 35906060))))))) (.node (.node (.node (.node (.node (.node (.leaf 36183820) (.leaf 36462665)) (.node (.leaf 36742595) (.leaf 37023610))) (.node (.node (.leaf 37305710) (.leaf 37588895)) (.node (.leaf 37873165) (.leaf 38158520)))) (.node (.node (.node (.leaf 38444960) (.leaf 38732485)) (.node (.leaf 39021095) (.leaf 39310790))) (.node (.node (.leaf 39601570) (.leaf 39893435)) (.node (.leaf 40186385) (.leaf 40480420))))) (.node (.node (.node (.node (.leaf 40775540) (.leaf 41071745)) (.node (.leaf 41369035) (.leaf 41667410))) (.node (.node (.leaf 41966870) (.leaf 42267415)) (.node (.leaf 42569045) (.leaf 42871760)))) (.node (.node (.node (.leaf 43175560) (.leaf 43480445)) (.node (.leaf 43786415) (.leaf 44093470))) (.node (.node (.leaf 44401610) (.leaf 44710835)) (.node (.leaf 45021145) (.leaf 45332540)))))) (.node (.node (.node (.node (.node (.leaf 45645020) (.leaf 45958585)) (.node (.leaf 46273235) (.leaf 46588970))) (.node (.node (.leaf 46905790) (.leaf 47223695)) (.node (.leaf 47542685) (.leaf 47862760)))) (.node (.node (.node (.leaf 48183920) (.leaf 48506165)) (.node (.leaf 48829495) (.leaf 49153910))) (.node (.node (.leaf 49479410) (.leaf 49805995)) (.node (.leaf 50133665) (.leaf 50462420))))) (.node (.node (.node (.node (.leaf 50792260) (.leaf 51123185)) (.node (.leaf 51455195) (.leaf 51788290))) (.node (.node (.leaf 52122470) (.leaf 52457735)) (.node (.leaf 52794085) (.leaf 53131520)))) (.node (.node (.node (.leaf 53470040) (.leaf 53809645)) (.node (.leaf 54150335) (.leaf 54492110))) (.node (.node (.leaf 54834970) (.leaf 55178915)) (.node (.leaf 55523945) (.leaf 55870060)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 56217260) (.leaf 56565545)) (.node (.leaf 56914915) (.leaf 57265370))) (.node (.node (.leaf 57616910) (.leaf 57969535)) (.node (.leaf 58323245) (.leaf 58678040)))) (.node (.node (.node (.leaf 59033920) (.leaf 59390885)) (.node (.leaf 59748935) (.leaf 60108070))) (.node (.node (.leaf 60468290) (.leaf 60829595)) (.node (.leaf 61191985) (.leaf 61555460))))) (.node (.node (.node (.node (.leaf 61920020) (.leaf 62285665)) (.node (.leaf 62652395) (.leaf 63020210))) (.node (.node (.leaf 63389110) (.leaf 63759095)) (.node (.leaf 64130165) (.leaf 64502320)))) (.node (.node (.node (.leaf 64875560) (.leaf 65249885)) (.node (.leaf 65625295) (.leaf 66001790))) (.node (.node (.leaf 66379370) (.leaf 66758035)) (.node (.leaf 67137785) (.leaf 67518620)))))) (.node (.node (.node (.node (.node (.leaf 67900540) (.leaf 68283545)) (.node (.leaf 68667635) (.leaf 69052810))) (.node (.node (.leaf 69439070) (.leaf 69826415)) (.node (.leaf 70214845) (.leaf 70604360)))) (.node (.node (.node (.leaf 70994960) (.leaf 71386645)) (.node (.leaf 71779415) (.leaf 72173270))) (.node (.node (.leaf 72568210) (.leaf 72964235)) (.node (.leaf 73361345) (.leaf 73759540))))) (.node (.node (.node (.node (.leaf 74158820) (.leaf 74559185)) (.node (.leaf 74960635) (.leaf 75363170))) (.node (.node (.leaf 75766790) (.leaf 76171495)) (.node (.leaf 76577285) (.leaf 76984160)))) (.node (.node (.node (.leaf 77392120) (.leaf 77801165)) (.node (.leaf 78211295) (.leaf 78622510))) (.node (.node (.leaf 79034810) (.leaf 79448195)) (.node (.leaf 79862665) (.leaf 80278220))))))) (.node (.node (.node (.node (.node (.node (.leaf 80694860) (.leaf 81112585)) (.node (.leaf 81531395) (.leaf 81951290))) (.node (.node (.leaf 82372270) (.leaf 82794335)) (.node (.leaf 83217485) (.leaf 83641720)))) (.node (.node (.node (.leaf 84067040) (.leaf 84493445)) (.node (.leaf 84920935) (.leaf 85349510))) (.node (.node (.leaf 85779170) (.leaf 86209915)) (.node (.leaf 86641745) (.leaf 87074660))))) (.node (.node (.node (.node (.leaf 87508660) (.leaf 87943745)) (.node (.leaf 88379915) (.leaf 88817170))) (.node (.node (.leaf 89255510) (.leaf 89694935)) (.node (.leaf 90135445) (.leaf 90577040)))) (.node (.node (.node (.leaf 91019720) (.leaf 91463485)) (.node (.leaf 91908335) (.leaf 92354270))) (.node (.node (.leaf 92801290) (.leaf 93249395)) (.node (.leaf 93698585) (.leaf 94148860)))))) (.node (.node (.node (.node (.node (.leaf 94600220) (.leaf 95052665)) (.node (.leaf 95506195) (.leaf 95960810))) (.node (.node (.leaf 96416510) (.leaf 96873295)) (.node (.leaf 97331165) (.leaf 97790120)))) (.node (.node (.node (.leaf 98250160) (.leaf 98711285)) (.node (.leaf 99173495) (.leaf 99636790))) (.node (.node (.leaf 100101170) (.leaf 100566635)) (.node (.leaf 101033185) (.leaf 101500820))))) (.node (.node (.node (.node (.leaf 101969540) (.leaf 102439345)) (.node (.leaf 102910235) (.leaf 103382210))) (.node (.node (.leaf 103855270) (.leaf 104329415)) (.node (.leaf 104804645) (.leaf 105280960)))) (.node (.node (.node (.leaf 105758360) (.leaf 106236845)) (.node (.leaf 106716415) (.leaf 107197070))) (.node (.node (.leaf 107678810) (.leaf 108161635)) (.node (.leaf 108645545) (.leaf 109130540))))))))))
private theorem hpT_g9_4_6 : buildWUTables 64 30 = (pB_g9_4_6, pT_g9_4_6) := by decide +kernel
private def pB_g9_4_9 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1481)) (.node (.leaf 2998) (.leaf 4551))) (.node (.node (.leaf 7581) (.leaf 10680)) (.node (.leaf 13848) (.leaf 18486)))) (.node (.node (.node (.leaf 23223) (.leaf 28059)) (.node (.leaf 34355) (.leaf 40777))) (.node (.node (.leaf 47325) (.leaf 55320)) (.node (.leaf 63465) (.leaf 71760))))) (.node (.node (.node (.node (.leaf 81486) (.leaf 91383)) (.node (.leaf 101451) (.leaf 112931))) (.node (.node (.leaf 124600) (.leaf 136458)) (.node (.leaf 149706) (.leaf 163158)))) (.node (.node (.node (.leaf 176814) (.leaf 191835)) (.node (.leaf 207072) (.leaf 222525))) (.node (.node (.leaf 239315) (.leaf 256330)) (.node (.leaf 273570) (.leaf 292116)))))) (.node (.node (.node (.node (.node (.leaf 310893) (.leaf 329901)) (.node (.leaf 350181) (.leaf 370695))) (.node (.node (.leaf 391443) (.leaf 413426)) (.node (.leaf 435643) (.leaf 458095)))) (.node (.node (.node (.leaf 481743) (.leaf 505625)) (.node (.leaf 529742) (.leaf 555017))) (.node (.node (.leaf 580525) (.leaf 606269)) (.node (.leaf 633132) (.leaf 660228))))) (.node (.node (.node (.node (.leaf 687560) (.leaf 715973)) (.node (.leaf 744618) (.leaf 773500))) (.node (.node (.leaf 803424) (.leaf 833580)) (.node (.leaf 863973) (.leaf 895370)))) (.node (.node (.node (.leaf 926998) (.leaf 958864)) (.node (.leaf 991695) (.leaf 1024757))) (.node (.node (.leaf 1058057) (.leaf 1092284)) (.node (.leaf 1126741) (.leaf 1161437))))))) (.node (.node (.node (.node (.node (.node (.leaf 1197021) (.leaf 1232835)) (.node (.leaf 1268888) (.leaf 1305791))) (.node (.node (.leaf 1342923) (.leaf 1380295)) (.node (.leaf 1418478) (.leaf 1456890)))) (.node (.node (.node (.leaf 1495542) (.leaf 1534967)) (.node (.leaf 1574620) (.leaf 1614514))) (.node (.node (.leaf 1655142) (.leaf 1695998)) (.node (.leaf 1737095) (.leaf 1778888))))) (.node (.node (.node (.node (.leaf 1820908) (.leaf 1863170)) (.node (.leaf 1906089) (.leaf 1949235))) (.node (.node (.leaf 1992623) (.leaf 2036630)) (.node (.leaf 2080863) (.leaf 2125339)))) (.node (.node (.node (.leaf 2170395) (.leaf 2215677)) (.node (.leaf 2261202) (.leaf 2307269))) (.node (.node (.leaf 2353561) (.leaf 2400097)) (.node (.leaf 2447136) (.leaf 2494400)))))) (.node (.node (.node (.node (.node (.leaf 2541908) (.leaf 2589881)) (.node (.leaf 2638078) (.leaf 2686520))) (.node (.node (.leaf 2735388) (.leaf 2784480)) (.node (.leaf 2833817) (.leaf 2883542)))) (.node (.node (.node (.leaf 2933490) (.leaf 2983684)) (.node (.leaf 3034227) (.leaf 3084993))) (.node (.node (.leaf 3136005) (.leaf 3187328)) (.node (.leaf 3238873) (.leaf 3290665))))) (.node (.node (.node (.node (.leaf 3342729) (.leaf 3395015)) (.node (.leaf 3447548) (.leaf 3500315))) (.node (.node (.leaf 3553304) (.leaf 3606503)) (.node (.leaf 3659900) (.leaf 3713484)))) (.node (.node (.node (.leaf 3767244) (.leaf 3821169)) (.node (.leaf 3875249) (.leaf 3929474))) (.node (.node (.leaf 3983834) (.leaf 4038320)) (.node (.leaf 4092923) (.leaf 4147634)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 4202445) (.leaf 4257348)) (.node (.leaf 4312335) (.leaf 4367399))) (.node (.node (.leaf 4422533) (.leaf 4477730)) (.node (.leaf 4532984) (.leaf 4588289)))) (.node (.node (.node (.leaf 4643639) (.leaf 4699029)) (.node (.leaf 4754454) (.leaf 4809909))) (.node (.node (.leaf 4865390) (.leaf 4920893)) (.node (.leaf 4976414) (.leaf 5031950))))) (.node (.node (.node (.node (.leaf 5087498) (.leaf 5143055)) (.node (.leaf 5198619) (.leaf 5254188))) (.node (.node (.leaf 5309760) (.leaf 5365334)) (.node (.leaf 5420909) (.leaf 5476484)))) (.node (.node (.node (.leaf 5532059) (.leaf 5587634)) (.node (.leaf 5643209) (.leaf 5698784))) (.node (.node (.leaf 5754359) (.leaf 5809934)) (.node (.leaf 5865509) (.leaf 5921084)))))) (.node (.node (.node (.node (.node (.leaf 5976659) (.leaf 6032234)) (.node (.leaf 6087809) (.leaf 6143384))) (.node (.node (.leaf 6198959) (.leaf 6254534)) (.node (.leaf 6310109) (.leaf 6365684)))) (.node (.node (.node (.leaf 6421259) (.leaf 6476834)) (.node (.leaf 6532409) (.leaf 6587984))) (.node (.node (.leaf 6643559) (.leaf 6699134)) (.node (.leaf 6754709) (.leaf 6810284))))) (.node (.node (.node (.node (.leaf 6865859) (.leaf 6921434)) (.node (.leaf 6977009) (.leaf 7032584))) (.node (.node (.leaf 7088159) (.leaf 7143734)) (.node (.leaf 7199309) (.leaf 7254884)))) (.node (.node (.node (.leaf 7310459) (.leaf 7366034)) (.node (.leaf 7421609) (.leaf 7477184))) (.node (.node (.leaf 7532759) (.leaf 7588334)) (.node (.leaf 7643909) (.leaf 7699484))))))) (.node (.node (.node (.node (.node (.node (.leaf 7755059) (.leaf 7810634)) (.node (.leaf 7866209) (.leaf 7921784))) (.node (.node (.leaf 7977359) (.leaf 8032934)) (.node (.leaf 8088509) (.leaf 8144084)))) (.node (.node (.node (.leaf 8199659) (.leaf 8255234)) (.node (.leaf 8310809) (.leaf 8366384))) (.node (.node (.leaf 8421959) (.leaf 8477534)) (.node (.leaf 8533109) (.leaf 8588684))))) (.node (.node (.node (.node (.leaf 8644259) (.leaf 8699834)) (.node (.leaf 8755409) (.leaf 8810984))) (.node (.node (.leaf 8866559) (.leaf 8922134)) (.node (.leaf 8977709) (.leaf 9033284)))) (.node (.node (.node (.leaf 9088859) (.leaf 9144434)) (.node (.leaf 9200009) (.leaf 9255584))) (.node (.node (.leaf 9311159) (.leaf 9366734)) (.node (.leaf 9422309) (.leaf 9477884)))))) (.node (.node (.node (.node (.node (.leaf 9533459) (.leaf 9589034)) (.node (.leaf 9644609) (.leaf 9700184))) (.node (.node (.leaf 9755759) (.leaf 9811334)) (.node (.leaf 9866909) (.leaf 9922484)))) (.node (.node (.node (.leaf 9978059) (.leaf 10033634)) (.node (.leaf 10089209) (.leaf 10144784))) (.node (.node (.leaf 10200359) (.leaf 10255934)) (.node (.leaf 10311509) (.leaf 10367084))))) (.node (.node (.node (.node (.leaf 10422659) (.leaf 10478234)) (.node (.leaf 10533809) (.leaf 10589384))) (.node (.node (.leaf 10644959) (.leaf 10700534)) (.node (.leaf 10756109) (.leaf 10811684)))) (.node (.node (.node (.leaf 10867259) (.leaf 10922834)) (.node (.leaf 10978409) (.leaf 11033984))) (.node (.node (.leaf 11089559) (.leaf 11145134)) (.node (.leaf 11200709) (.leaf 11256284))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 11311859) (.leaf 11367434)) (.node (.leaf 11423009) (.leaf 11478584))) (.node (.node (.leaf 11534159) (.leaf 11589734)) (.node (.leaf 11645309) (.leaf 11700884)))) (.node (.node (.node (.leaf 11756459) (.leaf 11812034)) (.node (.leaf 11867609) (.leaf 11923184))) (.node (.node (.leaf 11978759) (.leaf 12034334)) (.node (.leaf 12089909) (.leaf 12145484))))) (.node (.node (.node (.node (.leaf 12201059) (.leaf 12256634)) (.node (.leaf 12312209) (.leaf 12367784))) (.node (.node (.leaf 12423359) (.leaf 12478934)) (.node (.leaf 12534509) (.leaf 12590084)))) (.node (.node (.node (.leaf 12645659) (.leaf 12701234)) (.node (.leaf 12756809) (.leaf 12812384))) (.node (.node (.leaf 12867959) (.leaf 12923534)) (.node (.leaf 12979109) (.leaf 13034684)))))) (.node (.node (.node (.node (.node (.leaf 13090259) (.leaf 13145834)) (.node (.leaf 13201409) (.leaf 13256984))) (.node (.node (.leaf 13312559) (.leaf 13368134)) (.node (.leaf 13423709) (.leaf 13479284)))) (.node (.node (.node (.leaf 13534859) (.leaf 13590434)) (.node (.leaf 13646009) (.leaf 13701584))) (.node (.node (.leaf 13757159) (.leaf 13812734)) (.node (.leaf 13868309) (.leaf 13923884))))) (.node (.node (.node (.node (.leaf 13979459) (.leaf 14035034)) (.node (.leaf 14090609) (.leaf 14146184))) (.node (.node (.leaf 14201759) (.leaf 14257334)) (.node (.leaf 14312909) (.leaf 14368484)))) (.node (.node (.node (.leaf 14424059) (.leaf 14479634)) (.node (.leaf 14535209) (.leaf 14590784))) (.node (.node (.leaf 14646359) (.leaf 14701934)) (.node (.leaf 14757509) (.leaf 14813084))))))) (.node (.node (.node (.node (.node (.node (.leaf 14868659) (.leaf 14924234)) (.node (.leaf 14979809) (.leaf 15035384))) (.node (.node (.leaf 15090959) (.leaf 15146534)) (.node (.leaf 15202109) (.leaf 15257684)))) (.node (.node (.node (.leaf 15313259) (.leaf 15368834)) (.node (.leaf 15424409) (.leaf 15479984))) (.node (.node (.leaf 15535559) (.leaf 15591134)) (.node (.leaf 15646709) (.leaf 15702284))))) (.node (.node (.node (.node (.leaf 15757859) (.leaf 15813434)) (.node (.leaf 15869009) (.leaf 15924584))) (.node (.node (.leaf 15980159) (.leaf 16035734)) (.node (.leaf 16091309) (.leaf 16146884)))) (.node (.node (.node (.leaf 16202459) (.leaf 16258034)) (.node (.leaf 16313609) (.leaf 16369184))) (.node (.node (.leaf 16424759) (.leaf 16480334)) (.node (.leaf 16535909) (.leaf 16591484)))))) (.node (.node (.node (.node (.node (.leaf 16647059) (.leaf 16702634)) (.node (.leaf 16758209) (.leaf 16813784))) (.node (.node (.leaf 16869359) (.leaf 16924934)) (.node (.leaf 16980509) (.leaf 17036084)))) (.node (.node (.node (.leaf 17091659) (.leaf 17147234)) (.node (.leaf 17202809) (.leaf 17258384))) (.node (.node (.leaf 17313959) (.leaf 17369534)) (.node (.leaf 17425109) (.leaf 17480684))))) (.node (.node (.node (.node (.leaf 17536259) (.leaf 17591834)) (.node (.leaf 17647409) (.leaf 17702984))) (.node (.node (.leaf 17758559) (.leaf 17814134)) (.node (.leaf 17869709) (.leaf 17925284)))) (.node (.node (.node (.leaf 17980859) (.leaf 18036434)) (.node (.leaf 18092009) (.leaf 18147584))) (.node (.node (.leaf 18203159) (.leaf 18258734)) (.node (.leaf 18314309) (.leaf 18369884)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 18425459) (.leaf 18481034)) (.node (.leaf 18536609) (.leaf 18592184))) (.node (.node (.leaf 18647759) (.leaf 18703334)) (.node (.leaf 18758909) (.leaf 18814484)))) (.node (.node (.node (.leaf 18870059) (.leaf 18925634)) (.node (.leaf 18981209) (.leaf 19036784))) (.node (.node (.leaf 19092359) (.leaf 19147934)) (.node (.leaf 19203509) (.leaf 19259084))))) (.node (.node (.node (.node (.leaf 19314659) (.leaf 19370234)) (.node (.leaf 19425809) (.leaf 19481384))) (.node (.node (.leaf 19536959) (.leaf 19592534)) (.node (.leaf 19648109) (.leaf 19703684)))) (.node (.node (.node (.leaf 19759259) (.leaf 19814834)) (.node (.leaf 19870409) (.leaf 19925984))) (.node (.node (.leaf 19981559) (.leaf 20037134)) (.node (.leaf 20092709) (.leaf 20148284)))))) (.node (.node (.node (.node (.node (.leaf 20203859) (.leaf 20259434)) (.node (.leaf 20315009) (.leaf 20370584))) (.node (.node (.leaf 20426159) (.leaf 20481734)) (.node (.leaf 20537309) (.leaf 20592884)))) (.node (.node (.node (.leaf 20648459) (.leaf 20704034)) (.node (.leaf 20759609) (.leaf 20815184))) (.node (.node (.leaf 20870759) (.leaf 20926334)) (.node (.leaf 20981909) (.leaf 21037484))))) (.node (.node (.node (.node (.leaf 21093059) (.leaf 21148634)) (.node (.leaf 21204209) (.leaf 21259784))) (.node (.node (.leaf 21315359) (.leaf 21370934)) (.node (.leaf 21426509) (.leaf 21482084)))) (.node (.node (.node (.leaf 21537659) (.leaf 21593234)) (.node (.leaf 21648809) (.leaf 21704384))) (.node (.node (.leaf 21759959) (.leaf 21815534)) (.node (.leaf 21871109) (.leaf 21926684))))))) (.node (.node (.node (.node (.node (.node (.leaf 21982259) (.leaf 22037834)) (.node (.leaf 22093409) (.leaf 22148984))) (.node (.node (.leaf 22204559) (.leaf 22260134)) (.node (.leaf 22315709) (.leaf 22371284)))) (.node (.node (.node (.leaf 22426859) (.leaf 22482434)) (.node (.leaf 22538009) (.leaf 22593584))) (.node (.node (.leaf 22649159) (.leaf 22704734)) (.node (.leaf 22760309) (.leaf 22815884))))) (.node (.node (.node (.node (.leaf 22871459) (.leaf 22927034)) (.node (.leaf 22982609) (.leaf 23038184))) (.node (.node (.leaf 23093759) (.leaf 23149334)) (.node (.leaf 23204909) (.leaf 23260484)))) (.node (.node (.node (.leaf 23316059) (.leaf 23371634)) (.node (.leaf 23427209) (.leaf 23482784))) (.node (.node (.leaf 23538359) (.leaf 23593934)) (.node (.leaf 23649509) (.leaf 23705084)))))) (.node (.node (.node (.node (.node (.leaf 23760659) (.leaf 23816234)) (.node (.leaf 23871809) (.leaf 23927384))) (.node (.node (.leaf 23982959) (.leaf 24038534)) (.node (.leaf 24094109) (.leaf 24149684)))) (.node (.node (.node (.leaf 24205259) (.leaf 24260834)) (.node (.leaf 24316409) (.leaf 24371984))) (.node (.node (.leaf 24427559) (.leaf 24483134)) (.node (.leaf 24538709) (.leaf 24594284))))) (.node (.node (.node (.node (.leaf 24649859) (.leaf 24705434)) (.node (.leaf 24761009) (.leaf 24816584))) (.node (.node (.leaf 24872159) (.leaf 24927734)) (.node (.leaf 24983309) (.leaf 25038884)))) (.node (.node (.node (.leaf 25094459) (.leaf 25150034)) (.node (.leaf 25205609) (.leaf 25261184))) (.node (.node (.leaf 25316759) (.leaf 25372334)) (.node (.leaf 25427909) (.leaf 25483484))))))))))
private def pT_g9_4_9 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24531) (.leaf 27339))) (.node (.node (.leaf 30381) (.leaf 33670)) (.node (.leaf 37219) (.leaf 41040)))) (.node (.node (.node (.leaf 45147) (.leaf 49552)) (.node (.leaf 54268) (.leaf 59308))) (.node (.node (.leaf 64685) (.leaf 70411)) (.node (.leaf 76500) (.leaf 82964))))) (.node (.node (.node (.node (.leaf 89816) (.leaf 97069)) (.node (.leaf 104736) (.leaf 112829))) (.node (.node (.leaf 121362) (.leaf 130347)) (.node (.leaf 139797) (.leaf 149725)))) (.node (.node (.node (.leaf 160144) (.leaf 171066)) (.node (.leaf 182505) (.leaf 194473))) (.node (.node (.leaf 206983) (.leaf 220048)) (.node (.leaf 233681) (.leaf 247894))))))) (.node (.node (.node (.node (.node (.node (.leaf 262701) (.leaf 278114)) (.node (.leaf 294146) (.leaf 310810))) (.node (.node (.leaf 328119) (.leaf 346085)) (.node (.leaf 364722) (.leaf 384042)))) (.node (.node (.node (.leaf 404058) (.leaf 424783)) (.node (.leaf 446230) (.leaf 468411))) (.node (.node (.leaf 491340) (.leaf 515029)) (.node (.leaf 539491) (.leaf 564739))))) (.node (.node (.node (.node (.leaf 590786) (.leaf 617644)) (.node (.leaf 645327) (.leaf 673847))) (.node (.node (.leaf 703217) (.leaf 733450)) (.node (.leaf 764559) (.leaf 796556)))) (.node (.node (.node (.leaf 829455) (.leaf 863268)) (.node (.leaf 898008) (.leaf 933688))) (.node (.node (.leaf 970321) (.leaf 1007919)) (.node (.leaf 1046496) (.leaf 1086064)))))) (.node (.node (.node (.node (.node (.leaf 1126636) (.leaf 1168225)) (.node (.leaf 1210844) (.leaf 1254505))) (.node (.node (.leaf 1299222) (.leaf 1345007)) (.node (.leaf 1391873) (.leaf 1439833)))) (.node (.node (.node (.leaf 1488900) (.leaf 1539086)) (.node (.leaf 1590405) (.leaf 1642869))) (.node (.node (.leaf 1696491) (.leaf 1751284)) (.node (.leaf 1807261) (.leaf 1864434))))) (.node (.node (.node (.node (.leaf 1922817) (.leaf 1982422)) (.node (.leaf 2043262) (.leaf 2105350))) (.node (.node (.leaf 2168698) (.leaf 2233318)) (.node (.leaf 2299222) (.leaf 2366421)))) (.node (.node (.node (.leaf 2434926) (.leaf 2504748)) (.node (.leaf 2575897) (.leaf 2648383))) (.node (.node (.leaf 2722216) (.leaf 2797405)) (.node (.leaf 2873959) (.leaf 2951887)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3031197) (.leaf 3111897)) (.node (.leaf 3193995) (.leaf 3277498))) (.node (.node (.leaf 3362413) (.leaf 3448747)) (.node (.leaf 3536506) (.leaf 3625696)))) (.node (.node (.node (.leaf 3716323) (.leaf 3808392)) (.node (.leaf 3901908) (.leaf 3996876))) (.node (.node (.leaf 4093300) (.leaf 4191184)) (.node (.leaf 4290532) (.leaf 4391347))))) (.node (.node (.node (.node (.leaf 4493632) (.leaf 4597390)) (.node (.leaf 4702623) (.leaf 4809333))) (.node (.node (.leaf 4917522) (.leaf 5027191)) (.node (.leaf 5138341) (.leaf 5250973)))) (.node (.node (.node (.leaf 5365087) (.leaf 5480683)) (.node (.leaf 5597761) (.leaf 5716321))) (.node (.node (.leaf 5836363) (.leaf 5957887)) (.node (.leaf 6080893) (.leaf 6205381)))))) (.node (.node (.node (.node (.node (.leaf 6331351) (.leaf 6458803)) (.node (.leaf 6587737) (.leaf 6718153))) (.node (.node (.leaf 6850051) (.leaf 6983431)) (.node (.leaf 7118293) (.leaf 7254637)))) (.node (.node (.node (.leaf 7392463) (.leaf 7531771)) (.node (.leaf 7672561) (.leaf 7814833))) (.node (.node (.leaf 7958587) (.leaf 8103823)) (.node (.leaf 8250541) (.leaf 8398741))))) (.node (.node (.node (.node (.leaf 8548423) (.leaf 8699587)) (.node (.leaf 8852233) (.leaf 9006361))) (.node (.node (.leaf 9161971) (.leaf 9319063)) (.node (.leaf 9477637) (.leaf 9637693)))) (.node (.node (.node (.leaf 9799231) (.leaf 9962251)) (.node (.leaf 10126753) (.leaf 10292737))) (.node (.node (.leaf 10460203) (.leaf 10629151)) (.node (.leaf 10799581) (.leaf 10971493))))))) (.node (.node (.node (.node (.node (.node (.leaf 11144887) (.leaf 11319763)) (.node (.leaf 11496121) (.leaf 11673961))) (.node (.node (.leaf 11853283) (.leaf 12034087)) (.node (.leaf 12216373) (.leaf 12400141)))) (.node (.node (.node (.leaf 12585391) (.leaf 12772123)) (.node (.leaf 12960337) (.leaf 13150033))) (.node (.node (.leaf 13341211) (.leaf 13533871)) (.node (.leaf 13728013) (.leaf 13923637))))) (.node (.node (.node (.node (.leaf 14120743) (.leaf 14319331)) (.node (.leaf 14519401) (.leaf 14720953))) (.node (.node (.leaf 14923987) (.leaf 15128503)) (.node (.leaf 15334501) (.leaf 15541981)))) (.node (.node (.node (.leaf 15750943) (.leaf 15961387)) (.node (.leaf 16173313) (.leaf 16386721))) (.node (.node (.leaf 16601611) (.leaf 16817983)) (.node (.leaf 17035837) (.leaf 17255173)))))) (.node (.node (.node (.node (.node (.leaf 17475991) (.leaf 17698291)) (.node (.leaf 17922073) (.leaf 18147337))) (.node (.node (.leaf 18374083) (.leaf 18602311)) (.node (.leaf 18832021) (.leaf 19063213)))) (.node (.node (.node (.leaf 19295887) (.leaf 19530043)) (.node (.leaf 19765681) (.leaf 20002801))) (.node (.node (.leaf 20241403) (.leaf 20481487)) (.node (.leaf 20723053) (.leaf 20966101))))) (.node (.node (.node (.node (.leaf 21210631) (.leaf 21456643)) (.node (.leaf 21704137) (.leaf 21953113))) (.node (.node (.leaf 22203571) (.leaf 22455511)) (.node (.leaf 22708933) (.leaf 22963837)))) (.node (.node (.node (.leaf 23220223) (.leaf 23478091)) (.node (.leaf 23737441) (.leaf 23998273))) (.node (.node (.leaf 24260587) (.leaf 24524383)) (.node (.leaf 24789661) (.leaf 25056421))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 25324663) (.leaf 25594387)) (.node (.leaf 25865593) (.leaf 26138281))) (.node (.node (.leaf 26412451) (.leaf 26688103)) (.node (.leaf 26965237) (.leaf 27243853)))) (.node (.node (.node (.leaf 27523951) (.leaf 27805531)) (.node (.leaf 28088593) (.leaf 28373137))) (.node (.node (.leaf 28659163) (.leaf 28946671)) (.node (.leaf 29235661) (.leaf 29526133))))) (.node (.node (.node (.node (.leaf 29818087) (.leaf 30111523)) (.node (.leaf 30406441) (.leaf 30702841))) (.node (.node (.leaf 31000723) (.leaf 31300087)) (.node (.leaf 31600933) (.leaf 31903261)))) (.node (.node (.node (.leaf 32207071) (.leaf 32512363)) (.node (.leaf 32819137) (.leaf 33127393))) (.node (.node (.leaf 33437131) (.leaf 33748351)) (.node (.leaf 34061053) (.leaf 34375237)))))) (.node (.node (.node (.node (.node (.leaf 34690903) (.leaf 35008051)) (.node (.leaf 35326681) (.leaf 35646793))) (.node (.node (.leaf 35968387) (.leaf 36291463)) (.node (.leaf 36616021) (.leaf 36942061)))) (.node (.node (.node (.leaf 37269583) (.leaf 37598587)) (.node (.leaf 37929073) (.leaf 38261041))) (.node (.node (.leaf 38594491) (.leaf 38929423)) (.node (.leaf 39265837) (.leaf 39603733))))) (.node (.node (.node (.node (.leaf 39943111) (.leaf 40283971)) (.node (.leaf 40626313) (.leaf 40970137))) (.node (.node (.leaf 41315443) (.leaf 41662231)) (.node (.leaf 42010501) (.leaf 42360253)))) (.node (.node (.node (.leaf 42711487) (.leaf 43064203)) (.node (.leaf 43418401) (.leaf 43774081))) (.node (.node (.leaf 44131243) (.leaf 44489887)) (.node (.leaf 44850013) (.leaf 45211621))))))) (.node (.node (.node (.node (.node (.node (.leaf 45574711) (.leaf 45939283)) (.node (.leaf 46305337) (.leaf 46672873))) (.node (.node (.leaf 47041891) (.leaf 47412391)) (.node (.leaf 47784373) (.leaf 48157837)))) (.node (.node (.node (.leaf 48532783) (.leaf 48909211)) (.node (.leaf 49287121) (.leaf 49666513))) (.node (.node (.leaf 50047387) (.leaf 50429743)) (.node (.leaf 50813581) (.leaf 51198901))))) (.node (.node (.node (.node (.leaf 51585703) (.leaf 51973987)) (.node (.leaf 52363753) (.leaf 52755001))) (.node (.node (.leaf 53147731) (.leaf 53541943)) (.node (.leaf 53937637) (.leaf 54334813)))) (.node (.node (.node (.leaf 54733471) (.leaf 55133611)) (.node (.leaf 55535233) (.leaf 55938337))) (.node (.node (.leaf 56342923) (.leaf 56748991)) (.node (.leaf 57156541) (.leaf 57565573)))))) (.node (.node (.node (.node (.node (.leaf 57976087) (.leaf 58388083)) (.node (.leaf 58801561) (.leaf 59216521))) (.node (.node (.leaf 59632963) (.leaf 60050887)) (.node (.leaf 60470293) (.leaf 60891181)))) (.node (.node (.node (.leaf 61313551) (.leaf 61737403)) (.node (.leaf 62162737) (.leaf 62589553))) (.node (.node (.leaf 63017851) (.leaf 63447631)) (.node (.leaf 63878893) (.leaf 64311637))))) (.node (.node (.node (.node (.leaf 64745863) (.leaf 65181571)) (.node (.leaf 65618761) (.leaf 66057433))) (.node (.node (.leaf 66497587) (.leaf 66939223)) (.node (.leaf 67382341) (.leaf 67826941)))) (.node (.node (.node (.leaf 68273023) (.leaf 68720587)) (.node (.leaf 69169633) (.leaf 69620161))) (.node (.node (.leaf 70072171) (.leaf 70525663)) (.node (.leaf 70980637) (.leaf 71437093)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 71895031) (.leaf 72354451)) (.node (.leaf 72815353) (.leaf 73277737))) (.node (.node (.leaf 73741603) (.leaf 74206951)) (.node (.leaf 74673781) (.leaf 75142093)))) (.node (.node (.node (.leaf 75611887) (.leaf 76083163)) (.node (.leaf 76555921) (.leaf 77030161))) (.node (.node (.leaf 77505883) (.leaf 77983087)) (.node (.leaf 78461773) (.leaf 78941941))))) (.node (.node (.node (.node (.leaf 79423591) (.leaf 79906723)) (.node (.leaf 80391337) (.leaf 80877433))) (.node (.node (.leaf 81365011) (.leaf 81854071)) (.node (.leaf 82344613) (.leaf 82836637)))) (.node (.node (.node (.leaf 83330143) (.leaf 83825131)) (.node (.leaf 84321601) (.leaf 84819553))) (.node (.node (.leaf 85318987) (.leaf 85819903)) (.node (.leaf 86322301) (.leaf 86826181)))))) (.node (.node (.node (.node (.node (.leaf 87331543) (.leaf 87838387)) (.node (.leaf 88346713) (.leaf 88856521))) (.node (.node (.leaf 89367811) (.leaf 89880583)) (.node (.leaf 90394837) (.leaf 90910573)))) (.node (.node (.node (.leaf 91427791) (.leaf 91946491)) (.node (.leaf 92466673) (.leaf 92988337))) (.node (.node (.leaf 93511483) (.leaf 94036111)) (.node (.leaf 94562221) (.leaf 95089813))))) (.node (.node (.node (.node (.leaf 95618887) (.leaf 96149443)) (.node (.leaf 96681481) (.leaf 97215001))) (.node (.node (.leaf 97750003) (.leaf 98286487)) (.node (.leaf 98824453) (.leaf 99363901)))) (.node (.node (.node (.leaf 99904831) (.leaf 100447243)) (.node (.leaf 100991137) (.leaf 101536513))) (.node (.node (.leaf 102083371) (.leaf 102631711)) (.node (.leaf 103181533) (.leaf 103732837))))))) (.node (.node (.node (.node (.node (.node (.leaf 104285623) (.leaf 104839891)) (.node (.leaf 105395641) (.leaf 105952873))) (.node (.node (.leaf 106511587) (.leaf 107071783)) (.node (.leaf 107633461) (.leaf 108196621)))) (.node (.node (.node (.leaf 108761263) (.leaf 109327387)) (.node (.leaf 109894993) (.leaf 110464081))) (.node (.node (.leaf 111034651) (.leaf 111606703)) (.node (.leaf 112180237) (.leaf 112755253))))) (.node (.node (.node (.node (.leaf 113331751) (.leaf 113909731)) (.node (.leaf 114489193) (.leaf 115070137))) (.node (.node (.leaf 115652563) (.leaf 116236471)) (.node (.leaf 116821861) (.leaf 117408733)))) (.node (.node (.node (.leaf 117997087) (.leaf 118586923)) (.node (.leaf 119178241) (.leaf 119771041))) (.node (.node (.leaf 120365323) (.leaf 120961087)) (.node (.leaf 121558333) (.leaf 122157061)))))) (.node (.node (.node (.node (.node (.leaf 122757271) (.leaf 123358963)) (.node (.leaf 123962137) (.leaf 124566793))) (.node (.node (.leaf 125172931) (.leaf 125780551)) (.node (.leaf 126389653) (.leaf 127000237)))) (.node (.node (.node (.leaf 127612303) (.leaf 128225851)) (.node (.leaf 128840881) (.leaf 129457393))) (.node (.node (.leaf 130075387) (.leaf 130694863)) (.node (.leaf 131315821) (.leaf 131938261))))) (.node (.node (.node (.node (.leaf 132562183) (.leaf 133187587)) (.node (.leaf 133814473) (.leaf 134442841))) (.node (.node (.leaf 135072691) (.leaf 135704023)) (.node (.leaf 136336837) (.leaf 136971133)))) (.node (.node (.node (.leaf 137606911) (.leaf 138244171)) (.node (.leaf 138882913) (.leaf 139523137))) (.node (.node (.leaf 140164843) (.leaf 140808031)) (.node (.leaf 141452701) (.leaf 142098853))))))))))
private theorem hpT_g9_4_9 : buildWUTables 75 38 = (pB_g9_4_9, pT_g9_4_9) := by decide +kernel
private def pTbl_g9_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 6 => (pB_g9_4_6, pT_g9_4_6)
  | 9 => (pB_g9_4_9, pT_g9_4_9)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_4_5_9 : statsWU 269 75 38 = (344565, 52621621, 16804892, 9630892349) := by decide +kernel
private def ivs_g9_4_5 : List AQInterval := [⟨9, 226, 4, 633704, 1491960, 23066741870, 22562685262, 0⟩, ⟨9, 228, 3, 1491961, 2661674, 76165107388, 75795621473, 0⟩, ⟨9, 174, 0, 2661675, 4410000, 0, 0, 0⟩]
private def mask_g9_4_5 (i : Nat) : Bool := (i == 9)
private def pSt_g9_4_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (344565, 52621621, 16804892, 9630892349)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_5 : checkProfileCanon true 5 9 4 ivs_g9_4_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_5) (mask := mask_g9_4_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_9.symm)
    (by intro i hi; unfold mask_g9_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_5_9.symm)
    (by decide +kernel)

private theorem hst_g9_4_6_9 : statsWU 268 75 38 = (343083, 52222963, 16731039, 9523653347) := by decide +kernel
private def ivs_g9_4_6 : List AQInterval := [⟨9, 229, 4, 764775, 1626346, 7914748913, 7416496048, 0⟩, ⟨9, 231, 3, 1626347, 2848102, 64309107388, 63941974889, 0⟩, ⟨9, 173, 0, 2848103, 4410000, 0, 0, 0⟩]
private def mask_g9_4_6 (i : Nat) : Bool := (i == 9)
private def pSt_g9_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (343083, 52222963, 16731039, 9523653347)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_6 : checkProfileCanon true 6 9 4 ivs_g9_4_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_6) (mask := mask_g9_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_9.symm)
    (by intro i hi; unfold mask_g9_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_6_9.symm)
    (by decide +kernel)

private theorem hst_g9_4_7_9 : statsWU 267 75 38 = (341601, 51825787, 16657186, 9417210179) := by decide +kernel
private def ivs_g9_4_7 : List AQInterval := [⟨9, 227, 4, 895846, 1525489, 6976763088, 6484323891, 0⟩, ⟨9, 229, 3, 1525490, 2639864, 77097101946, 76725270555, 0⟩, ⟨9, 184, 0, 2639865, 4410000, 392730000000, 392652043095, 0⟩]
private def mask_g9_4_7 (i : Nat) : Bool := (i == 9)
private def pSt_g9_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (341601, 51825787, 16657186, 9417210179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_7 : checkProfileCanon true 7 9 4 ivs_g9_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_7) (mask := mask_g9_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_9.symm)
    (by intro i hi; unfold mask_g9_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_7_9.symm)
    (by decide +kernel)

private theorem hst_g9_4_8_9 : statsWU 266 75 38 = (340119, 51430093, 16583333, 9311559881) := by decide +kernel
private def ivs_g9_4_8 : List AQInterval := [⟨9, 229, 4, 1026917, 1502225, 0, 0, 0⟩, ⟨9, 228, 3, 1502226, 2561425, 76125107388, 75755629413, 0⟩, ⟨9, 202, 1, 2561426, 4410000, 266299730046, 266139697758, 0⟩]
private def mask_g9_4_8 (i : Nat) : Bool := (i == 9)
private def pSt_g9_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (340119, 51430093, 16583333, 9311559881)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_8 : checkProfileCanon true 8 9 4 ivs_g9_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_8) (mask := mask_g9_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_9.symm)
    (by intro i hi; unfold mask_g9_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_8_9.symm)
    (by decide +kernel)

private theorem hst_g9_4_9_9 : statsWU 265 75 38 = (338637, 51035881, 16509480, 9206699489) := by decide +kernel
private def ivs_g9_4_9 : List AQInterval := [⟨9, 232, 4, 1157988, 1451781, 0, 0, 0⟩, ⟨9, 227, 3, 1451782, 2477733, 75181112844, 74813988285, 0⟩, ⟨9, 226, 2, 2477734, 4135073, 155843417691, 155581305984, 0⟩, ⟨9, 158, 0, 4135074, 4410000, 0, 0, 0⟩]
private def mask_g9_4_9 (i : Nat) : Bool := (i == 9)
private def pSt_g9_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (338637, 51035881, 16509480, 9206699489)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_9 : checkProfileCanon true 9 9 4 ivs_g9_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_9) (mask := mask_g9_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_9.symm)
    (by intro i hi; unfold mask_g9_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_9_9.symm)
    (by decide +kernel)

private theorem hst_g9_4_10_9 : statsWU 264 75 38 = (337155, 50643151, 16435627, 9102626039) := by decide +kernel
private def ivs_g9_4_10 : List AQInterval := [⟨9, 235, 4, 1289059, 1444843, 0, 0, 0⟩, ⟨9, 227, 3, 1444844, 2435045, 75147112844, 74779995034, 0⟩, ⟨9, 247, 3, 2435046, 3698701, 20887085714, 20519967904, 0⟩, ⟨9, 169, 0, 3698702, 4410000, 0, 0, 0⟩]
private def mask_g9_4_10 (i : Nat) : Bool := (i == 9)
private def pSt_g9_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (337155, 50643151, 16435627, 9102626039)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_10 : checkProfileCanon true 10 9 4 ivs_g9_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_10) (mask := mask_g9_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_9.symm)
    (by intro i hi; unfold mask_g9_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_10_9.symm)
    (by decide +kernel)

private theorem hst_g9_4_11_9 : statsWU 263 75 38 = (335673, 50251903, 16361774, 8999336567) := by decide +kernel
private def ivs_g9_4_11 : List AQInterval := [⟨9, 229, 3, 1420130, 2321421, 91227085714, 90846005414, 0⟩, ⟨9, 246, 3, 2321422, 3533764, 34681074981, 34306958061, 0⟩, ⟨9, 179, 0, 3533765, 4410000, 363090000000, 363017926635, 0⟩]
private def mask_g9_4_11 (i : Nat) : Bool := (i == 9)
private def pSt_g9_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (335673, 50251903, 16361774, 8999336567)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_11 : checkProfileCanon true 11 9 4 ivs_g9_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_11) (mask := mask_g9_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_9.symm)
    (by intro i hi; unfold mask_g9_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_11_9.symm)
    (by decide +kernel)

private theorem hst_g9_4_12_9 : statsWU 262 75 38 = (334191, 49862137, 16287921, 8896828109) := by decide +kernel
private def ivs_g9_4_12 : List AQInterval := [⟨9, 236, 3, 1551201, 2636037, 82893064328, 82505148085, 0⟩, ⟨9, 251, 3, 2636038, 3864594, 10021080338, 9653985157, 0⟩, ⟨9, 174, 0, 3864595, 4410000, 0, 0, 0⟩]
private def mask_g9_4_12 (i : Nat) : Bool := (i == 9)
private def pSt_g9_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (334191, 49862137, 16287921, 8896828109)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_12 : checkProfileCanon true 12 9 4 ivs_g9_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_12) (mask := mask_g9_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_9.symm)
    (by intro i hi; unfold mask_g9_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_12_9.symm)
    (by decide +kernel)

private theorem hst_g9_4_13_9 : statsWU 261 75 38 = (332709, 49473853, 16214068, 8795097701) := by decide +kernel
private def ivs_g9_4_13 : List AQInterval := [⟨9, 240, 3, 1682272, 2848854, 71919059034, 71531219412, 0⟩, ⟨9, 228, 2, 2848855, 4197708, 134947425027, 134692373568, 0⟩, ⟨9, 170, 0, 4197709, 4410000, 0, 0, 0⟩]
private def mask_g9_4_13 (i : Nat) : Bool := (i == 9)
private def pSt_g9_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (332709, 49473853, 16214068, 8795097701)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_13 : checkProfileCanon true 13 9 4 ivs_g9_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_13) (mask := mask_g9_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_9.symm)
    (by intro i hi; unfold mask_g9_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_13_9.symm)
    (by decide +kernel)

private theorem hst_g9_4_14_9 : statsWU 260 75 38 = (331227, 49087051, 16140215, 8694142379) := by decide +kernel
private def ivs_g9_4_14 : List AQInterval := [⟨9, 244, 3, 1813343, 3035657, 60945053763, 60557299893, 0⟩, ⟨9, 231, 2, 3035658, 4410000, 127605421356, 127350369897, 0⟩]
private def mask_g9_4_14 (i : Nat) : Bool := (i == 9)
private def pSt_g9_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (331227, 49087051, 16140215, 8694142379)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_14 : checkProfileCanon true 14 9 4 ivs_g9_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_14) (mask := mask_g9_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_9.symm)
    (by intro i hi; unfold mask_g9_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_14_9.symm)
    (by decide +kernel)

private theorem hst_g9_4_15_9 : statsWU 259 75 38 = (329745, 48701731, 16066362, 8593959179) := by decide +kernel
private def ivs_g9_4_15 : List AQInterval := [⟨9, 242, 3, 1944414, 2943561, 58795064328, 58411931538, 0⟩, ⟨9, 256, 3, 2943562, 4005707, 0, 0, 0⟩, ⟨9, 183, 0, 4005708, 4410000, 366054000000, 365981338281, 0⟩]
private def mask_g9_4_15 (i : Nat) : Bool := (i == 9)
private def pSt_g9_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (329745, 48701731, 16066362, 8593959179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_15 : checkProfileCanon true 15 9 4 ivs_g9_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_15) (mask := mask_g9_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_9.symm)
    (by intro i hi; unfold mask_g9_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_15_9.symm)
    (by decide +kernel)

private theorem hst_g9_4_16_9 : statsWU 258 75 38 = (328263, 48317893, 15992509, 8494545137) := by decide +kernel
private def ivs_g9_4_16 : List AQInterval := [⟨9, 245, 3, 2075485, 3124416, 46939064328, 46558284954, 0⟩, ⟨9, 230, 2, 3124417, 4380701, 114097432386, 113849441175, 0⟩, ⟨9, 178, 0, 4380702, 4410000, 345306000000, 345237456759, 0⟩]
private def mask_g9_4_16 (i : Nat) : Bool := (i == 9)
private def pSt_g9_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (328263, 48317893, 15992509, 8494545137)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_16 : checkProfileCanon true 16 9 4 ivs_g9_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_16) (mask := mask_g9_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_9.symm)
    (by intro i hi; unfold mask_g9_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_16_9.symm)
    (by decide +kernel)

private theorem hst_g9_4_17_9 : statsWU 257 75 38 = (326781, 47935537, 15918656, 8395897289) := by decide +kernel
private def ivs_g9_4_17 : List AQInterval := [⟨9, 248, 3, 2206556, 3292821, 35083064328, 34704638370, 0⟩, ⟨9, 230, 2, 3292822, 4410000, 102173439762, 101930743737, 0⟩]
private def mask_g9_4_17 (i : Nat) : Bool := (i == 9)
private def pSt_g9_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (326781, 47935537, 15918656, 8395897289)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_17 : checkProfileCanon true 17 9 4 ivs_g9_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_17) (mask := mask_g9_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_9.symm)
    (by intro i hi; unfold mask_g9_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_17_9.symm)
    (by decide +kernel)

private theorem hst_g9_4_18_9 : statsWU 256 75 38 = (325299, 47554663, 15844803, 8298012671) := by decide +kernel
private def ivs_g9_4_18 : List AQInterval := [⟨9, 251, 3, 2337627, 3448777, 23227064328, 22850991786, 0⟩, ⟨9, 230, 2, 3448778, 4410000, 90273447150, 90036046311, 0⟩]
private def mask_g9_4_18 (i : Nat) : Bool := (i == 9)
private def pSt_g9_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (325299, 47554663, 15844803, 8298012671)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_18 : checkProfileCanon true 18 9 4 ivs_g9_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_18) (mask := mask_g9_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_9.symm)
    (by intro i hi; unfold mask_g9_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_18_9.symm)
    (by decide +kernel)

private theorem hst_g9_4_19_9 : statsWU 255 75 38 = (323817, 47175271, 15770950, 8200888319) := by decide +kernel
private def ivs_g9_4_19 : List AQInterval := [⟨9, 249, 3, 2468698, 3352580, 21207074981, 20835632650, 0⟩, ⟨9, 231, 2, 3352581, 4410000, 103685436072, 103440974985, 0⟩]
private def mask_g9_4_19 (i : Nat) : Bool := (i == 9)
private def pSt_g9_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (323817, 47175271, 15770950, 8200888319)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_19 : checkProfileCanon true 19 9 4 ivs_g9_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_19) (mask := mask_g9_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_9.symm)
    (by intro i hi; unfold mask_g9_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_19_9.symm)
    (by decide +kernel)

private theorem hst_g9_4_20_9 : statsWU 254 75 38 = (322335, 46797361, 15697097, 8104521269) := by decide +kernel
private def ivs_g9_4_20 : List AQInterval := [⟨9, 251, 3, 2599769, 3500166, 8551080338, 8184276952, 0⟩, ⟨9, 231, 2, 3500167, 4410000, 91775443455, 91536277554, 0⟩]
private def mask_g9_4_20 (i : Nat) : Bool := (i == 9)
private def pSt_g9_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (322335, 46797361, 15697097, 8104521269)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_20 : checkProfileCanon true 20 9 4 ivs_g9_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_20) (mask := mask_g9_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_9.symm)
    (by intro i hi; unfold mask_g9_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_20_9.symm)
    (by decide +kernel)

private theorem hst_g9_4_21_9 : statsWU 253 75 38 = (320853, 46420933, 15623244, 8008908557) := by decide +kernel
private def ivs_g9_4_21 : List AQInterval := [⟨9, 253, 3, 2730840, 3548808, 0, 0, 0⟩, ⟨9, 231, 2, 3548809, 4410000, 91775443455, 91536277554, 0⟩]
private def mask_g9_4_21 (i : Nat) : Bool := (i == 9)
private def pSt_g9_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (320853, 46420933, 15623244, 8008908557)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_21 : checkProfileCanon true 21 9 4 ivs_g9_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_21) (mask := mask_g9_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_9.symm)
    (by intro i hi; unfold mask_g9_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_21_9.symm)
    (by decide +kernel)

private theorem hst_g9_4_22_6 : statsWU 224 64 30 = (209405, 26705105, 8687285, 4074664335) := by decide +kernel
private theorem hst_g9_4_22_9 : statsWU 252 75 38 = (319371, 46045987, 15549391, 7914047219) := by decide +kernel
private def ivs_g9_4_22 : List AQInterval := [⟨9, 252, 3, 2861911, 3363965, 0, 0, 0⟩, ⟨6, 214, 2, 3363966, 4410000, 37203605217, 37039491372, 0⟩]
private def mask_g9_4_22 (i : Nat) : Bool := (i == 6) || ((i == 9))
private def pSt_g9_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (209405, 26705105, 8687285, 4074664335)
  | 9 => (319371, 46045987, 15549391, 7914047219)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_22 : checkProfileCanon true 22 9 4 ivs_g9_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_22) (mask := mask_g9_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_6.symm | inr hi => subst hi; exact hpT_g9_4_9.symm)
    (by intro i hi; unfold mask_g9_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_22_6.symm | inr hi => subst hi; exact hst_g9_4_22_9.symm)
    (by decide +kernel)

private theorem hst_g9_4_23_6 : statsWU 223 64 30 = (208320, 26462065, 8641250, 4020223375) := by decide +kernel
private theorem hst_g9_4_23_9 : statsWU 251 75 38 = (317889, 45672523, 15475538, 7819934291) := by decide +kernel
private def ivs_g9_4_23 : List AQInterval := [⟨9, 255, 3, 2992982, 3285637, 0, 0, 0⟩, ⟨6, 215, 2, 3285638, 4410000, 38135602429, 37970196746, 0⟩]
private def mask_g9_4_23 (i : Nat) : Bool := (i == 6) || ((i == 9))
private def pSt_g9_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (208320, 26462065, 8641250, 4020223375)
  | 9 => (317889, 45672523, 15475538, 7819934291)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_23 : checkProfileCanon true 23 9 4 ivs_g9_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_23) (mask := mask_g9_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_6.symm | inr hi => subst hi; exact hpT_g9_4_9.symm)
    (by intro i hi; unfold mask_g9_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_23_6.symm | inr hi => subst hi; exact hst_g9_4_23_9.symm)
    (by decide +kernel)

private theorem hst_g9_4_24_6 : statsWU 222 64 30 = (207235, 26220110, 8595215, 3966267410) := by decide +kernel
private theorem hst_g9_4_24_9 : statsWU 250 75 38 = (316407, 45300541, 15401685, 7726566809) := by decide +kernel
private def ivs_g9_4_24 : List AQInterval := [⟨9, 257, 3, 3124053, 3272276, 0, 0, 0⟩, ⟨6, 216, 2, 3272277, 4410000, 39059599645, 38892905300, 0⟩]
private def mask_g9_4_24 (i : Nat) : Bool := (i == 6) || ((i == 9))
private def pSt_g9_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (207235, 26220110, 8595215, 3966267410)
  | 9 => (316407, 45300541, 15401685, 7726566809)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_24 : checkProfileCanon true 24 9 4 ivs_g9_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_24) (mask := mask_g9_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_6.symm | inr hi => subst hi; exact hpT_g9_4_9.symm)
    (by intro i hi; unfold mask_g9_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_24_6.symm | inr hi => subst hi; exact hst_g9_4_24_9.symm)
    (by decide +kernel)

private theorem hst_g9_4_25_6 : statsWU 221 64 30 = (206150, 25979240, 8549180, 3912794270) := by decide +kernel
private def ivs_g9_4_25 : List AQInterval := [⟨6, 217, 2, 3255124, 4410000, 39961596866, 39793620211, 0⟩]
private def mask_g9_4_25 (i : Nat) : Bool := (i == 6)
private def pSt_g9_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (206150, 25979240, 8549180, 3912794270)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_25 : checkProfileCanon true 25 9 4 ivs_g9_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_25) (mask := mask_g9_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_6.symm)
    (by intro i hi; unfold mask_g9_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_25_6.symm)
    (by decide +kernel)

private theorem hst_g9_4_26_6 : statsWU 220 64 30 = (205065, 25739455, 8503145, 3859801785) := by decide +kernel
private def ivs_g9_4_26 : List AQInterval := [⟨6, 218, 2, 3386195, 4410000, 40827594093, 40658344656, 0⟩]
private def mask_g9_4_26 (i : Nat) : Bool := (i == 6)
private def pSt_g9_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (205065, 25739455, 8503145, 3859801785)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_26 : checkProfileCanon true 26 9 4 ivs_g9_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_26) (mask := mask_g9_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_6.symm)
    (by intro i hi; unfold mask_g9_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_26_6.symm)
    (by decide +kernel)

private theorem hst_g9_4_27_6 : statsWU 219 64 30 = (203980, 25500755, 8457110, 3807287785) := by decide +kernel
private def ivs_g9_4_27 : List AQInterval := [⟨6, 217, 2, 3517266, 4410000, 31587602429, 31423496524, 0⟩]
private def mask_g9_4_27 (i : Nat) : Bool := (i == 6)
private def pSt_g9_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (203980, 25500755, 8457110, 3807287785)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_27 : checkProfileCanon true 27 9 4 ivs_g9_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_27) (mask := mask_g9_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_6.symm)
    (by intro i hi; unfold mask_g9_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_27_6.symm)
    (by decide +kernel)

private theorem hst_g9_4_28_6 : statsWU 218 64 30 = (202895, 25263140, 8411075, 3755250100) := by decide +kernel
private def ivs_g9_4_28 : List AQInterval := [⟨6, 216, 2, 3648337, 4410000, 22335610804, 22176666296, 0⟩]
private def mask_g9_4_28 (i : Nat) : Bool := (i == 6)
private def pSt_g9_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (202895, 25263140, 8411075, 3755250100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_28 : checkProfileCanon true 28 9 4 ivs_g9_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_28) (mask := mask_g9_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_6.symm)
    (by intro i hi; unfold mask_g9_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_28_6.symm)
    (by decide +kernel)

private theorem hst_g9_4_29_6 : statsWU 217 64 30 = (201810, 25026610, 8365040, 3703686560) := by decide +kernel
private def ivs_g9_4_29 : List AQInterval := [⟨6, 216, 2, 3779408, 4410000, 13999616400, 13844548200, 0⟩]
private def mask_g9_4_29 (i : Nat) : Bool := (i == 6)
private def pSt_g9_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (201810, 25026610, 8365040, 3703686560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_29 : checkProfileCanon true 29 9 4 ivs_g9_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_29) (mask := mask_g9_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_6.symm)
    (by intro i hi; unfold mask_g9_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_29_6.symm)
    (by decide +kernel)

private theorem hst_g9_4_30_6 : statsWU 216 64 30 = (200725, 24791165, 8319005, 3652594995) := by decide +kernel
private def ivs_g9_4_30 : List AQInterval := [⟨6, 217, 2, 3910479, 4410000, 14909613601, 14753253563, 0⟩]
private def mask_g9_4_30 (i : Nat) : Bool := (i == 6)
private def pSt_g9_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (200725, 24791165, 8319005, 3652594995)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_30 : checkProfileCanon true 30 9 4 ivs_g9_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_30) (mask := mask_g9_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_6.symm)
    (by intro i hi; unfold mask_g9_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_30_6.symm)
    (by decide +kernel)

private theorem hst_g9_4_31_6 : statsWU 215 64 30 = (199640, 24556805, 8272970, 3601973235) := by decide +kernel
private def ivs_g9_4_31 : List AQInterval := [⟨6, 217, 2, 4041550, 4410000, 6579619200, 6427135470, 0⟩]
private def mask_g9_4_31 (i : Nat) : Bool := (i == 6)
private def pSt_g9_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (199640, 24556805, 8272970, 3601973235)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_31 : checkProfileCanon true 31 9 4 ivs_g9_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_31) (mask := mask_g9_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_6.symm)
    (by intro i hi; unfold mask_g9_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_31_6.symm)
    (by decide +kernel)

private theorem hst_g9_4_32_6 : statsWU 214 64 30 = (198555, 24323530, 8226935, 3551819110) := by decide +kernel
private def ivs_g9_4_32 : List AQInterval := [⟨6, 217, 2, 4172621, 4410000, 0, 0, 0⟩]
private def mask_g9_4_32 (i : Nat) : Bool := (i == 6)
private def pSt_g9_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (198555, 24323530, 8226935, 3551819110)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_32 : checkProfileCanon true 32 9 4 ivs_g9_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_32) (mask := mask_g9_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_6.symm)
    (by intro i hi; unfold mask_g9_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_32_6.symm)
    (by decide +kernel)

theorem groupHi_9_4_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 9 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g9_4_5, hpr_g9_4_5⟩
  | 6 => exact ⟨ivs_g9_4_6, hpr_g9_4_6⟩
  | 7 => exact ⟨ivs_g9_4_7, hpr_g9_4_7⟩
  | 8 => exact ⟨ivs_g9_4_8, hpr_g9_4_8⟩
  | 9 => exact ⟨ivs_g9_4_9, hpr_g9_4_9⟩
  | 10 => exact ⟨ivs_g9_4_10, hpr_g9_4_10⟩
  | 11 => exact ⟨ivs_g9_4_11, hpr_g9_4_11⟩
  | 12 => exact ⟨ivs_g9_4_12, hpr_g9_4_12⟩
  | 13 => exact ⟨ivs_g9_4_13, hpr_g9_4_13⟩
  | 14 => exact ⟨ivs_g9_4_14, hpr_g9_4_14⟩
  | 15 => exact ⟨ivs_g9_4_15, hpr_g9_4_15⟩
  | 16 => exact ⟨ivs_g9_4_16, hpr_g9_4_16⟩
  | 17 => exact ⟨ivs_g9_4_17, hpr_g9_4_17⟩
  | 18 => exact ⟨ivs_g9_4_18, hpr_g9_4_18⟩
  | 19 => exact ⟨ivs_g9_4_19, hpr_g9_4_19⟩
  | 20 => exact ⟨ivs_g9_4_20, hpr_g9_4_20⟩
  | 21 => exact ⟨ivs_g9_4_21, hpr_g9_4_21⟩
  | 22 => exact ⟨ivs_g9_4_22, hpr_g9_4_22⟩
  | 23 => exact ⟨ivs_g9_4_23, hpr_g9_4_23⟩
  | 24 => exact ⟨ivs_g9_4_24, hpr_g9_4_24⟩
  | 25 => exact ⟨ivs_g9_4_25, hpr_g9_4_25⟩
  | 26 => exact ⟨ivs_g9_4_26, hpr_g9_4_26⟩
  | 27 => exact ⟨ivs_g9_4_27, hpr_g9_4_27⟩
  | 28 => exact ⟨ivs_g9_4_28, hpr_g9_4_28⟩
  | 29 => exact ⟨ivs_g9_4_29, hpr_g9_4_29⟩
  | 30 => exact ⟨ivs_g9_4_30, hpr_g9_4_30⟩
  | 31 => exact ⟨ivs_g9_4_31, hpr_g9_4_31⟩
  | 32 => exact ⟨ivs_g9_4_32, hpr_g9_4_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
