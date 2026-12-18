import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def pB_g5_2_5 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1139)) (.node (.leaf 2306) (.leaf 3508))) (.node (.node (.leaf 5838) (.leaf 8228)) (.node (.leaf 10679) (.leaf 14250)))) (.node (.node (.node (.leaf 17905) (.leaf 21649)) (.node (.leaf 26498) (.leaf 31456))) (.node (.node (.leaf 36525) (.leaf 42684)) (.node (.leaf 48972) (.leaf 55392))))) (.node (.node (.node (.node (.leaf 62883) (.leaf 70521)) (.node (.leaf 78309) (.leaf 87146))) (.node (.node (.leaf 96145) (.leaf 105309)) (.node (.leaf 115497) (.leaf 125859)))) (.node (.node (.node (.leaf 136398) (.leaf 147933)) (.node (.leaf 159651) (.leaf 171555))) (.node (.node (.leaf 184424) (.leaf 197482)) (.node (.leaf 210732) (.leaf 224914)))))) (.node (.node (.node (.node (.node (.leaf 239289) (.leaf 253862)) (.node (.leaf 269332) (.leaf 285000))) (.node (.node (.leaf 300869) (.leaf 317602)) (.node (.leaf 334534) (.leaf 351673)))) (.node (.node (.node (.leaf 369638) (.leaf 387807)) (.node (.leaf 406183) (.leaf 425352))) (.node (.node (.leaf 444723) (.leaf 464307)) (.node (.leaf 484643) (.leaf 505186))))) (.node (.node (.node (.node (.leaf 525940) (.leaf 547413)) (.node (.leaf 569090) (.leaf 590984))) (.node (.node (.leaf 613556) (.leaf 636337)) (.node (.leaf 659333) (.leaf 682974)))) (.node (.node (.node (.leaf 706821) (.leaf 730889)) (.node (.leaf 755561) (.leaf 780444))) (.node (.node (.leaf 805546) (.leaf 831219)) (.node (.leaf 857100) (.leaf 883206))))))) (.node (.node (.node (.node (.node (.node (.leaf 909842) (.leaf 936691)) (.node (.leaf 963763) (.leaf 991332))) (.node (.node (.leaf 1019111) (.leaf 1047119)) (.node (.leaf 1075583) (.leaf 1104262)))) (.node (.node (.node (.leaf 1133168) (.leaf 1162497)) (.node (.leaf 1192038) (.leaf 1221812))) (.node (.node (.leaf 1251968) (.leaf 1282341)) (.node (.leaf 1312945) (.leaf 1343898))))) (.node (.node (.node (.node (.leaf 1375065) (.leaf 1406469)) (.node (.leaf 1438181) (.leaf 1470112))) (.node (.node (.leaf 1502278) (.leaf 1534719)) (.node (.leaf 1567376) (.leaf 1600274)))) (.node (.node (.node (.leaf 1633406) (.leaf 1666759)) (.node (.leaf 1700351) (.leaf 1734144))) (.node (.node (.leaf 1768156) (.leaf 1802375)) (.node (.leaf 1836793) (.leaf 1871398)))))) (.node (.node (.node (.node (.node (.leaf 1906209) (.leaf 1941187)) (.node (.leaf 1976351) (.leaf 2011690))) (.node (.node (.leaf 2047195) (.leaf 2082855)) (.node (.leaf 2118690) (.leaf 2154660)))) (.node (.node (.node (.leaf 2190785) (.leaf 2227055)) (.node (.leaf 2263460) (.leaf 2299991))) (.node (.node (.leaf 2336639) (.leaf 2373395)) (.node (.leaf 2410251) (.leaf 2447199))))) (.node (.node (.node (.node (.leaf 2484231) (.leaf 2521340)) (.node (.leaf 2558519) (.leaf 2595761))) (.node (.node (.leaf 2633060) (.leaf 2670410)) (.node (.leaf 2707805) (.leaf 2745240)))) (.node (.node (.node (.leaf 2782710) (.leaf 2820210)) (.node (.leaf 2857736) (.leaf 2895284))) (.node (.node (.leaf 2932850) (.leaf 2970431)) (.node (.leaf 3008024) (.leaf 3045626)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3083235) (.leaf 3120849)) (.node (.leaf 3158466) (.leaf 3196085))) (.node (.node (.leaf 3233705) (.leaf 3271325)) (.node (.leaf 3308945) (.leaf 3346565)))) (.node (.node (.node (.leaf 3384185) (.leaf 3421805)) (.node (.leaf 3459425) (.leaf 3497045))) (.node (.node (.leaf 3534665) (.leaf 3572285)) (.node (.leaf 3609905) (.leaf 3647525))))) (.node (.node (.node (.node (.leaf 3685145) (.leaf 3722765)) (.node (.leaf 3760385) (.leaf 3798005))) (.node (.node (.leaf 3835625) (.leaf 3873245)) (.node (.leaf 3910865) (.leaf 3948485)))) (.node (.node (.node (.leaf 3986105) (.leaf 4023725)) (.node (.leaf 4061345) (.leaf 4098965))) (.node (.node (.leaf 4136585) (.leaf 4174205)) (.node (.leaf 4211825) (.leaf 4249445)))))) (.node (.node (.node (.node (.node (.leaf 4287065) (.leaf 4324685)) (.node (.leaf 4362305) (.leaf 4399925))) (.node (.node (.leaf 4437545) (.leaf 4475165)) (.node (.leaf 4512785) (.leaf 4550405)))) (.node (.node (.node (.leaf 4588025) (.leaf 4625645)) (.node (.leaf 4663265) (.leaf 4700885))) (.node (.node (.leaf 4738505) (.leaf 4776125)) (.node (.leaf 4813745) (.leaf 4851365))))) (.node (.node (.node (.node (.leaf 4888985) (.leaf 4926605)) (.node (.leaf 4964225) (.leaf 5001845))) (.node (.node (.leaf 5039465) (.leaf 5077085)) (.node (.leaf 5114705) (.leaf 5152325)))) (.node (.node (.node (.leaf 5189945) (.leaf 5227565)) (.node (.leaf 5265185) (.leaf 5302805))) (.node (.node (.leaf 5340425) (.leaf 5378045)) (.node (.leaf 5415665) (.leaf 5453285))))))) (.node (.node (.node (.node (.node (.node (.leaf 5490905) (.leaf 5528525)) (.node (.leaf 5566145) (.leaf 5603765))) (.node (.node (.leaf 5641385) (.leaf 5679005)) (.node (.leaf 5716625) (.leaf 5754245)))) (.node (.node (.node (.leaf 5791865) (.leaf 5829485)) (.node (.leaf 5867105) (.leaf 5904725))) (.node (.node (.leaf 5942345) (.leaf 5979965)) (.node (.leaf 6017585) (.leaf 6055205))))) (.node (.node (.node (.node (.leaf 6092825) (.leaf 6130445)) (.node (.leaf 6168065) (.leaf 6205685))) (.node (.node (.leaf 6243305) (.leaf 6280925)) (.node (.leaf 6318545) (.leaf 6356165)))) (.node (.node (.node (.leaf 6393785) (.leaf 6431405)) (.node (.leaf 6469025) (.leaf 6506645))) (.node (.node (.leaf 6544265) (.leaf 6581885)) (.node (.leaf 6619505) (.leaf 6657125)))))) (.node (.node (.node (.node (.node (.leaf 6694745) (.leaf 6732365)) (.node (.leaf 6769985) (.leaf 6807605))) (.node (.node (.leaf 6845225) (.leaf 6882845)) (.node (.leaf 6920465) (.leaf 6958085)))) (.node (.node (.node (.leaf 6995705) (.leaf 7033325)) (.node (.leaf 7070945) (.leaf 7108565))) (.node (.node (.leaf 7146185) (.leaf 7183805)) (.node (.leaf 7221425) (.leaf 7259045))))) (.node (.node (.node (.node (.leaf 7296665) (.leaf 7334285)) (.node (.leaf 7371905) (.leaf 7409525))) (.node (.node (.leaf 7447145) (.leaf 7484765)) (.node (.leaf 7522385) (.leaf 7560005)))) (.node (.node (.node (.leaf 7597625) (.leaf 7635245)) (.node (.leaf 7672865) (.leaf 7710485))) (.node (.node (.leaf 7748105) (.leaf 7785725)) (.node (.leaf 7823345) (.leaf 7860965))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 7898585) (.leaf 7936205)) (.node (.leaf 7973825) (.leaf 8011445))) (.node (.node (.leaf 8049065) (.leaf 8086685)) (.node (.leaf 8124305) (.leaf 8161925)))) (.node (.node (.node (.leaf 8199545) (.leaf 8237165)) (.node (.leaf 8274785) (.leaf 8312405))) (.node (.node (.leaf 8350025) (.leaf 8387645)) (.node (.leaf 8425265) (.leaf 8462885))))) (.node (.node (.node (.node (.leaf 8500505) (.leaf 8538125)) (.node (.leaf 8575745) (.leaf 8613365))) (.node (.node (.leaf 8650985) (.leaf 8688605)) (.node (.leaf 8726225) (.leaf 8763845)))) (.node (.node (.node (.leaf 8801465) (.leaf 8839085)) (.node (.leaf 8876705) (.leaf 8914325))) (.node (.node (.leaf 8951945) (.leaf 8989565)) (.node (.leaf 9027185) (.leaf 9064805)))))) (.node (.node (.node (.node (.node (.leaf 9102425) (.leaf 9140045)) (.node (.leaf 9177665) (.leaf 9215285))) (.node (.node (.leaf 9252905) (.leaf 9290525)) (.node (.leaf 9328145) (.leaf 9365765)))) (.node (.node (.node (.leaf 9403385) (.leaf 9441005)) (.node (.leaf 9478625) (.leaf 9516245))) (.node (.node (.leaf 9553865) (.leaf 9591485)) (.node (.leaf 9629105) (.leaf 9666725))))) (.node (.node (.node (.node (.leaf 9704345) (.leaf 9741965)) (.node (.leaf 9779585) (.leaf 9817205))) (.node (.node (.leaf 9854825) (.leaf 9892445)) (.node (.leaf 9930065) (.leaf 9967685)))) (.node (.node (.node (.leaf 10005305) (.leaf 10042925)) (.node (.leaf 10080545) (.leaf 10118165))) (.node (.node (.leaf 10155785) (.leaf 10193405)) (.node (.leaf 10231025) (.leaf 10268645))))))) (.node (.node (.node (.node (.node (.node (.leaf 10306265) (.leaf 10343885)) (.node (.leaf 10381505) (.leaf 10419125))) (.node (.node (.leaf 10456745) (.leaf 10494365)) (.node (.leaf 10531985) (.leaf 10569605)))) (.node (.node (.node (.leaf 10607225) (.leaf 10644845)) (.node (.leaf 10682465) (.leaf 10720085))) (.node (.node (.leaf 10757705) (.leaf 10795325)) (.node (.leaf 10832945) (.leaf 10870565))))) (.node (.node (.node (.node (.leaf 10908185) (.leaf 10945805)) (.node (.leaf 10983425) (.leaf 11021045))) (.node (.node (.leaf 11058665) (.leaf 11096285)) (.node (.leaf 11133905) (.leaf 11171525)))) (.node (.node (.node (.leaf 11209145) (.leaf 11246765)) (.node (.leaf 11284385) (.leaf 11322005))) (.node (.node (.leaf 11359625) (.leaf 11397245)) (.node (.leaf 11434865) (.leaf 11472485)))))) (.node (.node (.node (.node (.node (.leaf 11510105) (.leaf 11547725)) (.node (.leaf 11585345) (.leaf 11622965))) (.node (.node (.leaf 11660585) (.leaf 11698205)) (.node (.leaf 11735825) (.leaf 11773445)))) (.node (.node (.node (.leaf 11811065) (.leaf 11848685)) (.node (.leaf 11886305) (.leaf 11923925))) (.node (.node (.leaf 11961545) (.leaf 11999165)) (.node (.leaf 12036785) (.leaf 12074405))))) (.node (.node (.node (.node (.leaf 12112025) (.leaf 12149645)) (.node (.leaf 12187265) (.leaf 12224885))) (.node (.node (.leaf 12262505) (.leaf 12300125)) (.node (.leaf 12337745) (.leaf 12375365)))) (.node (.node (.node (.leaf 12412985) (.leaf 12450605)) (.node (.leaf 12488225) (.leaf 12525845))) (.node (.node (.leaf 12563465) (.leaf 12601085)) (.node (.leaf 12638705) (.leaf 12676325)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 12713945) (.leaf 12751565)) (.node (.leaf 12789185) (.leaf 12826805))) (.node (.node (.leaf 12864425) (.leaf 12902045)) (.node (.leaf 12939665) (.leaf 12977285)))) (.node (.node (.node (.leaf 13014905) (.leaf 13052525)) (.node (.leaf 13090145) (.leaf 13127765))) (.node (.node (.leaf 13165385) (.leaf 13203005)) (.node (.leaf 13240625) (.leaf 13278245))))) (.node (.node (.node (.node (.leaf 13315865) (.leaf 13353485)) (.node (.leaf 13391105) (.leaf 13428725))) (.node (.node (.leaf 13466345) (.leaf 13503965)) (.node (.leaf 13541585) (.leaf 13579205)))) (.node (.node (.node (.leaf 13616825) (.leaf 13654445)) (.node (.leaf 13692065) (.leaf 13729685))) (.node (.node (.leaf 13767305) (.leaf 13804925)) (.node (.leaf 13842545) (.leaf 13880165)))))) (.node (.node (.node (.node (.node (.leaf 13917785) (.leaf 13955405)) (.node (.leaf 13993025) (.leaf 14030645))) (.node (.node (.leaf 14068265) (.leaf 14105885)) (.node (.leaf 14143505) (.leaf 14181125)))) (.node (.node (.node (.leaf 14218745) (.leaf 14256365)) (.node (.leaf 14293985) (.leaf 14331605))) (.node (.node (.leaf 14369225) (.leaf 14406845)) (.node (.leaf 14444465) (.leaf 14482085))))) (.node (.node (.node (.node (.leaf 14519705) (.leaf 14557325)) (.node (.leaf 14594945) (.leaf 14632565))) (.node (.node (.leaf 14670185) (.leaf 14707805)) (.node (.leaf 14745425) (.leaf 14783045)))) (.node (.node (.node (.leaf 14820665) (.leaf 14858285)) (.node (.leaf 14895905) (.leaf 14933525))) (.node (.node (.leaf 14971145) (.leaf 15008765)) (.node (.leaf 15046385) (.leaf 15084005))))))) (.node (.node (.node (.node (.node (.node (.leaf 15121625) (.leaf 15159245)) (.node (.leaf 15196865) (.leaf 15234485))) (.node (.node (.leaf 15272105) (.leaf 15309725)) (.node (.leaf 15347345) (.leaf 15384965)))) (.node (.node (.node (.leaf 15422585) (.leaf 15460205)) (.node (.leaf 15497825) (.leaf 15535445))) (.node (.node (.leaf 15573065) (.leaf 15610685)) (.node (.leaf 15648305) (.leaf 15685925))))) (.node (.node (.node (.node (.leaf 15723545) (.leaf 15761165)) (.node (.leaf 15798785) (.leaf 15836405))) (.node (.node (.leaf 15874025) (.leaf 15911645)) (.node (.leaf 15949265) (.leaf 15986885)))) (.node (.node (.node (.leaf 16024505) (.leaf 16062125)) (.node (.leaf 16099745) (.leaf 16137365))) (.node (.node (.leaf 16174985) (.leaf 16212605)) (.node (.leaf 16250225) (.leaf 16287845)))))) (.node (.node (.node (.node (.node (.leaf 16325465) (.leaf 16363085)) (.node (.leaf 16400705) (.leaf 16438325))) (.node (.node (.leaf 16475945) (.leaf 16513565)) (.node (.leaf 16551185) (.leaf 16588805)))) (.node (.node (.node (.leaf 16626425) (.leaf 16664045)) (.node (.leaf 16701665) (.leaf 16739285))) (.node (.node (.leaf 16776905) (.leaf 16814525)) (.node (.leaf 16852145) (.leaf 16889765))))) (.node (.node (.node (.node (.leaf 16927385) (.leaf 16965005)) (.node (.leaf 17002625) (.leaf 17040245))) (.node (.node (.leaf 17077865) (.leaf 17115485)) (.node (.leaf 17153105) (.leaf 17190725)))) (.node (.node (.node (.leaf 17228345) (.leaf 17265965)) (.node (.leaf 17303585) (.leaf 17341205))) (.node (.node (.leaf 17378825) (.leaf 17416445)) (.node (.leaf 17454065) (.leaf 17491685))))))))))
private def pT_g5_2_5 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17390)))))) (.node (.node (.node (.node (.node (.leaf 19566) (.leaf 21937)) (.node (.leaf 24515) (.leaf 27309))) (.node (.node (.leaf 30331) (.leaf 33590)) (.node (.leaf 37099) (.leaf 40866)))) (.node (.node (.node (.leaf 44905) (.leaf 49224)) (.node (.leaf 53837) (.leaf 58752))) (.node (.node (.leaf 63984) (.leaf 69540)) (.node (.leaf 75436) (.leaf 81679))))) (.node (.node (.node (.node (.leaf 88284) (.leaf 95259)) (.node (.leaf 102619) (.leaf 110371))) (.node (.node (.leaf 118531) (.leaf 127106)) (.node (.leaf 136111) (.leaf 145554)))) (.node (.node (.node (.leaf 155450) (.leaf 165806)) (.node (.leaf 176638) (.leaf 187953))) (.node (.node (.leaf 199766) (.leaf 212085)) (.node (.leaf 224925) (.leaf 238293))))))) (.node (.node (.node (.node (.node (.node (.leaf 252205) (.leaf 266668)) (.node (.leaf 281697) (.leaf 297300))) (.node (.node (.leaf 313492) (.leaf 330280)) (.node (.leaf 347680) (.leaf 365699)))) (.node (.node (.node (.leaf 384352) (.leaf 403647)) (.node (.leaf 423599) (.leaf 444215))) (.node (.node (.leaf 465511) (.leaf 487494)) (.node (.leaf 510179) (.leaf 533574))))) (.node (.node (.node (.node (.leaf 557694) (.leaf 582546)) (.node (.leaf 608146) (.leaf 634501))) (.node (.node (.leaf 661626) (.leaf 689529)) (.node (.leaf 718225) (.leaf 747721)))) (.node (.node (.node (.leaf 778033) (.leaf 809168)) (.node (.leaf 841141) (.leaf 873960))) (.node (.node (.leaf 907639) (.leaf 942186)) (.node (.leaf 977615) (.leaf 1013934)))))) (.node (.node (.node (.node (.node (.leaf 1051156) (.leaf 1089290)) (.node (.leaf 1128348) (.leaf 1168339))) (.node (.node (.leaf 1209275) (.leaf 1251165)) (.node (.leaf 1294020) (.leaf 1337850)))) (.node (.node (.node (.leaf 1382665) (.leaf 1428475)) (.node (.leaf 1475290) (.leaf 1523119))) (.node (.node (.leaf 1571971) (.leaf 1621855)) (.node (.leaf 1672779) (.leaf 1724751))))) (.node (.node (.node (.node (.leaf 1777779) (.leaf 1831870)) (.node (.leaf 1887031) (.leaf 1943269))) (.node (.node (.leaf 2000590) (.leaf 2059000)) (.node (.leaf 2118505) (.leaf 2179110)))) (.node (.node (.node (.leaf 2240820) (.leaf 2303640)) (.node (.leaf 2367574) (.leaf 2432626))) (.node (.node (.leaf 2498800) (.leaf 2566099)) (.node (.leaf 2634526) (.leaf 2704084)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2774775) (.leaf 2846601)) (.node (.leaf 2919564) (.leaf 2993665))) (.node (.node (.leaf 3068905) (.leaf 3145285)) (.node (.leaf 3222805) (.leaf 3301465)))) (.node (.node (.node (.leaf 3381265) (.leaf 3462205)) (.node (.leaf 3544285) (.leaf 3627505))) (.node (.node (.leaf 3711865) (.leaf 3797365)) (.node (.leaf 3884005) (.leaf 3971785))))) (.node (.node (.node (.node (.leaf 4060705) (.leaf 4150765)) (.node (.leaf 4241965) (.leaf 4334305))) (.node (.node (.leaf 4427785) (.leaf 4522405)) (.node (.leaf 4618165) (.leaf 4715065)))) (.node (.node (.node (.leaf 4813105) (.leaf 4912285)) (.node (.leaf 5012605) (.leaf 5114065))) (.node (.node (.leaf 5216665) (.leaf 5320405)) (.node (.leaf 5425285) (.leaf 5531305)))))) (.node (.node (.node (.node (.node (.leaf 5638465) (.leaf 5746765)) (.node (.leaf 5856205) (.leaf 5966785))) (.node (.node (.leaf 6078505) (.leaf 6191365)) (.node (.leaf 6305365) (.leaf 6420505)))) (.node (.node (.node (.leaf 6536785) (.leaf 6654205)) (.node (.leaf 6772765) (.leaf 6892465))) (.node (.node (.leaf 7013305) (.leaf 7135285)) (.node (.leaf 7258405) (.leaf 7382665))))) (.node (.node (.node (.node (.leaf 7508065) (.leaf 7634605)) (.node (.leaf 7762285) (.leaf 7891105))) (.node (.node (.leaf 8021065) (.leaf 8152165)) (.node (.leaf 8284405) (.leaf 8417785)))) (.node (.node (.node (.leaf 8552305) (.leaf 8687965)) (.node (.leaf 8824765) (.leaf 8962705))) (.node (.node (.leaf 9101785) (.leaf 9242005)) (.node (.leaf 9383365) (.leaf 9525865))))))) (.node (.node (.node (.node (.node (.node (.leaf 9669505) (.leaf 9814285)) (.node (.leaf 9960205) (.leaf 10107265))) (.node (.node (.leaf 10255465) (.leaf 10404805)) (.node (.leaf 10555285) (.leaf 10706905)))) (.node (.node (.node (.leaf 10859665) (.leaf 11013565)) (.node (.leaf 11168605) (.leaf 11324785))) (.node (.node (.leaf 11482105) (.leaf 11640565)) (.node (.leaf 11800165) (.leaf 11960905))))) (.node (.node (.node (.node (.leaf 12122785) (.leaf 12285805)) (.node (.leaf 12449965) (.leaf 12615265))) (.node (.node (.leaf 12781705) (.leaf 12949285)) (.node (.leaf 13118005) (.leaf 13287865)))) (.node (.node (.node (.leaf 13458865) (.leaf 13631005)) (.node (.leaf 13804285) (.leaf 13978705))) (.node (.node (.leaf 14154265) (.leaf 14330965)) (.node (.leaf 14508805) (.leaf 14687785)))))) (.node (.node (.node (.node (.node (.leaf 14867905) (.leaf 15049165)) (.node (.leaf 15231565) (.leaf 15415105))) (.node (.node (.leaf 15599785) (.leaf 15785605)) (.node (.leaf 15972565) (.leaf 16160665)))) (.node (.node (.node (.leaf 16349905) (.leaf 16540285)) (.node (.leaf 16731805) (.leaf 16924465))) (.node (.node (.leaf 17118265) (.leaf 17313205)) (.node (.leaf 17509285) (.leaf 17706505))))) (.node (.node (.node (.node (.leaf 17904865) (.leaf 18104365)) (.node (.leaf 18305005) (.leaf 18506785))) (.node (.node (.leaf 18709705) (.leaf 18913765)) (.node (.leaf 19118965) (.leaf 19325305)))) (.node (.node (.node (.leaf 19532785) (.leaf 19741405)) (.node (.leaf 19951165) (.leaf 20162065))) (.node (.node (.leaf 20374105) (.leaf 20587285)) (.node (.leaf 20801605) (.leaf 21017065))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 21233665) (.leaf 21451405)) (.node (.leaf 21670285) (.leaf 21890305))) (.node (.node (.leaf 22111465) (.leaf 22333765)) (.node (.leaf 22557205) (.leaf 22781785)))) (.node (.node (.node (.leaf 23007505) (.leaf 23234365)) (.node (.leaf 23462365) (.leaf 23691505))) (.node (.node (.leaf 23921785) (.leaf 24153205)) (.node (.leaf 24385765) (.leaf 24619465))))) (.node (.node (.node (.node (.leaf 24854305) (.leaf 25090285)) (.node (.leaf 25327405) (.leaf 25565665))) (.node (.node (.leaf 25805065) (.leaf 26045605)) (.node (.leaf 26287285) (.leaf 26530105)))) (.node (.node (.node (.leaf 26774065) (.leaf 27019165)) (.node (.leaf 27265405) (.leaf 27512785))) (.node (.node (.leaf 27761305) (.leaf 28010965)) (.node (.leaf 28261765) (.leaf 28513705)))))) (.node (.node (.node (.node (.node (.leaf 28766785) (.leaf 29021005)) (.node (.leaf 29276365) (.leaf 29532865))) (.node (.node (.leaf 29790505) (.leaf 30049285)) (.node (.leaf 30309205) (.leaf 30570265)))) (.node (.node (.node (.leaf 30832465) (.leaf 31095805)) (.node (.leaf 31360285) (.leaf 31625905))) (.node (.node (.leaf 31892665) (.leaf 32160565)) (.node (.leaf 32429605) (.leaf 32699785))))) (.node (.node (.node (.node (.leaf 32971105) (.leaf 33243565)) (.node (.leaf 33517165) (.leaf 33791905))) (.node (.node (.leaf 34067785) (.leaf 34344805)) (.node (.leaf 34622965) (.leaf 34902265)))) (.node (.node (.node (.leaf 35182705) (.leaf 35464285)) (.node (.leaf 35747005) (.leaf 36030865))) (.node (.node (.leaf 36315865) (.leaf 36602005)) (.node (.leaf 36889285) (.leaf 37177705))))))) (.node (.node (.node (.node (.node (.node (.leaf 37467265) (.leaf 37757965)) (.node (.leaf 38049805) (.leaf 38342785))) (.node (.node (.leaf 38636905) (.leaf 38932165)) (.node (.leaf 39228565) (.leaf 39526105)))) (.node (.node (.node (.leaf 39824785) (.leaf 40124605)) (.node (.leaf 40425565) (.leaf 40727665))) (.node (.node (.leaf 41030905) (.leaf 41335285)) (.node (.leaf 41640805) (.leaf 41947465))))) (.node (.node (.node (.node (.leaf 42255265) (.leaf 42564205)) (.node (.leaf 42874285) (.leaf 43185505))) (.node (.node (.leaf 43497865) (.leaf 43811365)) (.node (.leaf 44126005) (.leaf 44441785)))) (.node (.node (.node (.leaf 44758705) (.leaf 45076765)) (.node (.leaf 45395965) (.leaf 45716305))) (.node (.node (.leaf 46037785) (.leaf 46360405)) (.node (.leaf 46684165) (.leaf 47009065)))))) (.node (.node (.node (.node (.node (.leaf 47335105) (.leaf 47662285)) (.node (.leaf 47990605) (.leaf 48320065))) (.node (.node (.leaf 48650665) (.leaf 48982405)) (.node (.leaf 49315285) (.leaf 49649305)))) (.node (.node (.node (.leaf 49984465) (.leaf 50320765)) (.node (.leaf 50658205) (.leaf 50996785))) (.node (.node (.leaf 51336505) (.leaf 51677365)) (.node (.leaf 52019365) (.leaf 52362505))))) (.node (.node (.node (.node (.leaf 52706785) (.leaf 53052205)) (.node (.leaf 53398765) (.leaf 53746465))) (.node (.node (.leaf 54095305) (.leaf 54445285)) (.node (.leaf 54796405) (.leaf 55148665)))) (.node (.node (.node (.leaf 55502065) (.leaf 55856605)) (.node (.leaf 56212285) (.leaf 56569105))) (.node (.node (.leaf 56927065) (.leaf 57286165)) (.node (.leaf 57646405) (.leaf 58007785)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 58370305) (.leaf 58733965)) (.node (.leaf 59098765) (.leaf 59464705))) (.node (.node (.leaf 59831785) (.leaf 60200005)) (.node (.leaf 60569365) (.leaf 60939865)))) (.node (.node (.node (.leaf 61311505) (.leaf 61684285)) (.node (.leaf 62058205) (.leaf 62433265))) (.node (.node (.leaf 62809465) (.leaf 63186805)) (.node (.leaf 63565285) (.leaf 63944905))))) (.node (.node (.node (.node (.leaf 64325665) (.leaf 64707565)) (.node (.leaf 65090605) (.leaf 65474785))) (.node (.node (.leaf 65860105) (.leaf 66246565)) (.node (.leaf 66634165) (.leaf 67022905)))) (.node (.node (.node (.leaf 67412785) (.leaf 67803805)) (.node (.leaf 68195965) (.leaf 68589265))) (.node (.node (.leaf 68983705) (.leaf 69379285)) (.node (.leaf 69776005) (.leaf 70173865)))))) (.node (.node (.node (.node (.node (.leaf 70572865) (.leaf 70973005)) (.node (.leaf 71374285) (.leaf 71776705))) (.node (.node (.leaf 72180265) (.leaf 72584965)) (.node (.leaf 72990805) (.leaf 73397785)))) (.node (.node (.node (.leaf 73805905) (.leaf 74215165)) (.node (.leaf 74625565) (.leaf 75037105))) (.node (.node (.leaf 75449785) (.leaf 75863605)) (.node (.leaf 76278565) (.leaf 76694665))))) (.node (.node (.node (.node (.leaf 77111905) (.leaf 77530285)) (.node (.leaf 77949805) (.leaf 78370465))) (.node (.node (.leaf 78792265) (.leaf 79215205)) (.node (.leaf 79639285) (.leaf 80064505)))) (.node (.node (.node (.leaf 80490865) (.leaf 80918365)) (.node (.leaf 81347005) (.leaf 81776785))) (.node (.node (.leaf 82207705) (.leaf 82639765)) (.node (.leaf 83072965) (.leaf 83507305))))))) (.node (.node (.node (.node (.node (.node (.leaf 83942785) (.leaf 84379405)) (.node (.leaf 84817165) (.leaf 85256065))) (.node (.node (.leaf 85696105) (.leaf 86137285)) (.node (.leaf 86579605) (.leaf 87023065)))) (.node (.node (.node (.leaf 87467665) (.leaf 87913405)) (.node (.leaf 88360285) (.leaf 88808305))) (.node (.node (.leaf 89257465) (.leaf 89707765)) (.node (.leaf 90159205) (.leaf 90611785))))) (.node (.node (.node (.node (.leaf 91065505) (.leaf 91520365)) (.node (.leaf 91976365) (.leaf 92433505))) (.node (.node (.leaf 92891785) (.leaf 93351205)) (.node (.leaf 93811765) (.leaf 94273465)))) (.node (.node (.node (.leaf 94736305) (.leaf 95200285)) (.node (.leaf 95665405) (.leaf 96131665))) (.node (.node (.leaf 96599065) (.leaf 97067605)) (.node (.leaf 97537285) (.leaf 98008105)))))) (.node (.node (.node (.node (.node (.leaf 98480065) (.leaf 98953165)) (.node (.leaf 99427405) (.leaf 99902785))) (.node (.node (.leaf 100379305) (.leaf 100856965)) (.node (.leaf 101335765) (.leaf 101815705)))) (.node (.node (.node (.leaf 102296785) (.leaf 102779005)) (.node (.leaf 103262365) (.leaf 103746865))) (.node (.node (.leaf 104232505) (.leaf 104719285)) (.node (.leaf 105207205) (.leaf 105696265))))) (.node (.node (.node (.node (.leaf 106186465) (.leaf 106677805)) (.node (.leaf 107170285) (.leaf 107663905))) (.node (.node (.leaf 108158665) (.leaf 108654565)) (.node (.leaf 109151605) (.leaf 109649785)))) (.node (.node (.node (.leaf 110149105) (.leaf 110649565)) (.node (.leaf 111151165) (.leaf 111653905))) (.node (.node (.leaf 112157785) (.leaf 112662805)) (.node (.leaf 113168965) (.leaf 113676265))))))))))
private theorem hpT_g5_2_5 : buildWUTables 66 29 = (pB_g5_2_5, pT_g5_2_5) := by decide +kernel
private def pB_g5_2_6 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1220)) (.node (.leaf 2471) (.leaf 3756))) (.node (.node (.leaf 6254) (.leaf 8814)) (.node (.leaf 11437) (.leaf 15265)))) (.node (.node (.node (.leaf 19182) (.leaf 23189)) (.node (.leaf 28390) (.leaf 33704))) (.node (.node (.leaf 39132) (.leaf 45740)) (.node (.leaf 52482) (.leaf 59359))))) (.node (.node (.node (.node (.leaf 67399) (.leaf 75591)) (.node (.leaf 83936) (.leaf 93424))) (.node (.node (.leaf 103079) (.leaf 112902)) (.node (.leaf 123845) (.leaf 134967)))) (.node (.node (.node (.leaf 146269) (.leaf 158665)) (.node (.leaf 171249) (.leaf 184022))) (.node (.node (.leaf 197860) (.leaf 211892)) (.node (.leaf 226119) (.leaf 241379)))))) (.node (.node (.node (.node (.node (.leaf 256836) (.leaf 272491)) (.node (.leaf 289145) (.leaf 305997))) (.node (.node (.leaf 323050) (.leaf 341066)) (.node (.leaf 359282) (.leaf 377699)))) (.node (.node (.node (.leaf 397045) (.leaf 416589)) (.node (.leaf 436337) (.leaf 456976))) (.node (.node (.leaf 477815) (.leaf 498857)) (.node (.leaf 520756) (.leaf 542853))))) (.node (.node (.node (.node (.leaf 565156) (.leaf 588278)) (.node (.leaf 611600) (.leaf 635127))) (.node (.node (.leaf 659439) (.leaf 683949)) (.node (.leaf 708667) (.leaf 734132)))) (.node (.node (.node (.leaf 759797) (.leaf 785669)) (.node (.leaf 812254) (.leaf 839037))) (.node (.node (.leaf 866030) (.leaf 893698)) (.node (.leaf 921566) (.leaf 949643))))))) (.node (.node (.node (.node (.node (.node (.leaf 978361) (.leaf 1007277)) (.node (.leaf 1036405) (.leaf 1066136))) (.node (.node (.leaf 1096067) (.leaf 1126209)) (.node (.leaf 1156920) (.leaf 1187829)))) (.node (.node (.node (.leaf 1218952) (.leaf 1250606)) (.node (.leaf 1282460) (.leaf 1314527))) (.node (.node (.leaf 1347091) (.leaf 1379853)) (.node (.leaf 1412831) (.leaf 1446268))))) (.node (.node (.node (.node (.leaf 1479905) (.leaf 1513757)) (.node (.leaf 1548034) (.leaf 1582509))) (.node (.node (.leaf 1617202) (.leaf 1652282)) (.node (.leaf 1687562) (.leaf 1723059)))) (.node (.node (.node (.leaf 1758909) (.leaf 1794957)) (.node (.leaf 1831225) (.leaf 1867808))) (.node (.node (.leaf 1904591) (.leaf 1941593)) (.node (.leaf 1978876) (.leaf 2016357)))))) (.node (.node (.node (.node (.node (.leaf 2054060) (.leaf 2092006)) (.node (.leaf 2130152) (.leaf 2168519))) (.node (.node (.leaf 2207095) (.leaf 2245870)) (.node (.leaf 2284832) (.leaf 2324003)))) (.node (.node (.node (.leaf 2363339) (.leaf 2402862)) (.node (.leaf 2442561) (.leaf 2482425))) (.node (.node (.leaf 2522444) (.leaf 2562608)) (.node (.leaf 2602907) (.leaf 2643332))))) (.node (.node (.node (.node (.leaf 2683874) (.leaf 2724524)) (.node (.leaf 2765274) (.leaf 2806116))) (.node (.node (.leaf 2847042) (.leaf 2888045)) (.node (.leaf 2929118) (.leaf 2970254)))) (.node (.node (.node (.leaf 3011447) (.leaf 3052691)) (.node (.leaf 3093980) (.leaf 3135309))) (.node (.node (.leaf 3176673) (.leaf 3218067)) (.node (.leaf 3259487) (.leaf 3300929)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3342389) (.leaf 3383864)) (.node (.leaf 3425351) (.leaf 3466847))) (.node (.node (.leaf 3508350) (.leaf 3549858)) (.node (.leaf 3591369) (.leaf 3632882)))) (.node (.node (.node (.leaf 3674396) (.leaf 3715910)) (.node (.leaf 3757424) (.leaf 3798938))) (.node (.node (.leaf 3840452) (.leaf 3881966)) (.node (.leaf 3923480) (.leaf 3964994))))) (.node (.node (.node (.node (.leaf 4006508) (.leaf 4048022)) (.node (.leaf 4089536) (.leaf 4131050))) (.node (.node (.leaf 4172564) (.leaf 4214078)) (.node (.leaf 4255592) (.leaf 4297106)))) (.node (.node (.node (.leaf 4338620) (.leaf 4380134)) (.node (.leaf 4421648) (.leaf 4463162))) (.node (.node (.leaf 4504676) (.leaf 4546190)) (.node (.leaf 4587704) (.leaf 4629218)))))) (.node (.node (.node (.node (.node (.leaf 4670732) (.leaf 4712246)) (.node (.leaf 4753760) (.leaf 4795274))) (.node (.node (.leaf 4836788) (.leaf 4878302)) (.node (.leaf 4919816) (.leaf 4961330)))) (.node (.node (.node (.leaf 5002844) (.leaf 5044358)) (.node (.leaf 5085872) (.leaf 5127386))) (.node (.node (.leaf 5168900) (.leaf 5210414)) (.node (.leaf 5251928) (.leaf 5293442))))) (.node (.node (.node (.node (.leaf 5334956) (.leaf 5376470)) (.node (.leaf 5417984) (.leaf 5459498))) (.node (.node (.leaf 5501012) (.leaf 5542526)) (.node (.leaf 5584040) (.leaf 5625554)))) (.node (.node (.node (.leaf 5667068) (.leaf 5708582)) (.node (.leaf 5750096) (.leaf 5791610))) (.node (.node (.leaf 5833124) (.leaf 5874638)) (.node (.leaf 5916152) (.leaf 5957666))))))) (.node (.node (.node (.node (.node (.node (.leaf 5999180) (.leaf 6040694)) (.node (.leaf 6082208) (.leaf 6123722))) (.node (.node (.leaf 6165236) (.leaf 6206750)) (.node (.leaf 6248264) (.leaf 6289778)))) (.node (.node (.node (.leaf 6331292) (.leaf 6372806)) (.node (.leaf 6414320) (.leaf 6455834))) (.node (.node (.leaf 6497348) (.leaf 6538862)) (.node (.leaf 6580376) (.leaf 6621890))))) (.node (.node (.node (.node (.leaf 6663404) (.leaf 6704918)) (.node (.leaf 6746432) (.leaf 6787946))) (.node (.node (.leaf 6829460) (.leaf 6870974)) (.node (.leaf 6912488) (.leaf 6954002)))) (.node (.node (.node (.leaf 6995516) (.leaf 7037030)) (.node (.leaf 7078544) (.leaf 7120058))) (.node (.node (.leaf 7161572) (.leaf 7203086)) (.node (.leaf 7244600) (.leaf 7286114)))))) (.node (.node (.node (.node (.node (.leaf 7327628) (.leaf 7369142)) (.node (.leaf 7410656) (.leaf 7452170))) (.node (.node (.leaf 7493684) (.leaf 7535198)) (.node (.leaf 7576712) (.leaf 7618226)))) (.node (.node (.node (.leaf 7659740) (.leaf 7701254)) (.node (.leaf 7742768) (.leaf 7784282))) (.node (.node (.leaf 7825796) (.leaf 7867310)) (.node (.leaf 7908824) (.leaf 7950338))))) (.node (.node (.node (.node (.leaf 7991852) (.leaf 8033366)) (.node (.leaf 8074880) (.leaf 8116394))) (.node (.node (.leaf 8157908) (.leaf 8199422)) (.node (.leaf 8240936) (.leaf 8282450)))) (.node (.node (.node (.leaf 8323964) (.leaf 8365478)) (.node (.leaf 8406992) (.leaf 8448506))) (.node (.node (.leaf 8490020) (.leaf 8531534)) (.node (.leaf 8573048) (.leaf 8614562))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 8656076) (.leaf 8697590)) (.node (.leaf 8739104) (.leaf 8780618))) (.node (.node (.leaf 8822132) (.leaf 8863646)) (.node (.leaf 8905160) (.leaf 8946674)))) (.node (.node (.node (.leaf 8988188) (.leaf 9029702)) (.node (.leaf 9071216) (.leaf 9112730))) (.node (.node (.leaf 9154244) (.leaf 9195758)) (.node (.leaf 9237272) (.leaf 9278786))))) (.node (.node (.node (.node (.leaf 9320300) (.leaf 9361814)) (.node (.leaf 9403328) (.leaf 9444842))) (.node (.node (.leaf 9486356) (.leaf 9527870)) (.node (.leaf 9569384) (.leaf 9610898)))) (.node (.node (.node (.leaf 9652412) (.leaf 9693926)) (.node (.leaf 9735440) (.leaf 9776954))) (.node (.node (.leaf 9818468) (.leaf 9859982)) (.node (.leaf 9901496) (.leaf 9943010)))))) (.node (.node (.node (.node (.node (.leaf 9984524) (.leaf 10026038)) (.node (.leaf 10067552) (.leaf 10109066))) (.node (.node (.leaf 10150580) (.leaf 10192094)) (.node (.leaf 10233608) (.leaf 10275122)))) (.node (.node (.node (.leaf 10316636) (.leaf 10358150)) (.node (.leaf 10399664) (.leaf 10441178))) (.node (.node (.leaf 10482692) (.leaf 10524206)) (.node (.leaf 10565720) (.leaf 10607234))))) (.node (.node (.node (.node (.leaf 10648748) (.leaf 10690262)) (.node (.leaf 10731776) (.leaf 10773290))) (.node (.node (.leaf 10814804) (.leaf 10856318)) (.node (.leaf 10897832) (.leaf 10939346)))) (.node (.node (.node (.leaf 10980860) (.leaf 11022374)) (.node (.leaf 11063888) (.leaf 11105402))) (.node (.node (.leaf 11146916) (.leaf 11188430)) (.node (.leaf 11229944) (.leaf 11271458))))))) (.node (.node (.node (.node (.node (.node (.leaf 11312972) (.leaf 11354486)) (.node (.leaf 11396000) (.leaf 11437514))) (.node (.node (.leaf 11479028) (.leaf 11520542)) (.node (.leaf 11562056) (.leaf 11603570)))) (.node (.node (.node (.leaf 11645084) (.leaf 11686598)) (.node (.leaf 11728112) (.leaf 11769626))) (.node (.node (.leaf 11811140) (.leaf 11852654)) (.node (.leaf 11894168) (.leaf 11935682))))) (.node (.node (.node (.node (.leaf 11977196) (.leaf 12018710)) (.node (.leaf 12060224) (.leaf 12101738))) (.node (.node (.leaf 12143252) (.leaf 12184766)) (.node (.leaf 12226280) (.leaf 12267794)))) (.node (.node (.node (.leaf 12309308) (.leaf 12350822)) (.node (.leaf 12392336) (.leaf 12433850))) (.node (.node (.leaf 12475364) (.leaf 12516878)) (.node (.leaf 12558392) (.leaf 12599906)))))) (.node (.node (.node (.node (.node (.leaf 12641420) (.leaf 12682934)) (.node (.leaf 12724448) (.leaf 12765962))) (.node (.node (.leaf 12807476) (.leaf 12848990)) (.node (.leaf 12890504) (.leaf 12932018)))) (.node (.node (.node (.leaf 12973532) (.leaf 13015046)) (.node (.leaf 13056560) (.leaf 13098074))) (.node (.node (.leaf 13139588) (.leaf 13181102)) (.node (.leaf 13222616) (.leaf 13264130))))) (.node (.node (.node (.node (.leaf 13305644) (.leaf 13347158)) (.node (.leaf 13388672) (.leaf 13430186))) (.node (.node (.leaf 13471700) (.leaf 13513214)) (.node (.leaf 13554728) (.leaf 13596242)))) (.node (.node (.node (.leaf 13637756) (.leaf 13679270)) (.node (.leaf 13720784) (.leaf 13762298))) (.node (.node (.leaf 13803812) (.leaf 13845326)) (.node (.leaf 13886840) (.leaf 13928354)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 13969868) (.leaf 14011382)) (.node (.leaf 14052896) (.leaf 14094410))) (.node (.node (.leaf 14135924) (.leaf 14177438)) (.node (.leaf 14218952) (.leaf 14260466)))) (.node (.node (.node (.leaf 14301980) (.leaf 14343494)) (.node (.leaf 14385008) (.leaf 14426522))) (.node (.node (.leaf 14468036) (.leaf 14509550)) (.node (.leaf 14551064) (.leaf 14592578))))) (.node (.node (.node (.node (.leaf 14634092) (.leaf 14675606)) (.node (.leaf 14717120) (.leaf 14758634))) (.node (.node (.leaf 14800148) (.leaf 14841662)) (.node (.leaf 14883176) (.leaf 14924690)))) (.node (.node (.node (.leaf 14966204) (.leaf 15007718)) (.node (.leaf 15049232) (.leaf 15090746))) (.node (.node (.leaf 15132260) (.leaf 15173774)) (.node (.leaf 15215288) (.leaf 15256802)))))) (.node (.node (.node (.node (.node (.leaf 15298316) (.leaf 15339830)) (.node (.leaf 15381344) (.leaf 15422858))) (.node (.node (.leaf 15464372) (.leaf 15505886)) (.node (.leaf 15547400) (.leaf 15588914)))) (.node (.node (.node (.leaf 15630428) (.leaf 15671942)) (.node (.leaf 15713456) (.leaf 15754970))) (.node (.node (.leaf 15796484) (.leaf 15837998)) (.node (.leaf 15879512) (.leaf 15921026))))) (.node (.node (.node (.node (.leaf 15962540) (.leaf 16004054)) (.node (.leaf 16045568) (.leaf 16087082))) (.node (.node (.leaf 16128596) (.leaf 16170110)) (.node (.leaf 16211624) (.leaf 16253138)))) (.node (.node (.node (.leaf 16294652) (.leaf 16336166)) (.node (.leaf 16377680) (.leaf 16419194))) (.node (.node (.leaf 16460708) (.leaf 16502222)) (.node (.leaf 16543736) (.leaf 16585250))))))) (.node (.node (.node (.node (.node (.node (.leaf 16626764) (.leaf 16668278)) (.node (.leaf 16709792) (.leaf 16751306))) (.node (.node (.leaf 16792820) (.leaf 16834334)) (.node (.leaf 16875848) (.leaf 16917362)))) (.node (.node (.node (.leaf 16958876) (.leaf 17000390)) (.node (.leaf 17041904) (.leaf 17083418))) (.node (.node (.leaf 17124932) (.leaf 17166446)) (.node (.leaf 17207960) (.leaf 17249474))))) (.node (.node (.node (.node (.leaf 17290988) (.leaf 17332502)) (.node (.leaf 17374016) (.leaf 17415530))) (.node (.node (.leaf 17457044) (.leaf 17498558)) (.node (.leaf 17540072) (.leaf 17581586)))) (.node (.node (.node (.leaf 17623100) (.leaf 17664614)) (.node (.leaf 17706128) (.leaf 17747642))) (.node (.node (.leaf 17789156) (.leaf 17830670)) (.node (.leaf 17872184) (.leaf 17913698)))))) (.node (.node (.node (.node (.node (.leaf 17955212) (.leaf 17996726)) (.node (.leaf 18038240) (.leaf 18079754))) (.node (.node (.leaf 18121268) (.leaf 18162782)) (.node (.leaf 18204296) (.leaf 18245810)))) (.node (.node (.node (.leaf 18287324) (.leaf 18328838)) (.node (.leaf 18370352) (.leaf 18411866))) (.node (.node (.leaf 18453380) (.leaf 18494894)) (.node (.leaf 18536408) (.leaf 18577922))))) (.node (.node (.node (.node (.leaf 18619436) (.leaf 18660950)) (.node (.leaf 18702464) (.leaf 18743978))) (.node (.node (.leaf 18785492) (.leaf 18827006)) (.node (.leaf 18868520) (.leaf 18910034)))) (.node (.node (.node (.leaf 18951548) (.leaf 18993062)) (.node (.leaf 19034576) (.leaf 19076090))) (.node (.node (.leaf 19117604) (.leaf 19159118)) (.node (.leaf 19200632) (.leaf 19242146))))))))))
private def pT_g5_2_6 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24530) (.leaf 27336))) (.node (.node (.leaf 30373) (.leaf 33654)) (.node (.leaf 37189) (.leaf 40991)))) (.node (.node (.node (.leaf 45070) (.leaf 49440)) (.node (.leaf 54110) (.leaf 59094))) (.node (.node (.leaf 64402) (.leaf 70047)) (.node (.leaf 76039) (.leaf 82392))))) (.node (.node (.node (.node (.leaf 89115) (.leaf 96222)) (.node (.leaf 103723) (.leaf 111631))) (.node (.node (.leaf 119956) (.leaf 128712)) (.node (.leaf 137908) (.leaf 147558)))) (.node (.node (.node (.leaf 157672) (.leaf 168263)) (.node (.leaf 179341) (.leaf 190920))) (.node (.node (.leaf 203009) (.leaf 215622)) (.node (.leaf 228769) (.leaf 242463))))))) (.node (.node (.node (.node (.node (.node (.leaf 256714) (.leaf 271536)) (.node (.leaf 286938) (.leaf 302934))) (.node (.node (.leaf 319534) (.leaf 336751)) (.node (.leaf 354595) (.leaf 373080)))) (.node (.node (.node (.leaf 392215) (.leaf 412014)) (.node (.leaf 432487) (.leaf 453647))) (.node (.node (.leaf 475504) (.leaf 498072)) (.node (.leaf 521360) (.leaf 545382))))) (.node (.node (.node (.node (.leaf 570148) (.leaf 595671)) (.node (.leaf 621961) (.leaf 649032))) (.node (.node (.leaf 676893) (.leaf 705558)) (.node (.leaf 735037) (.leaf 765343)))) (.node (.node (.node (.leaf 796486) (.leaf 828480)) (.node (.leaf 861334) (.leaf 895062))) (.node (.node (.leaf 929674) (.leaf 965183)) (.node (.leaf 1001599) (.leaf 1038936)))))) (.node (.node (.node (.node (.node (.leaf 1077203) (.leaf 1116414)) (.node (.leaf 1156579) (.leaf 1197711))) (.node (.node (.leaf 1239820) (.leaf 1282919)) (.node (.leaf 1327018) (.leaf 1372129)))) (.node (.node (.node (.leaf 1418263) (.leaf 1465431)) (.node (.leaf 1513644) (.leaf 1562913))) (.node (.node (.leaf 1613248) (.leaf 1664659)) (.node (.leaf 1717156) (.leaf 1770748))))) (.node (.node (.node (.node (.leaf 1825444) (.leaf 1881253)) (.node (.leaf 1938183) (.leaf 1996242))) (.node (.node (.leaf 2055438) (.leaf 2115778)) (.node (.leaf 2177269) (.leaf 2239918)))) (.node (.node (.node (.leaf 2303731) (.leaf 2368714)) (.node (.leaf 2434873) (.leaf 2502213))) (.node (.node (.leaf 2570739) (.leaf 2640456)) (.node (.leaf 2711368) (.leaf 2783479)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2856793) (.leaf 2931313)) (.node (.leaf 3007042) (.leaf 3083983))) (.node (.node (.leaf 3162138) (.leaf 3241509)) (.node (.leaf 3322098) (.leaf 3403906)))) (.node (.node (.node (.leaf 3486934) (.leaf 3571183)) (.node (.leaf 3656653) (.leaf 3743344))) (.node (.node (.leaf 3831256) (.leaf 3920389)) (.node (.leaf 4010743) (.leaf 4102318))))) (.node (.node (.node (.node (.leaf 4195114) (.leaf 4289131)) (.node (.leaf 4384369) (.leaf 4480828))) (.node (.node (.leaf 4578508) (.leaf 4677409)) (.node (.leaf 4777531) (.leaf 4878874)))) (.node (.node (.node (.leaf 4981438) (.leaf 5085223)) (.node (.leaf 5190229) (.leaf 5296456))) (.node (.node (.leaf 5403904) (.leaf 5512573)) (.node (.leaf 5622463) (.leaf 5733574)))))) (.node (.node (.node (.node (.node (.leaf 5845906) (.leaf 5959459)) (.node (.leaf 6074233) (.leaf 6190228))) (.node (.node (.leaf 6307444) (.leaf 6425881)) (.node (.leaf 6545539) (.leaf 6666418)))) (.node (.node (.node (.leaf 6788518) (.leaf 6911839)) (.node (.leaf 7036381) (.leaf 7162144))) (.node (.node (.leaf 7289128) (.leaf 7417333)) (.node (.leaf 7546759) (.leaf 7677406))))) (.node (.node (.node (.node (.leaf 7809274) (.leaf 7942363)) (.node (.leaf 8076673) (.leaf 8212204))) (.node (.node (.leaf 8348956) (.leaf 8486929)) (.node (.leaf 8626123) (.leaf 8766538)))) (.node (.node (.node (.leaf 8908174) (.leaf 9051031)) (.node (.leaf 9195109) (.leaf 9340408))) (.node (.node (.leaf 9486928) (.leaf 9634669)) (.node (.leaf 9783631) (.leaf 9933814))))))) (.node (.node (.node (.node (.node (.node (.leaf 10085218) (.leaf 10237843)) (.node (.leaf 10391689) (.leaf 10546756))) (.node (.node (.leaf 10703044) (.leaf 10860553)) (.node (.leaf 11019283) (.leaf 11179234)))) (.node (.node (.node (.leaf 11340406) (.leaf 11502799)) (.node (.leaf 11666413) (.leaf 11831248))) (.node (.node (.leaf 11997304) (.leaf 12164581)) (.node (.leaf 12333079) (.leaf 12502798))))) (.node (.node (.node (.node (.leaf 12673738) (.leaf 12845899)) (.node (.leaf 13019281) (.leaf 13193884))) (.node (.node (.leaf 13369708) (.leaf 13546753)) (.node (.leaf 13725019) (.leaf 13904506)))) (.node (.node (.node (.leaf 14085214) (.leaf 14267143)) (.node (.leaf 14450293) (.leaf 14634664))) (.node (.node (.leaf 14820256) (.leaf 15007069)) (.node (.leaf 15195103) (.leaf 15384358)))))) (.node (.node (.node (.node (.node (.leaf 15574834) (.leaf 15766531)) (.node (.leaf 15959449) (.leaf 16153588))) (.node (.node (.leaf 16348948) (.leaf 16545529)) (.node (.leaf 16743331) (.leaf 16942354)))) (.node (.node (.node (.leaf 17142598) (.leaf 17344063)) (.node (.leaf 17546749) (.leaf 17750656))) (.node (.node (.leaf 17955784) (.leaf 18162133)) (.node (.leaf 18369703) (.leaf 18578494))))) (.node (.node (.node (.node (.leaf 18788506) (.leaf 18999739)) (.node (.leaf 19212193) (.leaf 19425868))) (.node (.node (.leaf 19640764) (.leaf 19856881)) (.node (.leaf 20074219) (.leaf 20292778)))) (.node (.node (.node (.leaf 20512558) (.leaf 20733559)) (.node (.leaf 20955781) (.leaf 21179224))) (.node (.node (.leaf 21403888) (.leaf 21629773)) (.node (.leaf 21856879) (.leaf 22085206))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 22314754) (.leaf 22545523)) (.node (.leaf 22777513) (.leaf 23010724))) (.node (.node (.leaf 23245156) (.leaf 23480809)) (.node (.leaf 23717683) (.leaf 23955778)))) (.node (.node (.node (.leaf 24195094) (.leaf 24435631)) (.node (.leaf 24677389) (.leaf 24920368))) (.node (.node (.leaf 25164568) (.leaf 25409989)) (.node (.leaf 25656631) (.leaf 25904494))))) (.node (.node (.node (.node (.leaf 26153578) (.leaf 26403883)) (.node (.leaf 26655409) (.leaf 26908156))) (.node (.node (.leaf 27162124) (.leaf 27417313)) (.node (.leaf 27673723) (.leaf 27931354)))) (.node (.node (.node (.leaf 28190206) (.leaf 28450279)) (.node (.leaf 28711573) (.leaf 28974088))) (.node (.node (.leaf 29237824) (.leaf 29502781)) (.node (.leaf 29768959) (.leaf 30036358)))))) (.node (.node (.node (.node (.node (.leaf 30304978) (.leaf 30574819)) (.node (.leaf 30845881) (.leaf 31118164))) (.node (.node (.leaf 31391668) (.leaf 31666393)) (.node (.leaf 31942339) (.leaf 32219506)))) (.node (.node (.node (.leaf 32497894) (.leaf 32777503)) (.node (.leaf 33058333) (.leaf 33340384))) (.node (.node (.leaf 33623656) (.leaf 33908149)) (.node (.leaf 34193863) (.leaf 34480798))))) (.node (.node (.node (.node (.leaf 34768954) (.leaf 35058331)) (.node (.leaf 35348929) (.leaf 35640748))) (.node (.node (.leaf 35933788) (.leaf 36228049)) (.node (.leaf 36523531) (.leaf 36820234)))) (.node (.node (.node (.leaf 37118158) (.leaf 37417303)) (.node (.leaf 37717669) (.leaf 38019256))) (.node (.node (.leaf 38322064) (.leaf 38626093)) (.node (.leaf 38931343) (.leaf 39237814))))))) (.node (.node (.node (.node (.node (.node (.leaf 39545506) (.leaf 39854419)) (.node (.leaf 40164553) (.leaf 40475908))) (.node (.node (.leaf 40788484) (.leaf 41102281)) (.node (.leaf 41417299) (.leaf 41733538)))) (.node (.node (.node (.leaf 42050998) (.leaf 42369679)) (.node (.leaf 42689581) (.leaf 43010704))) (.node (.node (.leaf 43333048) (.leaf 43656613)) (.node (.leaf 43981399) (.leaf 44307406))))) (.node (.node (.node (.node (.leaf 44634634) (.leaf 44963083)) (.node (.leaf 45292753) (.leaf 45623644))) (.node (.node (.leaf 45955756) (.leaf 46289089)) (.node (.leaf 46623643) (.leaf 46959418)))) (.node (.node (.node (.leaf 47296414) (.leaf 47634631)) (.node (.leaf 47974069) (.leaf 48314728))) (.node (.node (.leaf 48656608) (.leaf 48999709)) (.node (.leaf 49344031) (.leaf 49689574)))))) (.node (.node (.node (.node (.node (.leaf 50036338) (.leaf 50384323)) (.node (.leaf 50733529) (.leaf 51083956))) (.node (.node (.leaf 51435604) (.leaf 51788473)) (.node (.leaf 52142563) (.leaf 52497874)))) (.node (.node (.node (.leaf 52854406) (.leaf 53212159)) (.node (.leaf 53571133) (.leaf 53931328))) (.node (.node (.leaf 54292744) (.leaf 54655381)) (.node (.leaf 55019239) (.leaf 55384318))))) (.node (.node (.node (.node (.leaf 55750618) (.leaf 56118139)) (.node (.leaf 56486881) (.leaf 56856844))) (.node (.node (.leaf 57228028) (.leaf 57600433)) (.node (.leaf 57974059) (.leaf 58348906)))) (.node (.node (.node (.leaf 58724974) (.leaf 59102263)) (.node (.leaf 59480773) (.leaf 59860504))) (.node (.node (.leaf 60241456) (.leaf 60623629)) (.node (.leaf 61007023) (.leaf 61391638)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 61777474) (.leaf 62164531)) (.node (.leaf 62552809) (.leaf 62942308))) (.node (.node (.leaf 63333028) (.leaf 63724969)) (.node (.leaf 64118131) (.leaf 64512514)))) (.node (.node (.node (.leaf 64908118) (.leaf 65304943)) (.node (.leaf 65702989) (.leaf 66102256))) (.node (.node (.leaf 66502744) (.leaf 66904453)) (.node (.leaf 67307383) (.leaf 67711534))))) (.node (.node (.node (.node (.leaf 68116906) (.leaf 68523499)) (.node (.leaf 68931313) (.leaf 69340348))) (.node (.node (.leaf 69750604) (.leaf 70162081)) (.node (.leaf 70574779) (.leaf 70988698)))) (.node (.node (.node (.leaf 71403838) (.leaf 71820199)) (.node (.leaf 72237781) (.leaf 72656584))) (.node (.node (.leaf 73076608) (.leaf 73497853)) (.node (.leaf 73920319) (.leaf 74344006)))))) (.node (.node (.node (.node (.node (.leaf 74768914) (.leaf 75195043)) (.node (.leaf 75622393) (.leaf 76050964))) (.node (.node (.leaf 76480756) (.leaf 76911769)) (.node (.leaf 77344003) (.leaf 77777458)))) (.node (.node (.node (.leaf 78212134) (.leaf 78648031)) (.node (.leaf 79085149) (.leaf 79523488))) (.node (.node (.leaf 79963048) (.leaf 80403829)) (.node (.leaf 80845831) (.leaf 81289054))))) (.node (.node (.node (.node (.leaf 81733498) (.leaf 82179163)) (.node (.leaf 82626049) (.leaf 83074156))) (.node (.node (.leaf 83523484) (.leaf 83974033)) (.node (.leaf 84425803) (.leaf 84878794)))) (.node (.node (.node (.leaf 85333006) (.leaf 85788439)) (.node (.leaf 86245093) (.leaf 86702968))) (.node (.node (.leaf 87162064) (.leaf 87622381)) (.node (.leaf 88083919) (.leaf 88546678))))))) (.node (.node (.node (.node (.node (.node (.leaf 89010658) (.leaf 89475859)) (.node (.leaf 89942281) (.leaf 90409924))) (.node (.node (.leaf 90878788) (.leaf 91348873)) (.node (.leaf 91820179) (.leaf 92292706)))) (.node (.node (.node (.leaf 92766454) (.leaf 93241423)) (.node (.leaf 93717613) (.leaf 94195024))) (.node (.node (.leaf 94673656) (.leaf 95153509)) (.node (.leaf 95634583) (.leaf 96116878))))) (.node (.node (.node (.node (.leaf 96600394) (.leaf 97085131)) (.node (.leaf 97571089) (.leaf 98058268))) (.node (.node (.leaf 98546668) (.leaf 99036289)) (.node (.leaf 99527131) (.leaf 100019194)))) (.node (.node (.node (.leaf 100512478) (.leaf 101006983)) (.node (.leaf 101502709) (.leaf 101999656))) (.node (.node (.leaf 102497824) (.leaf 102997213)) (.node (.leaf 103497823) (.leaf 103999654)))))) (.node (.node (.node (.node (.node (.leaf 104502706) (.leaf 105006979)) (.node (.leaf 105512473) (.leaf 106019188))) (.node (.node (.leaf 106527124) (.leaf 107036281)) (.node (.leaf 107546659) (.leaf 108058258)))) (.node (.node (.node (.leaf 108571078) (.leaf 109085119)) (.node (.leaf 109600381) (.leaf 110116864))) (.node (.node (.leaf 110634568) (.leaf 111153493)) (.node (.leaf 111673639) (.leaf 112195006))))) (.node (.node (.node (.node (.leaf 112717594) (.leaf 113241403)) (.node (.leaf 113766433) (.leaf 114292684))) (.node (.node (.leaf 114820156) (.leaf 115348849)) (.node (.leaf 115878763) (.leaf 116409898)))) (.node (.node (.node (.leaf 116942254) (.leaf 117475831)) (.node (.leaf 118010629) (.leaf 118546648))) (.node (.node (.leaf 119083888) (.leaf 119622349)) (.node (.leaf 120162031) (.leaf 120702934))))))))))
private theorem hpT_g5_2_6 : buildWUTables 68 32 = (pB_g5_2_6, pT_g5_2_6) := by decide +kernel
private def pTbl_g5_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g5_2_5, pT_g5_2_5)
  | 6 => (pB_g5_2_6, pT_g5_2_6)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g5_2_3_6 : statsWU 243 68 32 = (256410, 35387836, 11313962, 5852434522) := by decide +kernel
private def ivs_g5_2_3 : List AQInterval := [⟨6, 204, 6, 385994, 1028241, 46820716620, 46301920593, 0⟩, ⟨6, 210, 5, 1028242, 1657093, 52276974879, 51859624659, 0⟩, ⟨6, 152, 0, 1657094, 4410000, 0, 0, 0⟩]
private def mask_g5_2_3 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (256410, 35387836, 11313962, 5852434522)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_3 : checkProfileCanon true 3 5 2 ivs_g5_2_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_3) (mask := mask_g5_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_3_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_4_6 : statsWU 242 68 32 = (255189, 35091133, 11258896, 5780335693) := by decide +kernel
private def ivs_g5_2_4 : List AQInterval := [⟨6, 202, 6, 517065, 916590, 45506732871, 44994649320, 0⟩, ⟨6, 205, 5, 916591, 1476498, 48431009565, 48028193118, 0⟩, ⟨6, 166, 0, 1476499, 4410000, 302808000000, 302747892612, 0⟩]
private def mask_g5_2_4 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (255189, 35091133, 11258896, 5780335693)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_4 : checkProfileCanon true 4 5 2 ivs_g5_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_4) (mask := mask_g5_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_4_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_5_6 : statsWU 241 68 32 = (253968, 34795651, 11203830, 5708829049) := by decide +kernel
private def ivs_g5_2_5 : List AQInterval := [⟨6, 209, 6, 648136, 1117636, 28850724729, 28338715020, 0⟩, ⟨6, 213, 5, 1117637, 1757263, 36004988710, 35596359389, 0⟩, ⟨6, 162, 0, 1757264, 4410000, 290598000000, 290540316297, 0⟩]
private def mask_g5_2_5 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (253968, 34795651, 11203830, 5708829049)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_5 : checkProfileCanon true 5 5 2 ivs_g5_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_5) (mask := mask_g5_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_5_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_6_6 : statsWU 240 68 32 = (252747, 34501390, 11148764, 5637912148) := by decide +kernel
private def ivs_g5_2_6 : List AQInterval := [⟨6, 214, 6, 779207, 1275399, 11318732871, 10813435638, 0⟩, ⟨6, 218, 5, 1275400, 1936452, 21352988710, 20947267811, 0⟩, ⟨6, 162, 0, 1936453, 4410000, 288156000000, 288098801034, 0⟩]
private def mask_g5_2_6 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (252747, 34501390, 11148764, 5637912148)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_6 : checkProfileCanon true 6 5 2 ivs_g5_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_6) (mask := mask_g5_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_6_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_7_6 : statsWU 239 68 32 = (251526, 34208350, 11093698, 5567582548) := by decide +kernel
private def ivs_g5_2_7 : List AQInterval := [⟨6, 214, 6, 910278, 1250214, 0, 0, 0⟩, ⟨6, 217, 5, 1250215, 1803696, 39012961121, 38592781879, 0⟩, ⟨6, 193, 2, 1803697, 3463225, 176127619200, 175941480192, 0⟩, ⟨6, 133, 0, 3463226, 4410000, 0, 0, 0⟩]
private def mask_g5_2_7 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (251526, 34208350, 11093698, 5567582548)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_7 : checkProfileCanon true 7 5 2 ivs_g5_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_7) (mask := mask_g5_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_7_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_8_6 : statsWU 238 68 32 = (250305, 33916531, 11038632, 5497837807) := by decide +kernel
private def ivs_g5_2_8 : List AQInterval := [⟨6, 212, 5, 1041349, 1505268, 53294961121, 52871946902, 0⟩, ⟨6, 225, 5, 1505269, 2135329, 8230974879, 7822367790, 0⟩, ⟨6, 166, 0, 2135330, 4410000, 295482000000, 295423346823, 0⟩]
private def mask_g5_2_8 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (250305, 33916531, 11038632, 5497837807)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_8 : checkProfileCanon true 8 5 2 ivs_g5_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_8) (mask := mask_g5_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_8_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_9_6 : statsWU 237 68 32 = (249084, 33625933, 10983566, 5428675483) := by decide +kernel
private def ivs_g5_2_9 : List AQInterval := [⟨6, 220, 5, 1172420, 1754893, 40778940651, 40350284268, 0⟩, ⟨6, 218, 4, 1754894, 2435636, 60225193738, 59893152863, 0⟩, ⟨6, 162, 0, 2435637, 4410000, 280830000000, 280774255245, 0⟩]
private def mask_g5_2_9 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (249084, 33625933, 10983566, 5428675483)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_9 : checkProfileCanon true 9 5 2 ivs_g5_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_9) (mask := mask_g5_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_9_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_10_6 : statsWU 236 68 32 = (247863, 33336556, 10928500, 5360093134) := by decide +kernel
private def ivs_g5_2_10 : List AQInterval := [⟨6, 225, 5, 1303491, 1934062, 26126940651, 25701192690, 0⟩, ⟨6, 224, 4, 1934063, 2691583, 50219182659, 49884729612, 0⟩, ⟨6, 159, 0, 2691584, 4410000, 0, 0, 0⟩]
private def mask_g5_2_10 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (247863, 33336556, 10928500, 5360093134)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_10 : checkProfileCanon true 10 5 2 ivs_g5_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_10) (mask := mask_g5_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_10_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_11_6 : statsWU 235 68 32 = (246642, 33048400, 10873434, 5292088318) := by decide +kernel
private def ivs_g5_2_11 : List AQInterval := [⟨6, 230, 5, 1434562, 2093393, 11474940651, 11052101112, 0⟩, ⟨6, 228, 4, 2093394, 2873680, 38009182659, 37677153297, 0⟩, ⟨6, 159, 0, 2873681, 4410000, 0, 0, 0⟩]
private def mask_g5_2_11 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (246642, 33048400, 10873434, 5292088318)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_11 : checkProfileCanon true 11 5 2 ivs_g5_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_11) (mask := mask_g5_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_11_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_12_6 : statsWU 234 68 32 = (245421, 32761465, 10818368, 5224658593) := by decide +kernel
private def ivs_g5_2_12 : List AQInterval := [⟨6, 225, 5, 1565633, 1936203, 7754974879, 7346462276, 0⟩, ⟨6, 223, 4, 1936204, 2591869, 49023188192, 48691169152, 0⟩, ⟨6, 203, 2, 2591870, 4190788, 150277613601, 150094383015, 0⟩, ⟨6, 135, 0, 4190789, 4410000, 0, 0, 0⟩]
private def mask_g5_2_12 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (245421, 32761465, 10818368, 5224658593)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_12 : checkProfileCanon true 12 5 2 ivs_g5_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_12) (mask := mask_g5_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_12_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_13_6 : statsWU 233 68 32 = (244200, 32475751, 10763302, 5157801517) := by decide +kernel
private def ivs_g5_2_13 : List AQInterval := [⟨6, 230, 5, 1696704, 1869744, 0, 0, 0⟩, ⟨6, 217, 4, 1869745, 2319728, 42727221610, 42409719272, 0⟩, ⟨6, 234, 4, 2319729, 3079043, 27953171636, 27618762259, 0⟩, ⟨6, 162, 0, 3079044, 4410000, 271062000000, 271008194193, 0⟩]
private def mask_g5_2_13 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (244200, 32475751, 10763302, 5157801517)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_13 : checkProfileCanon true 13 5 2 ivs_g5_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_13) (mask := mask_g5_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_13_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_14_5 : statsWU 196 66 29 = (186960, 21295675, 7920930, 2862885515) := by decide +kernel
private def ivs_g5_2_14 : List AQInterval := [⟨5, 197, 4, 1827775, 2458992, 17365371434, 17112383581, 0⟩, ⟨5, 195, 3, 2458993, 3453843, 49575530464, 49379283836, 0⟩, ⟨5, 130, 0, 3453844, 4410000, 0, 0, 0⟩]
private def mask_g5_2_14 (i : Nat) : Bool := (i == 5)
private def pSt_g5_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (186960, 21295675, 7920930, 2862885515)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_14 : checkProfileCanon true 14 5 2 ivs_g5_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_14) (mask := mask_g5_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_5.symm)
    (by intro i hi; unfold mask_g5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_14_5.symm)
    (by decide +kernel)

private theorem hst_g5_2_15_5 : statsWU 195 66 29 = (185820, 21072235, 7871275, 2819091275) := by decide +kernel
private def ivs_g5_2_15 : List AQInterval := [⟨5, 199, 4, 1958846, 2398876, 18547361395, 18290153432, 0⟩, ⟨5, 192, 3, 2398877, 3290223, 45463541911, 45272655974, 0⟩, ⟨5, 137, 0, 3290224, 4410000, 196080000000, 196041078120, 0⟩]
private def mask_g5_2_15 (i : Nat) : Bool := (i == 5)
private def pSt_g5_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (185820, 21072235, 7871275, 2819091275)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_15 : checkProfileCanon true 15 5 2 ivs_g5_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_15) (mask := mask_g5_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_5.symm)
    (by intro i hi; unfold mask_g5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_15_5.symm)
    (by decide +kernel)

private theorem hst_g5_2_16_6 : statsWU 230 68 32 = (240537, 31625935, 10598104, 4960641763) := by decide +kernel
private def ivs_g5_2_16 : List AQInterval := [⟨6, 227, 4, 2089917, 2635879, 36523188192, 36193650402, 0⟩, ⟨6, 241, 4, 2635880, 3360657, 2331177140, 2004038818, 0⟩, ⟨6, 184, 1, 3360658, 4410000, 191733818700, 191623783401, 0⟩]
private def mask_g5_2_16 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (240537, 31625935, 10598104, 4960641763)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_16 : checkProfileCanon true 16 5 2 ivs_g5_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_16) (mask := mask_g5_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_16_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_17_6 : statsWU 229 68 32 = (239316, 31345105, 10543038, 4896050863) := by decide +kernel
private def ivs_g5_2_17 : List AQInterval := [⟨6, 233, 4, 2220988, 2880488, 26291177140, 25959282758, 0⟩, ⟨6, 226, 3, 2880489, 3858530, 55491409920, 55246132998, 0⟩, ⟨6, 159, 0, 3858531, 4410000, 253968000000, 253917587352, 0⟩]
private def mask_g5_2_17 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (239316, 31345105, 10543038, 4896050863)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_17 : checkProfileCanon true 17 5 2 ivs_g5_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_17) (mask := mask_g5_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_17_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_18_6 : statsWU 228 68 32 = (238095, 31065496, 10487972, 4832020402) := by decide +kernel
private def ivs_g5_2_18 : List AQInterval := [⟨6, 238, 4, 2352059, 3080642, 15061171636, 14729321321, 0⟩, ⟨6, 231, 3, 3080643, 4133728, 48523401556, 48276187274, 0⟩, ⟨6, 157, 0, 4133729, 4410000, 0, 0, 0⟩]
private def mask_g5_2_18 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (238095, 31065496, 10487972, 4832020402)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_18 : checkProfileCanon true 18 5 2 ivs_g5_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_18) (mask := mask_g5_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_18_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_19_6 : statsWU 227 68 32 = (236874, 30787108, 10432906, 4768547938) := by decide +kernel
private def ivs_g5_2_19 : List AQInterval := [⟨6, 238, 4, 2483130, 2977752, 14799171636, 14467373328, 0⟩, ⟨6, 227, 3, 2977753, 3829830, 56869405735, 56622193835, 0⟩, ⟨6, 186, 1, 3829831, 4410000, 174997820100, 174891662697, 0⟩]
private def mask_g5_2_19 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (236874, 30787108, 10432906, 4768547938)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_19 : checkProfileCanon true 19 5 2 ivs_g5_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_19) (mask := mask_g5_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_19_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_20_6 : statsWU 226 68 32 = (235653, 30509941, 10377840, 4705631029) := by decide +kernel
private def ivs_g5_2_20 : List AQInterval := [⟨6, 241, 4, 2614201, 3138523, 1649177140, 1322174195, 0⟩, ⟨6, 231, 3, 3138524, 4065064, 48489401556, 48242194023, 0⟩, ⟨6, 169, 0, 4065065, 4410000, 275946000000, 275891224719, 0⟩]
private def mask_g5_2_20 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (235653, 30509941, 10377840, 4705631029)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_20 : checkProfileCanon true 20 5 2 ivs_g5_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_20) (mask := mask_g5_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_20_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_21_5 : statsWU 189 66 29 = (178980, 19755535, 7573345, 2565606575) := by decide +kernel
private def ivs_g5_2_21 : List AQInterval := [⟨5, 203, 3, 2745272, 3713929, 32049522916, 31853758643, 0⟩, ⟨5, 181, 2, 3713930, 4410000, 44041724481, 43923601101, 0⟩]
private def mask_g5_2_21 (i : Nat) : Bool := (i == 5)
private def pSt_g5_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (178980, 19755535, 7573345, 2565606575)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_21 : checkProfileCanon true 21 5 2 ivs_g5_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_21) (mask := mask_g5_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_5.symm)
    (by intro i hi; unfold mask_g5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_21_5.symm)
    (by decide +kernel)

private theorem hst_g5_2_22_5 : statsWU 188 66 29 = (177840, 19540075, 7523690, 2524884635) := by decide +kernel
private def ivs_g5_2_22 : List AQInterval := [⟨5, 207, 3, 2876343, 3937049, 24023519170, 23827860896, 0⟩, ⟨5, 181, 2, 3937050, 4410000, 34015729728, 33901679568, 0⟩]
private def mask_g5_2_22 (i : Nat) : Bool := (i == 5)
private def pSt_g5_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (177840, 19540075, 7523690, 2524884635)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_22 : checkProfileCanon true 22 5 2 ivs_g5_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_22) (mask := mask_g5_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_5.symm)
    (by intro i hi; unfold mask_g5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_22_5.symm)
    (by decide +kernel)

private theorem hst_g5_2_23_5 : statsWU 187 66 29 = (176700, 19325755, 7474035, 2484592475) := by decide +kernel
private def ivs_g5_2_23 : List AQInterval := [⟨5, 211, 3, 3007414, 3973668, 27413504396, 27211307929, 0⟩, ⟨5, 181, 2, 3973669, 4410000, 23991734976, 23881758036, 0⟩]
private def mask_g5_2_23 (i : Nat) : Bool := (i == 5)
private def pSt_g5_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (176700, 19325755, 7474035, 2484592475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_23 : checkProfileCanon true 23 5 2 ivs_g5_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_23) (mask := mask_g5_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_5.symm)
    (by intro i hi; unfold mask_g5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_23_5.symm)
    (by decide +kernel)

private theorem hst_g5_2_24_5 : statsWU 186 66 29 = (175560, 19112575, 7424380, 2444727815) := by decide +kernel
private def ivs_g5_2_24 : List AQInterval := [⟨5, 215, 3, 3138485, 4164484, 19239500760, 19037483340, 0⟩, ⟨5, 181, 2, 4164485, 4410000, 13967740224, 13861836504, 0⟩]
private def mask_g5_2_24 (i : Nat) : Bool := (i == 5)
private def pSt_g5_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (175560, 19112575, 7424380, 2444727815)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_24 : checkProfileCanon true 24 5 2 ivs_g5_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_24) (mask := mask_g5_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_5.symm)
    (by intro i hi; unfold mask_g5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_24_5.symm)
    (by decide +kernel)

private theorem hst_g5_2_25_5 : statsWU 185 66 29 = (174420, 18900535, 7374725, 2405288375) := by decide +kernel
private def ivs_g5_2_25 : List AQInterval := [⟨5, 218, 3, 3269556, 4338484, 10119500760, 9919293660, 0⟩, ⟨5, 165, 1, 4338485, 4410000, 103929861585, 103854280725, 0⟩]
private def mask_g5_2_25 (i : Nat) : Bool := (i == 5)
private def pSt_g5_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (174420, 18900535, 7374725, 2405288375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_25 : checkProfileCanon true 25 5 2 ivs_g5_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_25) (mask := mask_g5_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_5.symm)
    (by intro i hi; unfold mask_g5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_25_5.symm)
    (by decide +kernel)

private theorem hst_g5_2_26_6 : statsWU 220 68 32 = (228327, 28872580, 10047444, 4339659478) := by decide +kernel
private def ivs_g5_2_26 : List AQInterval := [⟨6, 234, 3, 3400627, 4020657, 38379401556, 38134200858, 0⟩, ⟨6, 237, 3, 4020658, 4410000, 0, 0, 0⟩]
private def mask_g5_2_26 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (228327, 28872580, 10047444, 4339659478)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_26 : checkProfileCanon true 26 5 2 ivs_g5_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_26) (mask := mask_g5_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_26_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_27_6 : statsWU 219 68 32 = (227106, 28603960, 9992378, 4280563078) := by decide +kernel
private def ivs_g5_2_27 : List AQInterval := [⟨6, 239, 3, 3531698, 4293770, 31179393220, 30932312330, 0⟩, ⟨6, 212, 2, 4293771, 4410000, 68807638800, 68650584012, 0⟩]
private def mask_g5_2_27 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (227106, 28603960, 9992378, 4280563078)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_27 : checkProfileCanon true 27 5 2 ivs_g5_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_27) (mask := mask_g5_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_27_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_28_6 : statsWU 218 68 32 = (225885, 28336561, 9937312, 4222002697) := by decide +kernel
private def ivs_g5_2_28 : List AQInterval := [⟨6, 241, 3, 3662769, 4410000, 20133397384, 19890162233, 0⟩]
private def mask_g5_2_28 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (225885, 28336561, 9937312, 4222002697)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_28 : checkProfileCanon true 28 5 2 ivs_g5_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_28) (mask := mask_g5_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_28_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_29_6 : statsWU 217 68 32 = (224664, 28070383, 9882246, 4163975893) := by decide +kernel
private def ivs_g5_2_29 : List AQInterval := [⟨6, 239, 3, 3793840, 4410000, 3807418304, 3575729104, 0⟩]
private def mask_g5_2_29 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (224664, 28070383, 9882246, 4163975893)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_29 : checkProfileCanon true 29 5 2 ivs_g5_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_29) (mask := mask_g5_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_29_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_30_6 : statsWU 216 68 32 = (223443, 27805426, 9827180, 4106480224) := by decide +kernel
private def ivs_g5_2_30 : List AQInterval := [⟨6, 241, 3, 3924911, 4410000, 6375409920, 6139882524, 0⟩]
private def mask_g5_2_30 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (223443, 27805426, 9827180, 4106480224)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_30 : checkProfileCanon true 30 5 2 ivs_g5_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_30) (mask := mask_g5_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_30_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_31_6 : statsWU 215 68 32 = (222222, 27541690, 9772114, 4049513248) := by decide +kernel
private def ivs_g5_2_31 : List AQInterval := [⟨6, 241, 3, 4055982, 4410000, 0, 0, 0⟩]
private def mask_g5_2_31 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (222222, 27541690, 9772114, 4049513248)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_31 : checkProfileCanon true 31 5 2 ivs_g5_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_31) (mask := mask_g5_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_31_6.symm)
    (by decide +kernel)

private theorem hst_g5_2_32_6 : statsWU 214 68 32 = (221001, 27279175, 9717048, 3993072523) := by decide +kernel
private def ivs_g5_2_32 : List AQInterval := [⟨6, 243, 3, 4187053, 4410000, 0, 0, 0⟩]
private def mask_g5_2_32 (i : Nat) : Bool := (i == 6)
private def pSt_g5_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (221001, 27279175, 9717048, 3993072523)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_32 : checkProfileCanon true 32 5 2 ivs_g5_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_32) (mask := mask_g5_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_6.symm)
    (by intro i hi; unfold mask_g5_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_32_6.symm)
    (by decide +kernel)

theorem groupHi_5_2_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 5 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_g5_2_3, hpr_g5_2_3⟩
  | 4 => exact ⟨ivs_g5_2_4, hpr_g5_2_4⟩
  | 5 => exact ⟨ivs_g5_2_5, hpr_g5_2_5⟩
  | 6 => exact ⟨ivs_g5_2_6, hpr_g5_2_6⟩
  | 7 => exact ⟨ivs_g5_2_7, hpr_g5_2_7⟩
  | 8 => exact ⟨ivs_g5_2_8, hpr_g5_2_8⟩
  | 9 => exact ⟨ivs_g5_2_9, hpr_g5_2_9⟩
  | 10 => exact ⟨ivs_g5_2_10, hpr_g5_2_10⟩
  | 11 => exact ⟨ivs_g5_2_11, hpr_g5_2_11⟩
  | 12 => exact ⟨ivs_g5_2_12, hpr_g5_2_12⟩
  | 13 => exact ⟨ivs_g5_2_13, hpr_g5_2_13⟩
  | 14 => exact ⟨ivs_g5_2_14, hpr_g5_2_14⟩
  | 15 => exact ⟨ivs_g5_2_15, hpr_g5_2_15⟩
  | 16 => exact ⟨ivs_g5_2_16, hpr_g5_2_16⟩
  | 17 => exact ⟨ivs_g5_2_17, hpr_g5_2_17⟩
  | 18 => exact ⟨ivs_g5_2_18, hpr_g5_2_18⟩
  | 19 => exact ⟨ivs_g5_2_19, hpr_g5_2_19⟩
  | 20 => exact ⟨ivs_g5_2_20, hpr_g5_2_20⟩
  | 21 => exact ⟨ivs_g5_2_21, hpr_g5_2_21⟩
  | 22 => exact ⟨ivs_g5_2_22, hpr_g5_2_22⟩
  | 23 => exact ⟨ivs_g5_2_23, hpr_g5_2_23⟩
  | 24 => exact ⟨ivs_g5_2_24, hpr_g5_2_24⟩
  | 25 => exact ⟨ivs_g5_2_25, hpr_g5_2_25⟩
  | 26 => exact ⟨ivs_g5_2_26, hpr_g5_2_26⟩
  | 27 => exact ⟨ivs_g5_2_27, hpr_g5_2_27⟩
  | 28 => exact ⟨ivs_g5_2_28, hpr_g5_2_28⟩
  | 29 => exact ⟨ivs_g5_2_29, hpr_g5_2_29⟩
  | 30 => exact ⟨ivs_g5_2_30, hpr_g5_2_30⟩
  | 31 => exact ⟨ivs_g5_2_31, hpr_g5_2_31⟩
  | 32 => exact ⟨ivs_g5_2_32, hpr_g5_2_32⟩
  | _ + 33 => omega

private def pB_g6_2_6 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1187)) (.node (.leaf 2405) (.leaf 3656))) (.node (.node (.leaf 6088) (.leaf 8581)) (.node (.leaf 11136) (.leaf 14864)))) (.node (.node (.node (.leaf 18680) (.leaf 22584)) (.node (.leaf 27650) (.leaf 32828))) (.node (.node (.leaf 38117) (.leaf 44554)) (.node (.leaf 51124) (.leaf 57825))))) (.node (.node (.node (.node (.leaf 65657) (.leaf 73640)) (.node (.leaf 81771) (.leaf 91013))) (.node (.node (.leaf 100421) (.leaf 109991)) (.node (.leaf 120649) (.leaf 131485)))) (.node (.node (.node (.leaf 142494) (.leaf 154565)) (.node (.leaf 166823) (.leaf 179262))) (.node (.node (.leaf 192734) (.leaf 206399)) (.node (.leaf 220250) (.leaf 235102)))))) (.node (.node (.node (.node (.node (.leaf 250150) (.leaf 265386)) (.node (.leaf 281589) (.leaf 297989))) (.node (.node (.leaf 314579) (.leaf 332100)) (.node (.leaf 349820) (.leaf 367729)))) (.node (.node (.node (.leaf 386535) (.leaf 405539)) (.node (.leaf 424734) (.leaf 444789))) (.node (.node (.leaf 465044) (.leaf 485489)) (.node (.leaf 506760) (.leaf 528230))))) (.node (.node (.node (.node (.leaf 549892) (.leaf 572343)) (.node (.leaf 594995) (.leaf 617838))) (.node (.node (.leaf 641436) (.leaf 665234)) (.node (.leaf 689225) (.leaf 713934)))) (.node (.node (.node (.leaf 738845) (.leaf 763948)) (.node (.leaf 789735) (.leaf 815723))) (.node (.node (.leaf 841905) (.leaf 868734)) (.node (.leaf 895766) (.leaf 922991))))))) (.node (.node (.node (.node (.node (.node (.leaf 950829) (.leaf 978869)) (.node (.leaf 1007104) (.leaf 1035915))) (.node (.node (.leaf 1064930) (.leaf 1094139)) (.node (.leaf 1123890) (.leaf 1153844)))) (.node (.node (.node (.leaf 1183994) (.leaf 1214649)) (.node (.leaf 1245509) (.leaf 1276564))) (.node (.node (.leaf 1308090) (.leaf 1339820)) (.node (.leaf 1371747) (.leaf 1404108))))) (.node (.node (.node (.node (.leaf 1436675) (.leaf 1469438)) (.node (.leaf 1502601) (.leaf 1535969))) (.node (.node (.leaf 1569535) (.leaf 1603464)) (.node (.leaf 1637600) (.leaf 1671933)))) (.node (.node (.node (.leaf 1706595) (.leaf 1741463)) (.node (.leaf 1776530) (.leaf 1811889))) (.node (.node (.leaf 1847456) (.leaf 1883221)) (.node (.leaf 1919244) (.leaf 1955474)))))) (.node (.node (.node (.node (.node (.leaf 1991904) (.leaf 2028555)) (.node (.leaf 2065415) (.leaf 2102474))) (.node (.node (.leaf 2139720) (.leaf 2177175)) (.node (.leaf 2214795) (.leaf 2252602)))) (.node (.node (.node (.leaf 2290585) (.leaf 2328733)) (.node (.leaf 2367036) (.leaf 2405484))) (.node (.node (.leaf 2444067) (.leaf 2482776)) (.node (.leaf 2521602) (.leaf 2560536))))) (.node (.node (.node (.node (.leaf 2599570) (.leaf 2638696)) (.node (.leaf 2677906) (.leaf 2717193))) (.node (.node (.leaf 2756550) (.leaf 2795970)) (.node (.leaf 2835447) (.leaf 2874975)))) (.node (.node (.node (.leaf 2914548) (.leaf 2954161)) (.node (.leaf 2993809) (.leaf 3033487))) (.node (.node (.leaf 3073191) (.leaf 3112917)) (.node (.leaf 3152661) (.leaf 3192420)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3232191) (.leaf 3271971)) (.node (.leaf 3311758) (.leaf 3351550))) (.node (.node (.leaf 3391345) (.leaf 3431142)) (.node (.leaf 3470940) (.leaf 3510738)))) (.node (.node (.node (.leaf 3550536) (.leaf 3590334)) (.node (.leaf 3630132) (.leaf 3669930))) (.node (.node (.leaf 3709728) (.leaf 3749526)) (.node (.leaf 3789324) (.leaf 3829122))))) (.node (.node (.node (.node (.leaf 3868920) (.leaf 3908718)) (.node (.leaf 3948516) (.leaf 3988314))) (.node (.node (.leaf 4028112) (.leaf 4067910)) (.node (.leaf 4107708) (.leaf 4147506)))) (.node (.node (.node (.leaf 4187304) (.leaf 4227102)) (.node (.leaf 4266900) (.leaf 4306698))) (.node (.node (.leaf 4346496) (.leaf 4386294)) (.node (.leaf 4426092) (.leaf 4465890)))))) (.node (.node (.node (.node (.node (.leaf 4505688) (.leaf 4545486)) (.node (.leaf 4585284) (.leaf 4625082))) (.node (.node (.leaf 4664880) (.leaf 4704678)) (.node (.leaf 4744476) (.leaf 4784274)))) (.node (.node (.node (.leaf 4824072) (.leaf 4863870)) (.node (.leaf 4903668) (.leaf 4943466))) (.node (.node (.leaf 4983264) (.leaf 5023062)) (.node (.leaf 5062860) (.leaf 5102658))))) (.node (.node (.node (.node (.leaf 5142456) (.leaf 5182254)) (.node (.leaf 5222052) (.leaf 5261850))) (.node (.node (.leaf 5301648) (.leaf 5341446)) (.node (.leaf 5381244) (.leaf 5421042)))) (.node (.node (.node (.leaf 5460840) (.leaf 5500638)) (.node (.leaf 5540436) (.leaf 5580234))) (.node (.node (.leaf 5620032) (.leaf 5659830)) (.node (.leaf 5699628) (.leaf 5739426))))))) (.node (.node (.node (.node (.node (.node (.leaf 5779224) (.leaf 5819022)) (.node (.leaf 5858820) (.leaf 5898618))) (.node (.node (.leaf 5938416) (.leaf 5978214)) (.node (.leaf 6018012) (.leaf 6057810)))) (.node (.node (.node (.leaf 6097608) (.leaf 6137406)) (.node (.leaf 6177204) (.leaf 6217002))) (.node (.node (.leaf 6256800) (.leaf 6296598)) (.node (.leaf 6336396) (.leaf 6376194))))) (.node (.node (.node (.node (.leaf 6415992) (.leaf 6455790)) (.node (.leaf 6495588) (.leaf 6535386))) (.node (.node (.leaf 6575184) (.leaf 6614982)) (.node (.leaf 6654780) (.leaf 6694578)))) (.node (.node (.node (.leaf 6734376) (.leaf 6774174)) (.node (.leaf 6813972) (.leaf 6853770))) (.node (.node (.leaf 6893568) (.leaf 6933366)) (.node (.leaf 6973164) (.leaf 7012962)))))) (.node (.node (.node (.node (.node (.leaf 7052760) (.leaf 7092558)) (.node (.leaf 7132356) (.leaf 7172154))) (.node (.node (.leaf 7211952) (.leaf 7251750)) (.node (.leaf 7291548) (.leaf 7331346)))) (.node (.node (.node (.leaf 7371144) (.leaf 7410942)) (.node (.leaf 7450740) (.leaf 7490538))) (.node (.node (.leaf 7530336) (.leaf 7570134)) (.node (.leaf 7609932) (.leaf 7649730))))) (.node (.node (.node (.node (.leaf 7689528) (.leaf 7729326)) (.node (.leaf 7769124) (.leaf 7808922))) (.node (.node (.leaf 7848720) (.leaf 7888518)) (.node (.leaf 7928316) (.leaf 7968114)))) (.node (.node (.node (.leaf 8007912) (.leaf 8047710)) (.node (.leaf 8087508) (.leaf 8127306))) (.node (.node (.leaf 8167104) (.leaf 8206902)) (.node (.leaf 8246700) (.leaf 8286498))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 8326296) (.leaf 8366094)) (.node (.leaf 8405892) (.leaf 8445690))) (.node (.node (.leaf 8485488) (.leaf 8525286)) (.node (.leaf 8565084) (.leaf 8604882)))) (.node (.node (.node (.leaf 8644680) (.leaf 8684478)) (.node (.leaf 8724276) (.leaf 8764074))) (.node (.node (.leaf 8803872) (.leaf 8843670)) (.node (.leaf 8883468) (.leaf 8923266))))) (.node (.node (.node (.node (.leaf 8963064) (.leaf 9002862)) (.node (.leaf 9042660) (.leaf 9082458))) (.node (.node (.leaf 9122256) (.leaf 9162054)) (.node (.leaf 9201852) (.leaf 9241650)))) (.node (.node (.node (.leaf 9281448) (.leaf 9321246)) (.node (.leaf 9361044) (.leaf 9400842))) (.node (.node (.leaf 9440640) (.leaf 9480438)) (.node (.leaf 9520236) (.leaf 9560034)))))) (.node (.node (.node (.node (.node (.leaf 9599832) (.leaf 9639630)) (.node (.leaf 9679428) (.leaf 9719226))) (.node (.node (.leaf 9759024) (.leaf 9798822)) (.node (.leaf 9838620) (.leaf 9878418)))) (.node (.node (.node (.leaf 9918216) (.leaf 9958014)) (.node (.leaf 9997812) (.leaf 10037610))) (.node (.node (.leaf 10077408) (.leaf 10117206)) (.node (.leaf 10157004) (.leaf 10196802))))) (.node (.node (.node (.node (.leaf 10236600) (.leaf 10276398)) (.node (.leaf 10316196) (.leaf 10355994))) (.node (.node (.leaf 10395792) (.leaf 10435590)) (.node (.leaf 10475388) (.leaf 10515186)))) (.node (.node (.node (.leaf 10554984) (.leaf 10594782)) (.node (.leaf 10634580) (.leaf 10674378))) (.node (.node (.leaf 10714176) (.leaf 10753974)) (.node (.leaf 10793772) (.leaf 10833570))))))) (.node (.node (.node (.node (.node (.node (.leaf 10873368) (.leaf 10913166)) (.node (.leaf 10952964) (.leaf 10992762))) (.node (.node (.leaf 11032560) (.leaf 11072358)) (.node (.leaf 11112156) (.leaf 11151954)))) (.node (.node (.node (.leaf 11191752) (.leaf 11231550)) (.node (.leaf 11271348) (.leaf 11311146))) (.node (.node (.leaf 11350944) (.leaf 11390742)) (.node (.leaf 11430540) (.leaf 11470338))))) (.node (.node (.node (.node (.leaf 11510136) (.leaf 11549934)) (.node (.leaf 11589732) (.leaf 11629530))) (.node (.node (.leaf 11669328) (.leaf 11709126)) (.node (.leaf 11748924) (.leaf 11788722)))) (.node (.node (.node (.leaf 11828520) (.leaf 11868318)) (.node (.leaf 11908116) (.leaf 11947914))) (.node (.node (.leaf 11987712) (.leaf 12027510)) (.node (.leaf 12067308) (.leaf 12107106)))))) (.node (.node (.node (.node (.node (.leaf 12146904) (.leaf 12186702)) (.node (.leaf 12226500) (.leaf 12266298))) (.node (.node (.leaf 12306096) (.leaf 12345894)) (.node (.leaf 12385692) (.leaf 12425490)))) (.node (.node (.node (.leaf 12465288) (.leaf 12505086)) (.node (.leaf 12544884) (.leaf 12584682))) (.node (.node (.leaf 12624480) (.leaf 12664278)) (.node (.leaf 12704076) (.leaf 12743874))))) (.node (.node (.node (.node (.leaf 12783672) (.leaf 12823470)) (.node (.leaf 12863268) (.leaf 12903066))) (.node (.node (.leaf 12942864) (.leaf 12982662)) (.node (.leaf 13022460) (.leaf 13062258)))) (.node (.node (.node (.leaf 13102056) (.leaf 13141854)) (.node (.leaf 13181652) (.leaf 13221450))) (.node (.node (.leaf 13261248) (.leaf 13301046)) (.node (.leaf 13340844) (.leaf 13380642)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 13420440) (.leaf 13460238)) (.node (.leaf 13500036) (.leaf 13539834))) (.node (.node (.leaf 13579632) (.leaf 13619430)) (.node (.leaf 13659228) (.leaf 13699026)))) (.node (.node (.node (.leaf 13738824) (.leaf 13778622)) (.node (.leaf 13818420) (.leaf 13858218))) (.node (.node (.leaf 13898016) (.leaf 13937814)) (.node (.leaf 13977612) (.leaf 14017410))))) (.node (.node (.node (.node (.leaf 14057208) (.leaf 14097006)) (.node (.leaf 14136804) (.leaf 14176602))) (.node (.node (.leaf 14216400) (.leaf 14256198)) (.node (.leaf 14295996) (.leaf 14335794)))) (.node (.node (.node (.leaf 14375592) (.leaf 14415390)) (.node (.leaf 14455188) (.leaf 14494986))) (.node (.node (.leaf 14534784) (.leaf 14574582)) (.node (.leaf 14614380) (.leaf 14654178)))))) (.node (.node (.node (.node (.node (.leaf 14693976) (.leaf 14733774)) (.node (.leaf 14773572) (.leaf 14813370))) (.node (.node (.leaf 14853168) (.leaf 14892966)) (.node (.leaf 14932764) (.leaf 14972562)))) (.node (.node (.node (.leaf 15012360) (.leaf 15052158)) (.node (.leaf 15091956) (.leaf 15131754))) (.node (.node (.leaf 15171552) (.leaf 15211350)) (.node (.leaf 15251148) (.leaf 15290946))))) (.node (.node (.node (.node (.leaf 15330744) (.leaf 15370542)) (.node (.leaf 15410340) (.leaf 15450138))) (.node (.node (.leaf 15489936) (.leaf 15529734)) (.node (.leaf 15569532) (.leaf 15609330)))) (.node (.node (.node (.leaf 15649128) (.leaf 15688926)) (.node (.leaf 15728724) (.leaf 15768522))) (.node (.node (.leaf 15808320) (.leaf 15848118)) (.node (.leaf 15887916) (.leaf 15927714))))))) (.node (.node (.node (.node (.node (.node (.leaf 15967512) (.leaf 16007310)) (.node (.leaf 16047108) (.leaf 16086906))) (.node (.node (.leaf 16126704) (.leaf 16166502)) (.node (.leaf 16206300) (.leaf 16246098)))) (.node (.node (.node (.leaf 16285896) (.leaf 16325694)) (.node (.leaf 16365492) (.leaf 16405290))) (.node (.node (.leaf 16445088) (.leaf 16484886)) (.node (.leaf 16524684) (.leaf 16564482))))) (.node (.node (.node (.node (.leaf 16604280) (.leaf 16644078)) (.node (.leaf 16683876) (.leaf 16723674))) (.node (.node (.leaf 16763472) (.leaf 16803270)) (.node (.leaf 16843068) (.leaf 16882866)))) (.node (.node (.node (.leaf 16922664) (.leaf 16962462)) (.node (.leaf 17002260) (.leaf 17042058))) (.node (.node (.leaf 17081856) (.leaf 17121654)) (.node (.leaf 17161452) (.leaf 17201250)))))) (.node (.node (.node (.node (.node (.leaf 17241048) (.leaf 17280846)) (.node (.leaf 17320644) (.leaf 17360442))) (.node (.node (.leaf 17400240) (.leaf 17440038)) (.node (.leaf 17479836) (.leaf 17519634)))) (.node (.node (.node (.leaf 17559432) (.leaf 17599230)) (.node (.leaf 17639028) (.leaf 17678826))) (.node (.node (.leaf 17718624) (.leaf 17758422)) (.node (.leaf 17798220) (.leaf 17838018))))) (.node (.node (.node (.node (.leaf 17877816) (.leaf 17917614)) (.node (.leaf 17957412) (.leaf 17997210))) (.node (.node (.leaf 18037008) (.leaf 18076806)) (.node (.leaf 18116604) (.leaf 18156402)))) (.node (.node (.node (.leaf 18196200) (.leaf 18235998)) (.node (.leaf 18275796) (.leaf 18315594))) (.node (.node (.leaf 18355392) (.leaf 18395190)) (.node (.leaf 18434988) (.leaf 18474786))))))))))
private def pT_g6_2_6 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24530) (.leaf 27336))) (.node (.node (.leaf 30373) (.leaf 33654)) (.node (.leaf 37189) (.leaf 40991)))) (.node (.node (.node (.leaf 45070) (.leaf 49439)) (.node (.leaf 54108) (.leaf 59090))) (.node (.node (.leaf 64395) (.leaf 70036)) (.node (.leaf 76023) (.leaf 82369))))) (.node (.node (.node (.node (.leaf 89084) (.leaf 96181)) (.node (.leaf 103670) (.leaf 111564))) (.node (.node (.leaf 119873) (.leaf 128610)) (.node (.leaf 137785) (.leaf 147411)))) (.node (.node (.node (.leaf 157498) (.leaf 168059)) (.node (.leaf 179104) (.leaf 190646))) (.node (.node (.leaf 202695) (.leaf 215264)) (.node (.leaf 228363) (.leaf 242005))))))) (.node (.node (.node (.node (.node (.node (.leaf 256200) (.leaf 270961)) (.node (.leaf 286298) (.leaf 302224))) (.node (.node (.leaf 318749) (.leaf 335886)) (.node (.leaf 353645) (.leaf 372039)))) (.node (.node (.node (.leaf 391078) (.leaf 410775)) (.node (.leaf 431140) (.leaf 452186))) (.node (.node (.leaf 473923) (.leaf 496364)) (.node (.leaf 519519) (.leaf 543401))))) (.node (.node (.node (.node (.leaf 568020) (.leaf 593389)) (.node (.leaf 619518) (.leaf 646420))) (.node (.node (.leaf 674105) (.leaf 702586)) (.node (.leaf 731873) (.leaf 761979)))) (.node (.node (.node (.leaf 792914) (.leaf 824691)) (.node (.leaf 857320) (.leaf 890814))) (.node (.node (.leaf 925183) (.leaf 960440)) (.node (.leaf 996595) (.leaf 1033661)))))) (.node (.node (.node (.node (.node (.leaf 1071648) (.leaf 1110569)) (.node (.leaf 1150434) (.leaf 1191256))) (.node (.node (.leaf 1233045) (.leaf 1275813)) (.node (.leaf 1319571) (.leaf 1364330)))) (.node (.node (.node (.leaf 1410101) (.leaf 1456895)) (.node (.leaf 1504722) (.leaf 1553592))) (.node (.node (.leaf 1603515) (.leaf 1654500)) (.node (.leaf 1706556) (.leaf 1759692))))) (.node (.node (.node (.node (.leaf 1813916) (.leaf 1869236)) (.node (.leaf 1925660) (.leaf 1983195))) (.node (.node (.leaf 2041848) (.leaf 2101626)) (.node (.leaf 2162535) (.leaf 2224581)))) (.node (.node (.node (.leaf 2287770) (.leaf 2352107)) (.node (.leaf 2417597) (.leaf 2484245))) (.node (.node (.leaf 2552055) (.leaf 2621031)) (.node (.leaf 2691177) (.leaf 2762496)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2834991) (.leaf 2908665)) (.node (.leaf 2983520) (.leaf 3059558))) (.node (.node (.leaf 3136781) (.leaf 3215190)) (.node (.leaf 3294786) (.leaf 3375570)))) (.node (.node (.node (.leaf 3457542) (.leaf 3540702)) (.node (.leaf 3625050) (.leaf 3710586))) (.node (.node (.leaf 3797310) (.leaf 3885222)) (.node (.leaf 3974322) (.leaf 4064610))))) (.node (.node (.node (.node (.leaf 4156086) (.leaf 4248750)) (.node (.leaf 4342602) (.leaf 4437642))) (.node (.node (.leaf 4533870) (.leaf 4631286)) (.node (.leaf 4729890) (.leaf 4829682)))) (.node (.node (.node (.leaf 4930662) (.leaf 5032830)) (.node (.leaf 5136186) (.leaf 5240730))) (.node (.node (.leaf 5346462) (.leaf 5453382)) (.node (.leaf 5561490) (.leaf 5670786)))))) (.node (.node (.node (.node (.node (.leaf 5781270) (.leaf 5892942)) (.node (.leaf 6005802) (.leaf 6119850))) (.node (.node (.leaf 6235086) (.leaf 6351510)) (.node (.leaf 6469122) (.leaf 6587922)))) (.node (.node (.node (.leaf 6707910) (.leaf 6829086)) (.node (.leaf 6951450) (.leaf 7075002))) (.node (.node (.leaf 7199742) (.leaf 7325670)) (.node (.leaf 7452786) (.leaf 7581090))))) (.node (.node (.node (.node (.leaf 7710582) (.leaf 7841262)) (.node (.leaf 7973130) (.leaf 8106186))) (.node (.node (.leaf 8240430) (.leaf 8375862)) (.node (.leaf 8512482) (.leaf 8650290)))) (.node (.node (.node (.leaf 8789286) (.leaf 8929470)) (.node (.leaf 9070842) (.leaf 9213402))) (.node (.node (.leaf 9357150) (.leaf 9502086)) (.node (.leaf 9648210) (.leaf 9795522))))))) (.node (.node (.node (.node (.node (.node (.leaf 9944022) (.leaf 10093710)) (.node (.leaf 10244586) (.leaf 10396650))) (.node (.node (.leaf 10549902) (.leaf 10704342)) (.node (.leaf 10859970) (.leaf 11016786)))) (.node (.node (.node (.leaf 11174790) (.leaf 11333982)) (.node (.leaf 11494362) (.leaf 11655930))) (.node (.node (.leaf 11818686) (.leaf 11982630)) (.node (.leaf 12147762) (.leaf 12314082))))) (.node (.node (.node (.node (.leaf 12481590) (.leaf 12650286)) (.node (.leaf 12820170) (.leaf 12991242))) (.node (.node (.leaf 13163502) (.leaf 13336950)) (.node (.leaf 13511586) (.leaf 13687410)))) (.node (.node (.node (.leaf 13864422) (.leaf 14042622)) (.node (.leaf 14222010) (.leaf 14402586))) (.node (.node (.leaf 14584350) (.leaf 14767302)) (.node (.leaf 14951442) (.leaf 15136770)))))) (.node (.node (.node (.node (.node (.leaf 15323286) (.leaf 15510990)) (.node (.leaf 15699882) (.leaf 15889962))) (.node (.node (.leaf 16081230) (.leaf 16273686)) (.node (.leaf 16467330) (.leaf 16662162)))) (.node (.node (.node (.leaf 16858182) (.leaf 17055390)) (.node (.leaf 17253786) (.leaf 17453370))) (.node (.node (.leaf 17654142) (.leaf 17856102)) (.node (.leaf 18059250) (.leaf 18263586))))) (.node (.node (.node (.node (.leaf 18469110) (.leaf 18675822)) (.node (.leaf 18883722) (.leaf 19092810))) (.node (.node (.leaf 19303086) (.leaf 19514550)) (.node (.leaf 19727202) (.leaf 19941042)))) (.node (.node (.node (.leaf 20156070) (.leaf 20372286)) (.node (.leaf 20589690) (.leaf 20808282))) (.node (.node (.leaf 21028062) (.leaf 21249030)) (.node (.leaf 21471186) (.leaf 21694530))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 21919062) (.leaf 22144782)) (.node (.leaf 22371690) (.leaf 22599786))) (.node (.node (.leaf 22829070) (.leaf 23059542)) (.node (.leaf 23291202) (.leaf 23524050)))) (.node (.node (.node (.leaf 23758086) (.leaf 23993310)) (.node (.leaf 24229722) (.leaf 24467322))) (.node (.node (.leaf 24706110) (.leaf 24946086)) (.node (.leaf 25187250) (.leaf 25429602))))) (.node (.node (.node (.node (.leaf 25673142) (.leaf 25917870)) (.node (.leaf 26163786) (.leaf 26410890))) (.node (.node (.leaf 26659182) (.leaf 26908662)) (.node (.leaf 27159330) (.leaf 27411186)))) (.node (.node (.node (.leaf 27664230) (.leaf 27918462)) (.node (.leaf 28173882) (.leaf 28430490))) (.node (.node (.leaf 28688286) (.leaf 28947270)) (.node (.leaf 29207442) (.leaf 29468802)))))) (.node (.node (.node (.node (.node (.leaf 29731350) (.leaf 29995086)) (.node (.leaf 30260010) (.leaf 30526122))) (.node (.node (.leaf 30793422) (.leaf 31061910)) (.node (.leaf 31331586) (.leaf 31602450)))) (.node (.node (.node (.leaf 31874502) (.leaf 32147742)) (.node (.leaf 32422170) (.leaf 32697786))) (.node (.node (.leaf 32974590) (.leaf 33252582)) (.node (.leaf 33531762) (.leaf 33812130))))) (.node (.node (.node (.node (.leaf 34093686) (.leaf 34376430)) (.node (.leaf 34660362) (.leaf 34945482))) (.node (.node (.leaf 35231790) (.leaf 35519286)) (.node (.leaf 35807970) (.leaf 36097842)))) (.node (.node (.node (.leaf 36388902) (.leaf 36681150)) (.node (.leaf 36974586) (.leaf 37269210))) (.node (.node (.leaf 37565022) (.leaf 37862022)) (.node (.leaf 38160210) (.leaf 38459586))))))) (.node (.node (.node (.node (.node (.node (.leaf 38760150) (.leaf 39061902)) (.node (.leaf 39364842) (.leaf 39668970))) (.node (.node (.leaf 39974286) (.leaf 40280790)) (.node (.leaf 40588482) (.leaf 40897362)))) (.node (.node (.node (.leaf 41207430) (.leaf 41518686)) (.node (.leaf 41831130) (.leaf 42144762))) (.node (.node (.leaf 42459582) (.leaf 42775590)) (.node (.leaf 43092786) (.leaf 43411170))))) (.node (.node (.node (.node (.leaf 43730742) (.leaf 44051502)) (.node (.leaf 44373450) (.leaf 44696586))) (.node (.node (.leaf 45020910) (.leaf 45346422)) (.node (.leaf 45673122) (.leaf 46001010)))) (.node (.node (.node (.leaf 46330086) (.leaf 46660350)) (.node (.leaf 46991802) (.leaf 47324442))) (.node (.node (.leaf 47658270) (.leaf 47993286)) (.node (.leaf 48329490) (.leaf 48666882)))))) (.node (.node (.node (.node (.node (.leaf 49005462) (.leaf 49345230)) (.node (.leaf 49686186) (.leaf 50028330))) (.node (.node (.leaf 50371662) (.leaf 50716182)) (.node (.leaf 51061890) (.leaf 51408786)))) (.node (.node (.node (.leaf 51756870) (.leaf 52106142)) (.node (.leaf 52456602) (.leaf 52808250))) (.node (.node (.leaf 53161086) (.leaf 53515110)) (.node (.leaf 53870322) (.leaf 54226722))))) (.node (.node (.node (.node (.leaf 54584310) (.leaf 54943086)) (.node (.leaf 55303050) (.leaf 55664202))) (.node (.node (.leaf 56026542) (.leaf 56390070)) (.node (.leaf 56754786) (.leaf 57120690)))) (.node (.node (.node (.leaf 57487782) (.leaf 57856062)) (.node (.leaf 58225530) (.leaf 58596186))) (.node (.node (.leaf 58968030) (.leaf 59341062)) (.node (.leaf 59715282) (.leaf 60090690)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 60467286) (.leaf 60845070)) (.node (.leaf 61224042) (.leaf 61604202))) (.node (.node (.leaf 61985550) (.leaf 62368086)) (.node (.leaf 62751810) (.leaf 63136722)))) (.node (.node (.node (.leaf 63522822) (.leaf 63910110)) (.node (.leaf 64298586) (.leaf 64688250))) (.node (.node (.leaf 65079102) (.leaf 65471142)) (.node (.leaf 65864370) (.leaf 66258786))))) (.node (.node (.node (.node (.leaf 66654390) (.leaf 67051182)) (.node (.leaf 67449162) (.leaf 67848330))) (.node (.node (.leaf 68248686) (.leaf 68650230)) (.node (.leaf 69052962) (.leaf 69456882)))) (.node (.node (.node (.leaf 69861990) (.leaf 70268286)) (.node (.leaf 70675770) (.leaf 71084442))) (.node (.node (.leaf 71494302) (.leaf 71905350)) (.node (.leaf 72317586) (.leaf 72731010)))))) (.node (.node (.node (.node (.node (.leaf 73145622) (.leaf 73561422)) (.node (.leaf 73978410) (.leaf 74396586))) (.node (.node (.leaf 74815950) (.leaf 75236502)) (.node (.leaf 75658242) (.leaf 76081170)))) (.node (.node (.node (.leaf 76505286) (.leaf 76930590)) (.node (.leaf 77357082) (.leaf 77784762))) (.node (.node (.leaf 78213630) (.leaf 78643686)) (.node (.leaf 79074930) (.leaf 79507362))))) (.node (.node (.node (.node (.leaf 79940982) (.leaf 80375790)) (.node (.leaf 80811786) (.leaf 81248970))) (.node (.node (.leaf 81687342) (.leaf 82126902)) (.node (.leaf 82567650) (.leaf 83009586)))) (.node (.node (.node (.leaf 83452710) (.leaf 83897022)) (.node (.leaf 84342522) (.leaf 84789210))) (.node (.node (.leaf 85237086) (.leaf 85686150)) (.node (.leaf 86136402) (.leaf 86587842))))))) (.node (.node (.node (.node (.node (.node (.leaf 87040470) (.leaf 87494286)) (.node (.leaf 87949290) (.leaf 88405482))) (.node (.node (.leaf 88862862) (.leaf 89321430)) (.node (.leaf 89781186) (.leaf 90242130)))) (.node (.node (.node (.leaf 90704262) (.leaf 91167582)) (.node (.leaf 91632090) (.leaf 92097786))) (.node (.node (.leaf 92564670) (.leaf 93032742)) (.node (.leaf 93502002) (.leaf 93972450))))) (.node (.node (.node (.node (.leaf 94444086) (.leaf 94916910)) (.node (.leaf 95390922) (.leaf 95866122))) (.node (.node (.leaf 96342510) (.leaf 96820086)) (.node (.leaf 97298850) (.leaf 97778802)))) (.node (.node (.node (.leaf 98259942) (.leaf 98742270)) (.node (.leaf 99225786) (.leaf 99710490))) (.node (.node (.leaf 100196382) (.leaf 100683462)) (.node (.leaf 101171730) (.leaf 101661186)))))) (.node (.node (.node (.node (.node (.leaf 102151830) (.leaf 102643662)) (.node (.leaf 103136682) (.leaf 103630890))) (.node (.node (.leaf 104126286) (.leaf 104622870)) (.node (.leaf 105120642) (.leaf 105619602)))) (.node (.node (.node (.leaf 106119750) (.leaf 106621086)) (.node (.leaf 107123610) (.leaf 107627322))) (.node (.node (.leaf 108132222) (.leaf 108638310)) (.node (.leaf 109145586) (.leaf 109654050))))) (.node (.node (.node (.node (.leaf 110163702) (.leaf 110674542)) (.node (.leaf 111186570) (.leaf 111699786))) (.node (.node (.leaf 112214190) (.leaf 112729782)) (.node (.leaf 113246562) (.leaf 113764530)))) (.node (.node (.node (.leaf 114283686) (.leaf 114804030)) (.node (.leaf 115325562) (.leaf 115848282))) (.node (.node (.leaf 116372190) (.leaf 116897286)) (.node (.leaf 117423570) (.leaf 117951042))))))))))
private theorem hpT_g6_2_6 : buildWUTables 67 32 = (pB_g6_2_6, pT_g6_2_6) := by decide +kernel
private def pB_g6_2_10 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1885)) (.node (.leaf 3809) (.leaf 5776))) (.node (.node (.leaf 9620) (.leaf 13543)) (.node (.leaf 17546) (.leaf 23418)))) (.node (.node (.node (.leaf 29404) (.leaf 35506)) (.node (.leaf 43465) (.leaf 51571))) (.node (.node (.leaf 59826) (.leaf 69923)) (.node (.leaf 80197) (.leaf 90650))))) (.node (.node (.node (.node (.leaf 102927) (.leaf 115408)) (.node (.leaf 128095) (.leaf 142585))) (.node (.node (.leaf 157303) (.leaf 172251)) (.node (.leaf 188978) (.leaf 205954)))) (.node (.node (.node (.leaf 223181) (.leaf 242160)) (.node (.leaf 261406) (.leaf 280921))) (.node (.node (.leaf 302158) (.leaf 323677)) (.node (.leaf 345480) (.leaf 368972)))))) (.node (.node (.node (.node (.node (.leaf 392758) (.leaf 416840)) (.node (.leaf 442575) (.leaf 468613))) (.node (.node (.leaf 494956) (.leaf 522913)) (.node (.leaf 551179) (.leaf 579756)))) (.node (.node (.node (.leaf 609905) (.leaf 640366)) (.node (.leaf 671142) (.leaf 703446))) (.node (.node (.leaf 736065) (.leaf 769001)) (.node (.leaf 803422) (.leaf 838158))))) (.node (.node (.node (.node (.leaf 873215) (.leaf 909710)) (.node (.leaf 946523) (.leaf 983656))) (.node (.node (.leaf 1022184) (.leaf 1061028)) (.node (.leaf 1100196) (.leaf 1140711)))) (.node (.node (.node (.leaf 1181545) (.leaf 1222702)) (.node (.leaf 1265163) (.leaf 1307941))) (.node (.node (.leaf 1351046) (.leaf 1395407)) (.node (.leaf 1440088) (.leaf 1485095))))))) (.node (.node (.node (.node (.node (.node (.leaf 1531315) (.leaf 1577853)) (.node (.leaf 1624721) (.leaf 1672754))) (.node (.node (.leaf 1721108) (.leaf 1769791)) (.node (.leaf 1819596) (.leaf 1869720)))) (.node (.node (.node (.leaf 1920177) (.leaf 1971708)) (.node (.leaf 2023561) (.leaf 2075746))) (.node (.node (.leaf 2128962) (.leaf 2182498)) (.node (.leaf 2236370) (.leaf 2291225))))) (.node (.node (.node (.node (.leaf 2346403) (.leaf 2401916)) (.node (.leaf 2458369) (.leaf 2515143))) (.node (.node (.leaf 2572256) (.leaf 2630261)) (.node (.leaf 2688590) (.leaf 2747257)))) (.node (.node (.node (.leaf 2806773) (.leaf 2866611)) (.node (.leaf 2926791) (.leaf 2987772))) (.node (.node (.leaf 3049078) (.leaf 3110725)) (.node (.leaf 3173130) (.leaf 3235858)))))) (.node (.node (.node (.node (.node (.leaf 3298931) (.leaf 3362714)) (.node (.leaf 3426823) (.leaf 3491276))) (.node (.node (.leaf 3556396) (.leaf 3621840)) (.node (.leaf 3687632) (.leaf 3754043)))) (.node (.node (.node (.leaf 3820781) (.leaf 3887866)) (.node (.leaf 3955527) (.leaf 4023513))) (.node (.node (.leaf 4091850) (.leaf 4160715)) (.node (.leaf 4229908) (.leaf 4299451))))) (.node (.node (.node (.node (.leaf 4369479) (.leaf 4439833)) (.node (.leaf 4510541) (.leaf 4581686))) (.node (.node (.leaf 4653160) (.leaf 4724987)) (.node (.leaf 4797208) (.leaf 4869756)))) (.node (.node (.node (.leaf 4942661) (.leaf 5015912)) (.node (.leaf 5089493) (.leaf 5163430))) (.node (.node (.leaf 5237670) (.leaf 5312239)) (.node (.leaf 5387122) (.leaf 5462307)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 5537779) (.leaf 5613565)) (.node (.leaf 5689611) (.leaf 5765944))) (.node (.node (.leaf 5842550) (.leaf 5919416)) (.node (.leaf 5996529) (.leaf 6073876)))) (.node (.node (.node (.leaf 6151445) (.leaf 6229224)) (.node (.leaf 6307201) (.leaf 6385365))) (.node (.node (.leaf 6463705) (.leaf 6542210)) (.node (.leaf 6620870) (.leaf 6699675))))) (.node (.node (.node (.node (.leaf 6778615) (.leaf 6857681)) (.node (.leaf 6936864) (.leaf 7016155))) (.node (.node (.leaf 7095546) (.leaf 7175029)) (.node (.leaf 7254596) (.leaf 7334240)))) (.node (.node (.node (.leaf 7413954) (.leaf 7493731)) (.node (.leaf 7573565) (.leaf 7653450))) (.node (.node (.leaf 7733380) (.leaf 7813350)) (.node (.leaf 7893355) (.leaf 7973390)))))) (.node (.node (.node (.node (.node (.leaf 8053451) (.leaf 8133534)) (.node (.leaf 8213635) (.leaf 8293751))) (.node (.node (.leaf 8373879) (.leaf 8454016)) (.node (.leaf 8534160) (.leaf 8614309)))) (.node (.node (.node (.leaf 8694461) (.leaf 8774615)) (.node (.leaf 8854770) (.leaf 8934925))) (.node (.node (.leaf 9015080) (.leaf 9095235)) (.node (.leaf 9175390) (.leaf 9255545))))) (.node (.node (.node (.node (.leaf 9335700) (.leaf 9415855)) (.node (.leaf 9496010) (.leaf 9576165))) (.node (.node (.leaf 9656320) (.leaf 9736475)) (.node (.leaf 9816630) (.leaf 9896785)))) (.node (.node (.node (.leaf 9976940) (.leaf 10057095)) (.node (.leaf 10137250) (.leaf 10217405))) (.node (.node (.leaf 10297560) (.leaf 10377715)) (.node (.leaf 10457870) (.leaf 10538025))))))) (.node (.node (.node (.node (.node (.node (.leaf 10618180) (.leaf 10698335)) (.node (.leaf 10778490) (.leaf 10858645))) (.node (.node (.leaf 10938800) (.leaf 11018955)) (.node (.leaf 11099110) (.leaf 11179265)))) (.node (.node (.node (.leaf 11259420) (.leaf 11339575)) (.node (.leaf 11419730) (.leaf 11499885))) (.node (.node (.leaf 11580040) (.leaf 11660195)) (.node (.leaf 11740350) (.leaf 11820505))))) (.node (.node (.node (.node (.leaf 11900660) (.leaf 11980815)) (.node (.leaf 12060970) (.leaf 12141125))) (.node (.node (.leaf 12221280) (.leaf 12301435)) (.node (.leaf 12381590) (.leaf 12461745)))) (.node (.node (.node (.leaf 12541900) (.leaf 12622055)) (.node (.leaf 12702210) (.leaf 12782365))) (.node (.node (.leaf 12862520) (.leaf 12942675)) (.node (.leaf 13022830) (.leaf 13102985)))))) (.node (.node (.node (.node (.node (.leaf 13183140) (.leaf 13263295)) (.node (.leaf 13343450) (.leaf 13423605))) (.node (.node (.leaf 13503760) (.leaf 13583915)) (.node (.leaf 13664070) (.leaf 13744225)))) (.node (.node (.node (.leaf 13824380) (.leaf 13904535)) (.node (.leaf 13984690) (.leaf 14064845))) (.node (.node (.leaf 14145000) (.leaf 14225155)) (.node (.leaf 14305310) (.leaf 14385465))))) (.node (.node (.node (.node (.leaf 14465620) (.leaf 14545775)) (.node (.leaf 14625930) (.leaf 14706085))) (.node (.node (.leaf 14786240) (.leaf 14866395)) (.node (.leaf 14946550) (.leaf 15026705)))) (.node (.node (.node (.leaf 15106860) (.leaf 15187015)) (.node (.leaf 15267170) (.leaf 15347325))) (.node (.node (.leaf 15427480) (.leaf 15507635)) (.node (.leaf 15587790) (.leaf 15667945))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 15748100) (.leaf 15828255)) (.node (.leaf 15908410) (.leaf 15988565))) (.node (.node (.leaf 16068720) (.leaf 16148875)) (.node (.leaf 16229030) (.leaf 16309185)))) (.node (.node (.node (.leaf 16389340) (.leaf 16469495)) (.node (.leaf 16549650) (.leaf 16629805))) (.node (.node (.leaf 16709960) (.leaf 16790115)) (.node (.leaf 16870270) (.leaf 16950425))))) (.node (.node (.node (.node (.leaf 17030580) (.leaf 17110735)) (.node (.leaf 17190890) (.leaf 17271045))) (.node (.node (.leaf 17351200) (.leaf 17431355)) (.node (.leaf 17511510) (.leaf 17591665)))) (.node (.node (.node (.leaf 17671820) (.leaf 17751975)) (.node (.leaf 17832130) (.leaf 17912285))) (.node (.node (.leaf 17992440) (.leaf 18072595)) (.node (.leaf 18152750) (.leaf 18232905)))))) (.node (.node (.node (.node (.node (.leaf 18313060) (.leaf 18393215)) (.node (.leaf 18473370) (.leaf 18553525))) (.node (.node (.leaf 18633680) (.leaf 18713835)) (.node (.leaf 18793990) (.leaf 18874145)))) (.node (.node (.node (.leaf 18954300) (.leaf 19034455)) (.node (.leaf 19114610) (.leaf 19194765))) (.node (.node (.leaf 19274920) (.leaf 19355075)) (.node (.leaf 19435230) (.leaf 19515385))))) (.node (.node (.node (.node (.leaf 19595540) (.leaf 19675695)) (.node (.leaf 19755850) (.leaf 19836005))) (.node (.node (.leaf 19916160) (.leaf 19996315)) (.node (.leaf 20076470) (.leaf 20156625)))) (.node (.node (.node (.leaf 20236780) (.leaf 20316935)) (.node (.leaf 20397090) (.leaf 20477245))) (.node (.node (.leaf 20557400) (.leaf 20637555)) (.node (.leaf 20717710) (.leaf 20797865))))))) (.node (.node (.node (.node (.node (.node (.leaf 20878020) (.leaf 20958175)) (.node (.leaf 21038330) (.leaf 21118485))) (.node (.node (.leaf 21198640) (.leaf 21278795)) (.node (.leaf 21358950) (.leaf 21439105)))) (.node (.node (.node (.leaf 21519260) (.leaf 21599415)) (.node (.leaf 21679570) (.leaf 21759725))) (.node (.node (.leaf 21839880) (.leaf 21920035)) (.node (.leaf 22000190) (.leaf 22080345))))) (.node (.node (.node (.node (.leaf 22160500) (.leaf 22240655)) (.node (.leaf 22320810) (.leaf 22400965))) (.node (.node (.leaf 22481120) (.leaf 22561275)) (.node (.leaf 22641430) (.leaf 22721585)))) (.node (.node (.node (.leaf 22801740) (.leaf 22881895)) (.node (.leaf 22962050) (.leaf 23042205))) (.node (.node (.leaf 23122360) (.leaf 23202515)) (.node (.leaf 23282670) (.leaf 23362825)))))) (.node (.node (.node (.node (.node (.leaf 23442980) (.leaf 23523135)) (.node (.leaf 23603290) (.leaf 23683445))) (.node (.node (.leaf 23763600) (.leaf 23843755)) (.node (.leaf 23923910) (.leaf 24004065)))) (.node (.node (.node (.leaf 24084220) (.leaf 24164375)) (.node (.leaf 24244530) (.leaf 24324685))) (.node (.node (.leaf 24404840) (.leaf 24484995)) (.node (.leaf 24565150) (.leaf 24645305))))) (.node (.node (.node (.node (.leaf 24725460) (.leaf 24805615)) (.node (.leaf 24885770) (.leaf 24965925))) (.node (.node (.leaf 25046080) (.leaf 25126235)) (.node (.leaf 25206390) (.leaf 25286545)))) (.node (.node (.node (.leaf 25366700) (.leaf 25446855)) (.node (.leaf 25527010) (.leaf 25607165))) (.node (.node (.leaf 25687320) (.leaf 25767475)) (.node (.leaf 25847630) (.leaf 25927785)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 26007940) (.leaf 26088095)) (.node (.leaf 26168250) (.leaf 26248405))) (.node (.node (.leaf 26328560) (.leaf 26408715)) (.node (.leaf 26488870) (.leaf 26569025)))) (.node (.node (.node (.leaf 26649180) (.leaf 26729335)) (.node (.leaf 26809490) (.leaf 26889645))) (.node (.node (.leaf 26969800) (.leaf 27049955)) (.node (.leaf 27130110) (.leaf 27210265))))) (.node (.node (.node (.node (.leaf 27290420) (.leaf 27370575)) (.node (.leaf 27450730) (.leaf 27530885))) (.node (.node (.leaf 27611040) (.leaf 27691195)) (.node (.leaf 27771350) (.leaf 27851505)))) (.node (.node (.node (.leaf 27931660) (.leaf 28011815)) (.node (.leaf 28091970) (.leaf 28172125))) (.node (.node (.leaf 28252280) (.leaf 28332435)) (.node (.leaf 28412590) (.leaf 28492745)))))) (.node (.node (.node (.node (.node (.leaf 28572900) (.leaf 28653055)) (.node (.leaf 28733210) (.leaf 28813365))) (.node (.node (.leaf 28893520) (.leaf 28973675)) (.node (.leaf 29053830) (.leaf 29133985)))) (.node (.node (.node (.leaf 29214140) (.leaf 29294295)) (.node (.leaf 29374450) (.leaf 29454605))) (.node (.node (.leaf 29534760) (.leaf 29614915)) (.node (.leaf 29695070) (.leaf 29775225))))) (.node (.node (.node (.node (.leaf 29855380) (.leaf 29935535)) (.node (.leaf 30015690) (.leaf 30095845))) (.node (.node (.leaf 30176000) (.leaf 30256155)) (.node (.leaf 30336310) (.leaf 30416465)))) (.node (.node (.node (.leaf 30496620) (.leaf 30576775)) (.node (.leaf 30656930) (.leaf 30737085))) (.node (.node (.leaf 30817240) (.leaf 30897395)) (.node (.leaf 30977550) (.leaf 31057705))))))) (.node (.node (.node (.node (.node (.node (.leaf 31137860) (.leaf 31218015)) (.node (.leaf 31298170) (.leaf 31378325))) (.node (.node (.leaf 31458480) (.leaf 31538635)) (.node (.leaf 31618790) (.leaf 31698945)))) (.node (.node (.node (.leaf 31779100) (.leaf 31859255)) (.node (.leaf 31939410) (.leaf 32019565))) (.node (.node (.leaf 32099720) (.leaf 32179875)) (.node (.leaf 32260030) (.leaf 32340185))))) (.node (.node (.node (.node (.leaf 32420340) (.leaf 32500495)) (.node (.leaf 32580650) (.leaf 32660805))) (.node (.node (.leaf 32740960) (.leaf 32821115)) (.node (.leaf 32901270) (.leaf 32981425)))) (.node (.node (.node (.leaf 33061580) (.leaf 33141735)) (.node (.leaf 33221890) (.leaf 33302045))) (.node (.node (.leaf 33382200) (.leaf 33462355)) (.node (.leaf 33542510) (.leaf 33622665)))))) (.node (.node (.node (.node (.node (.leaf 33702820) (.leaf 33782975)) (.node (.leaf 33863130) (.leaf 33943285))) (.node (.node (.leaf 34023440) (.leaf 34103595)) (.node (.leaf 34183750) (.leaf 34263905)))) (.node (.node (.node (.leaf 34344060) (.leaf 34424215)) (.node (.leaf 34504370) (.leaf 34584525))) (.node (.node (.leaf 34664680) (.leaf 34744835)) (.node (.leaf 34824990) (.leaf 34905145))))) (.node (.node (.node (.node (.leaf 34985300) (.leaf 35065455)) (.node (.leaf 35145610) (.leaf 35225765))) (.node (.node (.leaf 35305920) (.leaf 35386075)) (.node (.leaf 35466230) (.leaf 35546385)))) (.node (.node (.node (.leaf 35626540) (.leaf 35706695)) (.node (.leaf 35786850) (.leaf 35867005))) (.node (.node (.leaf 35947160) (.leaf 36027315)) (.node (.leaf 36107470) (.leaf 36187625))))))))))
private def pT_g6_2_10 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24531) (.leaf 27339))) (.node (.node (.leaf 30381) (.leaf 33670)) (.node (.leaf 37219) (.leaf 41041)))) (.node (.node (.node (.leaf 45150) (.leaf 49560)) (.node (.leaf 54284) (.leaf 59337))) (.node (.node (.leaf 64732) (.leaf 70484)) (.node (.leaf 76606) (.leaf 83114))))) (.node (.node (.node (.node (.leaf 90020) (.leaf 97341)) (.node (.leaf 105089) (.leaf 113281))) (.node (.node (.leaf 121929) (.leaf 131050)) (.node (.leaf 140656) (.leaf 150764)))) (.node (.node (.node (.leaf 161386) (.leaf 172539)) (.node (.leaf 184235) (.leaf 196491))) (.node (.node (.leaf 209319) (.leaf 222736)) (.node (.leaf 236754) (.leaf 251390))))))) (.node (.node (.node (.node (.node (.node (.leaf 266656) (.leaf 282569)) (.node (.leaf 299141) (.leaf 316389))) (.node (.node (.leaf 334325) (.leaf 352966)) (.node (.leaf 372324) (.leaf 392416)))) (.node (.node (.node (.leaf 413254) (.leaf 434855)) (.node (.leaf 457231) (.leaf 480399))) (.node (.node (.leaf 504371) (.leaf 529164)) (.node (.leaf 554790) (.leaf 581266))))) (.node (.node (.node (.node (.leaf 608604) (.leaf 636821)) (.node (.leaf 665929) (.leaf 695945))) (.node (.node (.leaf 726881) (.leaf 758754)) (.node (.leaf 791576) (.leaf 825364)))) (.node (.node (.node (.leaf 860130) (.leaf 895891)) (.node (.leaf 932659) (.leaf 970451))) (.node (.node (.leaf 1009279) (.leaf 1049160)) (.node (.leaf 1090106) (.leaf 1132134)))))) (.node (.node (.node (.node (.node (.leaf 1175256) (.leaf 1219489)) (.node (.leaf 1264845) (.leaf 1311341))) (.node (.node (.leaf 1358989) (.leaf 1407806)) (.node (.leaf 1457804) (.leaf 1509000)))) (.node (.node (.node (.leaf 1561406) (.leaf 1615039)) (.node (.leaf 1669911) (.leaf 1726039))) (.node (.node (.leaf 1783435) (.leaf 1842116)) (.node (.leaf 1902094) (.leaf 1963386))))) (.node (.node (.node (.node (.leaf 2026004) (.leaf 2089965)) (.node (.leaf 2155281) (.leaf 2221969))) (.node (.node (.leaf 2290041) (.leaf 2359514)) (.node (.leaf 2430400) (.leaf 2502716)))) (.node (.node (.node (.leaf 2576474) (.leaf 2651691)) (.node (.leaf 2728379) (.leaf 2806555))) (.node (.node (.leaf 2886231) (.leaf 2967423)) (.node (.leaf 3050144) (.leaf 3134409)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3220231) (.leaf 3307625)) (.node (.leaf 3396604) (.leaf 3487182))) (.node (.node (.leaf 3579373) (.leaf 3673190)) (.node (.leaf 3768646) (.leaf 3865754)))) (.node (.node (.node (.leaf 3964526) (.leaf 4064974)) (.node (.leaf 4167110) (.leaf 4270945))) (.node (.node (.leaf 4376490) (.leaf 4483756)) (.node (.leaf 4592753) (.leaf 4703491))))) (.node (.node (.node (.node (.leaf 4815980) (.leaf 4930229)) (.node (.leaf 5046247) (.leaf 5164043))) (.node (.node (.leaf 5283625) (.leaf 5405001)) (.node (.leaf 5528179) (.leaf 5653166)))) (.node (.node (.node (.leaf 5779969) (.leaf 5908595)) (.node (.leaf 6039050) (.leaf 6171340))) (.node (.node (.leaf 6305471) (.leaf 6441448)) (.node (.leaf 6579276) (.leaf 6718960)))))) (.node (.node (.node (.node (.node (.leaf 6860504) (.leaf 7003912)) (.node (.leaf 7149188) (.leaf 7296335))) (.node (.node (.leaf 7445356) (.leaf 7596254)) (.node (.leaf 7749031) (.leaf 7903689)))) (.node (.node (.node (.leaf 8060230) (.leaf 8218655)) (.node (.leaf 8378965) (.leaf 8541161))) (.node (.node (.leaf 8705243) (.leaf 8871211)) (.node (.leaf 9039065) (.leaf 9208805))))) (.node (.node (.node (.node (.leaf 9380431) (.leaf 9553943)) (.node (.leaf 9729341) (.leaf 9906625))) (.node (.node (.leaf 10085795) (.leaf 10266851)) (.node (.leaf 10449793) (.leaf 10634621)))) (.node (.node (.node (.leaf 10821335) (.leaf 11009935)) (.node (.leaf 11200421) (.leaf 11392793))) (.node (.node (.leaf 11587051) (.leaf 11783195)) (.node (.leaf 11981225) (.leaf 12181141))))))) (.node (.node (.node (.node (.node (.node (.leaf 12382943) (.leaf 12586631)) (.node (.leaf 12792205) (.leaf 12999665))) (.node (.node (.leaf 13209011) (.leaf 13420243)) (.node (.leaf 13633361) (.leaf 13848365)))) (.node (.node (.node (.leaf 14065255) (.leaf 14284031)) (.node (.leaf 14504693) (.leaf 14727241))) (.node (.node (.leaf 14951675) (.leaf 15177995)) (.node (.leaf 15406201) (.leaf 15636293))))) (.node (.node (.node (.node (.leaf 15868271) (.leaf 16102135)) (.node (.leaf 16337885) (.leaf 16575521))) (.node (.node (.leaf 16815043) (.leaf 17056451)) (.node (.leaf 17299745) (.leaf 17544925)))) (.node (.node (.node (.leaf 17791991) (.leaf 18040943)) (.node (.leaf 18291781) (.leaf 18544505))) (.node (.node (.leaf 18799115) (.leaf 19055611)) (.node (.leaf 19313993) (.leaf 19574261)))))) (.node (.node (.node (.node (.node (.leaf 19836415) (.leaf 20100455)) (.node (.leaf 20366381) (.leaf 20634193))) (.node (.node (.leaf 20903891) (.leaf 21175475)) (.node (.leaf 21448945) (.leaf 21724301)))) (.node (.node (.node (.leaf 22001543) (.leaf 22280671)) (.node (.leaf 22561685) (.leaf 22844585))) (.node (.node (.leaf 23129371) (.leaf 23416043)) (.node (.leaf 23704601) (.leaf 23995045))))) (.node (.node (.node (.node (.leaf 24287375) (.leaf 24581591)) (.node (.leaf 24877693) (.leaf 25175681))) (.node (.node (.leaf 25475555) (.leaf 25777315)) (.node (.leaf 26080961) (.leaf 26386493)))) (.node (.node (.node (.leaf 26693911) (.leaf 27003215)) (.node (.leaf 27314405) (.leaf 27627481))) (.node (.node (.leaf 27942443) (.leaf 28259291)) (.node (.leaf 28578025) (.leaf 28898645))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 29221151) (.leaf 29545543)) (.node (.leaf 29871821) (.leaf 30199985))) (.node (.node (.leaf 30530035) (.leaf 30861971)) (.node (.leaf 31195793) (.leaf 31531501)))) (.node (.node (.node (.leaf 31869095) (.leaf 32208575)) (.node (.leaf 32549941) (.leaf 32893193))) (.node (.node (.leaf 33238331) (.leaf 33585355)) (.node (.leaf 33934265) (.leaf 34285061))))) (.node (.node (.node (.node (.leaf 34637743) (.leaf 34992311)) (.node (.leaf 35348765) (.leaf 35707105))) (.node (.node (.leaf 36067331) (.leaf 36429443)) (.node (.leaf 36793441) (.leaf 37159325)))) (.node (.node (.node (.leaf 37527095) (.leaf 37896751)) (.node (.leaf 38268293) (.leaf 38641721))) (.node (.node (.leaf 39017035) (.leaf 39394235)) (.node (.leaf 39773321) (.leaf 40154293)))))) (.node (.node (.node (.node (.node (.leaf 40537151) (.leaf 40921895)) (.node (.leaf 41308525) (.leaf 41697041))) (.node (.node (.leaf 42087443) (.leaf 42479731)) (.node (.leaf 42873905) (.leaf 43269965)))) (.node (.node (.node (.leaf 43667911) (.leaf 44067743)) (.node (.leaf 44469461) (.leaf 44873065))) (.node (.node (.leaf 45278555) (.leaf 45685931)) (.node (.leaf 46095193) (.leaf 46506341))))) (.node (.node (.node (.node (.leaf 46919375) (.leaf 47334295)) (.node (.leaf 47751101) (.leaf 48169793))) (.node (.node (.leaf 48590371) (.leaf 49012835)) (.node (.leaf 49437185) (.leaf 49863421)))) (.node (.node (.node (.leaf 50291543) (.leaf 50721551)) (.node (.leaf 51153445) (.leaf 51587225))) (.node (.node (.leaf 52022891) (.leaf 52460443)) (.node (.leaf 52899881) (.leaf 53341205))))))) (.node (.node (.node (.node (.node (.node (.leaf 53784415) (.leaf 54229511)) (.node (.leaf 54676493) (.leaf 55125361))) (.node (.node (.leaf 55576115) (.leaf 56028755)) (.node (.leaf 56483281) (.leaf 56939693)))) (.node (.node (.node (.leaf 57397991) (.leaf 57858175)) (.node (.leaf 58320245) (.leaf 58784201))) (.node (.node (.leaf 59250043) (.leaf 59717771)) (.node (.leaf 60187385) (.leaf 60658885))))) (.node (.node (.node (.node (.leaf 61132271) (.leaf 61607543)) (.node (.leaf 62084701) (.leaf 62563745))) (.node (.node (.leaf 63044675) (.leaf 63527491)) (.node (.leaf 64012193) (.leaf 64498781)))) (.node (.node (.node (.leaf 64987255) (.leaf 65477615)) (.node (.leaf 65969861) (.leaf 66463993))) (.node (.node (.leaf 66960011) (.leaf 67457915)) (.node (.leaf 67957705) (.leaf 68459381)))))) (.node (.node (.node (.node (.node (.leaf 68962943) (.leaf 69468391)) (.node (.leaf 69975725) (.leaf 70484945))) (.node (.node (.leaf 70996051) (.leaf 71509043)) (.node (.leaf 72023921) (.leaf 72540685)))) (.node (.node (.node (.leaf 73059335) (.leaf 73579871)) (.node (.leaf 74102293) (.leaf 74626601))) (.node (.node (.leaf 75152795) (.leaf 75680875)) (.node (.leaf 76210841) (.leaf 76742693))))) (.node (.node (.node (.node (.leaf 77276431) (.leaf 77812055)) (.node (.leaf 78349565) (.leaf 78888961))) (.node (.node (.leaf 79430243) (.leaf 79973411)) (.node (.leaf 80518465) (.leaf 81065405)))) (.node (.node (.node (.leaf 81614231) (.leaf 82164943)) (.node (.leaf 82717541) (.leaf 83272025))) (.node (.node (.leaf 83828395) (.leaf 84386651)) (.node (.leaf 84946793) (.leaf 85508821)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 86072735) (.leaf 86638535)) (.node (.leaf 87206221) (.leaf 87775793))) (.node (.node (.leaf 88347251) (.leaf 88920595)) (.node (.leaf 89495825) (.leaf 90072941)))) (.node (.node (.node (.leaf 90651943) (.leaf 91232831)) (.node (.leaf 91815605) (.leaf 92400265))) (.node (.node (.leaf 92986811) (.leaf 93575243)) (.node (.leaf 94165561) (.leaf 94757765))))) (.node (.node (.node (.node (.leaf 95351855) (.leaf 95947831)) (.node (.leaf 96545693) (.leaf 97145441))) (.node (.node (.leaf 97747075) (.leaf 98350595)) (.node (.leaf 98956001) (.leaf 99563293)))) (.node (.node (.node (.leaf 100172471) (.leaf 100783535)) (.node (.leaf 101396485) (.leaf 102011321))) (.node (.node (.leaf 102628043) (.leaf 103246651)) (.node (.leaf 103867145) (.leaf 104489525)))))) (.node (.node (.node (.node (.node (.leaf 105113791) (.leaf 105739943)) (.node (.leaf 106367981) (.leaf 106997905))) (.node (.node (.leaf 107629715) (.leaf 108263411)) (.node (.leaf 108898993) (.leaf 109536461)))) (.node (.node (.node (.leaf 110175815) (.leaf 110817055)) (.node (.leaf 111460181) (.leaf 112105193))) (.node (.node (.leaf 112752091) (.leaf 113400875)) (.node (.leaf 114051545) (.leaf 114704101))))) (.node (.node (.node (.node (.leaf 115358543) (.leaf 116014871)) (.node (.leaf 116673085) (.leaf 117333185))) (.node (.node (.leaf 117995171) (.leaf 118659043)) (.node (.leaf 119324801) (.leaf 119992445)))) (.node (.node (.node (.leaf 120661975) (.leaf 121333391)) (.node (.leaf 122006693) (.leaf 122681881))) (.node (.node (.leaf 123358955) (.leaf 124037915)) (.node (.leaf 124718761) (.leaf 125401493))))))) (.node (.node (.node (.node (.node (.node (.leaf 126086111) (.leaf 126772615)) (.node (.leaf 127461005) (.leaf 128151281))) (.node (.node (.leaf 128843443) (.leaf 129537491)) (.node (.leaf 130233425) (.leaf 130931245)))) (.node (.node (.node (.leaf 131630951) (.leaf 132332543)) (.node (.leaf 133036021) (.leaf 133741385))) (.node (.node (.leaf 134448635) (.leaf 135157771)) (.node (.leaf 135868793) (.leaf 136581701))))) (.node (.node (.node (.node (.leaf 137296495) (.leaf 138013175)) (.node (.leaf 138731741) (.leaf 139452193))) (.node (.node (.leaf 140174531) (.leaf 140898755)) (.node (.leaf 141624865) (.leaf 142352861)))) (.node (.node (.node (.leaf 143082743) (.leaf 143814511)) (.node (.leaf 144548165) (.leaf 145283705))) (.node (.node (.leaf 146021131) (.leaf 146760443)) (.node (.leaf 147501641) (.leaf 148244725)))))) (.node (.node (.node (.node (.node (.leaf 148989695) (.leaf 149736551)) (.node (.leaf 150485293) (.leaf 151235921))) (.node (.node (.leaf 151988435) (.leaf 152742835)) (.node (.leaf 153499121) (.leaf 154257293)))) (.node (.node (.node (.leaf 155017351) (.leaf 155779295)) (.node (.leaf 156543125) (.leaf 157308841))) (.node (.node (.leaf 158076443) (.leaf 158845931)) (.node (.leaf 159617305) (.leaf 160390565))))) (.node (.node (.node (.node (.leaf 161165711) (.leaf 161942743)) (.node (.leaf 162721661) (.leaf 163502465))) (.node (.node (.leaf 164285155) (.leaf 165069731)) (.node (.leaf 165856193) (.leaf 166644541)))) (.node (.node (.node (.leaf 167434775) (.leaf 168226895)) (.node (.leaf 169020901) (.leaf 169816793))) (.node (.node (.leaf 170614571) (.leaf 171414235)) (.node (.leaf 172215785) (.leaf 173019221))))))))))
private theorem hpT_g6_2_10 : buildWUTables 85 40 = (pB_g6_2_10, pT_g6_2_10) := by decide +kernel
private def pTbl_g6_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 6 => (pB_g6_2_6, pT_g6_2_6)
  | 10 => (pB_g6_2_10, pT_g6_2_10)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_2_4_6 : statsWU 242 67 32 = (248886, 34166088, 10830292, 5625127134) := by decide +kernel
private def ivs_g6_2_4 : List AQInterval := [⟨6, 202, 5, 513457, 1086563, 48000927135, 47565471333, 0⟩, ⟨6, 203, 4, 1086564, 1796731, 54375210438, 54050960688, 0⟩, ⟨6, 161, 0, 1796732, 4410000, 0, 0, 0⟩]
private def mask_g6_2_4 (i : Nat) : Bool := (i == 6)
private def pSt_g6_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (248886, 34166088, 10830292, 5625127134)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_4 : checkProfileCanon true 4 6 2 ivs_g6_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_4) (mask := mask_g6_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_6.symm)
    (by intro i hi; unfold mask_g6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_4_6.symm)
    (by decide +kernel)

private theorem hst_g6_2_5_6 : statsWU 241 67 32 = (247698, 33878592, 10777470, 5555553102) := by decide +kernel
private def ivs_g6_2_5 : List AQInterval := [⟨6, 207, 5, 644528, 1271888, 33744927135, 33312301149, 0⟩, ⟨6, 210, 4, 1271889, 2100816, 44735193738, 44406227628, 0⟩, ⟨6, 155, 0, 2100817, 4410000, 0, 0, 0⟩]
private def mask_g6_2_5 (i : Nat) : Bool := (i == 6)
private def pSt_g6_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (247698, 33878592, 10777470, 5555553102)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_5 : checkProfileCanon true 5 6 2 ivs_g6_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_5) (mask := mask_g6_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_6.symm)
    (by intro i hi; unfold mask_g6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_5_6.symm)
    (by decide +kernel)

private theorem hst_g6_2_6_6 : statsWU 240 67 32 = (246510, 33592284, 10724648, 5486552874) := by decide +kernel
private def ivs_g6_2_6 : List AQInterval := [⟨6, 212, 5, 775599, 1430633, 19488927135, 19059130965, 0⟩, ⟨6, 214, 4, 1430634, 2204583, 47973171636, 47634788289, 0⟩, ⟨6, 158, 0, 2204584, 4410000, 0, 0, 0⟩]
private def mask_g6_2_6 (i : Nat) : Bool := (i == 6)
private def pSt_g6_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (246510, 33592284, 10724648, 5486552874)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_6 : checkProfileCanon true 6 6 2 ivs_g6_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_6) (mask := mask_g6_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_6.symm)
    (by intro i hi; unfold mask_g6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_6_6.symm)
    (by decide +kernel)

private theorem hst_g6_2_7_6 : statsWU 239 67 32 = (245322, 33307164, 10671826, 5418124074) := by decide +kernel
private def ivs_g6_2_7 : List AQInterval := [⟨6, 216, 5, 906670, 1568890, 4806933879, 4382729454, 0⟩, ⟨6, 218, 4, 1568891, 2384390, 36093171636, 35757146469, 0⟩, ⟨6, 158, 0, 2384391, 4410000, 0, 0, 0⟩]
private def mask_g6_2_7 (i : Nat) : Bool := (i == 6)
private def pSt_g6_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (245322, 33307164, 10671826, 5418124074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_7 : checkProfileCanon true 7 6 2 ivs_g6_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_7) (mask := mask_g6_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_6.symm)
    (by intro i hi; unfold mask_g6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_7_6.symm)
    (by decide +kernel)

private theorem hst_g6_2_8_6 : statsWU 238 67 32 = (244134, 33023232, 10619004, 5350264326) := by decide +kernel
private def ivs_g6_2_8 : List AQInterval := [⟨6, 212, 5, 1037741, 1427899, 3008961121, 2595928673, 0⟩, ⟨6, 214, 4, 1427900, 2136439, 47849171636, 47510812903, 0⟩, ⟨6, 201, 2, 2136440, 3914165, 156445602429, 156256712211, 0⟩, ⟨6, 133, 0, 3914166, 4410000, 0, 0, 0⟩]
private def mask_g6_2_8 (i : Nat) : Bool := (i == 6)
private def pSt_g6_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (244134, 33023232, 10619004, 5350264326)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_8 : checkProfileCanon true 8 6 2 ivs_g6_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_8) (mask := mask_g6_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_6.symm)
    (by intro i hi; unfold mask_g6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_8_6.symm)
    (by decide +kernel)

private theorem hst_g6_2_9_6 : statsWU 237 67 32 = (242946, 32740488, 10566182, 5282971254) := by decide +kernel
private def ivs_g6_2_9 : List AQInterval := [⟨6, 217, 5, 1168812, 1360854, 0, 0, 0⟩, ⟨6, 213, 4, 1360855, 2064667, 46977177140, 46641176587, 0⟩, ⟨6, 213, 3, 2064668, 3071957, 76647401556, 76394604660, 0⟩, ⟨6, 148, 0, 3071958, 4410000, 0, 0, 0⟩]
private def mask_g6_2_9 (i : Nat) : Bool := (i == 6)
private def pSt_g6_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (242946, 32740488, 10566182, 5282971254)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_9 : checkProfileCanon true 9 6 2 ivs_g6_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_9) (mask := mask_g6_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_6.symm)
    (by intro i hi; unfold mask_g6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_9_6.symm)
    (by decide +kernel)

private theorem hst_g6_2_10_6 : statsWU 236 67 32 = (241758, 32458932, 10513360, 5216242482) := by decide +kernel
private def ivs_g6_2_10 : List AQInterval := [⟨6, 212, 4, 1299883, 1982361, 46135182659, 45801540286, 0⟩, ⟨6, 228, 4, 1982362, 2830683, 0, 0, 0⟩, ⟨6, 160, 0, 2830684, 4410000, 264924000000, 264871412586, 0⟩]
private def mask_g6_2_10 (i : Nat) : Bool := (i == 6)
private def pSt_g6_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (241758, 32458932, 10513360, 5216242482)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_10 : checkProfileCanon true 10 6 2 ivs_g6_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_10) (mask := mask_g6_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_6.symm)
    (by intro i hi; unfold mask_g6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_10_6.symm)
    (by decide +kernel)

private theorem hst_g6_2_11_6 : statsWU 235 67 32 = (240570, 32178564, 10460538, 5150075634) := by decide +kernel
private def ivs_g6_2_11 : List AQInterval := [⟨6, 216, 4, 1430954, 2011272, 48919160680, 48576240020, 0⟩, ⟨6, 229, 4, 2011273, 2833670, 0, 0, 0⟩, ⟨6, 164, 0, 2833671, 4410000, 274428000000, 274373526042, 0⟩]
private def mask_g6_2_11 (i : Nat) : Bool := (i == 6)
private def pSt_g6_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (240570, 32178564, 10460538, 5150075634)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_11 : checkProfileCanon true 11 6 2 ivs_g6_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_11) (mask := mask_g6_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_6.symm)
    (by intro i hi; unfold mask_g6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_11_6.symm)
    (by decide +kernel)

private theorem hst_g6_2_12_6 : statsWU 234 67 32 = (239382, 31899384, 10407716, 5084468334) := by decide +kernel
private def ivs_g6_2_12 : List AQInterval := [⟨6, 221, 4, 1562025, 2224082, 37757155230, 37414286577, 0⟩, ⟨6, 214, 3, 2224083, 3082083, 64863409920, 64616272656, 0⟩, ⟨6, 162, 0, 3082084, 4410000, 264924000000, 264871412586, 0⟩]
private def mask_g6_2_12 (i : Nat) : Bool := (i == 6)
private def pSt_g6_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (239382, 31899384, 10407716, 5084468334)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_12 : checkProfileCanon true 12 6 2 ivs_g6_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_12) (mask := mask_g6_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_6.symm)
    (by intro i hi; unfold mask_g6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_12_6.symm)
    (by decide +kernel)

private theorem hst_g6_2_13_6 : statsWU 233 67 32 = (238194, 31621392, 10354894, 5019418206) := by decide +kernel
private def ivs_g6_2_13 : List AQInterval := [⟨6, 225, 4, 1693096, 2405511, 25877155230, 25536644757, 0⟩, ⟨6, 219, 3, 2405512, 3371819, 57639401556, 57390377748, 0⟩, ⟨6, 159, 0, 3371820, 4410000, 255420000000, 255369299130, 0⟩]
private def mask_g6_2_13 (i : Nat) : Bool := (i == 6)
private def pSt_g6_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (238194, 31621392, 10354894, 5019418206)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_13 : checkProfileCanon true 13 6 2 ivs_g6_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_13) (mask := mask_g6_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_6.symm)
    (by intro i hi; unfold mask_g6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_13_6.symm)
    (by decide +kernel)

private theorem hst_g6_2_14_6 : statsWU 232 67 32 = (237006, 31344588, 10302072, 4954922874) := by decide +kernel
private def ivs_g6_2_14 : List AQInterval := [⟨6, 229, 4, 1824167, 2569269, 13997155230, 13659002937, 0⟩, ⟨6, 223, 3, 2569270, 3605095, 49293397384, 49044373973, 0⟩, ⟨6, 157, 0, 3605096, 4410000, 0, 0, 0⟩]
private def mask_g6_2_14 (i : Nat) : Bool := (i == 6)
private def pSt_g6_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (237006, 31344588, 10302072, 4954922874)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_14 : checkProfileCanon true 14 6 2 ivs_g6_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_14) (mask := mask_g6_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_6.symm)
    (by intro i hi; unfold mask_g6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_14_6.symm)
    (by decide +kernel)

private theorem hst_g6_2_15_6 : statsWU 231 67 32 = (235818, 31068972, 10249250, 4890979962) := by decide +kernel
private def ivs_g6_2_15 : List AQInterval := [⟨6, 226, 4, 1955238, 2420857, 11653171636, 11321997809, 0⟩, ⟨6, 217, 3, 2420858, 3202002, 55359409920, 55114159200, 0⟩, ⟨6, 208, 2, 3202003, 4410000, 105979616400, 105806290170, 0⟩]
private def mask_g6_2_15 (i : Nat) : Bool := (i == 6)
private def pSt_g6_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (235818, 31068972, 10249250, 4890979962)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_15 : checkProfileCanon true 15 6 2 ivs_g6_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_15) (mask := mask_g6_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_6.symm)
    (by intro i hi; unfold mask_g6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_15_6.symm)
    (by decide +kernel)

private theorem hst_g6_2_16_6 : statsWU 230 67 32 = (234630, 30794544, 10196428, 4827587094) := by decide +kernel
private def ivs_g6_2_16 : List AQInterval := [⟨6, 229, 4, 2086309, 2519983, 0, 0, 0⟩, ⟨6, 220, 3, 2519984, 3399126, 45855409920, 45612045744, 0⟩, ⟨6, 189, 1, 3399127, 4410000, 188887811700, 188775562332, 0⟩]
private def mask_g6_2_16 (i : Nat) : Bool := (i == 6)
private def pSt_g6_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (234630, 30794544, 10196428, 4827587094)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_16 : checkProfileCanon true 16 6 2 ivs_g6_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_16) (mask := mask_g6_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_6.symm)
    (by intro i hi; unfold mask_g6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_16_6.symm)
    (by decide +kernel)

private theorem hst_g6_2_17_6 : statsWU 229 67 32 = (233442, 30521304, 10143606, 4764741894) := by decide +kernel
private theorem hst_g6_2_17_10 : statsWU 225 85 40 = (346081, 45990110, 18927035, 7137095500) := by decide +kernel
private def ivs_g6_2_17 : List AQInterval := [⟨6, 232, 4, 2217380, 2374400, 0, 0, 0⟩, ⟨10, 235, 4, 2374401, 3184227, 28032837351, 27565700949, 0⟩, ⟨10, 204, 2, 3184228, 4410000, 173611467619, 173365650380, 0⟩]
private def mask_g6_2_17 (i : Nat) : Bool := (i == 6) || ((i == 10))
private def pSt_g6_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (233442, 30521304, 10143606, 4764741894)
  | 10 => (346081, 45990110, 18927035, 7137095500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_17 : checkProfileCanon true 17 6 2 ivs_g6_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_17) (mask := mask_g6_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_6.symm | inr hi => subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_17_6.symm | inr hi => subst hi; exact hst_g6_2_17_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_18_10 : statsWU 224 85 40 = (344195, 45565760, 18820640, 7041616750) := by decide +kernel
private def ivs_g6_2_18 : List AQInterval := [⟨10, 238, 4, 2348451, 3217953, 30950813731, 30473720966, 0⟩, ⟨10, 233, 3, 3217954, 4410000, 80239130985, 79878204390, 0⟩]
private def mask_g6_2_18 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (344195, 45565760, 18820640, 7041616750)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_18 : checkProfileCanon true 18 6 2 ivs_g6_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_18) (mask := mask_g6_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_18_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_19_10 : statsWU 223 85 40 = (342309, 45143296, 18714245, 6946984814) := by decide +kernel
private def ivs_g6_2_19 : List AQInterval := [⟨10, 239, 4, 2479522, 3155452, 30386805948, 29906735286, 0⟩, ⟨10, 233, 3, 3155453, 4384557, 79337130985, 78976383437, 0⟩, ⟨10, 153, 0, 4384558, 4410000, 326360000000, 326295217540, 0⟩]
private def mask_g6_2_19 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (342309, 45143296, 18714245, 6946984814)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_19 : checkProfileCanon true 19 6 2 ivs_g6_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_19) (mask := mask_g6_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_19_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_20_10 : statsWU 222 85 40 = (340423, 44722718, 18607850, 6853195920) := by decide +kernel
private def ivs_g6_2_20 : List AQInterval := [⟨10, 244, 4, 2610593, 3359356, 12812798212, 12333144797, 0⟩, ⟨10, 232, 3, 3359357, 4410000, 55339155101, 54992745208, 0⟩]
private def mask_g6_2_20 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (340423, 44722718, 18607850, 6853195920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_20 : checkProfileCanon true 20 6 2 ivs_g6_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_20) (mask := mask_g6_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_20_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_21_10 : statsWU 221 85 40 = (338537, 44304026, 18501455, 6760246296) := by decide +kernel
private def ivs_g6_2_21 : List AQInterval := [⟨10, 245, 4, 2741664, 3360970, 0, 0, 0⟩, ⟨10, 233, 3, 3360971, 4410000, 56809149029, 56460036757, 0⟩]
private def mask_g6_2_21 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (338537, 44304026, 18501455, 6760246296)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_21 : checkProfileCanon true 21 6 2 ivs_g6_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_21) (mask := mask_g6_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_21_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_22_10 : statsWU 220 85 40 = (336651, 43887220, 18395060, 6668132170) := by decide +kernel
private def ivs_g6_2_22 : List AQInterval := [⟨10, 246, 4, 2872735, 3098152, 0, 0, 0⟩, ⟨10, 232, 3, 3098153, 4255582, 74201136970, 73843784963, 0⟩, ⟨10, 183, 1, 4255583, 4410000, 216891753879, 216750990780, 0⟩]
private def mask_g6_2_22 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (336651, 43887220, 18395060, 6668132170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_22 : checkProfileCanon true 22 6 2 ivs_g6_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_22) (mask := mask_g6_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_22_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_23_10 : statsWU 219 85 40 = (334765, 43472300, 18288665, 6576849770) := by decide +kernel
private def ivs_g6_2_23 : List AQInterval := [⟨10, 226, 3, 3003806, 3841745, 81333155101, 80981585399, 0⟩, ⟨10, 204, 2, 3841746, 4410000, 105929501366, 105710516563, 0⟩]
private def mask_g6_2_23 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (334765, 43472300, 18288665, 6576849770)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_23 : checkProfileCanon true 23 6 2 ivs_g6_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_23) (mask := mask_g6_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_23_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_24_10 : statsWU 218 85 40 = (332879, 43059266, 18182270, 6486395324) := by decide +kernel
private def ivs_g6_2_24 : List AQInterval := [⟨10, 235, 3, 3134877, 4298219, 77321119109, 76956056965, 0⟩, ⟨10, 204, 2, 4298220, 4410000, 72301518445, 72095989163, 0⟩]
private def mask_g6_2_24 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (332879, 43059266, 18182270, 6486395324)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_24 : checkProfileCanon true 24 6 2 ivs_g6_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_24) (mask := mask_g6_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_24_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_25_10 : statsWU 217 85 40 = (330993, 42648118, 18075875, 6396765060) := by decide +kernel
private def ivs_g6_2_25 : List AQInterval := [⟨10, 236, 3, 3265948, 4410000, 58627130985, 58270494372, 0⟩]
private def mask_g6_2_25 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (330993, 42648118, 18075875, 6396765060)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_25 : checkProfileCanon true 25 6 2 ivs_g6_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_25) (mask := mask_g6_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_25_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_26_10 : statsWU 216 85 40 = (329107, 42238856, 17969480, 6307955206) := by decide +kernel
private def ivs_g6_2_26 : List AQInterval := [⟨10, 237, 3, 3397019, 4410000, 58989125031, 58630052823, 0⟩]
private def mask_g6_2_26 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (329107, 42238856, 17969480, 6307955206)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_26 : checkProfileCanon true 26 6 2 ivs_g6_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_26) (mask := mask_g6_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_26_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_27_10 : statsWU 215 85 40 = (327221, 41831480, 17863085, 6219961990) := by decide +kernel
private def ivs_g6_2_27 : List AQInterval := [⟨10, 235, 3, 3528090, 4410000, 35023155101, 34680777934, 0⟩]
private def mask_g6_2_27 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (327221, 41831480, 17863085, 6219961990)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_27 : checkProfileCanon true 27 6 2 ivs_g6_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_27) (mask := mask_g6_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_27_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_28_10 : statsWU 214 85 40 = (325335, 41425990, 17756690, 6132781640) := by decide +kernel
private def ivs_g6_2_28 : List AQInterval := [⟨10, 234, 3, 3659161, 4410000, 12433179649, 12105032153, 0⟩]
private def mask_g6_2_28 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (325335, 41425990, 17756690, 6132781640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_28 : checkProfileCanon true 28 6 2 ivs_g6_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_28) (mask := mask_g6_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_28_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_29_10 : statsWU 213 85 40 = (323449, 41022386, 17650295, 6046410384) := by decide +kernel
private def ivs_g6_2_29 : List AQInterval := [⟨10, 234, 3, 3790232, 4410000, 0, 0, 0⟩]
private def mask_g6_2_29 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (323449, 41022386, 17650295, 6046410384)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_29 : checkProfileCanon true 29 6 2 ivs_g6_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_29) (mask := mask_g6_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_29_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_30_10 : statsWU 212 85 40 = (321563, 40620668, 17543900, 5960844450) := by decide +kernel
private def ivs_g6_2_30 : List AQInterval := [⟨10, 235, 3, 3921303, 4410000, 0, 0, 0⟩]
private def mask_g6_2_30 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (321563, 40620668, 17543900, 5960844450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_30 : checkProfileCanon true 30 6 2 ivs_g6_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_30) (mask := mask_g6_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_30_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_31_10 : statsWU 211 85 40 = (319677, 40220836, 17437505, 5876080066) := by decide +kernel
private def ivs_g6_2_31 : List AQInterval := [⟨10, 236, 3, 4052374, 4410000, 0, 0, 0⟩]
private def mask_g6_2_31 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (319677, 40220836, 17437505, 5876080066)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_31 : checkProfileCanon true 31 6 2 ivs_g6_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_31) (mask := mask_g6_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_31_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_32_10 : statsWU 210 85 40 = (317791, 39822890, 17331110, 5792113460) := by decide +kernel
private def ivs_g6_2_32 : List AQInterval := [⟨10, 212, 2, 4183445, 4410000, 92823484410, 92600369616, 0⟩]
private def mask_g6_2_32 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (317791, 39822890, 17331110, 5792113460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_32 : checkProfileCanon true 32 6 2 ivs_g6_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_32) (mask := mask_g6_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_32_10.symm)
    (by decide +kernel)

theorem groupHi_6_2_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 6 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g6_2_4, hpr_g6_2_4⟩
  | 5 => exact ⟨ivs_g6_2_5, hpr_g6_2_5⟩
  | 6 => exact ⟨ivs_g6_2_6, hpr_g6_2_6⟩
  | 7 => exact ⟨ivs_g6_2_7, hpr_g6_2_7⟩
  | 8 => exact ⟨ivs_g6_2_8, hpr_g6_2_8⟩
  | 9 => exact ⟨ivs_g6_2_9, hpr_g6_2_9⟩
  | 10 => exact ⟨ivs_g6_2_10, hpr_g6_2_10⟩
  | 11 => exact ⟨ivs_g6_2_11, hpr_g6_2_11⟩
  | 12 => exact ⟨ivs_g6_2_12, hpr_g6_2_12⟩
  | 13 => exact ⟨ivs_g6_2_13, hpr_g6_2_13⟩
  | 14 => exact ⟨ivs_g6_2_14, hpr_g6_2_14⟩
  | 15 => exact ⟨ivs_g6_2_15, hpr_g6_2_15⟩
  | 16 => exact ⟨ivs_g6_2_16, hpr_g6_2_16⟩
  | 17 => exact ⟨ivs_g6_2_17, hpr_g6_2_17⟩
  | 18 => exact ⟨ivs_g6_2_18, hpr_g6_2_18⟩
  | 19 => exact ⟨ivs_g6_2_19, hpr_g6_2_19⟩
  | 20 => exact ⟨ivs_g6_2_20, hpr_g6_2_20⟩
  | 21 => exact ⟨ivs_g6_2_21, hpr_g6_2_21⟩
  | 22 => exact ⟨ivs_g6_2_22, hpr_g6_2_22⟩
  | 23 => exact ⟨ivs_g6_2_23, hpr_g6_2_23⟩
  | 24 => exact ⟨ivs_g6_2_24, hpr_g6_2_24⟩
  | 25 => exact ⟨ivs_g6_2_25, hpr_g6_2_25⟩
  | 26 => exact ⟨ivs_g6_2_26, hpr_g6_2_26⟩
  | 27 => exact ⟨ivs_g6_2_27, hpr_g6_2_27⟩
  | 28 => exact ⟨ivs_g6_2_28, hpr_g6_2_28⟩
  | 29 => exact ⟨ivs_g6_2_29, hpr_g6_2_29⟩
  | 30 => exact ⟨ivs_g6_2_30, hpr_g6_2_30⟩
  | 31 => exact ⟨ivs_g6_2_31, hpr_g6_2_31⟩
  | 32 => exact ⟨ivs_g6_2_32, hpr_g6_2_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
