import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def pB_g9_1_6 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1088)) (.node (.leaf 2207) (.leaf 3356))) (.node (.node (.leaf 5589) (.leaf 7881)) (.node (.leaf 10230) (.leaf 13656)))) (.node (.node (.node (.leaf 17166) (.leaf 20757)) (.node (.leaf 25415) (.leaf 30179))) (.node (.node (.leaf 35045) (.leaf 40965)) (.node (.leaf 47010) (.leaf 53175))))) (.node (.node (.node (.node (.leaf 60378) (.leaf 67722)) (.node (.leaf 75201) (.leaf 83699))) (.node (.node (.leaf 92351) (.leaf 101150)) (.node (.leaf 110946) (.leaf 120906)))) (.node (.node (.node (.leaf 131022) (.leaf 142110)) (.node (.leaf 153369) (.leaf 164790))) (.node (.node (.leaf 177155) (.leaf 189695)) (.node (.leaf 202400) (.leaf 216018)))))) (.node (.node (.node (.node (.node (.leaf 229812) (.leaf 243771)) (.node (.leaf 258610) (.leaf 273625))) (.node (.node (.leaf 288805) (.leaf 304832)) (.node (.leaf 321035) (.leaf 337403)))) (.node (.node (.node (.leaf 354585) (.leaf 371943)) (.node (.leaf 389466) (.leaf 407770))) (.node (.node (.leaf 426250) (.leaf 444895)) (.node (.leaf 464288) (.leaf 483857))))) (.node (.node (.node (.node (.leaf 503591) (.leaf 524040)) (.node (.leaf 544665) (.leaf 565455))) (.node (.node (.leaf 586927) (.leaf 608575)) (.node (.leaf 630388) (.leaf 652850)))) (.node (.node (.node (.leaf 675488) (.leaf 698291)) (.node (.leaf 721710) (.leaf 745305))) (.node (.node (.leaf 769065) (.leaf 793408)) (.node (.leaf 817927) (.leaf 842611))))))) (.node (.node (.node (.node (.node (.node (.leaf 867845) (.leaf 893255)) (.node (.leaf 918830) (.leaf 944922))) (.node (.node (.leaf 971190) (.leaf 997623)) (.node (.leaf 1024540) (.leaf 1051633)))) (.node (.node (.node (.leaf 1078891) (.leaf 1106600)) (.node (.leaf 1134485) (.leaf 1162535))) (.node (.node (.leaf 1191003) (.leaf 1219647)) (.node (.leaf 1248456) (.leaf 1277650))))) (.node (.node (.node (.node (.leaf 1307020) (.leaf 1336555)) (.node (.leaf 1366442) (.leaf 1396505))) (.node (.node (.leaf 1426733) (.leaf 1457280)) (.node (.leaf 1488003) (.leaf 1518891)))) (.node (.node (.node (.leaf 1550065) (.leaf 1581415)) (.node (.leaf 1612930) (.leaf 1644698))) (.node (.node (.leaf 1676642) (.leaf 1708751)) (.node (.leaf 1741080) (.leaf 1773585)))))) (.node (.node (.node (.node (.node (.leaf 1806255) (.leaf 1839112)) (.node (.leaf 1872145) (.leaf 1905343))) (.node (.node (.leaf 1938696) (.leaf 1972194)) (.node (.leaf 2005827) (.leaf 2039586)))) (.node (.node (.node (.leaf 2073462) (.leaf 2107446)) (.node (.leaf 2141530) (.leaf 2175706))) (.node (.node (.leaf 2209966) (.leaf 2244303)) (.node (.leaf 2278710) (.leaf 2313180))))) (.node (.node (.node (.node (.leaf 2347707) (.leaf 2382285)) (.node (.leaf 2416908) (.leaf 2451571))) (.node (.node (.leaf 2486269) (.leaf 2520997)) (.node (.leaf 2555751) (.leaf 2590527)))) (.node (.node (.node (.leaf 2625321) (.leaf 2660130)) (.node (.leaf 2694951) (.leaf 2729781))) (.node (.node (.leaf 2764618) (.leaf 2799460)) (.node (.leaf 2834305) (.leaf 2869152)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2904000) (.leaf 2938848)) (.node (.leaf 2973696) (.leaf 3008544))) (.node (.node (.leaf 3043392) (.leaf 3078240)) (.node (.leaf 3113088) (.leaf 3147936)))) (.node (.node (.node (.leaf 3182784) (.leaf 3217632)) (.node (.leaf 3252480) (.leaf 3287328))) (.node (.node (.leaf 3322176) (.leaf 3357024)) (.node (.leaf 3391872) (.leaf 3426720))))) (.node (.node (.node (.node (.leaf 3461568) (.leaf 3496416)) (.node (.leaf 3531264) (.leaf 3566112))) (.node (.node (.leaf 3600960) (.leaf 3635808)) (.node (.leaf 3670656) (.leaf 3705504)))) (.node (.node (.node (.leaf 3740352) (.leaf 3775200)) (.node (.leaf 3810048) (.leaf 3844896))) (.node (.node (.leaf 3879744) (.leaf 3914592)) (.node (.leaf 3949440) (.leaf 3984288)))))) (.node (.node (.node (.node (.node (.leaf 4019136) (.leaf 4053984)) (.node (.leaf 4088832) (.leaf 4123680))) (.node (.node (.leaf 4158528) (.leaf 4193376)) (.node (.leaf 4228224) (.leaf 4263072)))) (.node (.node (.node (.leaf 4297920) (.leaf 4332768)) (.node (.leaf 4367616) (.leaf 4402464))) (.node (.node (.leaf 4437312) (.leaf 4472160)) (.node (.leaf 4507008) (.leaf 4541856))))) (.node (.node (.node (.node (.leaf 4576704) (.leaf 4611552)) (.node (.leaf 4646400) (.leaf 4681248))) (.node (.node (.leaf 4716096) (.leaf 4750944)) (.node (.leaf 4785792) (.leaf 4820640)))) (.node (.node (.node (.leaf 4855488) (.leaf 4890336)) (.node (.leaf 4925184) (.leaf 4960032))) (.node (.node (.leaf 4994880) (.leaf 5029728)) (.node (.leaf 5064576) (.leaf 5099424))))))) (.node (.node (.node (.node (.node (.node (.leaf 5134272) (.leaf 5169120)) (.node (.leaf 5203968) (.leaf 5238816))) (.node (.node (.leaf 5273664) (.leaf 5308512)) (.node (.leaf 5343360) (.leaf 5378208)))) (.node (.node (.node (.leaf 5413056) (.leaf 5447904)) (.node (.leaf 5482752) (.leaf 5517600))) (.node (.node (.leaf 5552448) (.leaf 5587296)) (.node (.leaf 5622144) (.leaf 5656992))))) (.node (.node (.node (.node (.leaf 5691840) (.leaf 5726688)) (.node (.leaf 5761536) (.leaf 5796384))) (.node (.node (.leaf 5831232) (.leaf 5866080)) (.node (.leaf 5900928) (.leaf 5935776)))) (.node (.node (.node (.leaf 5970624) (.leaf 6005472)) (.node (.leaf 6040320) (.leaf 6075168))) (.node (.node (.leaf 6110016) (.leaf 6144864)) (.node (.leaf 6179712) (.leaf 6214560)))))) (.node (.node (.node (.node (.node (.leaf 6249408) (.leaf 6284256)) (.node (.leaf 6319104) (.leaf 6353952))) (.node (.node (.leaf 6388800) (.leaf 6423648)) (.node (.leaf 6458496) (.leaf 6493344)))) (.node (.node (.node (.leaf 6528192) (.leaf 6563040)) (.node (.leaf 6597888) (.leaf 6632736))) (.node (.node (.leaf 6667584) (.leaf 6702432)) (.node (.leaf 6737280) (.leaf 6772128))))) (.node (.node (.node (.node (.leaf 6806976) (.leaf 6841824)) (.node (.leaf 6876672) (.leaf 6911520))) (.node (.node (.leaf 6946368) (.leaf 6981216)) (.node (.leaf 7016064) (.leaf 7050912)))) (.node (.node (.node (.leaf 7085760) (.leaf 7120608)) (.node (.leaf 7155456) (.leaf 7190304))) (.node (.node (.leaf 7225152) (.leaf 7260000)) (.node (.leaf 7294848) (.leaf 7329696))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 7364544) (.leaf 7399392)) (.node (.leaf 7434240) (.leaf 7469088))) (.node (.node (.leaf 7503936) (.leaf 7538784)) (.node (.leaf 7573632) (.leaf 7608480)))) (.node (.node (.node (.leaf 7643328) (.leaf 7678176)) (.node (.leaf 7713024) (.leaf 7747872))) (.node (.node (.leaf 7782720) (.leaf 7817568)) (.node (.leaf 7852416) (.leaf 7887264))))) (.node (.node (.node (.node (.leaf 7922112) (.leaf 7956960)) (.node (.leaf 7991808) (.leaf 8026656))) (.node (.node (.leaf 8061504) (.leaf 8096352)) (.node (.leaf 8131200) (.leaf 8166048)))) (.node (.node (.node (.leaf 8200896) (.leaf 8235744)) (.node (.leaf 8270592) (.leaf 8305440))) (.node (.node (.leaf 8340288) (.leaf 8375136)) (.node (.leaf 8409984) (.leaf 8444832)))))) (.node (.node (.node (.node (.node (.leaf 8479680) (.leaf 8514528)) (.node (.leaf 8549376) (.leaf 8584224))) (.node (.node (.leaf 8619072) (.leaf 8653920)) (.node (.leaf 8688768) (.leaf 8723616)))) (.node (.node (.node (.leaf 8758464) (.leaf 8793312)) (.node (.leaf 8828160) (.leaf 8863008))) (.node (.node (.leaf 8897856) (.leaf 8932704)) (.node (.leaf 8967552) (.leaf 9002400))))) (.node (.node (.node (.node (.leaf 9037248) (.leaf 9072096)) (.node (.leaf 9106944) (.leaf 9141792))) (.node (.node (.leaf 9176640) (.leaf 9211488)) (.node (.leaf 9246336) (.leaf 9281184)))) (.node (.node (.node (.leaf 9316032) (.leaf 9350880)) (.node (.leaf 9385728) (.leaf 9420576))) (.node (.node (.leaf 9455424) (.leaf 9490272)) (.node (.leaf 9525120) (.leaf 9559968))))))) (.node (.node (.node (.node (.node (.node (.leaf 9594816) (.leaf 9629664)) (.node (.leaf 9664512) (.leaf 9699360))) (.node (.node (.leaf 9734208) (.leaf 9769056)) (.node (.leaf 9803904) (.leaf 9838752)))) (.node (.node (.node (.leaf 9873600) (.leaf 9908448)) (.node (.leaf 9943296) (.leaf 9978144))) (.node (.node (.leaf 10012992) (.leaf 10047840)) (.node (.leaf 10082688) (.leaf 10117536))))) (.node (.node (.node (.node (.leaf 10152384) (.leaf 10187232)) (.node (.leaf 10222080) (.leaf 10256928))) (.node (.node (.leaf 10291776) (.leaf 10326624)) (.node (.leaf 10361472) (.leaf 10396320)))) (.node (.node (.node (.leaf 10431168) (.leaf 10466016)) (.node (.leaf 10500864) (.leaf 10535712))) (.node (.node (.leaf 10570560) (.leaf 10605408)) (.node (.leaf 10640256) (.leaf 10675104)))))) (.node (.node (.node (.node (.node (.leaf 10709952) (.leaf 10744800)) (.node (.leaf 10779648) (.leaf 10814496))) (.node (.node (.leaf 10849344) (.leaf 10884192)) (.node (.leaf 10919040) (.leaf 10953888)))) (.node (.node (.node (.leaf 10988736) (.leaf 11023584)) (.node (.leaf 11058432) (.leaf 11093280))) (.node (.node (.leaf 11128128) (.leaf 11162976)) (.node (.leaf 11197824) (.leaf 11232672))))) (.node (.node (.node (.node (.leaf 11267520) (.leaf 11302368)) (.node (.leaf 11337216) (.leaf 11372064))) (.node (.node (.leaf 11406912) (.leaf 11441760)) (.node (.leaf 11476608) (.leaf 11511456)))) (.node (.node (.node (.leaf 11546304) (.leaf 11581152)) (.node (.leaf 11616000) (.leaf 11650848))) (.node (.node (.leaf 11685696) (.leaf 11720544)) (.node (.leaf 11755392) (.leaf 11790240)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 11825088) (.leaf 11859936)) (.node (.leaf 11894784) (.leaf 11929632))) (.node (.node (.leaf 11964480) (.leaf 11999328)) (.node (.leaf 12034176) (.leaf 12069024)))) (.node (.node (.node (.leaf 12103872) (.leaf 12138720)) (.node (.leaf 12173568) (.leaf 12208416))) (.node (.node (.leaf 12243264) (.leaf 12278112)) (.node (.leaf 12312960) (.leaf 12347808))))) (.node (.node (.node (.node (.leaf 12382656) (.leaf 12417504)) (.node (.leaf 12452352) (.leaf 12487200))) (.node (.node (.leaf 12522048) (.leaf 12556896)) (.node (.leaf 12591744) (.leaf 12626592)))) (.node (.node (.node (.leaf 12661440) (.leaf 12696288)) (.node (.leaf 12731136) (.leaf 12765984))) (.node (.node (.leaf 12800832) (.leaf 12835680)) (.node (.leaf 12870528) (.leaf 12905376)))))) (.node (.node (.node (.node (.node (.leaf 12940224) (.leaf 12975072)) (.node (.leaf 13009920) (.leaf 13044768))) (.node (.node (.leaf 13079616) (.leaf 13114464)) (.node (.leaf 13149312) (.leaf 13184160)))) (.node (.node (.node (.leaf 13219008) (.leaf 13253856)) (.node (.leaf 13288704) (.leaf 13323552))) (.node (.node (.leaf 13358400) (.leaf 13393248)) (.node (.leaf 13428096) (.leaf 13462944))))) (.node (.node (.node (.node (.leaf 13497792) (.leaf 13532640)) (.node (.leaf 13567488) (.leaf 13602336))) (.node (.node (.leaf 13637184) (.leaf 13672032)) (.node (.leaf 13706880) (.leaf 13741728)))) (.node (.node (.node (.leaf 13776576) (.leaf 13811424)) (.node (.leaf 13846272) (.leaf 13881120))) (.node (.node (.leaf 13915968) (.leaf 13950816)) (.node (.leaf 13985664) (.leaf 14020512))))))) (.node (.node (.node (.node (.node (.node (.leaf 14055360) (.leaf 14090208)) (.node (.leaf 14125056) (.leaf 14159904))) (.node (.node (.leaf 14194752) (.leaf 14229600)) (.node (.leaf 14264448) (.leaf 14299296)))) (.node (.node (.node (.leaf 14334144) (.leaf 14368992)) (.node (.leaf 14403840) (.leaf 14438688))) (.node (.node (.leaf 14473536) (.leaf 14508384)) (.node (.leaf 14543232) (.leaf 14578080))))) (.node (.node (.node (.node (.leaf 14612928) (.leaf 14647776)) (.node (.leaf 14682624) (.leaf 14717472))) (.node (.node (.leaf 14752320) (.leaf 14787168)) (.node (.leaf 14822016) (.leaf 14856864)))) (.node (.node (.node (.leaf 14891712) (.leaf 14926560)) (.node (.leaf 14961408) (.leaf 14996256))) (.node (.node (.leaf 15031104) (.leaf 15065952)) (.node (.leaf 15100800) (.leaf 15135648)))))) (.node (.node (.node (.node (.node (.leaf 15170496) (.leaf 15205344)) (.node (.leaf 15240192) (.leaf 15275040))) (.node (.node (.leaf 15309888) (.leaf 15344736)) (.node (.leaf 15379584) (.leaf 15414432)))) (.node (.node (.node (.leaf 15449280) (.leaf 15484128)) (.node (.leaf 15518976) (.leaf 15553824))) (.node (.node (.leaf 15588672) (.leaf 15623520)) (.node (.leaf 15658368) (.leaf 15693216))))) (.node (.node (.node (.node (.leaf 15728064) (.leaf 15762912)) (.node (.leaf 15797760) (.leaf 15832608))) (.node (.node (.leaf 15867456) (.leaf 15902304)) (.node (.leaf 15937152) (.leaf 15972000)))) (.node (.node (.node (.leaf 16006848) (.leaf 16041696)) (.node (.leaf 16076544) (.leaf 16111392))) (.node (.node (.leaf 16146240) (.leaf 16181088)) (.node (.leaf 16215936) (.leaf 16250784))))))))))
private def pT_g9_1_6 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24530) (.leaf 27335))) (.node (.node (.leaf 30371) (.leaf 33649)) (.node (.leaf 37180) (.leaf 40975)))) (.node (.node (.node (.leaf 45045) (.leaf 49401)) (.node (.leaf 54054) (.leaf 59015))) (.node (.node (.leaf 64295) (.leaf 69905)) (.node (.leaf 75856) (.leaf 82159))))) (.node (.node (.node (.node (.leaf 88825) (.leaf 95865)) (.node (.leaf 103290) (.leaf 111111))) (.node (.node (.leaf 119339) (.leaf 127985)) (.node (.leaf 137060) (.leaf 146575)))) (.node (.node (.node (.leaf 156541) (.leaf 166969)) (.node (.leaf 177870) (.leaf 189255))) (.node (.node (.leaf 201135) (.leaf 213521)) (.node (.leaf 226424) (.leaf 239855))))))) (.node (.node (.node (.node (.node (.node (.leaf 253825) (.leaf 268345)) (.node (.leaf 283426) (.leaf 299079))) (.node (.node (.leaf 315315) (.leaf 332145)) (.node (.leaf 349580) (.leaf 367631)))) (.node (.node (.node (.leaf 386309) (.leaf 405625)) (.node (.leaf 425590) (.leaf 446215))) (.node (.node (.leaf 467511) (.leaf 489489)) (.node (.leaf 512160) (.leaf 535535))))) (.node (.node (.node (.node (.leaf 559625) (.leaf 584441)) (.node (.leaf 609994) (.leaf 636295))) (.node (.node (.leaf 663355) (.leaf 691185)) (.node (.leaf 719796) (.leaf 749199)))) (.node (.node (.node (.leaf 779405) (.leaf 810425)) (.node (.leaf 842270) (.leaf 874951))) (.node (.node (.leaf 908479) (.leaf 942865)) (.node (.leaf 978120) (.leaf 1014255)))))) (.node (.node (.node (.node (.node (.leaf 1051281) (.leaf 1089209)) (.node (.leaf 1128050) (.leaf 1167815))) (.node (.node (.leaf 1208514) (.leaf 1250157)) (.node (.leaf 1292754) (.leaf 1336314)))) (.node (.node (.node (.leaf 1380846) (.leaf 1426359)) (.node (.leaf 1472861) (.leaf 1520360))) (.node (.node (.leaf 1568864) (.leaf 1618380)) (.node (.leaf 1668915) (.leaf 1720476))))) (.node (.node (.node (.node (.leaf 1773069) (.leaf 1826700)) (.node (.leaf 1881375) (.leaf 1937099))) (.node (.node (.leaf 1993877) (.leaf 2051714)) (.node (.leaf 2110614) (.leaf 2170581)))) (.node (.node (.node (.leaf 2231619) (.leaf 2293731)) (.node (.leaf 2356920) (.leaf 2421189))) (.node (.node (.leaf 2486540) (.leaf 2552975)) (.node (.leaf 2620496) (.leaf 2689104)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2758800) (.leaf 2829585)) (.node (.leaf 2901459) (.leaf 2974422))) (.node (.node (.leaf 3048474) (.leaf 3123615)) (.node (.leaf 3199845) (.leaf 3277164)))) (.node (.node (.node (.leaf 3355572) (.leaf 3435069)) (.node (.leaf 3515655) (.leaf 3597330))) (.node (.node (.leaf 3680094) (.leaf 3763947)) (.node (.leaf 3848889) (.leaf 3934920))))) (.node (.node (.node (.node (.leaf 4022040) (.leaf 4110249)) (.node (.leaf 4199547) (.leaf 4289934))) (.node (.node (.leaf 4381410) (.leaf 4473975)) (.node (.leaf 4567629) (.leaf 4662372)))) (.node (.node (.node (.leaf 4758204) (.leaf 4855125)) (.node (.leaf 4953135) (.leaf 5052234))) (.node (.node (.leaf 5152422) (.leaf 5253699)) (.node (.leaf 5356065) (.leaf 5459520)))))) (.node (.node (.node (.node (.node (.leaf 5564064) (.leaf 5669697)) (.node (.leaf 5776419) (.leaf 5884230))) (.node (.node (.leaf 5993130) (.leaf 6103119)) (.node (.leaf 6214197) (.leaf 6326364)))) (.node (.node (.node (.leaf 6439620) (.leaf 6553965)) (.node (.leaf 6669399) (.leaf 6785922))) (.node (.node (.leaf 6903534) (.leaf 7022235)) (.node (.leaf 7142025) (.leaf 7262904))))) (.node (.node (.node (.node (.leaf 7384872) (.leaf 7507929)) (.node (.leaf 7632075) (.leaf 7757310))) (.node (.node (.leaf 7883634) (.leaf 8011047)) (.node (.leaf 8139549) (.leaf 8269140)))) (.node (.node (.node (.leaf 8399820) (.leaf 8531589)) (.node (.leaf 8664447) (.leaf 8798394))) (.node (.node (.leaf 8933430) (.leaf 9069555)) (.node (.leaf 9206769) (.leaf 9345072))))))) (.node (.node (.node (.node (.node (.node (.leaf 9484464) (.leaf 9624945)) (.node (.leaf 9766515) (.leaf 9909174))) (.node (.node (.leaf 10052922) (.leaf 10197759)) (.node (.leaf 10343685) (.leaf 10490700)))) (.node (.node (.node (.leaf 10638804) (.leaf 10787997)) (.node (.leaf 10938279) (.leaf 11089650))) (.node (.node (.leaf 11242110) (.leaf 11395659)) (.node (.leaf 11550297) (.leaf 11706024))))) (.node (.node (.node (.node (.leaf 11862840) (.leaf 12020745)) (.node (.leaf 12179739) (.leaf 12339822))) (.node (.node (.leaf 12500994) (.leaf 12663255)) (.node (.leaf 12826605) (.leaf 12991044)))) (.node (.node (.node (.leaf 13156572) (.leaf 13323189)) (.node (.leaf 13490895) (.leaf 13659690))) (.node (.node (.leaf 13829574) (.leaf 14000547)) (.node (.leaf 14172609) (.leaf 14345760)))))) (.node (.node (.node (.node (.node (.leaf 14520000) (.leaf 14695329)) (.node (.leaf 14871747) (.leaf 15049254))) (.node (.node (.leaf 15227850) (.leaf 15407535)) (.node (.leaf 15588309) (.leaf 15770172)))) (.node (.node (.node (.leaf 15953124) (.leaf 16137165)) (.node (.leaf 16322295) (.leaf 16508514))) (.node (.node (.leaf 16695822) (.leaf 16884219)) (.node (.leaf 17073705) (.leaf 17264280))))) (.node (.node (.node (.node (.leaf 17455944) (.leaf 17648697)) (.node (.leaf 17842539) (.leaf 18037470))) (.node (.node (.leaf 18233490) (.leaf 18430599)) (.node (.leaf 18628797) (.leaf 18828084)))) (.node (.node (.node (.leaf 19028460) (.leaf 19229925)) (.node (.leaf 19432479) (.leaf 19636122))) (.node (.node (.leaf 19840854) (.leaf 20046675)) (.node (.leaf 20253585) (.leaf 20461584))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 20670672) (.leaf 20880849)) (.node (.leaf 21092115) (.leaf 21304470))) (.node (.node (.leaf 21517914) (.leaf 21732447)) (.node (.leaf 21948069) (.leaf 22164780)))) (.node (.node (.node (.leaf 22382580) (.leaf 22601469)) (.node (.leaf 22821447) (.leaf 23042514))) (.node (.node (.leaf 23264670) (.leaf 23487915)) (.node (.leaf 23712249) (.leaf 23937672))))) (.node (.node (.node (.node (.leaf 24164184) (.leaf 24391785)) (.node (.leaf 24620475) (.leaf 24850254))) (.node (.node (.leaf 25081122) (.leaf 25313079)) (.node (.leaf 25546125) (.leaf 25780260)))) (.node (.node (.node (.leaf 26015484) (.leaf 26251797)) (.node (.leaf 26489199) (.leaf 26727690))) (.node (.node (.leaf 26967270) (.leaf 27207939)) (.node (.leaf 27449697) (.leaf 27692544)))))) (.node (.node (.node (.node (.node (.leaf 27936480) (.leaf 28181505)) (.node (.leaf 28427619) (.leaf 28674822))) (.node (.node (.leaf 28923114) (.leaf 29172495)) (.node (.leaf 29422965) (.leaf 29674524)))) (.node (.node (.node (.leaf 29927172) (.leaf 30180909)) (.node (.leaf 30435735) (.leaf 30691650))) (.node (.node (.leaf 30948654) (.leaf 31206747)) (.node (.leaf 31465929) (.leaf 31726200))))) (.node (.node (.node (.node (.leaf 31987560) (.leaf 32250009)) (.node (.leaf 32513547) (.leaf 32778174))) (.node (.node (.leaf 33043890) (.leaf 33310695)) (.node (.leaf 33578589) (.leaf 33847572)))) (.node (.node (.node (.leaf 34117644) (.leaf 34388805)) (.node (.leaf 34661055) (.leaf 34934394))) (.node (.node (.leaf 35208822) (.leaf 35484339)) (.node (.leaf 35760945) (.leaf 36038640))))))) (.node (.node (.node (.node (.node (.node (.leaf 36317424) (.leaf 36597297)) (.node (.leaf 36878259) (.leaf 37160310))) (.node (.node (.leaf 37443450) (.leaf 37727679)) (.node (.leaf 38012997) (.leaf 38299404)))) (.node (.node (.node (.leaf 38586900) (.leaf 38875485)) (.node (.leaf 39165159) (.leaf 39455922))) (.node (.node (.leaf 39747774) (.leaf 40040715)) (.node (.leaf 40334745) (.leaf 40629864))))) (.node (.node (.node (.node (.leaf 40926072) (.leaf 41223369)) (.node (.leaf 41521755) (.leaf 41821230))) (.node (.node (.leaf 42121794) (.leaf 42423447)) (.node (.leaf 42726189) (.leaf 43030020)))) (.node (.node (.node (.leaf 43334940) (.leaf 43640949)) (.node (.leaf 43948047) (.leaf 44256234))) (.node (.node (.leaf 44565510) (.leaf 44875875)) (.node (.leaf 45187329) (.leaf 45499872)))))) (.node (.node (.node (.node (.node (.leaf 45813504) (.leaf 46128225)) (.node (.leaf 46444035) (.leaf 46760934))) (.node (.node (.leaf 47078922) (.leaf 47397999)) (.node (.leaf 47718165) (.leaf 48039420)))) (.node (.node (.node (.leaf 48361764) (.leaf 48685197)) (.node (.leaf 49009719) (.leaf 49335330))) (.node (.node (.leaf 49662030) (.leaf 49989819)) (.node (.leaf 50318697) (.leaf 50648664))))) (.node (.node (.node (.node (.leaf 50979720) (.leaf 51311865)) (.node (.leaf 51645099) (.leaf 51979422))) (.node (.node (.leaf 52314834) (.leaf 52651335)) (.node (.leaf 52988925) (.leaf 53327604)))) (.node (.node (.node (.leaf 53667372) (.leaf 54008229)) (.node (.leaf 54350175) (.leaf 54693210))) (.node (.node (.leaf 55037334) (.leaf 55382547)) (.node (.leaf 55728849) (.leaf 56076240)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 56424720) (.leaf 56774289)) (.node (.leaf 57124947) (.leaf 57476694))) (.node (.node (.leaf 57829530) (.leaf 58183455)) (.node (.leaf 58538469) (.leaf 58894572)))) (.node (.node (.node (.leaf 59251764) (.leaf 59610045)) (.node (.leaf 59969415) (.leaf 60329874))) (.node (.node (.leaf 60691422) (.leaf 61054059)) (.node (.leaf 61417785) (.leaf 61782600))))) (.node (.node (.node (.node (.leaf 62148504) (.leaf 62515497)) (.node (.leaf 62883579) (.leaf 63252750))) (.node (.node (.leaf 63623010) (.leaf 63994359)) (.node (.leaf 64366797) (.leaf 64740324)))) (.node (.node (.node (.leaf 65114940) (.leaf 65490645)) (.node (.leaf 65867439) (.leaf 66245322))) (.node (.node (.leaf 66624294) (.leaf 67004355)) (.node (.leaf 67385505) (.leaf 67767744)))))) (.node (.node (.node (.node (.node (.leaf 68151072) (.leaf 68535489)) (.node (.leaf 68920995) (.leaf 69307590))) (.node (.node (.leaf 69695274) (.leaf 70084047)) (.node (.leaf 70473909) (.leaf 70864860)))) (.node (.node (.node (.leaf 71256900) (.leaf 71650029)) (.node (.leaf 72044247) (.leaf 72439554))) (.node (.node (.leaf 72835950) (.leaf 73233435)) (.node (.leaf 73632009) (.leaf 74031672))))) (.node (.node (.node (.node (.leaf 74432424) (.leaf 74834265)) (.node (.leaf 75237195) (.leaf 75641214))) (.node (.node (.leaf 76046322) (.leaf 76452519)) (.node (.leaf 76859805) (.leaf 77268180)))) (.node (.node (.node (.leaf 77677644) (.leaf 78088197)) (.node (.leaf 78499839) (.leaf 78912570))) (.node (.node (.leaf 79326390) (.leaf 79741299)) (.node (.leaf 80157297) (.leaf 80574384))))))) (.node (.node (.node (.node (.node (.node (.leaf 80992560) (.leaf 81411825)) (.node (.leaf 81832179) (.leaf 82253622))) (.node (.node (.leaf 82676154) (.leaf 83099775)) (.node (.leaf 83524485) (.leaf 83950284)))) (.node (.node (.node (.leaf 84377172) (.leaf 84805149)) (.node (.leaf 85234215) (.leaf 85664370))) (.node (.node (.leaf 86095614) (.leaf 86527947)) (.node (.leaf 86961369) (.leaf 87395880))))) (.node (.node (.node (.node (.leaf 87831480) (.leaf 88268169)) (.node (.leaf 88705947) (.leaf 89144814))) (.node (.node (.leaf 89584770) (.leaf 90025815)) (.node (.leaf 90467949) (.leaf 90911172)))) (.node (.node (.node (.leaf 91355484) (.leaf 91800885)) (.node (.leaf 92247375) (.leaf 92694954))) (.node (.node (.leaf 93143622) (.leaf 93593379)) (.node (.leaf 94044225) (.leaf 94496160)))))) (.node (.node (.node (.node (.node (.leaf 94949184) (.leaf 95403297)) (.node (.leaf 95858499) (.leaf 96314790))) (.node (.node (.leaf 96772170) (.leaf 97230639)) (.node (.leaf 97690197) (.leaf 98150844)))) (.node (.node (.node (.leaf 98612580) (.leaf 99075405)) (.node (.leaf 99539319) (.leaf 100004322))) (.node (.node (.leaf 100470414) (.leaf 100937595)) (.node (.leaf 101405865) (.leaf 101875224))))) (.node (.node (.node (.node (.leaf 102345672) (.leaf 102817209)) (.node (.leaf 103289835) (.leaf 103763550))) (.node (.node (.leaf 104238354) (.leaf 104714247)) (.node (.leaf 105191229) (.leaf 105669300)))) (.node (.node (.node (.leaf 106148460) (.leaf 106628709)) (.node (.leaf 107110047) (.leaf 107592474))) (.node (.node (.leaf 108075990) (.leaf 108560595)) (.node (.leaf 109046289) (.leaf 109533072))))))))))
private theorem hpT_g9_1_6 : buildWUTables 64 33 = (pB_g9_1_6, pT_g9_1_6) := by decide +kernel
private def pB_g9_1_11 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1763)) (.node (.leaf 3566) (.leaf 5408))) (.node (.node (.leaf 9009) (.leaf 12687)) (.node (.leaf 16440) (.leaf 21945)))) (.node (.node (.node (.leaf 27561) (.leaf 33285)) (.node (.leaf 40751) (.leaf 48359))) (.node (.node (.leaf 56105) (.leaf 65580)) (.node (.leaf 75225) (.leaf 85035))))) (.node (.node (.node (.node (.leaf 96558) (.leaf 108276)) (.node (.leaf 120183) (.leaf 133784))) (.node (.node (.leaf 147602) (.leaf 161630)) (.node (.leaf 177330) (.leaf 193266)))) (.node (.node (.node (.leaf 209430) (.leaf 227241)) (.node (.leaf 245304) (.leaf 263610))) (.node (.node (.leaf 283535) (.leaf 303725)) (.node (.leaf 324170) (.leaf 346203)))))) (.node (.node (.node (.node (.node (.leaf 368511) (.leaf 391083)) (.node (.leaf 415209) (.leaf 439617))) (.node (.node (.leaf 464295) (.leaf 490490)) (.node (.leaf 516971) (.leaf 543725)))) (.node (.node (.node (.leaf 571956) (.leaf 600474)) (.node (.leaf 629265) (.leaf 659491))) (.node (.node (.leaf 690004) (.leaf 720790)) (.node (.leaf 752969) (.leaf 785435))))) (.node (.node (.node (.node (.leaf 818174) (.leaf 852264)) (.node (.leaf 886641) (.leaf 921291))) (.node (.node (.leaf 957250) (.leaf 993496)) (.node (.leaf 1030015) (.leaf 1067801)))) (.node (.node (.node (.leaf 1105874) (.leaf 1144220)) (.node (.leaf 1183791) (.leaf 1223649))) (.node (.node (.leaf 1263780) (.leaf 1305094)) (.node (.leaf 1346695) (.leaf 1388569))))))) (.node (.node (.node (.node (.node (.node (.leaf 1431584) (.leaf 1474886)) (.node (.leaf 1518461) (.leaf 1563135))) (.node (.node (.leaf 1608096) (.leaf 1653330)) (.node (.leaf 1699621) (.leaf 1746199)))) (.node (.node (.node (.leaf 1793050) (.leaf 1840916)) (.node (.leaf 1889069) (.leaf 1937495))) (.node (.node (.leaf 1986894) (.leaf 2036580)) (.node (.leaf 2086539) (.leaf 2137429))))) (.node (.node (.node (.node (.leaf 2188606) (.leaf 2240056)) (.node (.leaf 2292395) (.leaf 2345021))) (.node (.node (.leaf 2397920) (.leaf 2451666)) (.node (.leaf 2505699) (.leaf 2560005)))) (.node (.node (.node (.leaf 2615116) (.leaf 2670514)) (.node (.leaf 2726185) (.leaf 2782619))) (.node (.node (.leaf 2839340) (.leaf 2896334)) (.node (.leaf 2954049) (.leaf 3012051)))))) (.node (.node (.node (.node (.node (.leaf 3070326) (.leaf 3129280)) (.node (.leaf 3188521) (.leaf 3248035))) (.node (.node (.leaf 3308186) (.leaf 3368624)) (.node (.leaf 3429335) (.leaf 3490641)))) (.node (.node (.node (.leaf 3552234) (.leaf 3614100)) (.node (.leaf 3676519) (.leaf 3739225))) (.node (.node (.leaf 3802204) (.leaf 3865694)) (.node (.leaf 3929471) (.leaf 3993521))))) (.node (.node (.node (.node (.leaf 4058040) (.leaf 4122846)) (.node (.leaf 4187925) (.leaf 4253431))) (.node (.node (.leaf 4319224) (.leaf 4385290)) (.node (.leaf 4451741) (.leaf 4518479)))) (.node (.node (.node (.leaf 4585490) (.leaf 4652844)) (.node (.leaf 4720485) (.leaf 4788399))) (.node (.node (.leaf 4856614) (.leaf 4925116)) (.node (.leaf 4993891) (.leaf 5062926)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 5132208) (.leaf 5201724)) (.node (.leaf 5271462) (.leaf 5341410))) (.node (.node (.leaf 5411556) (.leaf 5481889)) (.node (.leaf 5552398) (.leaf 5623072)))) (.node (.node (.node (.leaf 5693901) (.leaf 5764875)) (.node (.leaf 5835984) (.leaf 5907219))) (.node (.node (.leaf 5978571) (.leaf 6050031)) (.node (.leaf 6121591) (.leaf 6193243))))) (.node (.node (.node (.node (.leaf 6264979) (.leaf 6336792)) (.node (.leaf 6408675) (.leaf 6480621))) (.node (.node (.leaf 6552624) (.leaf 6624678)) (.node (.leaf 6696777) (.leaf 6768916)))) (.node (.node (.node (.leaf 6841090) (.leaf 6913294)) (.node (.leaf 6985524) (.leaf 7057776))) (.node (.node (.leaf 7130046) (.leaf 7202331)) (.node (.leaf 7274628) (.leaf 7346934)))))) (.node (.node (.node (.node (.node (.leaf 7419247) (.leaf 7491565)) (.node (.leaf 7563886) (.leaf 7636209))) (.node (.node (.leaf 7708533) (.leaf 7780857)) (.node (.leaf 7853181) (.leaf 7925505)))) (.node (.node (.node (.leaf 7997829) (.leaf 8070153)) (.node (.leaf 8142477) (.leaf 8214801))) (.node (.node (.leaf 8287125) (.leaf 8359449)) (.node (.leaf 8431773) (.leaf 8504097))))) (.node (.node (.node (.node (.leaf 8576421) (.leaf 8648745)) (.node (.leaf 8721069) (.leaf 8793393))) (.node (.node (.leaf 8865717) (.leaf 8938041)) (.node (.leaf 9010365) (.leaf 9082689)))) (.node (.node (.node (.leaf 9155013) (.leaf 9227337)) (.node (.leaf 9299661) (.leaf 9371985))) (.node (.node (.leaf 9444309) (.leaf 9516633)) (.node (.leaf 9588957) (.leaf 9661281))))))) (.node (.node (.node (.node (.node (.node (.leaf 9733605) (.leaf 9805929)) (.node (.leaf 9878253) (.leaf 9950577))) (.node (.node (.leaf 10022901) (.leaf 10095225)) (.node (.leaf 10167549) (.leaf 10239873)))) (.node (.node (.node (.leaf 10312197) (.leaf 10384521)) (.node (.leaf 10456845) (.leaf 10529169))) (.node (.node (.leaf 10601493) (.leaf 10673817)) (.node (.leaf 10746141) (.leaf 10818465))))) (.node (.node (.node (.node (.leaf 10890789) (.leaf 10963113)) (.node (.leaf 11035437) (.leaf 11107761))) (.node (.node (.leaf 11180085) (.leaf 11252409)) (.node (.leaf 11324733) (.leaf 11397057)))) (.node (.node (.node (.leaf 11469381) (.leaf 11541705)) (.node (.leaf 11614029) (.leaf 11686353))) (.node (.node (.leaf 11758677) (.leaf 11831001)) (.node (.leaf 11903325) (.leaf 11975649)))))) (.node (.node (.node (.node (.node (.leaf 12047973) (.leaf 12120297)) (.node (.leaf 12192621) (.leaf 12264945))) (.node (.node (.leaf 12337269) (.leaf 12409593)) (.node (.leaf 12481917) (.leaf 12554241)))) (.node (.node (.node (.leaf 12626565) (.leaf 12698889)) (.node (.leaf 12771213) (.leaf 12843537))) (.node (.node (.leaf 12915861) (.leaf 12988185)) (.node (.leaf 13060509) (.leaf 13132833))))) (.node (.node (.node (.node (.leaf 13205157) (.leaf 13277481)) (.node (.leaf 13349805) (.leaf 13422129))) (.node (.node (.leaf 13494453) (.leaf 13566777)) (.node (.leaf 13639101) (.leaf 13711425)))) (.node (.node (.node (.leaf 13783749) (.leaf 13856073)) (.node (.leaf 13928397) (.leaf 14000721))) (.node (.node (.leaf 14073045) (.leaf 14145369)) (.node (.leaf 14217693) (.leaf 14290017))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 14362341) (.leaf 14434665)) (.node (.leaf 14506989) (.leaf 14579313))) (.node (.node (.leaf 14651637) (.leaf 14723961)) (.node (.leaf 14796285) (.leaf 14868609)))) (.node (.node (.node (.leaf 14940933) (.leaf 15013257)) (.node (.leaf 15085581) (.leaf 15157905))) (.node (.node (.leaf 15230229) (.leaf 15302553)) (.node (.leaf 15374877) (.leaf 15447201))))) (.node (.node (.node (.node (.leaf 15519525) (.leaf 15591849)) (.node (.leaf 15664173) (.leaf 15736497))) (.node (.node (.leaf 15808821) (.leaf 15881145)) (.node (.leaf 15953469) (.leaf 16025793)))) (.node (.node (.node (.leaf 16098117) (.leaf 16170441)) (.node (.leaf 16242765) (.leaf 16315089))) (.node (.node (.leaf 16387413) (.leaf 16459737)) (.node (.leaf 16532061) (.leaf 16604385)))))) (.node (.node (.node (.node (.node (.leaf 16676709) (.leaf 16749033)) (.node (.leaf 16821357) (.leaf 16893681))) (.node (.node (.leaf 16966005) (.leaf 17038329)) (.node (.leaf 17110653) (.leaf 17182977)))) (.node (.node (.node (.leaf 17255301) (.leaf 17327625)) (.node (.leaf 17399949) (.leaf 17472273))) (.node (.node (.leaf 17544597) (.leaf 17616921)) (.node (.leaf 17689245) (.leaf 17761569))))) (.node (.node (.node (.node (.leaf 17833893) (.leaf 17906217)) (.node (.leaf 17978541) (.leaf 18050865))) (.node (.node (.leaf 18123189) (.leaf 18195513)) (.node (.leaf 18267837) (.leaf 18340161)))) (.node (.node (.node (.leaf 18412485) (.leaf 18484809)) (.node (.leaf 18557133) (.leaf 18629457))) (.node (.node (.leaf 18701781) (.leaf 18774105)) (.node (.leaf 18846429) (.leaf 18918753))))))) (.node (.node (.node (.node (.node (.node (.leaf 18991077) (.leaf 19063401)) (.node (.leaf 19135725) (.leaf 19208049))) (.node (.node (.leaf 19280373) (.leaf 19352697)) (.node (.leaf 19425021) (.leaf 19497345)))) (.node (.node (.node (.leaf 19569669) (.leaf 19641993)) (.node (.leaf 19714317) (.leaf 19786641))) (.node (.node (.leaf 19858965) (.leaf 19931289)) (.node (.leaf 20003613) (.leaf 20075937))))) (.node (.node (.node (.node (.leaf 20148261) (.leaf 20220585)) (.node (.leaf 20292909) (.leaf 20365233))) (.node (.node (.leaf 20437557) (.leaf 20509881)) (.node (.leaf 20582205) (.leaf 20654529)))) (.node (.node (.node (.leaf 20726853) (.leaf 20799177)) (.node (.leaf 20871501) (.leaf 20943825))) (.node (.node (.leaf 21016149) (.leaf 21088473)) (.node (.leaf 21160797) (.leaf 21233121)))))) (.node (.node (.node (.node (.node (.leaf 21305445) (.leaf 21377769)) (.node (.leaf 21450093) (.leaf 21522417))) (.node (.node (.leaf 21594741) (.leaf 21667065)) (.node (.leaf 21739389) (.leaf 21811713)))) (.node (.node (.node (.leaf 21884037) (.leaf 21956361)) (.node (.leaf 22028685) (.leaf 22101009))) (.node (.node (.leaf 22173333) (.leaf 22245657)) (.node (.leaf 22317981) (.leaf 22390305))))) (.node (.node (.node (.node (.leaf 22462629) (.leaf 22534953)) (.node (.leaf 22607277) (.leaf 22679601))) (.node (.node (.leaf 22751925) (.leaf 22824249)) (.node (.leaf 22896573) (.leaf 22968897)))) (.node (.node (.node (.leaf 23041221) (.leaf 23113545)) (.node (.leaf 23185869) (.leaf 23258193))) (.node (.node (.leaf 23330517) (.leaf 23402841)) (.node (.leaf 23475165) (.leaf 23547489)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 23619813) (.leaf 23692137)) (.node (.leaf 23764461) (.leaf 23836785))) (.node (.node (.leaf 23909109) (.leaf 23981433)) (.node (.leaf 24053757) (.leaf 24126081)))) (.node (.node (.node (.leaf 24198405) (.leaf 24270729)) (.node (.leaf 24343053) (.leaf 24415377))) (.node (.node (.leaf 24487701) (.leaf 24560025)) (.node (.leaf 24632349) (.leaf 24704673))))) (.node (.node (.node (.node (.leaf 24776997) (.leaf 24849321)) (.node (.leaf 24921645) (.leaf 24993969))) (.node (.node (.leaf 25066293) (.leaf 25138617)) (.node (.leaf 25210941) (.leaf 25283265)))) (.node (.node (.node (.leaf 25355589) (.leaf 25427913)) (.node (.leaf 25500237) (.leaf 25572561))) (.node (.node (.leaf 25644885) (.leaf 25717209)) (.node (.leaf 25789533) (.leaf 25861857)))))) (.node (.node (.node (.node (.node (.leaf 25934181) (.leaf 26006505)) (.node (.leaf 26078829) (.leaf 26151153))) (.node (.node (.leaf 26223477) (.leaf 26295801)) (.node (.leaf 26368125) (.leaf 26440449)))) (.node (.node (.node (.leaf 26512773) (.leaf 26585097)) (.node (.leaf 26657421) (.leaf 26729745))) (.node (.node (.leaf 26802069) (.leaf 26874393)) (.node (.leaf 26946717) (.leaf 27019041))))) (.node (.node (.node (.node (.leaf 27091365) (.leaf 27163689)) (.node (.leaf 27236013) (.leaf 27308337))) (.node (.node (.leaf 27380661) (.leaf 27452985)) (.node (.leaf 27525309) (.leaf 27597633)))) (.node (.node (.node (.leaf 27669957) (.leaf 27742281)) (.node (.leaf 27814605) (.leaf 27886929))) (.node (.node (.leaf 27959253) (.leaf 28031577)) (.node (.leaf 28103901) (.leaf 28176225))))))) (.node (.node (.node (.node (.node (.node (.leaf 28248549) (.leaf 28320873)) (.node (.leaf 28393197) (.leaf 28465521))) (.node (.node (.leaf 28537845) (.leaf 28610169)) (.node (.leaf 28682493) (.leaf 28754817)))) (.node (.node (.node (.leaf 28827141) (.leaf 28899465)) (.node (.leaf 28971789) (.leaf 29044113))) (.node (.node (.leaf 29116437) (.leaf 29188761)) (.node (.leaf 29261085) (.leaf 29333409))))) (.node (.node (.node (.node (.leaf 29405733) (.leaf 29478057)) (.node (.leaf 29550381) (.leaf 29622705))) (.node (.node (.leaf 29695029) (.leaf 29767353)) (.node (.leaf 29839677) (.leaf 29912001)))) (.node (.node (.node (.leaf 29984325) (.leaf 30056649)) (.node (.leaf 30128973) (.leaf 30201297))) (.node (.node (.leaf 30273621) (.leaf 30345945)) (.node (.leaf 30418269) (.leaf 30490593)))))) (.node (.node (.node (.node (.node (.leaf 30562917) (.leaf 30635241)) (.node (.leaf 30707565) (.leaf 30779889))) (.node (.node (.leaf 30852213) (.leaf 30924537)) (.node (.leaf 30996861) (.leaf 31069185)))) (.node (.node (.node (.leaf 31141509) (.leaf 31213833)) (.node (.leaf 31286157) (.leaf 31358481))) (.node (.node (.leaf 31430805) (.leaf 31503129)) (.node (.leaf 31575453) (.leaf 31647777))))) (.node (.node (.node (.node (.leaf 31720101) (.leaf 31792425)) (.node (.leaf 31864749) (.leaf 31937073))) (.node (.node (.leaf 32009397) (.leaf 32081721)) (.node (.leaf 32154045) (.leaf 32226369)))) (.node (.node (.node (.leaf 32298693) (.leaf 32371017)) (.node (.leaf 32443341) (.leaf 32515665))) (.node (.node (.leaf 32587989) (.leaf 32660313)) (.node (.leaf 32732637) (.leaf 32804961))))))))))
private def pT_g9_1_11 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24531) (.leaf 27339))) (.node (.node (.leaf 30381) (.leaf 33670)) (.node (.leaf 37219) (.leaf 41041)))) (.node (.node (.node (.leaf 45150) (.leaf 49560)) (.node (.leaf 54285) (.leaf 59339))) (.node (.node (.leaf 64736) (.leaf 70490)) (.node (.leaf 76615) (.leaf 83125))))) (.node (.node (.node (.node (.leaf 90034) (.leaf 97356)) (.node (.leaf 105105) (.leaf 113295))) (.node (.node (.leaf 121940) (.leaf 131054)) (.node (.leaf 140651) (.leaf 150745)))) (.node (.node (.node (.leaf 161350) (.leaf 172480)) (.node (.leaf 184149) (.leaf 196371))) (.node (.node (.leaf 209160) (.leaf 222530)) (.node (.leaf 236495) (.leaf 251069))))))) (.node (.node (.node (.node (.node (.node (.leaf 266266) (.leaf 282100)) (.node (.leaf 298585) (.leaf 315735))) (.node (.node (.leaf 333564) (.leaf 352086)) (.node (.leaf 371315) (.leaf 391265)))) (.node (.node (.node (.leaf 411950) (.leaf 433384)) (.node (.leaf 455581) (.leaf 478555))) (.node (.node (.leaf 502320) (.leaf 526890)) (.node (.leaf 552279) (.leaf 578501))))) (.node (.node (.node (.node (.leaf 605570) (.leaf 633500)) (.node (.leaf 662305) (.leaf 691999))) (.node (.node (.leaf 722596) (.leaf 754110)) (.node (.leaf 786555) (.leaf 819945)))) (.node (.node (.node (.leaf 854294) (.leaf 889616)) (.node (.leaf 925925) (.leaf 963235))) (.node (.node (.leaf 1001560) (.leaf 1040914)) (.node (.leaf 1081311) (.leaf 1122765)))))) (.node (.node (.node (.node (.node (.leaf 1165290) (.leaf 1208900)) (.node (.leaf 1253609) (.leaf 1299431))) (.node (.node (.leaf 1346380) (.leaf 1394470)) (.node (.leaf 1443715) (.leaf 1494129)))) (.node (.node (.node (.leaf 1545726) (.leaf 1598520)) (.node (.leaf 1652525) (.leaf 1707755))) (.node (.node (.leaf 1764224) (.leaf 1821946)) (.node (.leaf 1880935) (.leaf 1941205))))) (.node (.node (.node (.node (.leaf 2002770) (.leaf 2065644)) (.node (.leaf 2129841) (.leaf 2195375))) (.node (.node (.leaf 2262260) (.leaf 2330510)) (.node (.leaf 2400139) (.leaf 2471161)))) (.node (.node (.node (.leaf 2543590) (.leaf 2617440)) (.node (.leaf 2692725) (.leaf 2769459))) (.node (.node (.leaf 2847656) (.leaf 2927330)) (.node (.leaf 3008495) (.leaf 3091164)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3175350) (.leaf 3261066)) (.node (.leaf 3348324) (.leaf 3437136))) (.node (.node (.leaf 3527514) (.leaf 3619469)) (.node (.leaf 3713012) (.leaf 3808154)))) (.node (.node (.node (.leaf 3904905) (.leaf 4003275)) (.node (.leaf 4103274) (.leaf 4204911))) (.node (.node (.leaf 4308195) (.leaf 4413135)) (.node (.leaf 4519739) (.leaf 4628015))))) (.node (.node (.node (.node (.leaf 4737971) (.leaf 4849614)) (.node (.leaf 4962951) (.leaf 5077989))) (.node (.node (.leaf 5194734) (.leaf 5313192)) (.node (.leaf 5433369) (.leaf 5555270)))) (.node (.node (.node (.leaf 5678900) (.leaf 5804264)) (.node (.leaf 5931366) (.leaf 6060210))) (.node (.node (.leaf 6190800) (.leaf 6323139)) (.node (.leaf 6457230) (.leaf 6593076)))))) (.node (.node (.node (.node (.node (.leaf 6730679) (.leaf 6870041)) (.node (.leaf 7011164) (.leaf 7154049))) (.node (.node (.leaf 7298697) (.leaf 7445109)) (.node (.leaf 7593285) (.leaf 7743225)))) (.node (.node (.node (.leaf 7894929) (.leaf 8048397)) (.node (.leaf 8203629) (.leaf 8360625))) (.node (.node (.leaf 8519385) (.leaf 8679909)) (.node (.leaf 8842197) (.leaf 9006249))))) (.node (.node (.node (.node (.leaf 9172065) (.leaf 9339645)) (.node (.leaf 9508989) (.leaf 9680097))) (.node (.node (.leaf 9852969) (.leaf 10027605)) (.node (.leaf 10204005) (.leaf 10382169)))) (.node (.node (.node (.leaf 10562097) (.leaf 10743789)) (.node (.leaf 10927245) (.leaf 11112465))) (.node (.node (.leaf 11299449) (.leaf 11488197)) (.node (.leaf 11678709) (.leaf 11870985))))))) (.node (.node (.node (.node (.node (.node (.leaf 12065025) (.leaf 12260829)) (.node (.leaf 12458397) (.leaf 12657729))) (.node (.node (.leaf 12858825) (.leaf 13061685)) (.node (.leaf 13266309) (.leaf 13472697)))) (.node (.node (.node (.leaf 13680849) (.leaf 13890765)) (.node (.leaf 14102445) (.leaf 14315889))) (.node (.node (.leaf 14531097) (.leaf 14748069)) (.node (.leaf 14966805) (.leaf 15187305))))) (.node (.node (.node (.node (.leaf 15409569) (.leaf 15633597)) (.node (.leaf 15859389) (.leaf 16086945))) (.node (.node (.leaf 16316265) (.leaf 16547349)) (.node (.leaf 16780197) (.leaf 17014809)))) (.node (.node (.node (.leaf 17251185) (.leaf 17489325)) (.node (.leaf 17729229) (.leaf 17970897))) (.node (.node (.leaf 18214329) (.leaf 18459525)) (.node (.leaf 18706485) (.leaf 18955209)))))) (.node (.node (.node (.node (.node (.leaf 19205697) (.leaf 19457949)) (.node (.leaf 19711965) (.leaf 19967745))) (.node (.node (.leaf 20225289) (.leaf 20484597)) (.node (.leaf 20745669) (.leaf 21008505)))) (.node (.node (.node (.leaf 21273105) (.leaf 21539469)) (.node (.leaf 21807597) (.leaf 22077489))) (.node (.node (.leaf 22349145) (.leaf 22622565)) (.node (.leaf 22897749) (.leaf 23174697))))) (.node (.node (.node (.node (.leaf 23453409) (.leaf 23733885)) (.node (.leaf 24016125) (.leaf 24300129))) (.node (.node (.leaf 24585897) (.leaf 24873429)) (.node (.leaf 25162725) (.leaf 25453785)))) (.node (.node (.node (.leaf 25746609) (.leaf 26041197)) (.node (.leaf 26337549) (.leaf 26635665))) (.node (.node (.leaf 26935545) (.leaf 27237189)) (.node (.leaf 27540597) (.leaf 27845769))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 28152705) (.leaf 28461405)) (.node (.leaf 28771869) (.leaf 29084097))) (.node (.node (.leaf 29398089) (.leaf 29713845)) (.node (.leaf 30031365) (.leaf 30350649)))) (.node (.node (.node (.leaf 30671697) (.leaf 30994509)) (.node (.leaf 31319085) (.leaf 31645425))) (.node (.node (.leaf 31973529) (.leaf 32303397)) (.node (.leaf 32635029) (.leaf 32968425))))) (.node (.node (.node (.node (.leaf 33303585) (.leaf 33640509)) (.node (.leaf 33979197) (.leaf 34319649))) (.node (.node (.leaf 34661865) (.leaf 35005845)) (.node (.leaf 35351589) (.leaf 35699097)))) (.node (.node (.node (.leaf 36048369) (.leaf 36399405)) (.node (.leaf 36752205) (.leaf 37106769))) (.node (.node (.leaf 37463097) (.leaf 37821189)) (.node (.leaf 38181045) (.leaf 38542665)))))) (.node (.node (.node (.node (.node (.leaf 38906049) (.leaf 39271197)) (.node (.leaf 39638109) (.leaf 40006785))) (.node (.node (.leaf 40377225) (.leaf 40749429)) (.node (.leaf 41123397) (.leaf 41499129)))) (.node (.node (.node (.leaf 41876625) (.leaf 42255885)) (.node (.leaf 42636909) (.leaf 43019697))) (.node (.node (.leaf 43404249) (.leaf 43790565)) (.node (.leaf 44178645) (.leaf 44568489))))) (.node (.node (.node (.node (.leaf 44960097) (.leaf 45353469)) (.node (.leaf 45748605) (.leaf 46145505))) (.node (.node (.leaf 46544169) (.leaf 46944597)) (.node (.leaf 47346789) (.leaf 47750745)))) (.node (.node (.node (.leaf 48156465) (.leaf 48563949)) (.node (.leaf 48973197) (.leaf 49384209))) (.node (.node (.leaf 49796985) (.leaf 50211525)) (.node (.leaf 50627829) (.leaf 51045897))))))) (.node (.node (.node (.node (.node (.node (.leaf 51465729) (.leaf 51887325)) (.node (.leaf 52310685) (.leaf 52735809))) (.node (.node (.leaf 53162697) (.leaf 53591349)) (.node (.leaf 54021765) (.leaf 54453945)))) (.node (.node (.node (.leaf 54887889) (.leaf 55323597)) (.node (.leaf 55761069) (.leaf 56200305))) (.node (.node (.leaf 56641305) (.leaf 57084069)) (.node (.leaf 57528597) (.leaf 57974889))))) (.node (.node (.node (.node (.leaf 58422945) (.leaf 58872765)) (.node (.leaf 59324349) (.leaf 59777697))) (.node (.node (.leaf 60232809) (.leaf 60689685)) (.node (.leaf 61148325) (.leaf 61608729)))) (.node (.node (.node (.leaf 62070897) (.leaf 62534829)) (.node (.leaf 63000525) (.leaf 63467985))) (.node (.node (.leaf 63937209) (.leaf 64408197)) (.node (.leaf 64880949) (.leaf 65355465)))))) (.node (.node (.node (.node (.node (.leaf 65831745) (.leaf 66309789)) (.node (.leaf 66789597) (.leaf 67271169))) (.node (.node (.leaf 67754505) (.leaf 68239605)) (.node (.leaf 68726469) (.leaf 69215097)))) (.node (.node (.node (.leaf 69705489) (.leaf 70197645)) (.node (.leaf 70691565) (.leaf 71187249))) (.node (.node (.leaf 71684697) (.leaf 72183909)) (.node (.leaf 72684885) (.leaf 73187625))))) (.node (.node (.node (.node (.leaf 73692129) (.leaf 74198397)) (.node (.leaf 74706429) (.leaf 75216225))) (.node (.node (.leaf 75727785) (.leaf 76241109)) (.node (.leaf 76756197) (.leaf 77273049)))) (.node (.node (.node (.leaf 77791665) (.leaf 78312045)) (.node (.leaf 78834189) (.leaf 79358097))) (.node (.node (.leaf 79883769) (.leaf 80411205)) (.node (.leaf 80940405) (.leaf 81471369)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 82004097) (.leaf 82538589)) (.node (.leaf 83074845) (.leaf 83612865))) (.node (.node (.leaf 84152649) (.leaf 84694197)) (.node (.leaf 85237509) (.leaf 85782585)))) (.node (.node (.node (.leaf 86329425) (.leaf 86878029)) (.node (.leaf 87428397) (.leaf 87980529))) (.node (.node (.leaf 88534425) (.leaf 89090085)) (.node (.leaf 89647509) (.leaf 90206697))))) (.node (.node (.node (.node (.leaf 90767649) (.leaf 91330365)) (.node (.leaf 91894845) (.leaf 92461089))) (.node (.node (.leaf 93029097) (.leaf 93598869)) (.node (.leaf 94170405) (.leaf 94743705)))) (.node (.node (.node (.leaf 95318769) (.leaf 95895597)) (.node (.leaf 96474189) (.leaf 97054545))) (.node (.node (.leaf 97636665) (.leaf 98220549)) (.node (.leaf 98806197) (.leaf 99393609)))))) (.node (.node (.node (.node (.node (.leaf 99982785) (.leaf 100573725)) (.node (.leaf 101166429) (.leaf 101760897))) (.node (.node (.leaf 102357129) (.leaf 102955125)) (.node (.leaf 103554885) (.leaf 104156409)))) (.node (.node (.node (.leaf 104759697) (.leaf 105364749)) (.node (.leaf 105971565) (.leaf 106580145))) (.node (.node (.leaf 107190489) (.leaf 107802597)) (.node (.leaf 108416469) (.leaf 109032105))))) (.node (.node (.node (.node (.leaf 109649505) (.leaf 110268669)) (.node (.leaf 110889597) (.leaf 111512289))) (.node (.node (.leaf 112136745) (.leaf 112762965)) (.node (.leaf 113390949) (.leaf 114020697)))) (.node (.node (.node (.leaf 114652209) (.leaf 115285485)) (.node (.leaf 115920525) (.leaf 116557329))) (.node (.node (.leaf 117195897) (.leaf 117836229)) (.node (.leaf 118478325) (.leaf 119122185))))))) (.node (.node (.node (.node (.node (.node (.leaf 119767809) (.leaf 120415197)) (.node (.leaf 121064349) (.leaf 121715265))) (.node (.node (.leaf 122367945) (.leaf 123022389)) (.node (.leaf 123678597) (.leaf 124336569)))) (.node (.node (.node (.leaf 124996305) (.leaf 125657805)) (.node (.leaf 126321069) (.leaf 126986097))) (.node (.node (.leaf 127652889) (.leaf 128321445)) (.node (.leaf 128991765) (.leaf 129663849))))) (.node (.node (.node (.node (.leaf 130337697) (.leaf 131013309)) (.node (.leaf 131690685) (.leaf 132369825))) (.node (.node (.leaf 133050729) (.leaf 133733397)) (.node (.leaf 134417829) (.leaf 135104025)))) (.node (.node (.node (.leaf 135791985) (.leaf 136481709)) (.node (.leaf 137173197) (.leaf 137866449))) (.node (.node (.leaf 138561465) (.leaf 139258245)) (.node (.leaf 139956789) (.leaf 140657097)))))) (.node (.node (.node (.node (.node (.leaf 141359169) (.leaf 142063005)) (.node (.leaf 142768605) (.leaf 143475969))) (.node (.node (.leaf 144185097) (.leaf 144895989)) (.node (.leaf 145608645) (.leaf 146323065)))) (.node (.node (.node (.leaf 147039249) (.leaf 147757197)) (.node (.leaf 148476909) (.leaf 149198385))) (.node (.node (.leaf 149921625) (.leaf 150646629)) (.node (.leaf 151373397) (.leaf 152101929))))) (.node (.node (.node (.node (.leaf 152832225) (.leaf 153564285)) (.node (.leaf 154298109) (.leaf 155033697))) (.node (.node (.leaf 155771049) (.leaf 156510165)) (.node (.leaf 157251045) (.leaf 157993689)))) (.node (.node (.node (.leaf 158738097) (.leaf 159484269)) (.node (.leaf 160232205) (.leaf 160981905))) (.node (.node (.leaf 161733369) (.leaf 162486597)) (.node (.leaf 163241589) (.leaf 163998345))))))))))
private theorem hpT_g9_1_11 : buildWUTables 82 41 = (pB_g9_1_11, pT_g9_1_11) := by decide +kernel
private def pTbl_g9_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 6 => (pB_g9_1_6, pT_g9_1_6)
  | 11 => (pB_g9_1_11, pT_g9_1_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_1_8_11 : statsWU 266 82 41 = (398664, 60935763, 21210448, 11069242443) := by decide +kernel
private def ivs_g9_1_8 : List AQInterval := [⟨11, 229, 4, 1026917, 1555683, 57174610489, 56611625186, 0⟩, ⟨11, 243, 4, 1555684, 2390404, 7580594226, 7020996921, 0⟩, ⟨11, 223, 2, 2390405, 4064448, 204997351035, 204699019827, 0⟩, ⟨11, 157, 0, 4064449, 4410000, 0, 0, 0⟩]
private def mask_g9_1_8 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (398664, 60935763, 21210448, 11069242443)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_8 : checkProfileCanon true 8 9 1 ivs_g9_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_8) (mask := mask_g9_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_8_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_9_11 : statsWU 265 82 41 = (396900, 60466539, 21114303, 10944428859) := by decide +kernel
private def ivs_g9_1_9 : List AQInterval := [⟨11, 234, 4, 1157988, 1818779, 40240602340, 39677743283, 0⟩, ⟨11, 225, 3, 1818780, 2470759, 95879042461, 95479867298, 0⟩, ⟨11, 223, 2, 2470760, 3963062, 204997351035, 204699019827, 0⟩, ⟨11, 161, 0, 3963063, 4410000, 0, 0, 0⟩]
private def mask_g9_1_9 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (396900, 60466539, 21114303, 10944428859)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_9 : checkProfileCanon true 9 9 1 ivs_g9_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_9) (mask := mask_g9_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_9_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_10_11 : statsWU 264 82 41 = (395136, 59999079, 21018158, 10820551959) := by decide +kernel
private def ivs_g9_1_10 : List AQInterval := [⟨11, 238, 4, 1289059, 2005747, 22600602340, 22041244823, 0⟩, ⟨11, 233, 3, 2005748, 2969329, 88765010741, 88354654867, 0⟩, ⟨11, 202, 1, 2969330, 4410000, 302551697928, 302371718772, 0⟩]
private def mask_g9_1_10 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (395136, 59999079, 21018158, 10820551959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_10 : checkProfileCanon true 10 9 1 ivs_g9_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_10) (mask := mask_g9_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_10_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_11_11 : statsWU 263 82 41 = (393372, 59533383, 20922013, 10697608215) := by decide +kernel
private def ivs_g9_1_11 : List AQInterval := [⟨11, 238, 4, 1420130, 1826818, 21898602340, 21339384170, 0⟩, ⟨11, 243, 4, 1826819, 2231181, 0, 0, 0⟩, ⟨11, 240, 3, 2231182, 3347923, 80554985665, 80136304304, 0⟩, ⟨11, 183, 0, 3347924, 4410000, 437472000000, 437385161808, 0⟩]
private def mask_g9_1_11 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (393372, 59533383, 20922013, 10697608215)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_11 : checkProfileCanon true 11 9 1 ivs_g9_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_11) (mask := mask_g9_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_11_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_12_11 : statsWU 262 82 41 = (391608, 59069451, 20825868, 10575594099) := by decide +kernel
private def ivs_g9_1_12 : List AQInterval := [⟨11, 241, 4, 1551201, 1982496, 3618610489, 3066256052, 0⟩, ⟨11, 242, 4, 1982497, 2021372, 0, 0, 0⟩, ⟨11, 229, 3, 2021373, 2660182, 83095036089, 82695868866, 0⟩, ⟨11, 250, 3, 2660183, 3899788, 58718960925, 58294792230, 0⟩, ⟨11, 173, 0, 3899789, 4410000, 0, 0, 0⟩]
private def mask_g9_1_12 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (391608, 59069451, 20825868, 10575594099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_12 : checkProfileCanon true 12 9 1 ivs_g9_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_12) (mask := mask_g9_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_12_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_13_6 : statsWU 233 64 33 = (219978, 29048349, 9152704, 4603748589) := by decide +kernel
private def ivs_g9_1_13 : List AQInterval := [⟨6, 216, 3, 1682272, 2572807, 4549364380, 4296120065, 0⟩, ⟨6, 206, 2, 2572808, 3887381, 66387605217, 66217698348, 0⟩, ⟨6, 159, 0, 3887382, 4410000, 230868000000, 230822172702, 0⟩]
private def mask_g9_1_13 (i : Nat) : Bool := (i == 6)
private def pSt_g9_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (219978, 29048349, 9152704, 4603748589)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_13 : checkProfileCanon true 13 9 1 ivs_g9_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_13) (mask := mask_g9_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_6.symm)
    (by intro i hi; unfold mask_g9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_13_6.symm)
    (by decide +kernel)

private theorem hst_g9_1_14_6 : statsWU 232 64 33 = (218889, 28794612, 9106416, 4544627868) := by decide +kernel
private def ivs_g9_1_14 : List AQInterval := [⟨6, 216, 3, 1813343, 2546338, 0, 0, 0⟩, ⟨6, 203, 2, 2546339, 3618803, 63553613601, 63387597729, 0⟩, ⟨6, 184, 1, 3618804, 4410000, 128693821500, 128597411241, 0⟩]
private def mask_g9_1_14 (i : Nat) : Bool := (i == 6)
private def pSt_g9_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (218889, 28794612, 9106416, 4544627868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_14 : checkProfileCanon true 14 9 1 ivs_g9_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_14) (mask := mask_g9_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_6.symm)
    (by intro i hi; unfold mask_g9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_14_6.symm)
    (by decide +kernel)

private theorem hst_g9_1_15_6 : statsWU 231 64 33 = (217800, 28541964, 9060128, 4486013532) := by decide +kernel
private theorem hst_g9_1_15_11 : statsWU 259 82 41 = (386316, 57688239, 20537433, 10215094239) := by decide +kernel
private def ivs_g9_1_15 : List AQInterval := [⟨6, 216, 3, 1944414, 2391213, 0, 0, 0⟩, ⟨11, 243, 3, 2391214, 3434382, 65862985665, 65447220666, 0⟩, ⟨11, 227, 2, 3434383, 4410000, 125009385129, 124740466857, 0⟩]
private def mask_g9_1_15 (i : Nat) : Bool := (i == 6) || ((i == 11))
private def pSt_g9_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (217800, 28541964, 9060128, 4486013532)
  | 11 => (386316, 57688239, 20537433, 10215094239)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_15 : checkProfileCanon true 15 9 1 ivs_g9_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_15) (mask := mask_g9_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_6.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_15_6.symm | inr hi => subst hi; exact hst_g9_1_15_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_16_6 : statsWU 230 64 33 = (216711, 28290405, 9013840, 4427903403) := by decide +kernel
private theorem hst_g9_1_16_11 : statsWU 258 82 41 = (384552, 57231363, 20441288, 10096763355) := by decide +kernel
private def ivs_g9_1_16 : List AQInterval := [⟨6, 219, 3, 2075485, 2335572, 0, 0, 0⟩, ⟨11, 242, 3, 2335573, 3351926, 64230991905, 63818028138, 0⟩, ⟨11, 229, 2, 3351927, 4410000, 143723368026, 143443945134, 0⟩]
private def mask_g9_1_16 (i : Nat) : Bool := (i == 6) || ((i == 11))
private def pSt_g9_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (216711, 28290405, 9013840, 4427903403)
  | 11 => (384552, 57231363, 20441288, 10096763355)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_16 : checkProfileCanon true 16 9 1 ivs_g9_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_16) (mask := mask_g9_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_6.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_16_6.symm | inr hi => subst hi; exact hst_g9_1_16_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_17_6 : statsWU 229 64 33 = (215622, 28039935, 8967552, 4370295303) := by decide +kernel
private theorem hst_g9_1_17_11 : statsWU 257 82 41 = (382788, 56776251, 20345143, 9979344459) := by decide +kernel
private def ivs_g9_1_17 : List AQInterval := [⟨6, 221, 3, 2206556, 2329405, 0, 0, 0⟩, ⟨11, 243, 3, 2329406, 3212528, 82926967075, 82500434642, 0⟩, ⟨6, 212, 2, 3212529, 4410000, 46785605217, 46619589345, 0⟩]
private def mask_g9_1_17 (i : Nat) : Bool := (i == 6) || ((i == 11))
private def pSt_g9_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (215622, 28039935, 8967552, 4370295303)
  | 11 => (382788, 56776251, 20345143, 9979344459)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_17 : checkProfileCanon true 17 9 1 ivs_g9_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_17) (mask := mask_g9_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_6.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_17_6.symm | inr hi => subst hi; exact hst_g9_1_17_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_18_11 : statsWU 256 82 41 = (381024, 56322903, 20248998, 9862834023) := by decide +kernel
private def ivs_g9_1_18 : List AQInterval := [⟨11, 247, 3, 2337627, 3450362, 70092960925, 69666534491, 0⟩, ⟨11, 230, 2, 3450363, 4410000, 131089372293, 130814151249, 0⟩]
private def mask_g9_1_18 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (381024, 56322903, 20248998, 9862834023)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_18 : checkProfileCanon true 18 9 1 ivs_g9_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_18) (mask := mask_g9_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_18_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_19_11 : statsWU 255 82 41 = (379260, 55871319, 20152853, 9747228519) := by decide +kernel
private def ivs_g9_1_19 : List AQInterval := [⟨11, 250, 3, 2468698, 3447227, 73128942629, 72694650037, 0⟩, ⟨11, 230, 2, 3447228, 4410000, 131089372293, 130814151249, 0⟩]
private def mask_g9_1_19 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (379260, 55871319, 20152853, 9747228519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_19 : checkProfileCanon true 19 9 1 ivs_g9_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_19) (mask := mask_g9_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_19_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_20_11 : statsWU 254 82 41 = (377496, 55421499, 20056708, 9632524419) := by decide +kernel
private def ivs_g9_1_20 : List AQInterval := [⟨11, 254, 3, 2599769, 3656976, 60206936585, 59772809542, 0⟩, ⟨11, 230, 2, 3656977, 4410000, 116441380845, 116172462573, 0⟩]
private def mask_g9_1_20 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (377496, 55421499, 20056708, 9632524419)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_20 : checkProfileCanon true 20 9 1 ivs_g9_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_20) (mask := mask_g9_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_20_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_21_11 : statsWU 253 82 41 = (375732, 54973443, 19960563, 9518718195) := by decide +kernel
private def ivs_g9_1_21 : List AQInterval := [⟨11, 257, 3, 2730840, 3847693, 46094936585, 45663610774, 0⟩, ⟨11, 230, 2, 3847694, 4410000, 101833389417, 101570773917, 0⟩]
private def mask_g9_1_21 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (375732, 54973443, 19960563, 9518718195)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_21 : checkProfileCanon true 21 9 1 ivs_g9_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_21) (mask := mask_g9_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_21_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_22_11 : statsWU 252 82 41 = (373968, 54527151, 19864418, 9405806319) := by decide +kernel
private def ivs_g9_1_22 : List AQInterval := [⟨11, 255, 3, 2861911, 3738430, 42936948701, 42511059805, 0⟩, ⟨11, 231, 2, 3738431, 4410000, 118467376566, 118196357370, 0⟩]
private def mask_g9_1_22 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (373968, 54527151, 19864418, 9405806319)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_22 : checkProfileCanon true 22 9 1 ivs_g9_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_22) (mask := mask_g9_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_22_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_23_11 : statsWU 251 82 41 = (372204, 54082623, 19768273, 9293785263) := by decide +kernel
private def ivs_g9_1_23 : List AQInterval := [⟨11, 259, 3, 2992982, 3923236, 29958942629, 29533219282, 0⟩, ⟨11, 231, 2, 3923237, 4410000, 103841385129, 103576668705, 0⟩]
private def mask_g9_1_23 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (372204, 54082623, 19768273, 9293785263)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_23 : checkProfileCanon true 23 9 1 ivs_g9_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_23) (mask := mask_g9_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_23_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_24_11 : statsWU 250 82 41 = (370440, 53639859, 19672128, 9182651499) := by decide +kernel
private def ivs_g9_1_24 : List AQInterval := [⟨11, 261, 3, 3124053, 4093876, 14712948701, 14292662269, 0⟩, ⟨11, 231, 2, 4093877, 4410000, 89249393709, 88990980057, 0⟩]
private def mask_g9_1_24 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (370440, 53639859, 19672128, 9182651499)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_24 : checkProfileCanon true 24 9 1 ivs_g9_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_24) (mask := mask_g9_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_24_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_25_11 : statsWU 249 82 41 = (368676, 53198859, 19575983, 9072401499) := by decide +kernel
private def ivs_g9_1_25 : List AQInterval := [⟨11, 264, 3, 3255124, 4252346, 600948701, 183463501, 0⟩, ⟨11, 231, 2, 4252347, 4410000, 74681402301, 74429291421, 0⟩]
private def mask_g9_1_25 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (368676, 53198859, 19575983, 9072401499)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_25 : checkProfileCanon true 25 9 1 ivs_g9_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_25) (mask := mask_g9_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_25_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_26_6 : statsWU 220 64 33 = (205821, 25834710, 8550960, 3874054338) := by decide +kernel
private def ivs_g9_1_26 : List AQInterval := [⟨6, 218, 2, 3386195, 4410000, 43971594093, 43801720572, 0⟩]
private def mask_g9_1_26 (i : Nat) : Bool := (i == 6)
private def pSt_g9_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (205821, 25834710, 8550960, 3874054338)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_26 : checkProfileCanon true 26 9 1 ivs_g9_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_26) (mask := mask_g9_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_6.symm)
    (by intro i hi; unfold mask_g9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_26_6.symm)
    (by decide +kernel)

private theorem hst_g9_1_27_6 : statsWU 219 64 33 = (204732, 25595130, 8504672, 3821346738) := by decide +kernel
private def ivs_g9_1_27 : List AQInterval := [⟨6, 216, 2, 3517266, 4410000, 33697605217, 33534187313, 0⟩]
private def mask_g9_1_27 (i : Nat) : Bool := (i == 6)
private def pSt_g9_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (204732, 25595130, 8504672, 3821346738)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_27 : checkProfileCanon true 27 9 1 ivs_g9_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_27) (mask := mask_g9_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_6.symm)
    (by intro i hi; unfold mask_g9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_27_6.symm)
    (by decide +kernel)

private theorem hst_g9_1_28_6 : statsWU 218 64 33 = (203643, 25356639, 8458384, 3769117209) := by decide +kernel
private def ivs_g9_1_28 : List AQInterval := [⟨6, 216, 2, 3648337, 4410000, 25287610804, 25128080324, 0⟩]
private def mask_g9_1_28 (i : Nat) : Bool := (i == 6)
private def pSt_g9_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (203643, 25356639, 8458384, 3769117209)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_28 : checkProfileCanon true 28 9 1 ivs_g9_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_28) (mask := mask_g9_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_6.symm)
    (by intro i hi; unfold mask_g9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_28_6.symm)
    (by decide +kernel)

private theorem hst_g9_1_29_6 : statsWU 217 64 33 = (202554, 25119237, 8412096, 3717363573) := by decide +kernel
private def ivs_g9_1_29 : List AQInterval := [⟨6, 215, 2, 3779408, 4410000, 15945619200, 15791276319, 0⟩]
private def mask_g9_1_29 (i : Nat) : Bool := (i == 6)
private def pSt_g9_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (202554, 25119237, 8412096, 3717363573)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_29 : checkProfileCanon true 29 9 1 ivs_g9_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_29) (mask := mask_g9_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_6.symm)
    (by intro i hi; unfold mask_g9_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_29_6.symm)
    (by decide +kernel)

private theorem hst_g9_1_30_6 : statsWU 216 64 33 = (201465, 24882924, 8365808, 3666083652) := by decide +kernel
private def ivs_g9_1_30 : List AQInterval := [⟨6, 216, 2, 3910479, 4410000, 16879616400, 16723976520, 0⟩]
private def mask_g9_1_30 (i : Nat) : Bool := (i == 6)
private def pSt_g9_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (201465, 24882924, 8365808, 3666083652)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_30 : checkProfileCanon true 30 9 1 ivs_g9_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_30) (mask := mask_g9_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_6.symm)
    (by intro i hi; unfold mask_g9_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_30_6.symm)
    (by decide +kernel)

private theorem hst_g9_1_31_6 : statsWU 215 64 33 = (200376, 24647700, 8319520, 3615275268) := by decide +kernel
private def ivs_g9_1_31 : List AQInterval := [⟨6, 216, 2, 4041550, 4410000, 8477622000, 8325873117, 0⟩]
private def mask_g9_1_31 (i : Nat) : Bool := (i == 6)
private def pSt_g9_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (200376, 24647700, 8319520, 3615275268)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_31 : checkProfileCanon true 31 9 1 ivs_g9_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_31) (mask := mask_g9_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_6.symm)
    (by intro i hi; unfold mask_g9_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_31_6.symm)
    (by decide +kernel)

private theorem hst_g9_1_32_6 : statsWU 214 64 33 = (199287, 24413565, 8273232, 3564936243) := by decide +kernel
private def ivs_g9_1_32 : List AQInterval := [⟨6, 217, 2, 4172621, 4410000, 1009624800, 860469915, 0⟩]
private def mask_g9_1_32 (i : Nat) : Bool := (i == 6)
private def pSt_g9_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (199287, 24413565, 8273232, 3564936243)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_32 : checkProfileCanon true 32 9 1 ivs_g9_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_32) (mask := mask_g9_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_6.symm)
    (by intro i hi; unfold mask_g9_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_32_6.symm)
    (by decide +kernel)

theorem groupHi_9_1_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 9 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g9_1_8, hpr_g9_1_8⟩
  | 9 => exact ⟨ivs_g9_1_9, hpr_g9_1_9⟩
  | 10 => exact ⟨ivs_g9_1_10, hpr_g9_1_10⟩
  | 11 => exact ⟨ivs_g9_1_11, hpr_g9_1_11⟩
  | 12 => exact ⟨ivs_g9_1_12, hpr_g9_1_12⟩
  | 13 => exact ⟨ivs_g9_1_13, hpr_g9_1_13⟩
  | 14 => exact ⟨ivs_g9_1_14, hpr_g9_1_14⟩
  | 15 => exact ⟨ivs_g9_1_15, hpr_g9_1_15⟩
  | 16 => exact ⟨ivs_g9_1_16, hpr_g9_1_16⟩
  | 17 => exact ⟨ivs_g9_1_17, hpr_g9_1_17⟩
  | 18 => exact ⟨ivs_g9_1_18, hpr_g9_1_18⟩
  | 19 => exact ⟨ivs_g9_1_19, hpr_g9_1_19⟩
  | 20 => exact ⟨ivs_g9_1_20, hpr_g9_1_20⟩
  | 21 => exact ⟨ivs_g9_1_21, hpr_g9_1_21⟩
  | 22 => exact ⟨ivs_g9_1_22, hpr_g9_1_22⟩
  | 23 => exact ⟨ivs_g9_1_23, hpr_g9_1_23⟩
  | 24 => exact ⟨ivs_g9_1_24, hpr_g9_1_24⟩
  | 25 => exact ⟨ivs_g9_1_25, hpr_g9_1_25⟩
  | 26 => exact ⟨ivs_g9_1_26, hpr_g9_1_26⟩
  | 27 => exact ⟨ivs_g9_1_27, hpr_g9_1_27⟩
  | 28 => exact ⟨ivs_g9_1_28, hpr_g9_1_28⟩
  | 29 => exact ⟨ivs_g9_1_29, hpr_g9_1_29⟩
  | 30 => exact ⟨ivs_g9_1_30, hpr_g9_1_30⟩
  | 31 => exact ⟨ivs_g9_1_31, hpr_g9_1_31⟩
  | 32 => exact ⟨ivs_g9_1_32, hpr_g9_1_32⟩
  | _ + 33 => omega

private def pB_g4_2_5 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1169)) (.node (.leaf 2366) (.leaf 3599))) (.node (.node (.leaf 5989) (.leaf 8440)) (.node (.leaf 10953) (.leaf 14615)))) (.node (.node (.node (.leaf 18362) (.leaf 22200)) (.node (.leaf 27171) (.leaf 32253))) (.node (.node (.leaf 37448) (.leaf 43761)) (.node (.leaf 50205) (.leaf 56784))))) (.node (.node (.node (.node (.leaf 64461) (.leaf 72288)) (.node (.leaf 80268) (.leaf 89324))) (.node (.node (.leaf 98546) (.leaf 107936)) (.node (.leaf 118377) (.leaf 128997)))) (.node (.node (.node (.leaf 139797) (.leaf 151620)) (.node (.leaf 163632) (.leaf 175833))) (.node (.node (.leaf 189026) (.leaf 202415)) (.node (.leaf 215999) (.leaf 230542)))))) (.node (.node (.node (.node (.node (.leaf 245286) (.leaf 260231)) (.node (.leaf 276100) (.leaf 292176))) (.node (.node (.leaf 308456) (.leaf 325627)) (.node (.leaf 343007) (.leaf 360597)))) (.node (.node (.node (.leaf 379040) (.leaf 397698)) (.node (.leaf 416566) (.leaf 436254))) (.node (.node (.leaf 456156) (.leaf 476274)) (.node (.leaf 497171) (.leaf 518288))))) (.node (.node (.node (.node (.leaf 539618) (.leaf 561694)) (.node (.leaf 583987) (.leaf 606499))) (.node (.node (.leaf 629715) (.leaf 653154)) (.node (.leaf 676809) (.leaf 701135)))) (.node (.node (.node (.leaf 725681) (.leaf 750449)) (.node (.leaf 775846) (.leaf 801469))) (.node (.node (.leaf 827311) (.leaf 853749)) (.node (.leaf 880410) (.leaf 907296))))))) (.node (.node (.node (.node (.node (.node (.leaf 934736) (.leaf 962405)) (.node (.leaf 990296) (.leaf 1018708))) (.node (.node (.leaf 1047346) (.leaf 1076212)) (.node (.leaf 1105557) (.leaf 1135134)))) (.node (.node (.node (.leaf 1164936) (.leaf 1195184)) (.node (.leaf 1225661) (.leaf 1256369))) (.node (.node (.leaf 1287481) (.leaf 1318828)) (.node (.leaf 1350403) (.leaf 1382349))))) (.node (.node (.node (.node (.leaf 1414527) (.leaf 1446939)) (.node (.leaf 1479680) (.leaf 1512659))) (.node (.node (.leaf 1545869) (.leaf 1579375)) (.node (.leaf 1613116) (.leaf 1647094)))) (.node (.node (.node (.leaf 1681326) (.leaf 1715799)) (.node (.leaf 1750506) (.leaf 1785434))) (.node (.node (.leaf 1820601) (.leaf 1855969)) (.node (.leaf 1891556) (.leaf 1927350)))))) (.node (.node (.node (.node (.node (.leaf 1963343) (.leaf 1999523)) (.node (.leaf 2035909) (.leaf 2072462))) (.node (.node (.leaf 2109201) (.leaf 2146115)) (.node (.leaf 2183195) (.leaf 2220430)))) (.node (.node (.node (.leaf 2257840) (.leaf 2295385)) (.node (.leaf 2333085) (.leaf 2370930))) (.node (.node (.leaf 2408910) (.leaf 2447016)) (.node (.leaf 2485239) (.leaf 2523570))))) (.node (.node (.node (.node (.leaf 2562001) (.leaf 2600524)) (.node (.leaf 2639131) (.leaf 2677815))) (.node (.node (.leaf 2716569) (.leaf 2755386)) (.node (.leaf 2794260) (.leaf 2833185)))) (.node (.node (.node (.leaf 2872155) (.leaf 2911165)) (.node (.leaf 2950210) (.leaf 2989285))) (.node (.node (.leaf 3028386) (.leaf 3067509)) (.node (.leaf 3106650) (.leaf 3145806)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3184974) (.leaf 3224151)) (.node (.leaf 3263335) (.leaf 3302524))) (.node (.node (.leaf 3341716) (.leaf 3380910)) (.node (.leaf 3420105) (.leaf 3459300)))) (.node (.node (.node (.leaf 3498495) (.leaf 3537690)) (.node (.leaf 3576885) (.leaf 3616080))) (.node (.node (.leaf 3655275) (.leaf 3694470)) (.node (.leaf 3733665) (.leaf 3772860))))) (.node (.node (.node (.node (.leaf 3812055) (.leaf 3851250)) (.node (.leaf 3890445) (.leaf 3929640))) (.node (.node (.leaf 3968835) (.leaf 4008030)) (.node (.leaf 4047225) (.leaf 4086420)))) (.node (.node (.node (.leaf 4125615) (.leaf 4164810)) (.node (.leaf 4204005) (.leaf 4243200))) (.node (.node (.leaf 4282395) (.leaf 4321590)) (.node (.leaf 4360785) (.leaf 4399980)))))) (.node (.node (.node (.node (.node (.leaf 4439175) (.leaf 4478370)) (.node (.leaf 4517565) (.leaf 4556760))) (.node (.node (.leaf 4595955) (.leaf 4635150)) (.node (.leaf 4674345) (.leaf 4713540)))) (.node (.node (.node (.leaf 4752735) (.leaf 4791930)) (.node (.leaf 4831125) (.leaf 4870320))) (.node (.node (.leaf 4909515) (.leaf 4948710)) (.node (.leaf 4987905) (.leaf 5027100))))) (.node (.node (.node (.node (.leaf 5066295) (.leaf 5105490)) (.node (.leaf 5144685) (.leaf 5183880))) (.node (.node (.leaf 5223075) (.leaf 5262270)) (.node (.leaf 5301465) (.leaf 5340660)))) (.node (.node (.node (.leaf 5379855) (.leaf 5419050)) (.node (.leaf 5458245) (.leaf 5497440))) (.node (.node (.leaf 5536635) (.leaf 5575830)) (.node (.leaf 5615025) (.leaf 5654220))))))) (.node (.node (.node (.node (.node (.node (.leaf 5693415) (.leaf 5732610)) (.node (.leaf 5771805) (.leaf 5811000))) (.node (.node (.leaf 5850195) (.leaf 5889390)) (.node (.leaf 5928585) (.leaf 5967780)))) (.node (.node (.node (.leaf 6006975) (.leaf 6046170)) (.node (.leaf 6085365) (.leaf 6124560))) (.node (.node (.leaf 6163755) (.leaf 6202950)) (.node (.leaf 6242145) (.leaf 6281340))))) (.node (.node (.node (.node (.leaf 6320535) (.leaf 6359730)) (.node (.leaf 6398925) (.leaf 6438120))) (.node (.node (.leaf 6477315) (.leaf 6516510)) (.node (.leaf 6555705) (.leaf 6594900)))) (.node (.node (.node (.leaf 6634095) (.leaf 6673290)) (.node (.leaf 6712485) (.leaf 6751680))) (.node (.node (.leaf 6790875) (.leaf 6830070)) (.node (.leaf 6869265) (.leaf 6908460)))))) (.node (.node (.node (.node (.node (.leaf 6947655) (.leaf 6986850)) (.node (.leaf 7026045) (.leaf 7065240))) (.node (.node (.leaf 7104435) (.leaf 7143630)) (.node (.leaf 7182825) (.leaf 7222020)))) (.node (.node (.node (.leaf 7261215) (.leaf 7300410)) (.node (.leaf 7339605) (.leaf 7378800))) (.node (.node (.leaf 7417995) (.leaf 7457190)) (.node (.leaf 7496385) (.leaf 7535580))))) (.node (.node (.node (.node (.leaf 7574775) (.leaf 7613970)) (.node (.leaf 7653165) (.leaf 7692360))) (.node (.node (.leaf 7731555) (.leaf 7770750)) (.node (.leaf 7809945) (.leaf 7849140)))) (.node (.node (.node (.leaf 7888335) (.leaf 7927530)) (.node (.leaf 7966725) (.leaf 8005920))) (.node (.node (.leaf 8045115) (.leaf 8084310)) (.node (.leaf 8123505) (.leaf 8162700))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 8201895) (.leaf 8241090)) (.node (.leaf 8280285) (.leaf 8319480))) (.node (.node (.leaf 8358675) (.leaf 8397870)) (.node (.leaf 8437065) (.leaf 8476260)))) (.node (.node (.node (.leaf 8515455) (.leaf 8554650)) (.node (.leaf 8593845) (.leaf 8633040))) (.node (.node (.leaf 8672235) (.leaf 8711430)) (.node (.leaf 8750625) (.leaf 8789820))))) (.node (.node (.node (.node (.leaf 8829015) (.leaf 8868210)) (.node (.leaf 8907405) (.leaf 8946600))) (.node (.node (.leaf 8985795) (.leaf 9024990)) (.node (.leaf 9064185) (.leaf 9103380)))) (.node (.node (.node (.leaf 9142575) (.leaf 9181770)) (.node (.leaf 9220965) (.leaf 9260160))) (.node (.node (.leaf 9299355) (.leaf 9338550)) (.node (.leaf 9377745) (.leaf 9416940)))))) (.node (.node (.node (.node (.node (.leaf 9456135) (.leaf 9495330)) (.node (.leaf 9534525) (.leaf 9573720))) (.node (.node (.leaf 9612915) (.leaf 9652110)) (.node (.leaf 9691305) (.leaf 9730500)))) (.node (.node (.node (.leaf 9769695) (.leaf 9808890)) (.node (.leaf 9848085) (.leaf 9887280))) (.node (.node (.leaf 9926475) (.leaf 9965670)) (.node (.leaf 10004865) (.leaf 10044060))))) (.node (.node (.node (.node (.leaf 10083255) (.leaf 10122450)) (.node (.leaf 10161645) (.leaf 10200840))) (.node (.node (.leaf 10240035) (.leaf 10279230)) (.node (.leaf 10318425) (.leaf 10357620)))) (.node (.node (.node (.leaf 10396815) (.leaf 10436010)) (.node (.leaf 10475205) (.leaf 10514400))) (.node (.node (.leaf 10553595) (.leaf 10592790)) (.node (.leaf 10631985) (.leaf 10671180))))))) (.node (.node (.node (.node (.node (.node (.leaf 10710375) (.leaf 10749570)) (.node (.leaf 10788765) (.leaf 10827960))) (.node (.node (.leaf 10867155) (.leaf 10906350)) (.node (.leaf 10945545) (.leaf 10984740)))) (.node (.node (.node (.leaf 11023935) (.leaf 11063130)) (.node (.leaf 11102325) (.leaf 11141520))) (.node (.node (.leaf 11180715) (.leaf 11219910)) (.node (.leaf 11259105) (.leaf 11298300))))) (.node (.node (.node (.node (.leaf 11337495) (.leaf 11376690)) (.node (.leaf 11415885) (.leaf 11455080))) (.node (.node (.leaf 11494275) (.leaf 11533470)) (.node (.leaf 11572665) (.leaf 11611860)))) (.node (.node (.node (.leaf 11651055) (.leaf 11690250)) (.node (.leaf 11729445) (.leaf 11768640))) (.node (.node (.leaf 11807835) (.leaf 11847030)) (.node (.leaf 11886225) (.leaf 11925420)))))) (.node (.node (.node (.node (.node (.leaf 11964615) (.leaf 12003810)) (.node (.leaf 12043005) (.leaf 12082200))) (.node (.node (.leaf 12121395) (.leaf 12160590)) (.node (.leaf 12199785) (.leaf 12238980)))) (.node (.node (.node (.leaf 12278175) (.leaf 12317370)) (.node (.leaf 12356565) (.leaf 12395760))) (.node (.node (.leaf 12434955) (.leaf 12474150)) (.node (.leaf 12513345) (.leaf 12552540))))) (.node (.node (.node (.node (.leaf 12591735) (.leaf 12630930)) (.node (.leaf 12670125) (.leaf 12709320))) (.node (.node (.leaf 12748515) (.leaf 12787710)) (.node (.leaf 12826905) (.leaf 12866100)))) (.node (.node (.node (.leaf 12905295) (.leaf 12944490)) (.node (.leaf 12983685) (.leaf 13022880))) (.node (.node (.leaf 13062075) (.leaf 13101270)) (.node (.leaf 13140465) (.leaf 13179660)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 13218855) (.leaf 13258050)) (.node (.leaf 13297245) (.leaf 13336440))) (.node (.node (.leaf 13375635) (.leaf 13414830)) (.node (.leaf 13454025) (.leaf 13493220)))) (.node (.node (.node (.leaf 13532415) (.leaf 13571610)) (.node (.leaf 13610805) (.leaf 13650000))) (.node (.node (.leaf 13689195) (.leaf 13728390)) (.node (.leaf 13767585) (.leaf 13806780))))) (.node (.node (.node (.node (.leaf 13845975) (.leaf 13885170)) (.node (.leaf 13924365) (.leaf 13963560))) (.node (.node (.leaf 14002755) (.leaf 14041950)) (.node (.leaf 14081145) (.leaf 14120340)))) (.node (.node (.node (.leaf 14159535) (.leaf 14198730)) (.node (.leaf 14237925) (.leaf 14277120))) (.node (.node (.leaf 14316315) (.leaf 14355510)) (.node (.leaf 14394705) (.leaf 14433900)))))) (.node (.node (.node (.node (.node (.leaf 14473095) (.leaf 14512290)) (.node (.leaf 14551485) (.leaf 14590680))) (.node (.node (.leaf 14629875) (.leaf 14669070)) (.node (.leaf 14708265) (.leaf 14747460)))) (.node (.node (.node (.leaf 14786655) (.leaf 14825850)) (.node (.leaf 14865045) (.leaf 14904240))) (.node (.node (.leaf 14943435) (.leaf 14982630)) (.node (.leaf 15021825) (.leaf 15061020))))) (.node (.node (.node (.node (.leaf 15100215) (.leaf 15139410)) (.node (.leaf 15178605) (.leaf 15217800))) (.node (.node (.leaf 15256995) (.leaf 15296190)) (.node (.leaf 15335385) (.leaf 15374580)))) (.node (.node (.node (.leaf 15413775) (.leaf 15452970)) (.node (.leaf 15492165) (.leaf 15531360))) (.node (.node (.leaf 15570555) (.leaf 15609750)) (.node (.leaf 15648945) (.leaf 15688140))))))) (.node (.node (.node (.node (.node (.node (.leaf 15727335) (.leaf 15766530)) (.node (.leaf 15805725) (.leaf 15844920))) (.node (.node (.leaf 15884115) (.leaf 15923310)) (.node (.leaf 15962505) (.leaf 16001700)))) (.node (.node (.node (.leaf 16040895) (.leaf 16080090)) (.node (.leaf 16119285) (.leaf 16158480))) (.node (.node (.leaf 16197675) (.leaf 16236870)) (.node (.leaf 16276065) (.leaf 16315260))))) (.node (.node (.node (.node (.leaf 16354455) (.leaf 16393650)) (.node (.leaf 16432845) (.leaf 16472040))) (.node (.node (.leaf 16511235) (.leaf 16550430)) (.node (.leaf 16589625) (.leaf 16628820)))) (.node (.node (.node (.leaf 16668015) (.leaf 16707210)) (.node (.leaf 16746405) (.leaf 16785600))) (.node (.node (.leaf 16824795) (.leaf 16863990)) (.node (.leaf 16903185) (.leaf 16942380)))))) (.node (.node (.node (.node (.node (.leaf 16981575) (.leaf 17020770)) (.node (.leaf 17059965) (.leaf 17099160))) (.node (.node (.leaf 17138355) (.leaf 17177550)) (.node (.leaf 17216745) (.leaf 17255940)))) (.node (.node (.node (.leaf 17295135) (.leaf 17334330)) (.node (.leaf 17373525) (.leaf 17412720))) (.node (.node (.leaf 17451915) (.leaf 17491110)) (.node (.leaf 17530305) (.leaf 17569500))))) (.node (.node (.node (.node (.leaf 17608695) (.leaf 17647890)) (.node (.leaf 17687085) (.leaf 17726280))) (.node (.node (.leaf 17765475) (.leaf 17804670)) (.node (.leaf 17843865) (.leaf 17883060)))) (.node (.node (.node (.leaf 17922255) (.leaf 17961450)) (.node (.leaf 18000645) (.leaf 18039840))) (.node (.node (.leaf 18079035) (.leaf 18118230)) (.node (.leaf 18157425) (.leaf 18196620))))))))))
private def pT_g4_2_5 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17390)))))) (.node (.node (.node (.node (.node (.leaf 19566) (.leaf 21937)) (.node (.leaf 24515) (.leaf 27309))) (.node (.node (.leaf 30331) (.leaf 33590)) (.node (.leaf 37099) (.leaf 40866)))) (.node (.node (.node (.leaf 44905) (.leaf 49224)) (.node (.leaf 53837) (.leaf 58752))) (.node (.node (.leaf 63984) (.leaf 69540)) (.node (.leaf 75436) (.leaf 81679))))) (.node (.node (.node (.node (.leaf 88285) (.leaf 95261)) (.node (.leaf 102623) (.leaf 110378))) (.node (.node (.leaf 118542) (.leaf 127122)) (.node (.leaf 136134) (.leaf 145585)))) (.node (.node (.node (.leaf 155491) (.leaf 165859)) (.node (.leaf 176705) (.leaf 188036))) (.node (.node (.leaf 199868) (.leaf 212208)) (.node (.leaf 225072) (.leaf 238467))))))) (.node (.node (.node (.node (.node (.node (.leaf 252409) (.leaf 266905)) (.node (.leaf 281971) (.leaf 297614))) (.node (.node (.leaf 313850) (.leaf 330686)) (.node (.leaf 348138) (.leaf 366213)))) (.node (.node (.node (.leaf 384927) (.leaf 404287)) (.node (.leaf 424309) (.leaf 445000))) (.node (.node (.leaf 466376) (.leaf 488444)) (.node (.leaf 511220) (.leaf 534711))))) (.node (.node (.node (.node (.leaf 558933) (.leaf 583893)) (.node (.leaf 609607) (.leaf 636082))) (.node (.node (.leaf 663334) (.leaf 691370)) (.node (.leaf 720206) (.leaf 749849)))) (.node (.node (.node (.leaf 780315) (.leaf 811611)) (.node (.leaf 843753) (.leaf 876748))) (.node (.node (.leaf 910611) (.leaf 945350)) (.node (.leaf 980979) (.leaf 1017506)))))) (.node (.node (.node (.node (.node (.leaf 1054945) (.leaf 1093304)) (.node (.leaf 1132596) (.leaf 1172830))) (.node (.node (.leaf 1214018) (.leaf 1256169)) (.node (.leaf 1299295) (.leaf 1343405)))) (.node (.node (.node (.leaf 1388510) (.leaf 1434620)) (.node (.leaf 1481745) (.leaf 1529895))) (.node (.node (.leaf 1579080) (.leaf 1629309)) (.node (.leaf 1680591) (.leaf 1732935))))) (.node (.node (.node (.node (.leaf 1786349) (.leaf 1840841)) (.node (.leaf 1896419) (.leaf 1953090))) (.node (.node (.leaf 2010861) (.leaf 2069739)) (.node (.leaf 2129730) (.leaf 2190840)))) (.node (.node (.node (.leaf 2253075) (.leaf 2316440)) (.node (.leaf 2380940) (.leaf 2446580))) (.node (.node (.leaf 2513364) (.leaf 2581296)) (.node (.leaf 2650380) (.leaf 2720619)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2792016) (.leaf 2864574)) (.node (.leaf 2938295) (.leaf 3013181))) (.node (.node (.leaf 3089234) (.leaf 3166455)) (.node (.leaf 3244845) (.leaf 3324405)))) (.node (.node (.node (.leaf 3405135) (.leaf 3487035)) (.node (.leaf 3570105) (.leaf 3654345))) (.node (.node (.leaf 3739755) (.leaf 3826335)) (.node (.leaf 3914085) (.leaf 4003005))))) (.node (.node (.node (.node (.leaf 4093095) (.leaf 4184355)) (.node (.leaf 4276785) (.leaf 4370385))) (.node (.node (.leaf 4465155) (.leaf 4561095)) (.node (.leaf 4658205) (.leaf 4756485)))) (.node (.node (.node (.leaf 4855935) (.leaf 4956555)) (.node (.leaf 5058345) (.leaf 5161305))) (.node (.node (.leaf 5265435) (.leaf 5370735)) (.node (.leaf 5477205) (.leaf 5584845)))))) (.node (.node (.node (.node (.node (.leaf 5693655) (.leaf 5803635)) (.node (.leaf 5914785) (.leaf 6027105))) (.node (.node (.leaf 6140595) (.leaf 6255255)) (.node (.leaf 6371085) (.leaf 6488085)))) (.node (.node (.node (.leaf 6606255) (.leaf 6725595)) (.node (.leaf 6846105) (.leaf 6967785))) (.node (.node (.leaf 7090635) (.leaf 7214655)) (.node (.leaf 7339845) (.leaf 7466205))))) (.node (.node (.node (.node (.leaf 7593735) (.leaf 7722435)) (.node (.leaf 7852305) (.leaf 7983345))) (.node (.node (.leaf 8115555) (.leaf 8248935)) (.node (.leaf 8383485) (.leaf 8519205)))) (.node (.node (.node (.leaf 8656095) (.leaf 8794155)) (.node (.leaf 8933385) (.leaf 9073785))) (.node (.node (.leaf 9215355) (.leaf 9358095)) (.node (.leaf 9502005) (.leaf 9647085))))))) (.node (.node (.node (.node (.node (.node (.leaf 9793335) (.leaf 9940755)) (.node (.leaf 10089345) (.leaf 10239105))) (.node (.node (.leaf 10390035) (.leaf 10542135)) (.node (.leaf 10695405) (.leaf 10849845)))) (.node (.node (.node (.leaf 11005455) (.leaf 11162235)) (.node (.leaf 11320185) (.leaf 11479305))) (.node (.node (.leaf 11639595) (.leaf 11801055)) (.node (.leaf 11963685) (.leaf 12127485))))) (.node (.node (.node (.node (.leaf 12292455) (.leaf 12458595)) (.node (.leaf 12625905) (.leaf 12794385))) (.node (.node (.leaf 12964035) (.leaf 13134855)) (.node (.leaf 13306845) (.leaf 13480005)))) (.node (.node (.node (.leaf 13654335) (.leaf 13829835)) (.node (.leaf 14006505) (.leaf 14184345))) (.node (.node (.leaf 14363355) (.leaf 14543535)) (.node (.leaf 14724885) (.leaf 14907405)))))) (.node (.node (.node (.node (.node (.leaf 15091095) (.leaf 15275955)) (.node (.leaf 15461985) (.leaf 15649185))) (.node (.node (.leaf 15837555) (.leaf 16027095)) (.node (.leaf 16217805) (.leaf 16409685)))) (.node (.node (.node (.leaf 16602735) (.leaf 16796955)) (.node (.leaf 16992345) (.leaf 17188905))) (.node (.node (.leaf 17386635) (.leaf 17585535)) (.node (.leaf 17785605) (.leaf 17986845))))) (.node (.node (.node (.node (.leaf 18189255) (.leaf 18392835)) (.node (.leaf 18597585) (.leaf 18803505))) (.node (.node (.leaf 19010595) (.leaf 19218855)) (.node (.leaf 19428285) (.leaf 19638885)))) (.node (.node (.node (.leaf 19850655) (.leaf 20063595)) (.node (.leaf 20277705) (.leaf 20492985))) (.node (.node (.leaf 20709435) (.leaf 20927055)) (.node (.leaf 21145845) (.leaf 21365805))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 21586935) (.leaf 21809235)) (.node (.leaf 22032705) (.leaf 22257345))) (.node (.node (.leaf 22483155) (.leaf 22710135)) (.node (.leaf 22938285) (.leaf 23167605)))) (.node (.node (.node (.leaf 23398095) (.leaf 23629755)) (.node (.leaf 23862585) (.leaf 24096585))) (.node (.node (.leaf 24331755) (.leaf 24568095)) (.node (.leaf 24805605) (.leaf 25044285))))) (.node (.node (.node (.node (.leaf 25284135) (.leaf 25525155)) (.node (.leaf 25767345) (.leaf 26010705))) (.node (.node (.leaf 26255235) (.leaf 26500935)) (.node (.leaf 26747805) (.leaf 26995845)))) (.node (.node (.node (.leaf 27245055) (.leaf 27495435)) (.node (.leaf 27746985) (.leaf 27999705))) (.node (.node (.leaf 28253595) (.leaf 28508655)) (.node (.leaf 28764885) (.leaf 29022285)))))) (.node (.node (.node (.node (.node (.leaf 29280855) (.leaf 29540595)) (.node (.leaf 29801505) (.leaf 30063585))) (.node (.node (.leaf 30326835) (.leaf 30591255)) (.node (.leaf 30856845) (.leaf 31123605)))) (.node (.node (.node (.leaf 31391535) (.leaf 31660635)) (.node (.leaf 31930905) (.leaf 32202345))) (.node (.node (.leaf 32474955) (.leaf 32748735)) (.node (.leaf 33023685) (.leaf 33299805))))) (.node (.node (.node (.node (.leaf 33577095) (.leaf 33855555)) (.node (.leaf 34135185) (.leaf 34415985))) (.node (.node (.leaf 34697955) (.leaf 34981095)) (.node (.leaf 35265405) (.leaf 35550885)))) (.node (.node (.node (.leaf 35837535) (.leaf 36125355)) (.node (.leaf 36414345) (.leaf 36704505))) (.node (.node (.leaf 36995835) (.leaf 37288335)) (.node (.leaf 37582005) (.leaf 37876845))))))) (.node (.node (.node (.node (.node (.node (.leaf 38172855) (.leaf 38470035)) (.node (.leaf 38768385) (.leaf 39067905))) (.node (.node (.leaf 39368595) (.leaf 39670455)) (.node (.leaf 39973485) (.leaf 40277685)))) (.node (.node (.node (.leaf 40583055) (.leaf 40889595)) (.node (.leaf 41197305) (.leaf 41506185))) (.node (.node (.leaf 41816235) (.leaf 42127455)) (.node (.leaf 42439845) (.leaf 42753405))))) (.node (.node (.node (.node (.leaf 43068135) (.leaf 43384035)) (.node (.leaf 43701105) (.leaf 44019345))) (.node (.node (.leaf 44338755) (.leaf 44659335)) (.node (.leaf 44981085) (.leaf 45304005)))) (.node (.node (.node (.leaf 45628095) (.leaf 45953355)) (.node (.leaf 46279785) (.leaf 46607385))) (.node (.node (.leaf 46936155) (.leaf 47266095)) (.node (.leaf 47597205) (.leaf 47929485)))))) (.node (.node (.node (.node (.node (.leaf 48262935) (.leaf 48597555)) (.node (.leaf 48933345) (.leaf 49270305))) (.node (.node (.leaf 49608435) (.leaf 49947735)) (.node (.leaf 50288205) (.leaf 50629845)))) (.node (.node (.node (.leaf 50972655) (.leaf 51316635)) (.node (.leaf 51661785) (.leaf 52008105))) (.node (.node (.leaf 52355595) (.leaf 52704255)) (.node (.leaf 53054085) (.leaf 53405085))))) (.node (.node (.node (.node (.leaf 53757255) (.leaf 54110595)) (.node (.leaf 54465105) (.leaf 54820785))) (.node (.node (.leaf 55177635) (.leaf 55535655)) (.node (.leaf 55894845) (.leaf 56255205)))) (.node (.node (.node (.leaf 56616735) (.leaf 56979435)) (.node (.leaf 57343305) (.leaf 57708345))) (.node (.node (.leaf 58074555) (.leaf 58441935)) (.node (.leaf 58810485) (.leaf 59180205)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 59551095) (.leaf 59923155)) (.node (.leaf 60296385) (.leaf 60670785))) (.node (.node (.leaf 61046355) (.leaf 61423095)) (.node (.leaf 61801005) (.leaf 62180085)))) (.node (.node (.node (.leaf 62560335) (.leaf 62941755)) (.node (.leaf 63324345) (.leaf 63708105))) (.node (.node (.leaf 64093035) (.leaf 64479135)) (.node (.leaf 64866405) (.leaf 65254845))))) (.node (.node (.node (.node (.leaf 65644455) (.leaf 66035235)) (.node (.leaf 66427185) (.leaf 66820305))) (.node (.node (.leaf 67214595) (.leaf 67610055)) (.node (.leaf 68006685) (.leaf 68404485)))) (.node (.node (.node (.leaf 68803455) (.leaf 69203595)) (.node (.leaf 69604905) (.leaf 70007385))) (.node (.node (.leaf 70411035) (.leaf 70815855)) (.node (.leaf 71221845) (.leaf 71629005)))))) (.node (.node (.node (.node (.node (.leaf 72037335) (.leaf 72446835)) (.node (.leaf 72857505) (.leaf 73269345))) (.node (.node (.leaf 73682355) (.leaf 74096535)) (.node (.leaf 74511885) (.leaf 74928405)))) (.node (.node (.node (.leaf 75346095) (.leaf 75764955)) (.node (.leaf 76184985) (.leaf 76606185))) (.node (.node (.leaf 77028555) (.leaf 77452095)) (.node (.leaf 77876805) (.leaf 78302685))))) (.node (.node (.node (.node (.leaf 78729735) (.leaf 79157955)) (.node (.leaf 79587345) (.leaf 80017905))) (.node (.node (.leaf 80449635) (.leaf 80882535)) (.node (.leaf 81316605) (.leaf 81751845)))) (.node (.node (.node (.leaf 82188255) (.leaf 82625835)) (.node (.leaf 83064585) (.leaf 83504505))) (.node (.node (.leaf 83945595) (.leaf 84387855)) (.node (.leaf 84831285) (.leaf 85275885))))))) (.node (.node (.node (.node (.node (.node (.leaf 85721655) (.leaf 86168595)) (.node (.leaf 86616705) (.leaf 87065985))) (.node (.node (.leaf 87516435) (.leaf 87968055)) (.node (.leaf 88420845) (.leaf 88874805)))) (.node (.node (.node (.leaf 89329935) (.leaf 89786235)) (.node (.leaf 90243705) (.leaf 90702345))) (.node (.node (.leaf 91162155) (.leaf 91623135)) (.node (.leaf 92085285) (.leaf 92548605))))) (.node (.node (.node (.node (.leaf 93013095) (.leaf 93478755)) (.node (.leaf 93945585) (.leaf 94413585))) (.node (.node (.leaf 94882755) (.leaf 95353095)) (.node (.leaf 95824605) (.leaf 96297285)))) (.node (.node (.node (.leaf 96771135) (.leaf 97246155)) (.node (.leaf 97722345) (.leaf 98199705))) (.node (.node (.leaf 98678235) (.leaf 99157935)) (.node (.leaf 99638805) (.leaf 100120845)))))) (.node (.node (.node (.node (.node (.leaf 100604055) (.leaf 101088435)) (.node (.leaf 101573985) (.leaf 102060705))) (.node (.node (.leaf 102548595) (.leaf 103037655)) (.node (.leaf 103527885) (.leaf 104019285)))) (.node (.node (.node (.leaf 104511855) (.leaf 105005595)) (.node (.leaf 105500505) (.leaf 105996585))) (.node (.node (.leaf 106493835) (.leaf 106992255)) (.node (.leaf 107491845) (.leaf 107992605))))) (.node (.node (.node (.node (.leaf 108494535) (.leaf 108997635)) (.node (.leaf 109501905) (.leaf 110007345))) (.node (.node (.leaf 110513955) (.leaf 111021735)) (.node (.leaf 111530685) (.leaf 112040805)))) (.node (.node (.node (.leaf 112552095) (.leaf 113064555)) (.node (.leaf 113578185) (.leaf 114092985))) (.node (.node (.leaf 114608955) (.leaf 115126095)) (.node (.leaf 115644405) (.leaf 116163885))))))))))
private theorem hpT_g4_2_5 : buildWUTables 67 29 = (pB_g4_2_5, pT_g4_2_5) := by decide +kernel
private def pB_g4_2_6 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1253)) (.node (.leaf 2537) (.leaf 3856))) (.node (.node (.leaf 6420) (.leaf 9047)) (.node (.leaf 11738) (.leaf 15666)))) (.node (.node (.node (.leaf 19684) (.leaf 23794)) (.node (.leaf 29129) (.leaf 34579))) (.node (.node (.leaf 40146) (.leaf 46923)) (.node (.leaf 53837) (.leaf 60890))))) (.node (.node (.node (.node (.leaf 69135) (.leaf 77536)) (.node (.leaf 86095) (.leaf 95825))) (.node (.node (.leaf 105727) (.leaf 115803)) (.node (.leaf 127026) (.leaf 138434)))) (.node (.node (.node (.leaf 150029) (.leaf 162744)) (.node (.leaf 175654) (.leaf 188761))) (.node (.node (.leaf 202958) (.leaf 217357)) (.node (.leaf 231960) (.leaf 247620)))))) (.node (.node (.node (.node (.node (.leaf 263486) (.leaf 279560)) (.node (.leaf 296656) (.leaf 313960))) (.node (.node (.leaf 331476) (.leaf 349977)) (.node (.leaf 368689) (.leaf 387614)))) (.node (.node (.node (.leaf 407489) (.leaf 427574)) (.node (.leaf 447876) (.leaf 469088))) (.node (.node (.leaf 490513) (.leaf 512154)) (.node (.leaf 534670) (.leaf 557397))))) (.node (.node (.node (.node (.leaf 580344) (.leaf 604126)) (.node (.leaf 628122) (.leaf 652337))) (.node (.node (.leaf 677352) (.leaf 702579)) (.node (.leaf 728029) (.leaf 754239)))) (.node (.node (.node (.leaf 780664) (.leaf 807311)) (.node (.leaf 834683) (.leaf 862268))) (.node (.node (.leaf 890079) (.leaf 918575)) (.node (.leaf 947287) (.leaf 976224))))))) (.node (.node (.node (.node (.node (.node (.leaf 1005811) (.leaf 1035612)) (.node (.leaf 1065642) (.leaf 1096282))) (.node (.node (.leaf 1127139) (.leaf 1158224)) (.node (.leaf 1189884) (.leaf 1221759)))) (.node (.node (.node (.leaf 1253866) (.leaf 1286508)) (.node (.leaf 1319368) (.leaf 1352459))) (.node (.node (.leaf 1386050) (.leaf 1419857)) (.node (.leaf 1453899) (.leaf 1488401))))) (.node (.node (.node (.node (.leaf 1523122) (.leaf 1558077)) (.node (.leaf 1593457) (.leaf 1629054))) (.node (.node (.leaf 1664889) (.leaf 1701109)) (.node (.leaf 1737549) (.leaf 1774226)))) (.node (.node (.node (.leaf 1811253) (.leaf 1848498)) (.node (.leaf 1885984) (.leaf 1923780))) (.node (.node (.leaf 1961797) (.leaf 2000054)) (.node (.leaf 2038586) (.leaf 2077337)))))) (.node (.node (.node (.node (.node (.leaf 2116332) (.leaf 2155562)) (.node (.leaf 2195014) (.leaf 2234709))) (.node (.node (.leaf 2274604) (.leaf 2314720)) (.node (.leaf 2355045) (.leaf 2395569)))) (.node (.node (.node (.leaf 2436280) (.leaf 2477200)) (.node (.leaf 2518285) (.leaf 2559557))) (.node (.node (.leaf 2601005) (.leaf 2642618)) (.node (.leaf 2684386) (.leaf 2726299))))) (.node (.node (.node (.node (.leaf 2768347) (.leaf 2810521)) (.node (.leaf 2852812) (.leaf 2895211))) (.node (.node (.leaf 2937710) (.leaf 2980301)) (.node (.leaf 3022976) (.leaf 3065728)))) (.node (.node (.node (.leaf 3108550) (.leaf 3151435)) (.node (.leaf 3194377) (.leaf 3237370))) (.node (.node (.leaf 3280408) (.leaf 3323486)) (.node (.leaf 3366599) (.leaf 3409742)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3452911) (.leaf 3496102)) (.node (.leaf 3539311) (.leaf 3582535))) (.node (.node (.leaf 3625771) (.leaf 3669016)) (.node (.leaf 3712268) (.leaf 3755525)))) (.node (.node (.node (.leaf 3798785) (.leaf 3842047)) (.node (.leaf 3885310) (.leaf 3928573))) (.node (.node (.leaf 3971836) (.leaf 4015099)) (.node (.leaf 4058362) (.leaf 4101625))))) (.node (.node (.node (.node (.leaf 4144888) (.leaf 4188151)) (.node (.leaf 4231414) (.leaf 4274677))) (.node (.node (.leaf 4317940) (.leaf 4361203)) (.node (.leaf 4404466) (.leaf 4447729)))) (.node (.node (.node (.leaf 4490992) (.leaf 4534255)) (.node (.leaf 4577518) (.leaf 4620781))) (.node (.node (.leaf 4664044) (.leaf 4707307)) (.node (.leaf 4750570) (.leaf 4793833)))))) (.node (.node (.node (.node (.node (.leaf 4837096) (.leaf 4880359)) (.node (.leaf 4923622) (.leaf 4966885))) (.node (.node (.leaf 5010148) (.leaf 5053411)) (.node (.leaf 5096674) (.leaf 5139937)))) (.node (.node (.node (.leaf 5183200) (.leaf 5226463)) (.node (.leaf 5269726) (.leaf 5312989))) (.node (.node (.leaf 5356252) (.leaf 5399515)) (.node (.leaf 5442778) (.leaf 5486041))))) (.node (.node (.node (.node (.leaf 5529304) (.leaf 5572567)) (.node (.leaf 5615830) (.leaf 5659093))) (.node (.node (.leaf 5702356) (.leaf 5745619)) (.node (.leaf 5788882) (.leaf 5832145)))) (.node (.node (.node (.leaf 5875408) (.leaf 5918671)) (.node (.leaf 5961934) (.leaf 6005197))) (.node (.node (.leaf 6048460) (.leaf 6091723)) (.node (.leaf 6134986) (.leaf 6178249))))))) (.node (.node (.node (.node (.node (.node (.leaf 6221512) (.leaf 6264775)) (.node (.leaf 6308038) (.leaf 6351301))) (.node (.node (.leaf 6394564) (.leaf 6437827)) (.node (.leaf 6481090) (.leaf 6524353)))) (.node (.node (.node (.leaf 6567616) (.leaf 6610879)) (.node (.leaf 6654142) (.leaf 6697405))) (.node (.node (.leaf 6740668) (.leaf 6783931)) (.node (.leaf 6827194) (.leaf 6870457))))) (.node (.node (.node (.node (.leaf 6913720) (.leaf 6956983)) (.node (.leaf 7000246) (.leaf 7043509))) (.node (.node (.leaf 7086772) (.leaf 7130035)) (.node (.leaf 7173298) (.leaf 7216561)))) (.node (.node (.node (.leaf 7259824) (.leaf 7303087)) (.node (.leaf 7346350) (.leaf 7389613))) (.node (.node (.leaf 7432876) (.leaf 7476139)) (.node (.leaf 7519402) (.leaf 7562665)))))) (.node (.node (.node (.node (.node (.leaf 7605928) (.leaf 7649191)) (.node (.leaf 7692454) (.leaf 7735717))) (.node (.node (.leaf 7778980) (.leaf 7822243)) (.node (.leaf 7865506) (.leaf 7908769)))) (.node (.node (.node (.leaf 7952032) (.leaf 7995295)) (.node (.leaf 8038558) (.leaf 8081821))) (.node (.node (.leaf 8125084) (.leaf 8168347)) (.node (.leaf 8211610) (.leaf 8254873))))) (.node (.node (.node (.node (.leaf 8298136) (.leaf 8341399)) (.node (.leaf 8384662) (.leaf 8427925))) (.node (.node (.leaf 8471188) (.leaf 8514451)) (.node (.leaf 8557714) (.leaf 8600977)))) (.node (.node (.node (.leaf 8644240) (.leaf 8687503)) (.node (.leaf 8730766) (.leaf 8774029))) (.node (.node (.leaf 8817292) (.leaf 8860555)) (.node (.leaf 8903818) (.leaf 8947081))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 8990344) (.leaf 9033607)) (.node (.leaf 9076870) (.leaf 9120133))) (.node (.node (.leaf 9163396) (.leaf 9206659)) (.node (.leaf 9249922) (.leaf 9293185)))) (.node (.node (.node (.leaf 9336448) (.leaf 9379711)) (.node (.leaf 9422974) (.leaf 9466237))) (.node (.node (.leaf 9509500) (.leaf 9552763)) (.node (.leaf 9596026) (.leaf 9639289))))) (.node (.node (.node (.node (.leaf 9682552) (.leaf 9725815)) (.node (.leaf 9769078) (.leaf 9812341))) (.node (.node (.leaf 9855604) (.leaf 9898867)) (.node (.leaf 9942130) (.leaf 9985393)))) (.node (.node (.node (.leaf 10028656) (.leaf 10071919)) (.node (.leaf 10115182) (.leaf 10158445))) (.node (.node (.leaf 10201708) (.leaf 10244971)) (.node (.leaf 10288234) (.leaf 10331497)))))) (.node (.node (.node (.node (.node (.leaf 10374760) (.leaf 10418023)) (.node (.leaf 10461286) (.leaf 10504549))) (.node (.node (.leaf 10547812) (.leaf 10591075)) (.node (.leaf 10634338) (.leaf 10677601)))) (.node (.node (.node (.leaf 10720864) (.leaf 10764127)) (.node (.leaf 10807390) (.leaf 10850653))) (.node (.node (.leaf 10893916) (.leaf 10937179)) (.node (.leaf 10980442) (.leaf 11023705))))) (.node (.node (.node (.node (.leaf 11066968) (.leaf 11110231)) (.node (.leaf 11153494) (.leaf 11196757))) (.node (.node (.leaf 11240020) (.leaf 11283283)) (.node (.leaf 11326546) (.leaf 11369809)))) (.node (.node (.node (.leaf 11413072) (.leaf 11456335)) (.node (.leaf 11499598) (.leaf 11542861))) (.node (.node (.leaf 11586124) (.leaf 11629387)) (.node (.leaf 11672650) (.leaf 11715913))))))) (.node (.node (.node (.node (.node (.node (.leaf 11759176) (.leaf 11802439)) (.node (.leaf 11845702) (.leaf 11888965))) (.node (.node (.leaf 11932228) (.leaf 11975491)) (.node (.leaf 12018754) (.leaf 12062017)))) (.node (.node (.node (.leaf 12105280) (.leaf 12148543)) (.node (.leaf 12191806) (.leaf 12235069))) (.node (.node (.leaf 12278332) (.leaf 12321595)) (.node (.leaf 12364858) (.leaf 12408121))))) (.node (.node (.node (.node (.leaf 12451384) (.leaf 12494647)) (.node (.leaf 12537910) (.leaf 12581173))) (.node (.node (.leaf 12624436) (.leaf 12667699)) (.node (.leaf 12710962) (.leaf 12754225)))) (.node (.node (.node (.leaf 12797488) (.leaf 12840751)) (.node (.leaf 12884014) (.leaf 12927277))) (.node (.node (.leaf 12970540) (.leaf 13013803)) (.node (.leaf 13057066) (.leaf 13100329)))))) (.node (.node (.node (.node (.node (.leaf 13143592) (.leaf 13186855)) (.node (.leaf 13230118) (.leaf 13273381))) (.node (.node (.leaf 13316644) (.leaf 13359907)) (.node (.leaf 13403170) (.leaf 13446433)))) (.node (.node (.node (.leaf 13489696) (.leaf 13532959)) (.node (.leaf 13576222) (.leaf 13619485))) (.node (.node (.leaf 13662748) (.leaf 13706011)) (.node (.leaf 13749274) (.leaf 13792537))))) (.node (.node (.node (.node (.leaf 13835800) (.leaf 13879063)) (.node (.leaf 13922326) (.leaf 13965589))) (.node (.node (.leaf 14008852) (.leaf 14052115)) (.node (.leaf 14095378) (.leaf 14138641)))) (.node (.node (.node (.leaf 14181904) (.leaf 14225167)) (.node (.leaf 14268430) (.leaf 14311693))) (.node (.node (.leaf 14354956) (.leaf 14398219)) (.node (.leaf 14441482) (.leaf 14484745)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 14528008) (.leaf 14571271)) (.node (.leaf 14614534) (.leaf 14657797))) (.node (.node (.leaf 14701060) (.leaf 14744323)) (.node (.leaf 14787586) (.leaf 14830849)))) (.node (.node (.node (.leaf 14874112) (.leaf 14917375)) (.node (.leaf 14960638) (.leaf 15003901))) (.node (.node (.leaf 15047164) (.leaf 15090427)) (.node (.leaf 15133690) (.leaf 15176953))))) (.node (.node (.node (.node (.leaf 15220216) (.leaf 15263479)) (.node (.leaf 15306742) (.leaf 15350005))) (.node (.node (.leaf 15393268) (.leaf 15436531)) (.node (.leaf 15479794) (.leaf 15523057)))) (.node (.node (.node (.leaf 15566320) (.leaf 15609583)) (.node (.leaf 15652846) (.leaf 15696109))) (.node (.node (.leaf 15739372) (.leaf 15782635)) (.node (.leaf 15825898) (.leaf 15869161)))))) (.node (.node (.node (.node (.node (.leaf 15912424) (.leaf 15955687)) (.node (.leaf 15998950) (.leaf 16042213))) (.node (.node (.leaf 16085476) (.leaf 16128739)) (.node (.leaf 16172002) (.leaf 16215265)))) (.node (.node (.node (.leaf 16258528) (.leaf 16301791)) (.node (.leaf 16345054) (.leaf 16388317))) (.node (.node (.leaf 16431580) (.leaf 16474843)) (.node (.leaf 16518106) (.leaf 16561369))))) (.node (.node (.node (.node (.leaf 16604632) (.leaf 16647895)) (.node (.leaf 16691158) (.leaf 16734421))) (.node (.node (.leaf 16777684) (.leaf 16820947)) (.node (.leaf 16864210) (.leaf 16907473)))) (.node (.node (.node (.leaf 16950736) (.leaf 16993999)) (.node (.leaf 17037262) (.leaf 17080525))) (.node (.node (.leaf 17123788) (.leaf 17167051)) (.node (.leaf 17210314) (.leaf 17253577))))))) (.node (.node (.node (.node (.node (.node (.leaf 17296840) (.leaf 17340103)) (.node (.leaf 17383366) (.leaf 17426629))) (.node (.node (.leaf 17469892) (.leaf 17513155)) (.node (.leaf 17556418) (.leaf 17599681)))) (.node (.node (.node (.leaf 17642944) (.leaf 17686207)) (.node (.leaf 17729470) (.leaf 17772733))) (.node (.node (.leaf 17815996) (.leaf 17859259)) (.node (.leaf 17902522) (.leaf 17945785))))) (.node (.node (.node (.node (.leaf 17989048) (.leaf 18032311)) (.node (.leaf 18075574) (.leaf 18118837))) (.node (.node (.leaf 18162100) (.leaf 18205363)) (.node (.leaf 18248626) (.leaf 18291889)))) (.node (.node (.node (.leaf 18335152) (.leaf 18378415)) (.node (.leaf 18421678) (.leaf 18464941))) (.node (.node (.leaf 18508204) (.leaf 18551467)) (.node (.leaf 18594730) (.leaf 18637993)))))) (.node (.node (.node (.node (.node (.leaf 18681256) (.leaf 18724519)) (.node (.leaf 18767782) (.leaf 18811045))) (.node (.node (.leaf 18854308) (.leaf 18897571)) (.node (.leaf 18940834) (.leaf 18984097)))) (.node (.node (.node (.leaf 19027360) (.leaf 19070623)) (.node (.leaf 19113886) (.leaf 19157149))) (.node (.node (.leaf 19200412) (.leaf 19243675)) (.node (.leaf 19286938) (.leaf 19330201))))) (.node (.node (.node (.node (.leaf 19373464) (.leaf 19416727)) (.node (.leaf 19459990) (.leaf 19503253))) (.node (.node (.leaf 19546516) (.leaf 19589779)) (.node (.leaf 19633042) (.leaf 19676305)))) (.node (.node (.node (.leaf 19719568) (.leaf 19762831)) (.node (.leaf 19806094) (.leaf 19849357))) (.node (.node (.leaf 19892620) (.leaf 19935883)) (.node (.leaf 19979146) (.leaf 20022409))))))))))
private def pT_g4_2_6 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24530) (.leaf 27336))) (.node (.node (.leaf 30373) (.leaf 33654)) (.node (.leaf 37189) (.leaf 40991)))) (.node (.node (.node (.leaf 45070) (.leaf 49440)) (.node (.leaf 54110) (.leaf 59095))) (.node (.node (.leaf 64404) (.leaf 70051)) (.node (.leaf 76046) (.leaf 82403))))) (.node (.node (.node (.node (.leaf 89131) (.leaf 96245)) (.node (.leaf 103754) (.leaf 111672))) (.node (.node (.leaf 120009) (.leaf 128779)) (.node (.leaf 137991) (.leaf 147660)))) (.node (.node (.node (.leaf 157795) (.leaf 168410)) (.node (.leaf 179515) (.leaf 191124))) (.node (.node (.leaf 203246) (.leaf 215896)) (.node (.leaf 229083) (.leaf 242821))))))) (.node (.node (.node (.node (.node (.node (.leaf 257120) (.leaf 271994)) (.node (.leaf 287452) (.leaf 303509))) (.node (.node (.leaf 320174) (.leaf 337461)) (.node (.leaf 355380) (.leaf 373945)))) (.node (.node (.node (.leaf 393165) (.leaf 413055)) (.node (.leaf 433624) (.leaf 454886))) (.node (.node (.leaf 476851) (.leaf 499533)) (.node (.leaf 522941) (.leaf 547090))))) (.node (.node (.node (.node (.leaf 571989) (.leaf 597652)) (.node (.leaf 624089) (.leaf 651314))) (.node (.node (.leaf 679336) (.leaf 708170)) (.node (.leaf 737825) (.leaf 768315)))) (.node (.node (.node (.leaf 799650) (.leaf 831844)) (.node (.leaf 864906) (.leaf 898851))) (.node (.node (.leaf 933688) (.leaf 969431)) (.node (.leaf 1006090) (.leaf 1043679)))))) (.node (.node (.node (.node (.node (.leaf 1082207) (.leaf 1121689)) (.node (.leaf 1162134) (.leaf 1203556))) (.node (.node (.leaf 1245965) (.leaf 1289374)) (.node (.leaf 1333793) (.leaf 1379235)))) (.node (.node (.node (.leaf 1425710) (.leaf 1473230)) (.node (.leaf 1521806) (.leaf 1571449))) (.node (.node (.leaf 1622170) (.leaf 1673980)) (.node (.leaf 1726889) (.leaf 1780907))))) (.node (.node (.node (.node (.leaf 1836044) (.leaf 1892309)) (.node (.leaf 1949711) (.leaf 2008259))) (.node (.node (.leaf 2067961) (.leaf 2128825)) (.node (.leaf 2190859) (.leaf 2254070)))) (.node (.node (.node (.leaf 2318465) (.leaf 2384051)) (.node (.leaf 2450834) (.leaf 2518820))) (.node (.node (.leaf 2588015) (.leaf 2658424)) (.node (.leaf 2730052) (.leaf 2802904)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2876984) (.leaf 2952296)) (.node (.leaf 3028844) (.leaf 3106631))) (.node (.node (.leaf 3185660) (.leaf 3265934)) (.node (.leaf 3347455) (.leaf 3430225)))) (.node (.node (.node (.leaf 3514246) (.leaf 3599519)) (.node (.leaf 3686045) (.leaf 3773825))) (.node (.node (.leaf 3862859) (.leaf 3953147)) (.node (.leaf 4044689) (.leaf 4137485))))) (.node (.node (.node (.node (.leaf 4231535) (.leaf 4326839)) (.node (.leaf 4423397) (.leaf 4521209))) (.node (.node (.leaf 4620275) (.leaf 4720595)) (.node (.leaf 4822169) (.leaf 4924997)))) (.node (.node (.node (.leaf 5029079) (.leaf 5134415)) (.node (.leaf 5241005) (.leaf 5348849))) (.node (.node (.leaf 5457947) (.leaf 5568299)) (.node (.leaf 5679905) (.leaf 5792765)))))) (.node (.node (.node (.node (.node (.leaf 5906879) (.leaf 6022247)) (.node (.leaf 6138869) (.leaf 6256745))) (.node (.node (.leaf 6375875) (.leaf 6496259)) (.node (.leaf 6617897) (.leaf 6740789)))) (.node (.node (.node (.leaf 6864935) (.leaf 6990335)) (.node (.leaf 7116989) (.leaf 7244897))) (.node (.node (.leaf 7374059) (.leaf 7504475)) (.node (.leaf 7636145) (.leaf 7769069))))) (.node (.node (.node (.node (.leaf 7903247) (.leaf 8038679)) (.node (.leaf 8175365) (.leaf 8313305))) (.node (.node (.leaf 8452499) (.leaf 8592947)) (.node (.leaf 8734649) (.leaf 8877605)))) (.node (.node (.node (.leaf 9021815) (.leaf 9167279)) (.node (.leaf 9313997) (.leaf 9461969))) (.node (.node (.leaf 9611195) (.leaf 9761675)) (.node (.leaf 9913409) (.leaf 10066397))))))) (.node (.node (.node (.node (.node (.node (.leaf 10220639) (.leaf 10376135)) (.node (.leaf 10532885) (.leaf 10690889))) (.node (.node (.leaf 10850147) (.leaf 11010659)) (.node (.leaf 11172425) (.leaf 11335445)))) (.node (.node (.node (.leaf 11499719) (.leaf 11665247)) (.node (.leaf 11832029) (.leaf 12000065))) (.node (.node (.leaf 12169355) (.leaf 12339899)) (.node (.leaf 12511697) (.leaf 12684749))))) (.node (.node (.node (.node (.leaf 12859055) (.leaf 13034615)) (.node (.leaf 13211429) (.leaf 13389497))) (.node (.node (.leaf 13568819) (.leaf 13749395)) (.node (.leaf 13931225) (.leaf 14114309)))) (.node (.node (.node (.leaf 14298647) (.leaf 14484239)) (.node (.leaf 14671085) (.leaf 14859185))) (.node (.node (.leaf 15048539) (.leaf 15239147)) (.node (.leaf 15431009) (.leaf 15624125)))))) (.node (.node (.node (.node (.node (.leaf 15818495) (.leaf 16014119)) (.node (.leaf 16210997) (.leaf 16409129))) (.node (.node (.leaf 16608515) (.leaf 16809155)) (.node (.leaf 17011049) (.leaf 17214197)))) (.node (.node (.node (.leaf 17418599) (.leaf 17624255)) (.node (.leaf 17831165) (.leaf 18039329))) (.node (.node (.leaf 18248747) (.leaf 18459419)) (.node (.leaf 18671345) (.leaf 18884525))))) (.node (.node (.node (.node (.leaf 19098959) (.leaf 19314647)) (.node (.leaf 19531589) (.leaf 19749785))) (.node (.node (.leaf 19969235) (.leaf 20189939)) (.node (.leaf 20411897) (.leaf 20635109)))) (.node (.node (.node (.leaf 20859575) (.leaf 21085295)) (.node (.leaf 21312269) (.leaf 21540497))) (.node (.node (.leaf 21769979) (.leaf 22000715)) (.node (.leaf 22232705) (.leaf 22465949))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 22700447) (.leaf 22936199)) (.node (.leaf 23173205) (.leaf 23411465))) (.node (.node (.leaf 23650979) (.leaf 23891747)) (.node (.leaf 24133769) (.leaf 24377045)))) (.node (.node (.node (.leaf 24621575) (.leaf 24867359)) (.node (.leaf 25114397) (.leaf 25362689))) (.node (.node (.leaf 25612235) (.leaf 25863035)) (.node (.leaf 26115089) (.leaf 26368397))))) (.node (.node (.node (.node (.leaf 26622959) (.leaf 26878775)) (.node (.leaf 27135845) (.leaf 27394169))) (.node (.node (.leaf 27653747) (.leaf 27914579)) (.node (.leaf 28176665) (.leaf 28440005)))) (.node (.node (.node (.leaf 28704599) (.leaf 28970447)) (.node (.leaf 29237549) (.leaf 29505905))) (.node (.node (.leaf 29775515) (.leaf 30046379)) (.node (.leaf 30318497) (.leaf 30591869)))))) (.node (.node (.node (.node (.node (.leaf 30866495) (.leaf 31142375)) (.node (.leaf 31419509) (.leaf 31697897))) (.node (.node (.leaf 31977539) (.leaf 32258435)) (.node (.leaf 32540585) (.leaf 32823989)))) (.node (.node (.node (.leaf 33108647) (.leaf 33394559)) (.node (.leaf 33681725) (.leaf 33970145))) (.node (.node (.leaf 34259819) (.leaf 34550747)) (.node (.leaf 34842929) (.leaf 35136365))))) (.node (.node (.node (.node (.leaf 35431055) (.leaf 35726999)) (.node (.leaf 36024197) (.leaf 36322649))) (.node (.node (.leaf 36622355) (.leaf 36923315)) (.node (.leaf 37225529) (.leaf 37528997)))) (.node (.node (.node (.leaf 37833719) (.leaf 38139695)) (.node (.leaf 38446925) (.leaf 38755409))) (.node (.node (.leaf 39065147) (.leaf 39376139)) (.node (.leaf 39688385) (.leaf 40001885))))))) (.node (.node (.node (.node (.node (.node (.leaf 40316639) (.leaf 40632647)) (.node (.leaf 40949909) (.leaf 41268425))) (.node (.node (.leaf 41588195) (.leaf 41909219)) (.node (.leaf 42231497) (.leaf 42555029)))) (.node (.node (.node (.leaf 42879815) (.leaf 43205855)) (.node (.leaf 43533149) (.leaf 43861697))) (.node (.node (.leaf 44191499) (.leaf 44522555)) (.node (.leaf 44854865) (.leaf 45188429))))) (.node (.node (.node (.node (.leaf 45523247) (.leaf 45859319)) (.node (.leaf 46196645) (.leaf 46535225))) (.node (.node (.leaf 46875059) (.leaf 47216147)) (.node (.leaf 47558489) (.leaf 47902085)))) (.node (.node (.node (.leaf 48246935) (.leaf 48593039)) (.node (.leaf 48940397) (.leaf 49289009))) (.node (.node (.leaf 49638875) (.leaf 49989995)) (.node (.leaf 50342369) (.leaf 50695997)))))) (.node (.node (.node (.node (.node (.leaf 51050879) (.leaf 51407015)) (.node (.leaf 51764405) (.leaf 52123049))) (.node (.node (.leaf 52482947) (.leaf 52844099)) (.node (.leaf 53206505) (.leaf 53570165)))) (.node (.node (.node (.leaf 53935079) (.leaf 54301247)) (.node (.leaf 54668669) (.leaf 55037345))) (.node (.node (.leaf 55407275) (.leaf 55778459)) (.node (.leaf 56150897) (.leaf 56524589))))) (.node (.node (.node (.node (.leaf 56899535) (.leaf 57275735)) (.node (.leaf 57653189) (.leaf 58031897))) (.node (.node (.leaf 58411859) (.leaf 58793075)) (.node (.leaf 59175545) (.leaf 59559269)))) (.node (.node (.node (.leaf 59944247) (.leaf 60330479)) (.node (.leaf 60717965) (.leaf 61106705))) (.node (.node (.leaf 61496699) (.leaf 61887947)) (.node (.leaf 62280449) (.leaf 62674205)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 63069215) (.leaf 63465479)) (.node (.leaf 63862997) (.leaf 64261769))) (.node (.node (.leaf 64661795) (.leaf 65063075)) (.node (.leaf 65465609) (.leaf 65869397)))) (.node (.node (.node (.leaf 66274439) (.leaf 66680735)) (.node (.leaf 67088285) (.leaf 67497089))) (.node (.node (.leaf 67907147) (.leaf 68318459)) (.node (.leaf 68731025) (.leaf 69144845))))) (.node (.node (.node (.node (.leaf 69559919) (.leaf 69976247)) (.node (.leaf 70393829) (.leaf 70812665))) (.node (.node (.leaf 71232755) (.leaf 71654099)) (.node (.leaf 72076697) (.leaf 72500549)))) (.node (.node (.node (.leaf 72925655) (.leaf 73352015)) (.node (.leaf 73779629) (.leaf 74208497))) (.node (.node (.leaf 74638619) (.leaf 75069995)) (.node (.leaf 75502625) (.leaf 75936509)))))) (.node (.node (.node (.node (.node (.leaf 76371647) (.leaf 76808039)) (.node (.leaf 77245685) (.leaf 77684585))) (.node (.node (.leaf 78124739) (.leaf 78566147)) (.node (.leaf 79008809) (.leaf 79452725)))) (.node (.node (.node (.leaf 79897895) (.leaf 80344319)) (.node (.leaf 80791997) (.leaf 81240929))) (.node (.node (.leaf 81691115) (.leaf 82142555)) (.node (.leaf 82595249) (.leaf 83049197))))) (.node (.node (.node (.node (.leaf 83504399) (.leaf 83960855)) (.node (.leaf 84418565) (.leaf 84877529))) (.node (.node (.leaf 85337747) (.leaf 85799219)) (.node (.leaf 86261945) (.leaf 86725925)))) (.node (.node (.node (.leaf 87191159) (.leaf 87657647)) (.node (.leaf 88125389) (.leaf 88594385))) (.node (.node (.leaf 89064635) (.leaf 89536139)) (.node (.leaf 90008897) (.leaf 90482909))))))) (.node (.node (.node (.node (.node (.node (.leaf 90958175) (.leaf 91434695)) (.node (.leaf 91912469) (.leaf 92391497))) (.node (.node (.leaf 92871779) (.leaf 93353315)) (.node (.leaf 93836105) (.leaf 94320149)))) (.node (.node (.node (.leaf 94805447) (.leaf 95291999)) (.node (.leaf 95779805) (.leaf 96268865))) (.node (.node (.leaf 96759179) (.leaf 97250747)) (.node (.leaf 97743569) (.leaf 98237645))))) (.node (.node (.node (.node (.leaf 98732975) (.leaf 99229559)) (.node (.leaf 99727397) (.leaf 100226489))) (.node (.node (.leaf 100726835) (.leaf 101228435)) (.node (.leaf 101731289) (.leaf 102235397)))) (.node (.node (.node (.leaf 102740759) (.leaf 103247375)) (.node (.leaf 103755245) (.leaf 104264369))) (.node (.node (.leaf 104774747) (.leaf 105286379)) (.node (.leaf 105799265) (.leaf 106313405)))))) (.node (.node (.node (.node (.node (.leaf 106828799) (.leaf 107345447)) (.node (.leaf 107863349) (.leaf 108382505))) (.node (.node (.leaf 108902915) (.leaf 109424579)) (.node (.leaf 109947497) (.leaf 110471669)))) (.node (.node (.node (.leaf 110997095) (.leaf 111523775)) (.node (.leaf 112051709) (.leaf 112580897))) (.node (.node (.leaf 113111339) (.leaf 113643035)) (.node (.leaf 114175985) (.leaf 114710189))))) (.node (.node (.node (.node (.leaf 115245647) (.leaf 115782359)) (.node (.leaf 116320325) (.leaf 116859545))) (.node (.node (.leaf 117400019) (.leaf 117941747)) (.node (.leaf 118484729) (.leaf 119028965)))) (.node (.node (.node (.leaf 119574455) (.leaf 120121199)) (.node (.leaf 120669197) (.leaf 121218449))) (.node (.node (.leaf 121768955) (.leaf 122320715)) (.node (.leaf 122873729) (.leaf 123427997))))))))))
private theorem hpT_g4_2_6 : buildWUTables 69 32 = (pB_g4_2_6, pT_g4_2_6) := by decide +kernel
private def pTbl_g4_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g4_2_5, pT_g4_2_5)
  | 6 => (pB_g4_2_6, pT_g4_2_6)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g4_2_2_6 : statsWU 244 69 32 = (263967, 36625160, 11806212, 6084157618) := by decide +kernel
private def ivs_g4_2_2 : List AQInterval := [⟨6, 201, 8, 258531, 676142, 39580288881, 38893117611, 0⟩, ⟨6, 208, 7, 676143, 1095822, 39452555214, 38871143553, 0⟩, ⟨6, 161, 0, 1095823, 4410000, 0, 0, 0⟩]
private def mask_g4_2_2 (i : Nat) : Bool := (i == 6)
private def pSt_g4_2_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (263967, 36625160, 11806212, 6084157618)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_2 : checkProfileCanon true 2 4 2 ivs_g4_2_2 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_2) (mask := mask_g4_2_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_6.symm)
    (by intro i hi; unfold mask_g4_2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_2_6.symm)
    (by decide +kernel)

private theorem hst_g4_2_3_6 : statsWU 243 69 32 = (262713, 36319184, 11748869, 6009499474) := by decide +kernel
private def ivs_g4_2_3 : List AQInterval := [⟨6, 209, 8, 389602, 846625, 17008288881, 16325598153, 0⟩, ⟨6, 216, 7, 846626, 1294122, 20082545600, 19501162126, 0⟩, ⟨6, 160, 0, 1294123, 4410000, 0, 0, 0⟩]
private def mask_g4_2_3 (i : Nat) : Bool := (i == 6)
private def pSt_g4_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (262713, 36319184, 11748869, 6009499474)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_3 : checkProfileCanon true 3 4 2 ivs_g4_2_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_3) (mask := mask_g4_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_6.symm)
    (by intro i hi; unfold mask_g4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_3_6.symm)
    (by decide +kernel)

private theorem hst_g4_2_4_6 : statsWU 242 69 32 = (261459, 36014462, 11691526, 5935452028) := by decide +kernel
private def ivs_g4_2_4 : List AQInterval := [⟨6, 207, 8, 520673, 677947, 15752310543, 15078468945, 0⟩, ⟨6, 210, 7, 677948, 1073948, 40354536016, 39765323702, 0⟩, ⟨6, 217, 6, 1073949, 1563705, 51474757475, 50971257064, 0⟩, ⟨6, 155, 0, 1563706, 4410000, 0, 0, 0⟩]
private def mask_g4_2_4 (i : Nat) : Bool := (i == 6)
private def pSt_g4_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (261459, 36014462, 11691526, 5935452028)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_4 : checkProfileCanon true 4 4 2 ivs_g4_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_4) (mask := mask_g4_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_6.symm)
    (by intro i hi; unfold mask_g4_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_4_6.symm)
    (by decide +kernel)

private theorem hst_g4_2_5_6 : statsWU 241 69 32 = (260205, 35710994, 11634183, 5862012772) := by decide +kernel
private def ivs_g4_2_5 : List AQInterval := [⟨6, 211, 7, 651744, 1019728, 40586526465, 39993476352, 0⟩, ⟨6, 214, 6, 1019729, 1465196, 48648782304, 48155699967, 0⟩, ⟨6, 168, 0, 1465197, 4410000, 314754000000, 314691521331, 0⟩]
private def mask_g4_2_5 (i : Nat) : Bool := (i == 6)
private def pSt_g4_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (260205, 35710994, 11634183, 5862012772)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_5 : checkProfileCanon true 5 4 2 ivs_g4_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_5) (mask := mask_g4_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_6.symm)
    (by intro i hi; unfold mask_g4_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_5_6.symm)
    (by decide +kernel)

private theorem hst_g4_2_6_6 : statsWU 240 69 32 = (258951, 35408780, 11576840, 5789179198) := by decide +kernel
private def ivs_g4_2_6 : List AQInterval := [⟨6, 218, 7, 782815, 1209814, 20522526465, 19933459056, 0⟩, ⟨6, 222, 6, 1209815, 1695781, 32870765729, 32374235050, 0⟩, ⟨6, 164, 0, 1695782, 4410000, 302214000000, 302154010521, 0⟩]
private def mask_g4_2_6 (i : Nat) : Bool := (i == 6)
private def pSt_g4_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (258951, 35408780, 11576840, 5789179198)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_6 : checkProfileCanon true 6 4 2 ivs_g4_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_6) (mask := mask_g4_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_6.symm)
    (by intro i hi; unfold mask_g4_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_6_6.symm)
    (by decide +kernel)

private theorem hst_g4_2_7_6 : statsWU 239 69 32 = (257697, 35107820, 11519497, 5716948798) := by decide +kernel
private def ivs_g4_2_7 : List AQInterval := [⟨6, 224, 7, 913886, 1351688, 0, 0, 0⟩, ⟨6, 227, 6, 1351689, 1850007, 14418774006, 13929192018, 0⟩, ⟨6, 165, 0, 1850008, 4410000, 302214000000, 302154010521, 0⟩]
private def mask_g4_2_7 (i : Nat) : Bool := (i == 6)
private def pSt_g4_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (257697, 35107820, 11519497, 5716948798)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_7 : checkProfileCanon true 7 4 2 ivs_g4_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_7) (mask := mask_g4_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_6.symm)
    (by intro i hi; unfold mask_g4_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_7_6.symm)
    (by decide +kernel)

private theorem hst_g4_2_8_6 : statsWU 238 69 32 = (256443, 34808114, 11462154, 5645319064) := by decide +kernel
private def ivs_g4_2_8 : List AQInterval := [⟨6, 225, 7, 1044957, 1148884, 0, 0, 0⟩, ⟨6, 220, 6, 1148885, 1583012, 30908782304, 30419221357, 0⟩, ⟨6, 224, 5, 1583013, 2150753, 55110981786, 54695811096, 0⟩, ⟨6, 161, 0, 2150754, 4410000, 289674000000, 289616499711, 0⟩]
private def mask_g4_2_8 (i : Nat) : Bool := (i == 6)
private def pSt_g4_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (256443, 34808114, 11462154, 5645319064)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_8 : checkProfileCanon true 8 4 2 ivs_g4_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_8) (mask := mask_g4_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_6.symm)
    (by intro i hi; unfold mask_g4_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_8_6.symm)
    (by decide +kernel)

private theorem hst_g4_2_9_6 : statsWU 237 69 32 = (255189, 34509662, 11404811, 5574287488) := by decide +kernel
private def ivs_g4_2_9 : List AQInterval := [⟨6, 224, 6, 1176028, 1607006, 33904749246, 33401469567, 0⟩, ⟨6, 224, 5, 1607007, 2120404, 55034981786, 54619826182, 0⟩, ⟨6, 169, 0, 2120405, 4410000, 309738000000, 309676517007, 0⟩]
private def mask_g4_2_9 (i : Nat) : Bool := (i == 6)
private def pSt_g4_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (255189, 34509662, 11404811, 5574287488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_9 : checkProfileCanon true 9 4 2 ivs_g4_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_9) (mask := mask_g4_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_6.symm)
    (by intro i hi; unfold mask_g4_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_9_6.symm)
    (by decide +kernel)

private theorem hst_g4_2_10_6 : statsWU 236 69 32 = (253935, 34212464, 11347468, 5503851562) := by decide +kernel
private def ivs_g4_2_10 : List AQInterval := [⟨6, 231, 6, 1307099, 1795967, 17128741044, 16625535207, 0⟩, ⟨6, 231, 5, 1795968, 2433670, 21613002601, 21212744819, 0⟩, ⟨6, 162, 0, 2433671, 4410000, 287166000000, 287108997549, 0⟩]
private def mask_g4_2_10 (i : Nat) : Bool := (i == 6)
private def pSt_g4_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (253935, 34212464, 11347468, 5503851562)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_10 : checkProfileCanon true 10 4 2 ivs_g4_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_10) (mask := mask_g4_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_6.symm)
    (by intro i hi; unfold mask_g4_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_10_6.symm)
    (by decide +kernel)

private theorem hst_g4_2_11_6 : statsWU 235 69 32 = (252681, 33916520, 11290125, 5434008778) := by decide +kernel
private def ivs_g4_2_11 : List AQInterval := [⟨6, 235, 6, 1438170, 1910183, 0, 0, 0⟩, ⟨6, 234, 5, 1910184, 2487497, 24938981786, 24529800238, 0⟩, ⟨6, 166, 0, 2487498, 4410000, 297198000000, 297139006197, 0⟩]
private def mask_g4_2_11 (i : Nat) : Bool := (i == 6)
private def pSt_g4_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (252681, 33916520, 11290125, 5434008778)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_11 : checkProfileCanon true 11 4 2 ivs_g4_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_11) (mask := mask_g4_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_6.symm)
    (by intro i hi; unfold mask_g4_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_11_6.symm)
    (by decide +kernel)

private theorem hst_g4_2_12_5 : statsWU 198 67 29 = (193635, 22295325, 8314705, 3028510485) := by decide +kernel
private def ivs_g4_2_12 : List AQInterval := [⟨5, 200, 5, 1569241, 1980532, 20899198639, 20576909672, 0⟩, ⟨5, 198, 4, 1980533, 2742064, 30319386664, 30069873752, 0⟩, ⟨5, 135, 0, 2742065, 4410000, 202410000000, 202369821615, 0⟩]
private def mask_g4_2_12 (i : Nat) : Bool := (i == 5)
private def pSt_g4_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (193635, 22295325, 8314705, 3028510485)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_12 : checkProfileCanon true 12 4 2 ivs_g4_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_12) (mask := mask_g4_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_5.symm)
    (by intro i hi; unfold mask_g4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_12_5.symm)
    (by decide +kernel)

private theorem hst_g4_2_13_5 : statsWU 197 67 29 = (192465, 22063665, 8263040, 2982641805) := by decide +kernel
private def ivs_g4_2_13 : List AQInterval := [⟨5, 206, 5, 1700312, 2188721, 7677192430, 7355063057, 0⟩, ⟨5, 204, 4, 2188722, 2993843, 21185376489, 20933637201, 0⟩, ⟨5, 133, 0, 2993844, 4410000, 195390000000, 195351215085, 0⟩]
private def mask_g4_2_13 (i : Nat) : Bool := (i == 5)
private def pSt_g4_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (192465, 22063665, 8263040, 2982641805)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_13 : checkProfileCanon true 13 4 2 ivs_g4_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_13) (mask := mask_g4_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_5.symm)
    (by intro i hi; unfold mask_g4_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_13_5.symm)
    (by decide +kernel)

private theorem hst_g4_2_14_6 : statsWU 232 69 32 = (248919, 33036212, 11118096, 5228014198) := by decide +kernel
private def ivs_g4_2_14 : List AQInterval := [⟨6, 231, 5, 1831383, 2293711, 21425002601, 21024782137, 0⟩, ⟨6, 229, 4, 2293712, 2931329, 60061199295, 59731397103, 0⟩, ⟨6, 181, 1, 2931330, 4410000, 212023820100, 211910313036, 0⟩]
private def mask_g4_2_14 (i : Nat) : Bool := (i == 6)
private def pSt_g4_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (248919, 33036212, 11118096, 5228014198)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_14 : checkProfileCanon true 14 4 2 ivs_g4_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_14) (mask := mask_g4_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_6.symm)
    (by intro i hi; unfold mask_g4_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_14_6.symm)
    (by decide +kernel)

private theorem hst_g4_2_15_6 : statsWU 231 69 32 = (247665, 32745284, 11060753, 5160518902) := by decide +kernel
private def ivs_g4_2_15 : List AQInterval := [⟨6, 235, 5, 1962454, 2309880, 25322974879, 24910975028, 0⟩, ⟨6, 228, 4, 2309881, 2858176, 58655204862, 58327891860, 0⟩, ⟨6, 225, 3, 2858177, 3842868, 97231401556, 96974518736, 0⟩, ⟨6, 145, 0, 3842869, 4410000, 0, 0, 0⟩]
private def mask_g4_2_15 (i : Nat) : Bool := (i == 6)
private def pSt_g4_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (247665, 32745284, 11060753, 5160518902)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_15 : checkProfileCanon true 15 4 2 ivs_g4_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_15) (mask := mask_g4_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_6.symm)
    (by intro i hi; unfold mask_g4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_15_6.symm)
    (by decide +kernel)

private theorem hst_g4_2_16_6 : statsWU 230 69 32 = (246411, 32455610, 11003410, 5093604208) := by decide +kernel
private def ivs_g4_2_16 : List AQInterval := [⟨6, 241, 5, 2093525, 2495405, 11252967990, 10841026101, 0⟩, ⟨6, 234, 4, 2495406, 3121096, 48823193738, 48493416160, 0⟩, ⟨6, 205, 2, 3121097, 4410000, 141193624800, 141016643391, 0⟩]
private def mask_g4_2_16 (i : Nat) : Bool := (i == 6)
private def pSt_g4_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (246411, 32455610, 11003410, 5093604208)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_16 : checkProfileCanon true 16 4 2 ivs_g4_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_16) (mask := mask_g4_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_6.symm)
    (by intro i hi; unfold mask_g4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_16_6.symm)
    (by decide +kernel)

private theorem hst_g4_2_17_5 : statsWU 193 67 29 = (187785, 21148725, 8056380, 2803765185) := by decide +kernel
private def ivs_g4_2_17 : List AQInterval := [⟨5, 209, 4, 2224596, 2989581, 24917351460, 24654934857, 0⟩, ⟨5, 181, 2, 2989582, 4345537, 98585703614, 98448469051, 0⟩, ⟨5, 118, 0, 4345538, 4410000, 0, 0, 0⟩]
private def mask_g4_2_17 (i : Nat) : Bool := (i == 5)
private def pSt_g4_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (187785, 21148725, 8056380, 2803765185)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_17 : checkProfileCanon true 17 4 2 ivs_g4_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_17) (mask := mask_g4_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_5.symm)
    (by intro i hi; unfold mask_g4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_17_5.symm)
    (by decide +kernel)

private theorem hst_g4_2_18_5 : statsWU 192 67 29 = (186615, 20922915, 8004715, 2760183855) := by decide +kernel
private def ivs_g4_2_18 : List AQInterval := [⟨5, 214, 4, 2355667, 3193776, 14221346535, 13959097863, 0⟩, ⟨5, 182, 2, 3193777, 4410000, 89769706205, 89635250245, 0⟩]
private def mask_g4_2_18 (i : Nat) : Bool := (i == 5)
private def pSt_g4_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (186615, 20922915, 8004715, 2760183855)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_18 : checkProfileCanon true 18 4 2 ivs_g4_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_18) (mask := mask_g4_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_5.symm)
    (by intro i hi; unfold mask_g4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_18_5.symm)
    (by decide +kernel)

private theorem hst_g4_2_19_5 : statsWU 191 67 29 = (185445, 20698275, 7953050, 2717052975) := by decide +kernel
private def ivs_g4_2_19 : List AQInterval := [⟨5, 215, 4, 2486738, 3133370, 14207341640, 13943152432, 0⟩, ⟨5, 209, 3, 3133371, 4311501, 35989522916, 35792976553, 0⟩, ⟨5, 125, 0, 4311502, 4410000, 0, 0, 0⟩]
private def mask_g4_2_19 (i : Nat) : Bool := (i == 5)
private def pSt_g4_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (185445, 20698275, 7953050, 2717052975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_19 : checkProfileCanon true 19 4 2 ivs_g4_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_19) (mask := mask_g4_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_5.symm)
    (by intro i hi; unfold mask_g4_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_19_5.symm)
    (by decide +kernel)

private theorem hst_g4_2_20_5 : statsWU 190 67 29 = (184275, 20474805, 7901385, 2674370205) := by decide +kernel
private def ivs_g4_2_20 : List AQInterval := [⟨5, 219, 4, 2617809, 3301721, 2507341640, 2245474882, 0⟩, ⟨5, 182, 2, 3301722, 4410000, 79139711405, 79009429900, 0⟩]
private def mask_g4_2_20 (i : Nat) : Bool := (i == 5)
private def pSt_g4_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (184275, 20474805, 7901385, 2674370205)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_20 : checkProfileCanon true 20 4 2 ivs_g4_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_20) (mask := mask_g4_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_5.symm)
    (by intro i hi; unfold mask_g4_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_20_5.symm)
    (by decide +kernel)

private theorem hst_g4_2_21_6 : statsWU 225 69 32 = (240141, 31026050, 10716695, 4767651988) := by decide +kernel
private def ivs_g4_2_21 : List AQInterval := [⟨6, 240, 4, 2748880, 3303139, 20815204862, 20495403100, 0⟩, ⟨6, 232, 3, 3303140, 4213328, 63787409920, 63540486242, 0⟩, ⟨6, 162, 0, 4213329, 4410000, 262086000000, 262033975929, 0⟩]
private def mask_g4_2_21 (i : Nat) : Bool := (i == 6)
private def pSt_g4_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (240141, 31026050, 10716695, 4767651988)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_21 : checkProfileCanon true 21 4 2 ivs_g4_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_21) (mask := mask_g4_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_6.symm)
    (by intro i hi; unfold mask_g4_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_21_6.symm)
    (by decide +kernel)

private theorem hst_g4_2_22_6 : statsWU 224 69 32 = (238887, 30743900, 10659352, 4704168238) := by decide +kernel
private def ivs_g4_2_22 : List AQInterval := [⟨6, 245, 4, 2879951, 3517175, 9559199295, 9239421750, 0⟩, ⟨6, 236, 3, 3517176, 4410000, 55395405735, 55148486424, 0⟩]
private def mask_g4_2_22 (i : Nat) : Bool := (i == 6)
private def pSt_g4_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (238887, 30743900, 10659352, 4704168238)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_22 : checkProfileCanon true 22 4 2 ivs_g4_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_22) (mask := mask_g4_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_6.symm)
    (by intro i hi; unfold mask_g4_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_22_6.symm)
    (by decide +kernel)

private theorem hst_g4_2_23_6 : statsWU 223 69 32 = (237633, 30463004, 10602009, 4641247534) := by decide +kernel
private def ivs_g4_2_23 : List AQInterval := [⟨6, 250, 4, 3011022, 3565497, 15461171636, 15129241921, 0⟩, ⟨6, 236, 3, 3565498, 4410000, 55361405735, 55114493173, 0⟩]
private def mask_g4_2_23 (i : Nat) : Bool := (i == 6)
private def pSt_g4_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (237633, 30463004, 10602009, 4641247534)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_23 : checkProfileCanon true 23 4 2 ivs_g4_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_23) (mask := mask_g4_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_6.symm)
    (by intro i hi; unfold mask_g4_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_23_6.symm)
    (by decide +kernel)

private theorem hst_g4_2_24_6 : statsWU 222 69 32 = (236379, 30183362, 10544666, 4578887368) := by decide +kernel
private def ivs_g4_2_24 : List AQInterval := [⟨6, 253, 4, 3142093, 3723626, 1741177140, 1414155933, 0⟩, ⟨6, 235, 3, 3723627, 4410000, 38807422501, 38570452010, 0⟩]
private def mask_g4_2_24 (i : Nat) : Bool := (i == 6)
private def pSt_g4_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (236379, 30183362, 10544666, 4578887368)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_24 : checkProfileCanon true 24 4 2 ivs_g4_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_24) (mask := mask_g4_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_6.symm)
    (by intro i hi; unfold mask_g4_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_24_6.symm)
    (by decide +kernel)

private theorem hst_g4_2_25_5 : statsWU 185 67 29 = (178425, 19375005, 7643060, 2467596105) := by decide +kernel
private def ivs_g4_2_25 : List AQInterval := [⟨5, 215, 3, 3273164, 4410000, 27813511739, 27614151043, 0⟩]
private def mask_g4_2_25 (i : Nat) : Bool := (i == 5)
private def pSt_g4_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (178425, 19375005, 7643060, 2467596105)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_25 : checkProfileCanon true 25 4 2 ivs_g4_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_25) (mask := mask_g4_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_5.symm)
    (by intro i hi; unfold mask_g4_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_25_5.symm)
    (by decide +kernel)

private theorem hst_g4_2_26_5 : statsWU 184 67 29 = (177255, 19158555, 7591395, 2427552855) := by decide +kernel
private def ivs_g4_2_26 : List AQInterval := [⟨5, 217, 3, 3404235, 4410000, 29139504396, 28936965318, 0⟩]
private def mask_g4_2_26 (i : Nat) : Bool := (i == 5)
private def pSt_g4_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (177255, 19158555, 7591395, 2427552855)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_26 : checkProfileCanon true 26 4 2 ivs_g4_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_26) (mask := mask_g4_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_5.symm)
    (by intro i hi; unfold mask_g4_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_26_5.symm)
    (by decide +kernel)

private theorem hst_g4_2_27_5 : statsWU 183 67 29 = (176085, 18943275, 7539730, 2387941335) := by decide +kernel
private def ivs_g4_2_27 : List AQInterval := [⟨5, 214, 3, 3535306, 4410000, 13017526681, 12827034965, 0⟩]
private def mask_g4_2_27 (i : Nat) : Bool := (i == 5)
private def pSt_g4_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (176085, 18943275, 7539730, 2387941335)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_27 : checkProfileCanon true 27 4 2 ivs_g4_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_27) (mask := mask_g4_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_5.symm)
    (by intro i hi; unfold mask_g4_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_27_5.symm)
    (by decide +kernel)

private theorem hst_g4_2_28_5 : statsWU 182 67 29 = (174915, 18729165, 7488065, 2348759205) := by decide +kernel
private def ivs_g4_2_28 : List AQInterval := [⟨5, 213, 3, 3666377, 4410000, 0, 0, 0⟩]
private def mask_g4_2_28 (i : Nat) : Bool := (i == 5)
private def pSt_g4_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (174915, 18729165, 7488065, 2348759205)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_28 : checkProfileCanon true 28 4 2 ivs_g4_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_28) (mask := mask_g4_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_5.symm)
    (by intro i hi; unfold mask_g4_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_28_5.symm)
    (by decide +kernel)

private theorem hst_g4_2_29_6 : statsWU 217 69 32 = (230109, 28803962, 10257951, 4275406828) := by decide +kernel
private def ivs_g4_2_29 : List AQInterval := [⟨6, 238, 3, 3797448, 4410000, 28701422501, 28466458051, 0⟩]
private def mask_g4_2_29 (i : Nat) : Bool := (i == 6)
private def pSt_g4_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (230109, 28803962, 10257951, 4275406828)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_29 : checkProfileCanon true 29 4 2 ivs_g4_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_29) (mask := mask_g4_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_6.symm)
    (by intro i hi; unfold mask_g4_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_29_6.symm)
    (by decide +kernel)

private theorem hst_g4_2_30_6 : statsWU 216 69 32 = (228855, 28531844, 10200608, 4216357222) := by decide +kernel
private def ivs_g4_2_30 : List AQInterval := [⟨6, 239, 3, 3928519, 4410000, 30225418304, 29988485131, 0⟩]
private def mask_g4_2_30 (i : Nat) : Bool := (i == 6)
private def pSt_g4_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (228855, 28531844, 10200608, 4216357222)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_30 : checkProfileCanon true 30 4 2 ivs_g4_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_30) (mask := mask_g4_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_6.symm)
    (by intro i hi; unfold mask_g4_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_30_6.symm)
    (by decide +kernel)

private theorem hst_g4_2_31_6 : statsWU 215 69 32 = (227601, 28260980, 10143265, 4157850598) := by decide +kernel
private def ivs_g4_2_31 : List AQInterval := [⟨6, 238, 3, 4059590, 4410000, 13827435100, 13600424942, 0⟩]
private def mask_g4_2_31 (i : Nat) : Bool := (i == 6)
private def pSt_g4_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (227601, 28260980, 10143265, 4157850598)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_31 : checkProfileCanon true 31 4 2 ivs_g4_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_31) (mask := mask_g4_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_6.symm)
    (by intro i hi; unfold mask_g4_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_31_6.symm)
    (by decide +kernel)

private theorem hst_g4_2_32_6 : statsWU 214 69 32 = (226347, 27991370, 10085922, 4099884448) := by decide +kernel
private def ivs_g4_2_32 : List AQInterval := [⟨6, 238, 3, 4190661, 4410000, 0, 0, 0⟩]
private def mask_g4_2_32 (i : Nat) : Bool := (i == 6)
private def pSt_g4_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (226347, 27991370, 10085922, 4099884448)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_32 : checkProfileCanon true 32 4 2 ivs_g4_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_32) (mask := mask_g4_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_6.symm)
    (by intro i hi; unfold mask_g4_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_32_6.symm)
    (by decide +kernel)

theorem groupHi_4_2_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 4 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact ⟨ivs_g4_2_2, hpr_g4_2_2⟩
  | 3 => exact ⟨ivs_g4_2_3, hpr_g4_2_3⟩
  | 4 => exact ⟨ivs_g4_2_4, hpr_g4_2_4⟩
  | 5 => exact ⟨ivs_g4_2_5, hpr_g4_2_5⟩
  | 6 => exact ⟨ivs_g4_2_6, hpr_g4_2_6⟩
  | 7 => exact ⟨ivs_g4_2_7, hpr_g4_2_7⟩
  | 8 => exact ⟨ivs_g4_2_8, hpr_g4_2_8⟩
  | 9 => exact ⟨ivs_g4_2_9, hpr_g4_2_9⟩
  | 10 => exact ⟨ivs_g4_2_10, hpr_g4_2_10⟩
  | 11 => exact ⟨ivs_g4_2_11, hpr_g4_2_11⟩
  | 12 => exact ⟨ivs_g4_2_12, hpr_g4_2_12⟩
  | 13 => exact ⟨ivs_g4_2_13, hpr_g4_2_13⟩
  | 14 => exact ⟨ivs_g4_2_14, hpr_g4_2_14⟩
  | 15 => exact ⟨ivs_g4_2_15, hpr_g4_2_15⟩
  | 16 => exact ⟨ivs_g4_2_16, hpr_g4_2_16⟩
  | 17 => exact ⟨ivs_g4_2_17, hpr_g4_2_17⟩
  | 18 => exact ⟨ivs_g4_2_18, hpr_g4_2_18⟩
  | 19 => exact ⟨ivs_g4_2_19, hpr_g4_2_19⟩
  | 20 => exact ⟨ivs_g4_2_20, hpr_g4_2_20⟩
  | 21 => exact ⟨ivs_g4_2_21, hpr_g4_2_21⟩
  | 22 => exact ⟨ivs_g4_2_22, hpr_g4_2_22⟩
  | 23 => exact ⟨ivs_g4_2_23, hpr_g4_2_23⟩
  | 24 => exact ⟨ivs_g4_2_24, hpr_g4_2_24⟩
  | 25 => exact ⟨ivs_g4_2_25, hpr_g4_2_25⟩
  | 26 => exact ⟨ivs_g4_2_26, hpr_g4_2_26⟩
  | 27 => exact ⟨ivs_g4_2_27, hpr_g4_2_27⟩
  | 28 => exact ⟨ivs_g4_2_28, hpr_g4_2_28⟩
  | 29 => exact ⟨ivs_g4_2_29, hpr_g4_2_29⟩
  | 30 => exact ⟨ivs_g4_2_30, hpr_g4_2_30⟩
  | 31 => exact ⟨ivs_g4_2_31, hpr_g4_2_31⟩
  | 32 => exact ⟨ivs_g4_2_32, hpr_g4_2_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
