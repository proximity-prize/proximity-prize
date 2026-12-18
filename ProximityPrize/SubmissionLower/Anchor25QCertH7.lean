import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def pB_g9_2_6 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1088)) (.node (.leaf 2207) (.leaf 3356))) (.node (.node (.leaf 5589) (.leaf 7881)) (.node (.leaf 10230) (.leaf 13656)))) (.node (.node (.node (.leaf 17166) (.leaf 20757)) (.node (.leaf 25415) (.leaf 30179))) (.node (.node (.leaf 35045) (.leaf 40965)) (.node (.leaf 47010) (.leaf 53175))))) (.node (.node (.node (.node (.leaf 60378) (.leaf 67722)) (.node (.leaf 75201) (.leaf 83699))) (.node (.node (.leaf 92351) (.leaf 101150)) (.node (.leaf 110946) (.leaf 120906)))) (.node (.node (.node (.leaf 131022) (.leaf 142110)) (.node (.leaf 153369) (.leaf 164790))) (.node (.node (.leaf 177155) (.leaf 189695)) (.node (.leaf 202400) (.leaf 216018)))))) (.node (.node (.node (.node (.node (.leaf 229812) (.leaf 243771)) (.node (.leaf 258610) (.leaf 273625))) (.node (.node (.leaf 288805) (.leaf 304832)) (.node (.leaf 321035) (.leaf 337403)))) (.node (.node (.node (.leaf 354585) (.leaf 371943)) (.node (.leaf 389466) (.leaf 407770))) (.node (.node (.leaf 426250) (.leaf 444895)) (.node (.leaf 464288) (.leaf 483857))))) (.node (.node (.node (.node (.leaf 503591) (.leaf 524040)) (.node (.leaf 544665) (.leaf 565455))) (.node (.node (.leaf 586927) (.leaf 608575)) (.node (.leaf 630388) (.leaf 652850)))) (.node (.node (.node (.leaf 675488) (.leaf 698291)) (.node (.leaf 721710) (.leaf 745305))) (.node (.node (.leaf 769065) (.leaf 793408)) (.node (.leaf 817927) (.leaf 842611))))))) (.node (.node (.node (.node (.node (.node (.leaf 867845) (.leaf 893255)) (.node (.leaf 918830) (.leaf 944922))) (.node (.node (.leaf 971190) (.leaf 997623)) (.node (.leaf 1024540) (.leaf 1051633)))) (.node (.node (.node (.leaf 1078891) (.leaf 1106600)) (.node (.leaf 1134485) (.leaf 1162535))) (.node (.node (.leaf 1191003) (.leaf 1219647)) (.node (.leaf 1248456) (.leaf 1277650))))) (.node (.node (.node (.node (.leaf 1307020) (.leaf 1336555)) (.node (.leaf 1366442) (.leaf 1396505))) (.node (.node (.leaf 1426733) (.leaf 1457280)) (.node (.leaf 1488003) (.leaf 1518891)))) (.node (.node (.node (.leaf 1550065) (.leaf 1581415)) (.node (.leaf 1612930) (.leaf 1644698))) (.node (.node (.leaf 1676642) (.leaf 1708751)) (.node (.leaf 1741080) (.leaf 1773585)))))) (.node (.node (.node (.node (.node (.leaf 1806255) (.leaf 1839112)) (.node (.leaf 1872145) (.leaf 1905343))) (.node (.node (.leaf 1938696) (.leaf 1972194)) (.node (.leaf 2005827) (.leaf 2039586)))) (.node (.node (.node (.leaf 2073462) (.leaf 2107446)) (.node (.leaf 2141530) (.leaf 2175706))) (.node (.node (.leaf 2209966) (.leaf 2244303)) (.node (.leaf 2278710) (.leaf 2313180))))) (.node (.node (.node (.node (.leaf 2347707) (.leaf 2382285)) (.node (.leaf 2416908) (.leaf 2451571))) (.node (.node (.leaf 2486269) (.leaf 2520997)) (.node (.leaf 2555751) (.leaf 2590527)))) (.node (.node (.node (.leaf 2625321) (.leaf 2660130)) (.node (.leaf 2694951) (.leaf 2729781))) (.node (.node (.leaf 2764618) (.leaf 2799460)) (.node (.leaf 2834305) (.leaf 2869152)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2904000) (.leaf 2938848)) (.node (.leaf 2973696) (.leaf 3008544))) (.node (.node (.leaf 3043392) (.leaf 3078240)) (.node (.leaf 3113088) (.leaf 3147936)))) (.node (.node (.node (.leaf 3182784) (.leaf 3217632)) (.node (.leaf 3252480) (.leaf 3287328))) (.node (.node (.leaf 3322176) (.leaf 3357024)) (.node (.leaf 3391872) (.leaf 3426720))))) (.node (.node (.node (.node (.leaf 3461568) (.leaf 3496416)) (.node (.leaf 3531264) (.leaf 3566112))) (.node (.node (.leaf 3600960) (.leaf 3635808)) (.node (.leaf 3670656) (.leaf 3705504)))) (.node (.node (.node (.leaf 3740352) (.leaf 3775200)) (.node (.leaf 3810048) (.leaf 3844896))) (.node (.node (.leaf 3879744) (.leaf 3914592)) (.node (.leaf 3949440) (.leaf 3984288)))))) (.node (.node (.node (.node (.node (.leaf 4019136) (.leaf 4053984)) (.node (.leaf 4088832) (.leaf 4123680))) (.node (.node (.leaf 4158528) (.leaf 4193376)) (.node (.leaf 4228224) (.leaf 4263072)))) (.node (.node (.node (.leaf 4297920) (.leaf 4332768)) (.node (.leaf 4367616) (.leaf 4402464))) (.node (.node (.leaf 4437312) (.leaf 4472160)) (.node (.leaf 4507008) (.leaf 4541856))))) (.node (.node (.node (.node (.leaf 4576704) (.leaf 4611552)) (.node (.leaf 4646400) (.leaf 4681248))) (.node (.node (.leaf 4716096) (.leaf 4750944)) (.node (.leaf 4785792) (.leaf 4820640)))) (.node (.node (.node (.leaf 4855488) (.leaf 4890336)) (.node (.leaf 4925184) (.leaf 4960032))) (.node (.node (.leaf 4994880) (.leaf 5029728)) (.node (.leaf 5064576) (.leaf 5099424))))))) (.node (.node (.node (.node (.node (.node (.leaf 5134272) (.leaf 5169120)) (.node (.leaf 5203968) (.leaf 5238816))) (.node (.node (.leaf 5273664) (.leaf 5308512)) (.node (.leaf 5343360) (.leaf 5378208)))) (.node (.node (.node (.leaf 5413056) (.leaf 5447904)) (.node (.leaf 5482752) (.leaf 5517600))) (.node (.node (.leaf 5552448) (.leaf 5587296)) (.node (.leaf 5622144) (.leaf 5656992))))) (.node (.node (.node (.node (.leaf 5691840) (.leaf 5726688)) (.node (.leaf 5761536) (.leaf 5796384))) (.node (.node (.leaf 5831232) (.leaf 5866080)) (.node (.leaf 5900928) (.leaf 5935776)))) (.node (.node (.node (.leaf 5970624) (.leaf 6005472)) (.node (.leaf 6040320) (.leaf 6075168))) (.node (.node (.leaf 6110016) (.leaf 6144864)) (.node (.leaf 6179712) (.leaf 6214560)))))) (.node (.node (.node (.node (.node (.leaf 6249408) (.leaf 6284256)) (.node (.leaf 6319104) (.leaf 6353952))) (.node (.node (.leaf 6388800) (.leaf 6423648)) (.node (.leaf 6458496) (.leaf 6493344)))) (.node (.node (.node (.leaf 6528192) (.leaf 6563040)) (.node (.leaf 6597888) (.leaf 6632736))) (.node (.node (.leaf 6667584) (.leaf 6702432)) (.node (.leaf 6737280) (.leaf 6772128))))) (.node (.node (.node (.node (.leaf 6806976) (.leaf 6841824)) (.node (.leaf 6876672) (.leaf 6911520))) (.node (.node (.leaf 6946368) (.leaf 6981216)) (.node (.leaf 7016064) (.leaf 7050912)))) (.node (.node (.node (.leaf 7085760) (.leaf 7120608)) (.node (.leaf 7155456) (.leaf 7190304))) (.node (.node (.leaf 7225152) (.leaf 7260000)) (.node (.leaf 7294848) (.leaf 7329696))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 7364544) (.leaf 7399392)) (.node (.leaf 7434240) (.leaf 7469088))) (.node (.node (.leaf 7503936) (.leaf 7538784)) (.node (.leaf 7573632) (.leaf 7608480)))) (.node (.node (.node (.leaf 7643328) (.leaf 7678176)) (.node (.leaf 7713024) (.leaf 7747872))) (.node (.node (.leaf 7782720) (.leaf 7817568)) (.node (.leaf 7852416) (.leaf 7887264))))) (.node (.node (.node (.node (.leaf 7922112) (.leaf 7956960)) (.node (.leaf 7991808) (.leaf 8026656))) (.node (.node (.leaf 8061504) (.leaf 8096352)) (.node (.leaf 8131200) (.leaf 8166048)))) (.node (.node (.node (.leaf 8200896) (.leaf 8235744)) (.node (.leaf 8270592) (.leaf 8305440))) (.node (.node (.leaf 8340288) (.leaf 8375136)) (.node (.leaf 8409984) (.leaf 8444832)))))) (.node (.node (.node (.node (.node (.leaf 8479680) (.leaf 8514528)) (.node (.leaf 8549376) (.leaf 8584224))) (.node (.node (.leaf 8619072) (.leaf 8653920)) (.node (.leaf 8688768) (.leaf 8723616)))) (.node (.node (.node (.leaf 8758464) (.leaf 8793312)) (.node (.leaf 8828160) (.leaf 8863008))) (.node (.node (.leaf 8897856) (.leaf 8932704)) (.node (.leaf 8967552) (.leaf 9002400))))) (.node (.node (.node (.node (.leaf 9037248) (.leaf 9072096)) (.node (.leaf 9106944) (.leaf 9141792))) (.node (.node (.leaf 9176640) (.leaf 9211488)) (.node (.leaf 9246336) (.leaf 9281184)))) (.node (.node (.node (.leaf 9316032) (.leaf 9350880)) (.node (.leaf 9385728) (.leaf 9420576))) (.node (.node (.leaf 9455424) (.leaf 9490272)) (.node (.leaf 9525120) (.leaf 9559968))))))) (.node (.node (.node (.node (.node (.node (.leaf 9594816) (.leaf 9629664)) (.node (.leaf 9664512) (.leaf 9699360))) (.node (.node (.leaf 9734208) (.leaf 9769056)) (.node (.leaf 9803904) (.leaf 9838752)))) (.node (.node (.node (.leaf 9873600) (.leaf 9908448)) (.node (.leaf 9943296) (.leaf 9978144))) (.node (.node (.leaf 10012992) (.leaf 10047840)) (.node (.leaf 10082688) (.leaf 10117536))))) (.node (.node (.node (.node (.leaf 10152384) (.leaf 10187232)) (.node (.leaf 10222080) (.leaf 10256928))) (.node (.node (.leaf 10291776) (.leaf 10326624)) (.node (.leaf 10361472) (.leaf 10396320)))) (.node (.node (.node (.leaf 10431168) (.leaf 10466016)) (.node (.leaf 10500864) (.leaf 10535712))) (.node (.node (.leaf 10570560) (.leaf 10605408)) (.node (.leaf 10640256) (.leaf 10675104)))))) (.node (.node (.node (.node (.node (.leaf 10709952) (.leaf 10744800)) (.node (.leaf 10779648) (.leaf 10814496))) (.node (.node (.leaf 10849344) (.leaf 10884192)) (.node (.leaf 10919040) (.leaf 10953888)))) (.node (.node (.node (.leaf 10988736) (.leaf 11023584)) (.node (.leaf 11058432) (.leaf 11093280))) (.node (.node (.leaf 11128128) (.leaf 11162976)) (.node (.leaf 11197824) (.leaf 11232672))))) (.node (.node (.node (.node (.leaf 11267520) (.leaf 11302368)) (.node (.leaf 11337216) (.leaf 11372064))) (.node (.node (.leaf 11406912) (.leaf 11441760)) (.node (.leaf 11476608) (.leaf 11511456)))) (.node (.node (.node (.leaf 11546304) (.leaf 11581152)) (.node (.leaf 11616000) (.leaf 11650848))) (.node (.node (.leaf 11685696) (.leaf 11720544)) (.node (.leaf 11755392) (.leaf 11790240)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 11825088) (.leaf 11859936)) (.node (.leaf 11894784) (.leaf 11929632))) (.node (.node (.leaf 11964480) (.leaf 11999328)) (.node (.leaf 12034176) (.leaf 12069024)))) (.node (.node (.node (.leaf 12103872) (.leaf 12138720)) (.node (.leaf 12173568) (.leaf 12208416))) (.node (.node (.leaf 12243264) (.leaf 12278112)) (.node (.leaf 12312960) (.leaf 12347808))))) (.node (.node (.node (.node (.leaf 12382656) (.leaf 12417504)) (.node (.leaf 12452352) (.leaf 12487200))) (.node (.node (.leaf 12522048) (.leaf 12556896)) (.node (.leaf 12591744) (.leaf 12626592)))) (.node (.node (.node (.leaf 12661440) (.leaf 12696288)) (.node (.leaf 12731136) (.leaf 12765984))) (.node (.node (.leaf 12800832) (.leaf 12835680)) (.node (.leaf 12870528) (.leaf 12905376)))))) (.node (.node (.node (.node (.node (.leaf 12940224) (.leaf 12975072)) (.node (.leaf 13009920) (.leaf 13044768))) (.node (.node (.leaf 13079616) (.leaf 13114464)) (.node (.leaf 13149312) (.leaf 13184160)))) (.node (.node (.node (.leaf 13219008) (.leaf 13253856)) (.node (.leaf 13288704) (.leaf 13323552))) (.node (.node (.leaf 13358400) (.leaf 13393248)) (.node (.leaf 13428096) (.leaf 13462944))))) (.node (.node (.node (.node (.leaf 13497792) (.leaf 13532640)) (.node (.leaf 13567488) (.leaf 13602336))) (.node (.node (.leaf 13637184) (.leaf 13672032)) (.node (.leaf 13706880) (.leaf 13741728)))) (.node (.node (.node (.leaf 13776576) (.leaf 13811424)) (.node (.leaf 13846272) (.leaf 13881120))) (.node (.node (.leaf 13915968) (.leaf 13950816)) (.node (.leaf 13985664) (.leaf 14020512))))))) (.node (.node (.node (.node (.node (.node (.leaf 14055360) (.leaf 14090208)) (.node (.leaf 14125056) (.leaf 14159904))) (.node (.node (.leaf 14194752) (.leaf 14229600)) (.node (.leaf 14264448) (.leaf 14299296)))) (.node (.node (.node (.leaf 14334144) (.leaf 14368992)) (.node (.leaf 14403840) (.leaf 14438688))) (.node (.node (.leaf 14473536) (.leaf 14508384)) (.node (.leaf 14543232) (.leaf 14578080))))) (.node (.node (.node (.node (.leaf 14612928) (.leaf 14647776)) (.node (.leaf 14682624) (.leaf 14717472))) (.node (.node (.leaf 14752320) (.leaf 14787168)) (.node (.leaf 14822016) (.leaf 14856864)))) (.node (.node (.node (.leaf 14891712) (.leaf 14926560)) (.node (.leaf 14961408) (.leaf 14996256))) (.node (.node (.leaf 15031104) (.leaf 15065952)) (.node (.leaf 15100800) (.leaf 15135648)))))) (.node (.node (.node (.node (.node (.leaf 15170496) (.leaf 15205344)) (.node (.leaf 15240192) (.leaf 15275040))) (.node (.node (.leaf 15309888) (.leaf 15344736)) (.node (.leaf 15379584) (.leaf 15414432)))) (.node (.node (.node (.leaf 15449280) (.leaf 15484128)) (.node (.leaf 15518976) (.leaf 15553824))) (.node (.node (.leaf 15588672) (.leaf 15623520)) (.node (.leaf 15658368) (.leaf 15693216))))) (.node (.node (.node (.node (.leaf 15728064) (.leaf 15762912)) (.node (.leaf 15797760) (.leaf 15832608))) (.node (.node (.leaf 15867456) (.leaf 15902304)) (.node (.leaf 15937152) (.leaf 15972000)))) (.node (.node (.node (.leaf 16006848) (.leaf 16041696)) (.node (.leaf 16076544) (.leaf 16111392))) (.node (.node (.leaf 16146240) (.leaf 16181088)) (.node (.leaf 16215936) (.leaf 16250784))))))))))
private def pT_g9_2_6 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24530) (.leaf 27335))) (.node (.node (.leaf 30371) (.leaf 33649)) (.node (.leaf 37180) (.leaf 40975)))) (.node (.node (.node (.leaf 45045) (.leaf 49401)) (.node (.leaf 54054) (.leaf 59015))) (.node (.node (.leaf 64295) (.leaf 69905)) (.node (.leaf 75856) (.leaf 82159))))) (.node (.node (.node (.node (.leaf 88825) (.leaf 95865)) (.node (.leaf 103290) (.leaf 111111))) (.node (.node (.leaf 119339) (.leaf 127985)) (.node (.leaf 137060) (.leaf 146575)))) (.node (.node (.node (.leaf 156541) (.leaf 166969)) (.node (.leaf 177870) (.leaf 189255))) (.node (.node (.leaf 201135) (.leaf 213521)) (.node (.leaf 226424) (.leaf 239855))))))) (.node (.node (.node (.node (.node (.node (.leaf 253825) (.leaf 268345)) (.node (.leaf 283426) (.leaf 299079))) (.node (.node (.leaf 315315) (.leaf 332145)) (.node (.leaf 349580) (.leaf 367631)))) (.node (.node (.node (.leaf 386309) (.leaf 405625)) (.node (.leaf 425590) (.leaf 446215))) (.node (.node (.leaf 467511) (.leaf 489489)) (.node (.leaf 512160) (.leaf 535535))))) (.node (.node (.node (.node (.leaf 559625) (.leaf 584441)) (.node (.leaf 609994) (.leaf 636295))) (.node (.node (.leaf 663355) (.leaf 691185)) (.node (.leaf 719796) (.leaf 749199)))) (.node (.node (.node (.leaf 779405) (.leaf 810425)) (.node (.leaf 842270) (.leaf 874951))) (.node (.node (.leaf 908479) (.leaf 942865)) (.node (.leaf 978120) (.leaf 1014255)))))) (.node (.node (.node (.node (.node (.leaf 1051281) (.leaf 1089209)) (.node (.leaf 1128050) (.leaf 1167815))) (.node (.node (.leaf 1208514) (.leaf 1250157)) (.node (.leaf 1292754) (.leaf 1336314)))) (.node (.node (.node (.leaf 1380846) (.leaf 1426359)) (.node (.leaf 1472861) (.leaf 1520360))) (.node (.node (.leaf 1568864) (.leaf 1618380)) (.node (.leaf 1668915) (.leaf 1720476))))) (.node (.node (.node (.node (.leaf 1773069) (.leaf 1826700)) (.node (.leaf 1881375) (.leaf 1937099))) (.node (.node (.leaf 1993877) (.leaf 2051714)) (.node (.leaf 2110614) (.leaf 2170581)))) (.node (.node (.node (.leaf 2231619) (.leaf 2293731)) (.node (.leaf 2356920) (.leaf 2421189))) (.node (.node (.leaf 2486540) (.leaf 2552975)) (.node (.leaf 2620496) (.leaf 2689104)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2758800) (.leaf 2829585)) (.node (.leaf 2901459) (.leaf 2974422))) (.node (.node (.leaf 3048474) (.leaf 3123615)) (.node (.leaf 3199845) (.leaf 3277164)))) (.node (.node (.node (.leaf 3355572) (.leaf 3435069)) (.node (.leaf 3515655) (.leaf 3597330))) (.node (.node (.leaf 3680094) (.leaf 3763947)) (.node (.leaf 3848889) (.leaf 3934920))))) (.node (.node (.node (.node (.leaf 4022040) (.leaf 4110249)) (.node (.leaf 4199547) (.leaf 4289934))) (.node (.node (.leaf 4381410) (.leaf 4473975)) (.node (.leaf 4567629) (.leaf 4662372)))) (.node (.node (.node (.leaf 4758204) (.leaf 4855125)) (.node (.leaf 4953135) (.leaf 5052234))) (.node (.node (.leaf 5152422) (.leaf 5253699)) (.node (.leaf 5356065) (.leaf 5459520)))))) (.node (.node (.node (.node (.node (.leaf 5564064) (.leaf 5669697)) (.node (.leaf 5776419) (.leaf 5884230))) (.node (.node (.leaf 5993130) (.leaf 6103119)) (.node (.leaf 6214197) (.leaf 6326364)))) (.node (.node (.node (.leaf 6439620) (.leaf 6553965)) (.node (.leaf 6669399) (.leaf 6785922))) (.node (.node (.leaf 6903534) (.leaf 7022235)) (.node (.leaf 7142025) (.leaf 7262904))))) (.node (.node (.node (.node (.leaf 7384872) (.leaf 7507929)) (.node (.leaf 7632075) (.leaf 7757310))) (.node (.node (.leaf 7883634) (.leaf 8011047)) (.node (.leaf 8139549) (.leaf 8269140)))) (.node (.node (.node (.leaf 8399820) (.leaf 8531589)) (.node (.leaf 8664447) (.leaf 8798394))) (.node (.node (.leaf 8933430) (.leaf 9069555)) (.node (.leaf 9206769) (.leaf 9345072))))))) (.node (.node (.node (.node (.node (.node (.leaf 9484464) (.leaf 9624945)) (.node (.leaf 9766515) (.leaf 9909174))) (.node (.node (.leaf 10052922) (.leaf 10197759)) (.node (.leaf 10343685) (.leaf 10490700)))) (.node (.node (.node (.leaf 10638804) (.leaf 10787997)) (.node (.leaf 10938279) (.leaf 11089650))) (.node (.node (.leaf 11242110) (.leaf 11395659)) (.node (.leaf 11550297) (.leaf 11706024))))) (.node (.node (.node (.node (.leaf 11862840) (.leaf 12020745)) (.node (.leaf 12179739) (.leaf 12339822))) (.node (.node (.leaf 12500994) (.leaf 12663255)) (.node (.leaf 12826605) (.leaf 12991044)))) (.node (.node (.node (.leaf 13156572) (.leaf 13323189)) (.node (.leaf 13490895) (.leaf 13659690))) (.node (.node (.leaf 13829574) (.leaf 14000547)) (.node (.leaf 14172609) (.leaf 14345760)))))) (.node (.node (.node (.node (.node (.leaf 14520000) (.leaf 14695329)) (.node (.leaf 14871747) (.leaf 15049254))) (.node (.node (.leaf 15227850) (.leaf 15407535)) (.node (.leaf 15588309) (.leaf 15770172)))) (.node (.node (.node (.leaf 15953124) (.leaf 16137165)) (.node (.leaf 16322295) (.leaf 16508514))) (.node (.node (.leaf 16695822) (.leaf 16884219)) (.node (.leaf 17073705) (.leaf 17264280))))) (.node (.node (.node (.node (.leaf 17455944) (.leaf 17648697)) (.node (.leaf 17842539) (.leaf 18037470))) (.node (.node (.leaf 18233490) (.leaf 18430599)) (.node (.leaf 18628797) (.leaf 18828084)))) (.node (.node (.node (.leaf 19028460) (.leaf 19229925)) (.node (.leaf 19432479) (.leaf 19636122))) (.node (.node (.leaf 19840854) (.leaf 20046675)) (.node (.leaf 20253585) (.leaf 20461584))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 20670672) (.leaf 20880849)) (.node (.leaf 21092115) (.leaf 21304470))) (.node (.node (.leaf 21517914) (.leaf 21732447)) (.node (.leaf 21948069) (.leaf 22164780)))) (.node (.node (.node (.leaf 22382580) (.leaf 22601469)) (.node (.leaf 22821447) (.leaf 23042514))) (.node (.node (.leaf 23264670) (.leaf 23487915)) (.node (.leaf 23712249) (.leaf 23937672))))) (.node (.node (.node (.node (.leaf 24164184) (.leaf 24391785)) (.node (.leaf 24620475) (.leaf 24850254))) (.node (.node (.leaf 25081122) (.leaf 25313079)) (.node (.leaf 25546125) (.leaf 25780260)))) (.node (.node (.node (.leaf 26015484) (.leaf 26251797)) (.node (.leaf 26489199) (.leaf 26727690))) (.node (.node (.leaf 26967270) (.leaf 27207939)) (.node (.leaf 27449697) (.leaf 27692544)))))) (.node (.node (.node (.node (.node (.leaf 27936480) (.leaf 28181505)) (.node (.leaf 28427619) (.leaf 28674822))) (.node (.node (.leaf 28923114) (.leaf 29172495)) (.node (.leaf 29422965) (.leaf 29674524)))) (.node (.node (.node (.leaf 29927172) (.leaf 30180909)) (.node (.leaf 30435735) (.leaf 30691650))) (.node (.node (.leaf 30948654) (.leaf 31206747)) (.node (.leaf 31465929) (.leaf 31726200))))) (.node (.node (.node (.node (.leaf 31987560) (.leaf 32250009)) (.node (.leaf 32513547) (.leaf 32778174))) (.node (.node (.leaf 33043890) (.leaf 33310695)) (.node (.leaf 33578589) (.leaf 33847572)))) (.node (.node (.node (.leaf 34117644) (.leaf 34388805)) (.node (.leaf 34661055) (.leaf 34934394))) (.node (.node (.leaf 35208822) (.leaf 35484339)) (.node (.leaf 35760945) (.leaf 36038640))))))) (.node (.node (.node (.node (.node (.node (.leaf 36317424) (.leaf 36597297)) (.node (.leaf 36878259) (.leaf 37160310))) (.node (.node (.leaf 37443450) (.leaf 37727679)) (.node (.leaf 38012997) (.leaf 38299404)))) (.node (.node (.node (.leaf 38586900) (.leaf 38875485)) (.node (.leaf 39165159) (.leaf 39455922))) (.node (.node (.leaf 39747774) (.leaf 40040715)) (.node (.leaf 40334745) (.leaf 40629864))))) (.node (.node (.node (.node (.leaf 40926072) (.leaf 41223369)) (.node (.leaf 41521755) (.leaf 41821230))) (.node (.node (.leaf 42121794) (.leaf 42423447)) (.node (.leaf 42726189) (.leaf 43030020)))) (.node (.node (.node (.leaf 43334940) (.leaf 43640949)) (.node (.leaf 43948047) (.leaf 44256234))) (.node (.node (.leaf 44565510) (.leaf 44875875)) (.node (.leaf 45187329) (.leaf 45499872)))))) (.node (.node (.node (.node (.node (.leaf 45813504) (.leaf 46128225)) (.node (.leaf 46444035) (.leaf 46760934))) (.node (.node (.leaf 47078922) (.leaf 47397999)) (.node (.leaf 47718165) (.leaf 48039420)))) (.node (.node (.node (.leaf 48361764) (.leaf 48685197)) (.node (.leaf 49009719) (.leaf 49335330))) (.node (.node (.leaf 49662030) (.leaf 49989819)) (.node (.leaf 50318697) (.leaf 50648664))))) (.node (.node (.node (.node (.leaf 50979720) (.leaf 51311865)) (.node (.leaf 51645099) (.leaf 51979422))) (.node (.node (.leaf 52314834) (.leaf 52651335)) (.node (.leaf 52988925) (.leaf 53327604)))) (.node (.node (.node (.leaf 53667372) (.leaf 54008229)) (.node (.leaf 54350175) (.leaf 54693210))) (.node (.node (.leaf 55037334) (.leaf 55382547)) (.node (.leaf 55728849) (.leaf 56076240)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 56424720) (.leaf 56774289)) (.node (.leaf 57124947) (.leaf 57476694))) (.node (.node (.leaf 57829530) (.leaf 58183455)) (.node (.leaf 58538469) (.leaf 58894572)))) (.node (.node (.node (.leaf 59251764) (.leaf 59610045)) (.node (.leaf 59969415) (.leaf 60329874))) (.node (.node (.leaf 60691422) (.leaf 61054059)) (.node (.leaf 61417785) (.leaf 61782600))))) (.node (.node (.node (.node (.leaf 62148504) (.leaf 62515497)) (.node (.leaf 62883579) (.leaf 63252750))) (.node (.node (.leaf 63623010) (.leaf 63994359)) (.node (.leaf 64366797) (.leaf 64740324)))) (.node (.node (.node (.leaf 65114940) (.leaf 65490645)) (.node (.leaf 65867439) (.leaf 66245322))) (.node (.node (.leaf 66624294) (.leaf 67004355)) (.node (.leaf 67385505) (.leaf 67767744)))))) (.node (.node (.node (.node (.node (.leaf 68151072) (.leaf 68535489)) (.node (.leaf 68920995) (.leaf 69307590))) (.node (.node (.leaf 69695274) (.leaf 70084047)) (.node (.leaf 70473909) (.leaf 70864860)))) (.node (.node (.node (.leaf 71256900) (.leaf 71650029)) (.node (.leaf 72044247) (.leaf 72439554))) (.node (.node (.leaf 72835950) (.leaf 73233435)) (.node (.leaf 73632009) (.leaf 74031672))))) (.node (.node (.node (.node (.leaf 74432424) (.leaf 74834265)) (.node (.leaf 75237195) (.leaf 75641214))) (.node (.node (.leaf 76046322) (.leaf 76452519)) (.node (.leaf 76859805) (.leaf 77268180)))) (.node (.node (.node (.leaf 77677644) (.leaf 78088197)) (.node (.leaf 78499839) (.leaf 78912570))) (.node (.node (.leaf 79326390) (.leaf 79741299)) (.node (.leaf 80157297) (.leaf 80574384))))))) (.node (.node (.node (.node (.node (.node (.leaf 80992560) (.leaf 81411825)) (.node (.leaf 81832179) (.leaf 82253622))) (.node (.node (.leaf 82676154) (.leaf 83099775)) (.node (.leaf 83524485) (.leaf 83950284)))) (.node (.node (.node (.leaf 84377172) (.leaf 84805149)) (.node (.leaf 85234215) (.leaf 85664370))) (.node (.node (.leaf 86095614) (.leaf 86527947)) (.node (.leaf 86961369) (.leaf 87395880))))) (.node (.node (.node (.node (.leaf 87831480) (.leaf 88268169)) (.node (.leaf 88705947) (.leaf 89144814))) (.node (.node (.leaf 89584770) (.leaf 90025815)) (.node (.leaf 90467949) (.leaf 90911172)))) (.node (.node (.node (.leaf 91355484) (.leaf 91800885)) (.node (.leaf 92247375) (.leaf 92694954))) (.node (.node (.leaf 93143622) (.leaf 93593379)) (.node (.leaf 94044225) (.leaf 94496160)))))) (.node (.node (.node (.node (.node (.leaf 94949184) (.leaf 95403297)) (.node (.leaf 95858499) (.leaf 96314790))) (.node (.node (.leaf 96772170) (.leaf 97230639)) (.node (.leaf 97690197) (.leaf 98150844)))) (.node (.node (.node (.leaf 98612580) (.leaf 99075405)) (.node (.leaf 99539319) (.leaf 100004322))) (.node (.node (.leaf 100470414) (.leaf 100937595)) (.node (.leaf 101405865) (.leaf 101875224))))) (.node (.node (.node (.node (.leaf 102345672) (.leaf 102817209)) (.node (.leaf 103289835) (.leaf 103763550))) (.node (.node (.leaf 104238354) (.leaf 104714247)) (.node (.leaf 105191229) (.leaf 105669300)))) (.node (.node (.node (.leaf 106148460) (.leaf 106628709)) (.node (.leaf 107110047) (.leaf 107592474))) (.node (.node (.leaf 108075990) (.leaf 108560595)) (.node (.leaf 109046289) (.leaf 109533072))))))))))
private theorem hpT_g9_2_6 : buildWUTables 64 32 = (pB_g9_2_6, pT_g9_2_6) := by decide +kernel
private def pB_g9_2_11 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1762)) (.node (.leaf 3563) (.leaf 5404))) (.node (.node (.leaf 9002) (.leaf 12676)) (.node (.leaf 16427) (.leaf 21927)))) (.node (.node (.node (.leaf 27537) (.leaf 33258)) (.node (.leaf 40717) (.leaf 48317))) (.node (.node (.leaf 56059) (.leaf 65525)) (.node (.leaf 75160) (.leaf 84965))))) (.node (.node (.node (.node (.leaf 96477) (.leaf 108183)) (.node (.leaf 120084) (.leaf 133672))) (.node (.node (.leaf 147476) (.leaf 161497)) (.node (.leaf 177182) (.leaf 193102)))) (.node (.node (.node (.leaf 209258) (.leaf 227052)) (.node (.leaf 245097) (.leaf 263394))) (.node (.node (.leaf 283300) (.leaf 303470)) (.node (.leaf 323905) (.leaf 345917)))))) (.node (.node (.node (.node (.node (.leaf 368203) (.leaf 390764)) (.node (.leaf 414867) (.leaf 439251))) (.node (.node (.leaf 463917) (.leaf 490087)) (.node (.leaf 516542) (.leaf 543283)))) (.node (.node (.node (.leaf 571487) (.leaf 599977)) (.node (.leaf 628755) (.leaf 658953))) (.node (.node (.leaf 689438) (.leaf 720211)) (.node (.leaf 752362) (.leaf 784799))))) (.node (.node (.node (.node (.leaf 817526) (.leaf 851587)) (.node (.leaf 885935) (.leaf 920573))) (.node (.node (.leaf 956503) (.leaf 992719)) (.node (.leaf 1029227) (.leaf 1066983)))) (.node (.node (.node (.leaf 1105026) (.leaf 1143361)) (.node (.leaf 1182902) (.leaf 1222729))) (.node (.node (.leaf 1262850) (.leaf 1304133)) (.node (.leaf 1345703) (.leaf 1387567))))))) (.node (.node (.node (.node (.node (.node (.leaf 1430551) (.leaf 1473821)) (.node (.leaf 1517387) (.leaf 1562029))) (.node (.node (.leaf 1606958) (.leaf 1652183)) (.node (.leaf 1698442) (.leaf 1744987)))) (.node (.node (.node (.leaf 1791830) (.leaf 1839663)) (.node (.leaf 1887783) (.leaf 1936201))) (.node (.node (.leaf 1985567) (.leaf 2035219)) (.node (.leaf 2085171) (.leaf 2136027))))) (.node (.node (.node (.node (.leaf 2187170) (.leaf 2238613)) (.node (.leaf 2290918) (.leaf 2343509))) (.node (.node (.leaf 2396402) (.leaf 2450113)) (.node (.leaf 2504111) (.leaf 2558411)))) (.node (.node (.node (.leaf 2613487) (.leaf 2668849)) (.node (.leaf 2724515) (.leaf 2780913))) (.node (.node (.leaf 2837598) (.leaf 2894587)) (.node (.leaf 2952266) (.leaf 3010231)))))) (.node (.node (.node (.node (.node (.leaf 3068502) (.leaf 3127419)) (.node (.leaf 3186623) (.leaf 3246133))) (.node (.node (.leaf 3306247) (.leaf 3366647)) (.node (.leaf 3427355) (.leaf 3488623)))) (.node (.node (.node (.leaf 3550178) (.leaf 3612041)) (.node (.leaf 3674422) (.leaf 3737089))) (.node (.node (.leaf 3800066) (.leaf 3863517)) (.node (.leaf 3927255) (.leaf 3991303))))) (.node (.node (.node (.node (.leaf 4055783) (.leaf 4120549)) (.node (.leaf 4185627) (.leaf 4251093))) (.node (.node (.leaf 4316846) (.leaf 4382911)) (.node (.leaf 4449322) (.leaf 4516019)))) (.node (.node (.node (.leaf 4583030) (.leaf 4650343)) (.node (.leaf 4717943) (.leaf 4785857))) (.node (.node (.leaf 4854031) (.leaf 4922492)) (.node (.leaf 4991226) (.leaf 5060220)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 5129461) (.leaf 5198936)) (.node (.leaf 5268633) (.leaf 5338540))) (.node (.node (.leaf 5408645) (.leaf 5478937)) (.node (.leaf 5549405) (.leaf 5620038)))) (.node (.node (.node (.leaf 5690826) (.leaf 5761759)) (.node (.leaf 5832827) (.leaf 5904021))) (.node (.node (.leaf 5975332) (.leaf 6046751)) (.node (.leaf 6118270) (.leaf 6189881))))) (.node (.node (.node (.node (.leaf 6261576) (.leaf 6333348)) (.node (.leaf 6405190) (.leaf 6477095))) (.node (.node (.leaf 6549057) (.leaf 6621070)) (.node (.leaf 6693128) (.leaf 6765226)))) (.node (.node (.node (.leaf 6837359) (.leaf 6909522)) (.node (.leaf 6981711) (.leaf 7053922))) (.node (.node (.leaf 7126151) (.leaf 7198395)) (.node (.leaf 7270651) (.leaf 7342916)))))) (.node (.node (.node (.node (.node (.leaf 7415188) (.leaf 7487465)) (.node (.leaf 7559745) (.leaf 7632027))) (.node (.node (.leaf 7704310) (.leaf 7776593)) (.node (.leaf 7848876) (.leaf 7921159)))) (.node (.node (.node (.leaf 7993442) (.leaf 8065725)) (.node (.leaf 8138008) (.leaf 8210291))) (.node (.node (.leaf 8282574) (.leaf 8354857)) (.node (.leaf 8427140) (.leaf 8499423))))) (.node (.node (.node (.node (.leaf 8571706) (.leaf 8643989)) (.node (.leaf 8716272) (.leaf 8788555))) (.node (.node (.leaf 8860838) (.leaf 8933121)) (.node (.leaf 9005404) (.leaf 9077687)))) (.node (.node (.node (.leaf 9149970) (.leaf 9222253)) (.node (.leaf 9294536) (.leaf 9366819))) (.node (.node (.leaf 9439102) (.leaf 9511385)) (.node (.leaf 9583668) (.leaf 9655951))))))) (.node (.node (.node (.node (.node (.node (.leaf 9728234) (.leaf 9800517)) (.node (.leaf 9872800) (.leaf 9945083))) (.node (.node (.leaf 10017366) (.leaf 10089649)) (.node (.leaf 10161932) (.leaf 10234215)))) (.node (.node (.node (.leaf 10306498) (.leaf 10378781)) (.node (.leaf 10451064) (.leaf 10523347))) (.node (.node (.leaf 10595630) (.leaf 10667913)) (.node (.leaf 10740196) (.leaf 10812479))))) (.node (.node (.node (.node (.leaf 10884762) (.leaf 10957045)) (.node (.leaf 11029328) (.leaf 11101611))) (.node (.node (.leaf 11173894) (.leaf 11246177)) (.node (.leaf 11318460) (.leaf 11390743)))) (.node (.node (.node (.leaf 11463026) (.leaf 11535309)) (.node (.leaf 11607592) (.leaf 11679875))) (.node (.node (.leaf 11752158) (.leaf 11824441)) (.node (.leaf 11896724) (.leaf 11969007)))))) (.node (.node (.node (.node (.node (.leaf 12041290) (.leaf 12113573)) (.node (.leaf 12185856) (.leaf 12258139))) (.node (.node (.leaf 12330422) (.leaf 12402705)) (.node (.leaf 12474988) (.leaf 12547271)))) (.node (.node (.node (.leaf 12619554) (.leaf 12691837)) (.node (.leaf 12764120) (.leaf 12836403))) (.node (.node (.leaf 12908686) (.leaf 12980969)) (.node (.leaf 13053252) (.leaf 13125535))))) (.node (.node (.node (.node (.leaf 13197818) (.leaf 13270101)) (.node (.leaf 13342384) (.leaf 13414667))) (.node (.node (.leaf 13486950) (.leaf 13559233)) (.node (.leaf 13631516) (.leaf 13703799)))) (.node (.node (.node (.leaf 13776082) (.leaf 13848365)) (.node (.leaf 13920648) (.leaf 13992931))) (.node (.node (.leaf 14065214) (.leaf 14137497)) (.node (.leaf 14209780) (.leaf 14282063))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 14354346) (.leaf 14426629)) (.node (.leaf 14498912) (.leaf 14571195))) (.node (.node (.leaf 14643478) (.leaf 14715761)) (.node (.leaf 14788044) (.leaf 14860327)))) (.node (.node (.node (.leaf 14932610) (.leaf 15004893)) (.node (.leaf 15077176) (.leaf 15149459))) (.node (.node (.leaf 15221742) (.leaf 15294025)) (.node (.leaf 15366308) (.leaf 15438591))))) (.node (.node (.node (.node (.leaf 15510874) (.leaf 15583157)) (.node (.leaf 15655440) (.leaf 15727723))) (.node (.node (.leaf 15800006) (.leaf 15872289)) (.node (.leaf 15944572) (.leaf 16016855)))) (.node (.node (.node (.leaf 16089138) (.leaf 16161421)) (.node (.leaf 16233704) (.leaf 16305987))) (.node (.node (.leaf 16378270) (.leaf 16450553)) (.node (.leaf 16522836) (.leaf 16595119)))))) (.node (.node (.node (.node (.node (.leaf 16667402) (.leaf 16739685)) (.node (.leaf 16811968) (.leaf 16884251))) (.node (.node (.leaf 16956534) (.leaf 17028817)) (.node (.leaf 17101100) (.leaf 17173383)))) (.node (.node (.node (.leaf 17245666) (.leaf 17317949)) (.node (.leaf 17390232) (.leaf 17462515))) (.node (.node (.leaf 17534798) (.leaf 17607081)) (.node (.leaf 17679364) (.leaf 17751647))))) (.node (.node (.node (.node (.leaf 17823930) (.leaf 17896213)) (.node (.leaf 17968496) (.leaf 18040779))) (.node (.node (.leaf 18113062) (.leaf 18185345)) (.node (.leaf 18257628) (.leaf 18329911)))) (.node (.node (.node (.leaf 18402194) (.leaf 18474477)) (.node (.leaf 18546760) (.leaf 18619043))) (.node (.node (.leaf 18691326) (.leaf 18763609)) (.node (.leaf 18835892) (.leaf 18908175))))))) (.node (.node (.node (.node (.node (.node (.leaf 18980458) (.leaf 19052741)) (.node (.leaf 19125024) (.leaf 19197307))) (.node (.node (.leaf 19269590) (.leaf 19341873)) (.node (.leaf 19414156) (.leaf 19486439)))) (.node (.node (.node (.leaf 19558722) (.leaf 19631005)) (.node (.leaf 19703288) (.leaf 19775571))) (.node (.node (.leaf 19847854) (.leaf 19920137)) (.node (.leaf 19992420) (.leaf 20064703))))) (.node (.node (.node (.node (.leaf 20136986) (.leaf 20209269)) (.node (.leaf 20281552) (.leaf 20353835))) (.node (.node (.leaf 20426118) (.leaf 20498401)) (.node (.leaf 20570684) (.leaf 20642967)))) (.node (.node (.node (.leaf 20715250) (.leaf 20787533)) (.node (.leaf 20859816) (.leaf 20932099))) (.node (.node (.leaf 21004382) (.leaf 21076665)) (.node (.leaf 21148948) (.leaf 21221231)))))) (.node (.node (.node (.node (.node (.leaf 21293514) (.leaf 21365797)) (.node (.leaf 21438080) (.leaf 21510363))) (.node (.node (.leaf 21582646) (.leaf 21654929)) (.node (.leaf 21727212) (.leaf 21799495)))) (.node (.node (.node (.leaf 21871778) (.leaf 21944061)) (.node (.leaf 22016344) (.leaf 22088627))) (.node (.node (.leaf 22160910) (.leaf 22233193)) (.node (.leaf 22305476) (.leaf 22377759))))) (.node (.node (.node (.node (.leaf 22450042) (.leaf 22522325)) (.node (.leaf 22594608) (.leaf 22666891))) (.node (.node (.leaf 22739174) (.leaf 22811457)) (.node (.leaf 22883740) (.leaf 22956023)))) (.node (.node (.node (.leaf 23028306) (.leaf 23100589)) (.node (.leaf 23172872) (.leaf 23245155))) (.node (.node (.leaf 23317438) (.leaf 23389721)) (.node (.leaf 23462004) (.leaf 23534287)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 23606570) (.leaf 23678853)) (.node (.leaf 23751136) (.leaf 23823419))) (.node (.node (.leaf 23895702) (.leaf 23967985)) (.node (.leaf 24040268) (.leaf 24112551)))) (.node (.node (.node (.leaf 24184834) (.leaf 24257117)) (.node (.leaf 24329400) (.leaf 24401683))) (.node (.node (.leaf 24473966) (.leaf 24546249)) (.node (.leaf 24618532) (.leaf 24690815))))) (.node (.node (.node (.node (.leaf 24763098) (.leaf 24835381)) (.node (.leaf 24907664) (.leaf 24979947))) (.node (.node (.leaf 25052230) (.leaf 25124513)) (.node (.leaf 25196796) (.leaf 25269079)))) (.node (.node (.node (.leaf 25341362) (.leaf 25413645)) (.node (.leaf 25485928) (.leaf 25558211))) (.node (.node (.leaf 25630494) (.leaf 25702777)) (.node (.leaf 25775060) (.leaf 25847343)))))) (.node (.node (.node (.node (.node (.leaf 25919626) (.leaf 25991909)) (.node (.leaf 26064192) (.leaf 26136475))) (.node (.node (.leaf 26208758) (.leaf 26281041)) (.node (.leaf 26353324) (.leaf 26425607)))) (.node (.node (.node (.leaf 26497890) (.leaf 26570173)) (.node (.leaf 26642456) (.leaf 26714739))) (.node (.node (.leaf 26787022) (.leaf 26859305)) (.node (.leaf 26931588) (.leaf 27003871))))) (.node (.node (.node (.node (.leaf 27076154) (.leaf 27148437)) (.node (.leaf 27220720) (.leaf 27293003))) (.node (.node (.leaf 27365286) (.leaf 27437569)) (.node (.leaf 27509852) (.leaf 27582135)))) (.node (.node (.node (.leaf 27654418) (.leaf 27726701)) (.node (.leaf 27798984) (.leaf 27871267))) (.node (.node (.leaf 27943550) (.leaf 28015833)) (.node (.leaf 28088116) (.leaf 28160399))))))) (.node (.node (.node (.node (.node (.node (.leaf 28232682) (.leaf 28304965)) (.node (.leaf 28377248) (.leaf 28449531))) (.node (.node (.leaf 28521814) (.leaf 28594097)) (.node (.leaf 28666380) (.leaf 28738663)))) (.node (.node (.node (.leaf 28810946) (.leaf 28883229)) (.node (.leaf 28955512) (.leaf 29027795))) (.node (.node (.leaf 29100078) (.leaf 29172361)) (.node (.leaf 29244644) (.leaf 29316927))))) (.node (.node (.node (.node (.leaf 29389210) (.leaf 29461493)) (.node (.leaf 29533776) (.leaf 29606059))) (.node (.node (.leaf 29678342) (.leaf 29750625)) (.node (.leaf 29822908) (.leaf 29895191)))) (.node (.node (.node (.leaf 29967474) (.leaf 30039757)) (.node (.leaf 30112040) (.leaf 30184323))) (.node (.node (.leaf 30256606) (.leaf 30328889)) (.node (.leaf 30401172) (.leaf 30473455)))))) (.node (.node (.node (.node (.node (.leaf 30545738) (.leaf 30618021)) (.node (.leaf 30690304) (.leaf 30762587))) (.node (.node (.leaf 30834870) (.leaf 30907153)) (.node (.leaf 30979436) (.leaf 31051719)))) (.node (.node (.node (.leaf 31124002) (.leaf 31196285)) (.node (.leaf 31268568) (.leaf 31340851))) (.node (.node (.leaf 31413134) (.leaf 31485417)) (.node (.leaf 31557700) (.leaf 31629983))))) (.node (.node (.node (.node (.leaf 31702266) (.leaf 31774549)) (.node (.leaf 31846832) (.leaf 31919115))) (.node (.node (.leaf 31991398) (.leaf 32063681)) (.node (.leaf 32135964) (.leaf 32208247)))) (.node (.node (.node (.leaf 32280530) (.leaf 32352813)) (.node (.leaf 32425096) (.leaf 32497379))) (.node (.node (.leaf 32569662) (.leaf 32641945)) (.node (.leaf 32714228) (.leaf 32786511))))))))))
private def pT_g9_2_11 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24531) (.leaf 27339))) (.node (.node (.leaf 30381) (.leaf 33670)) (.node (.leaf 37219) (.leaf 41041)))) (.node (.node (.node (.leaf 45150) (.leaf 49560)) (.node (.leaf 54284) (.leaf 59337))) (.node (.node (.leaf 64732) (.leaf 70484)) (.node (.leaf 76606) (.leaf 83113))))) (.node (.node (.node (.node (.leaf 90018) (.leaf 97336)) (.node (.leaf 105080) (.leaf 113265))) (.node (.node (.leaf 121904) (.leaf 131012)) (.node (.leaf 140602) (.leaf 150689)))) (.node (.node (.node (.leaf 161286) (.leaf 172408)) (.node (.leaf 184068) (.leaf 196281))) (.node (.node (.leaf 209060) (.leaf 222420)) (.node (.leaf 236374) (.leaf 250937))))))) (.node (.node (.node (.node (.node (.node (.leaf 266122) (.leaf 281944)) (.node (.leaf 298416) (.leaf 315553))) (.node (.node (.leaf 333368) (.leaf 351876)) (.node (.leaf 371090) (.leaf 391025)))) (.node (.node (.node (.leaf 411694) (.leaf 433112)) (.node (.leaf 455292) (.leaf 478249))) (.node (.node (.leaf 501996) (.leaf 526548)) (.node (.leaf 551918) (.leaf 578121))))) (.node (.node (.node (.node (.leaf 605170) (.leaf 633080)) (.node (.leaf 661864) (.leaf 691537))) (.node (.node (.leaf 722112) (.leaf 753604)) (.node (.leaf 786026) (.leaf 819393)))) (.node (.node (.node (.leaf 853718) (.leaf 889016)) (.node (.leaf 925300) (.leaf 962585))) (.node (.node (.leaf 1000884) (.leaf 1040212)) (.node (.leaf 1080582) (.leaf 1122009)))))) (.node (.node (.node (.node (.node (.leaf 1164506) (.leaf 1208088)) (.node (.leaf 1252768) (.leaf 1298561))) (.node (.node (.leaf 1345480) (.leaf 1393540)) (.node (.leaf 1442754) (.leaf 1493137)))) (.node (.node (.node (.leaf 1544702) (.leaf 1597464)) (.node (.leaf 1651436) (.leaf 1706633))) (.node (.node (.leaf 1763068) (.leaf 1820756)) (.node (.leaf 1879710) (.leaf 1939945))))) (.node (.node (.node (.node (.leaf 2001474) (.leaf 2064312)) (.node (.leaf 2128472) (.leaf 2193969))) (.node (.node (.leaf 2260816) (.leaf 2329028)) (.node (.leaf 2398618) (.leaf 2469601)))) (.node (.node (.node (.leaf 2541990) (.leaf 2615800)) (.node (.leaf 2691044) (.leaf 2767737))) (.node (.node (.leaf 2845892) (.leaf 2925523)) (.node (.leaf 3006644) (.leaf 3089268)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3173408) (.leaf 3259077)) (.node (.leaf 3346287) (.leaf 3435050))) (.node (.node (.leaf 3525378) (.leaf 3617282)) (.node (.leaf 3710773) (.leaf 3805862)))) (.node (.node (.node (.leaf 3902559) (.leaf 4000874)) (.node (.leaf 4100817) (.leaf 4202397))) (.node (.node (.leaf 4305623) (.leaf 4410504)) (.node (.leaf 4517048) (.leaf 4625263))))) (.node (.node (.node (.node (.leaf 4735157) (.leaf 4846737)) (.node (.leaf 4960010) (.leaf 5074983))) (.node (.node (.leaf 5191662) (.leaf 5310053)) (.node (.leaf 5430162) (.leaf 5551994)))) (.node (.node (.node (.leaf 5675554) (.leaf 5800847)) (.node (.leaf 5927877) (.leaf 6056648))) (.node (.node (.leaf 6187164) (.leaf 6319428)) (.node (.leaf 6453443) (.leaf 6589212)))))) (.node (.node (.node (.node (.node (.leaf 6726737) (.leaf 6866020)) (.node (.leaf 7007063) (.leaf 7149867))) (.node (.node (.leaf 7294433) (.leaf 7440762)) (.node (.leaf 7588854) (.leaf 7738709)))) (.node (.node (.node (.leaf 7890327) (.leaf 8043708)) (.node (.leaf 8198852) (.leaf 8355759))) (.node (.node (.leaf 8514429) (.leaf 8674862)) (.node (.leaf 8837058) (.leaf 9001017))))) (.node (.node (.node (.node (.leaf 9166739) (.leaf 9334224)) (.node (.leaf 9503472) (.leaf 9674483))) (.node (.node (.leaf 9847257) (.leaf 10021794)) (.node (.leaf 10198094) (.leaf 10376157)))) (.node (.node (.node (.leaf 10555983) (.leaf 10737572)) (.node (.leaf 10920924) (.leaf 11106039))) (.node (.node (.leaf 11292917) (.leaf 11481558)) (.node (.leaf 11671962) (.leaf 11864129))))))) (.node (.node (.node (.node (.node (.node (.leaf 12058059) (.leaf 12253752)) (.node (.leaf 12451208) (.leaf 12650427))) (.node (.node (.leaf 12851409) (.leaf 13054154)) (.node (.leaf 13258662) (.leaf 13464933)))) (.node (.node (.node (.leaf 13672967) (.leaf 13882764)) (.node (.leaf 14094324) (.leaf 14307647))) (.node (.node (.leaf 14522733) (.leaf 14739582)) (.node (.leaf 14958194) (.leaf 15178569))))) (.node (.node (.node (.node (.leaf 15400707) (.leaf 15624608)) (.node (.leaf 15850272) (.leaf 16077699))) (.node (.node (.leaf 16306889) (.leaf 16537842)) (.node (.leaf 16770558) (.leaf 17005037)))) (.node (.node (.node (.leaf 17241279) (.leaf 17479284)) (.node (.leaf 17719052) (.leaf 17960583))) (.node (.node (.leaf 18203877) (.leaf 18448934)) (.node (.leaf 18695754) (.leaf 18944337)))))) (.node (.node (.node (.node (.node (.leaf 19194683) (.leaf 19446792)) (.node (.leaf 19700664) (.leaf 19956299))) (.node (.node (.leaf 20213697) (.leaf 20472858)) (.node (.leaf 20733782) (.leaf 20996469)))) (.node (.node (.node (.leaf 21260919) (.leaf 21527132)) (.node (.leaf 21795108) (.leaf 22064847))) (.node (.node (.leaf 22336349) (.leaf 22609614)) (.node (.leaf 22884642) (.leaf 23161433))))) (.node (.node (.node (.node (.leaf 23439987) (.leaf 23720304)) (.node (.leaf 24002384) (.leaf 24286227))) (.node (.node (.leaf 24571833) (.leaf 24859202)) (.node (.leaf 25148334) (.leaf 25439229)))) (.node (.node (.node (.leaf 25731887) (.leaf 26026308)) (.node (.leaf 26322492) (.leaf 26620439))) (.node (.node (.leaf 26920149) (.leaf 27221622)) (.node (.leaf 27524858) (.leaf 27829857))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 28136619) (.leaf 28445144)) (.node (.leaf 28755432) (.leaf 29067483))) (.node (.node (.leaf 29381297) (.leaf 29696874)) (.node (.leaf 30014214) (.leaf 30333317)))) (.node (.node (.node (.leaf 30654183) (.leaf 30976812)) (.node (.leaf 31301204) (.leaf 31627359))) (.node (.node (.leaf 31955277) (.leaf 32284958)) (.node (.leaf 32616402) (.leaf 32949609))))) (.node (.node (.node (.node (.leaf 33284579) (.leaf 33621312)) (.node (.leaf 33959808) (.leaf 34300067))) (.node (.node (.leaf 34642089) (.leaf 34985874)) (.node (.leaf 35331422) (.leaf 35678733)))) (.node (.node (.node (.leaf 36027807) (.leaf 36378644)) (.node (.leaf 36731244) (.leaf 37085607))) (.node (.node (.leaf 37441733) (.leaf 37799622)) (.node (.leaf 38159274) (.leaf 38520689)))))) (.node (.node (.node (.node (.node (.leaf 38883867) (.leaf 39248808)) (.node (.leaf 39615512) (.leaf 39983979))) (.node (.node (.leaf 40354209) (.leaf 40726202)) (.node (.leaf 41099958) (.leaf 41475477)))) (.node (.node (.node (.leaf 41852759) (.leaf 42231804)) (.node (.leaf 42612612) (.leaf 42995183))) (.node (.node (.leaf 43379517) (.leaf 43765614)) (.node (.leaf 44153474) (.leaf 44543097))))) (.node (.node (.node (.node (.leaf 44934483) (.leaf 45327632)) (.node (.leaf 45722544) (.leaf 46119219))) (.node (.node (.leaf 46517657) (.leaf 46917858)) (.node (.leaf 47319822) (.leaf 47723549)))) (.node (.node (.node (.leaf 48129039) (.leaf 48536292)) (.node (.leaf 48945308) (.leaf 49356087))) (.node (.node (.leaf 49768629) (.leaf 50182934)) (.node (.leaf 50599002) (.leaf 51016833))))))) (.node (.node (.node (.node (.node (.node (.leaf 51436427) (.leaf 51857784)) (.node (.leaf 52280904) (.leaf 52705787))) (.node (.node (.leaf 53132433) (.leaf 53560842)) (.node (.leaf 53991014) (.leaf 54422949)))) (.node (.node (.node (.leaf 54856647) (.leaf 55292108)) (.node (.leaf 55729332) (.leaf 56168319))) (.node (.node (.leaf 56609069) (.leaf 57051582)) (.node (.leaf 57495858) (.leaf 57941897))))) (.node (.node (.node (.node (.leaf 58389699) (.leaf 58839264)) (.node (.leaf 59290592) (.leaf 59743683))) (.node (.node (.leaf 60198537) (.leaf 60655154)) (.node (.leaf 61113534) (.leaf 61573677)))) (.node (.node (.node (.leaf 62035583) (.leaf 62499252)) (.node (.leaf 62964684) (.leaf 63431879))) (.node (.node (.leaf 63900837) (.leaf 64371558)) (.node (.leaf 64844042) (.leaf 65318289)))))) (.node (.node (.node (.node (.node (.leaf 65794299) (.leaf 66272072)) (.node (.leaf 66751608) (.leaf 67232907))) (.node (.node (.leaf 67715969) (.leaf 68200794)) (.node (.leaf 68687382) (.leaf 69175733)))) (.node (.node (.node (.leaf 69665847) (.leaf 70157724)) (.node (.leaf 70651364) (.leaf 71146767))) (.node (.node (.leaf 71643933) (.leaf 72142862)) (.node (.leaf 72643554) (.leaf 73146009))))) (.node (.node (.node (.node (.leaf 73650227) (.leaf 74156208)) (.node (.leaf 74663952) (.leaf 75173459))) (.node (.node (.leaf 75684729) (.leaf 76197762)) (.node (.leaf 76712558) (.leaf 77229117)))) (.node (.node (.node (.leaf 77747439) (.leaf 78267524)) (.node (.leaf 78789372) (.leaf 79312983))) (.node (.node (.leaf 79838357) (.leaf 80365494)) (.node (.leaf 80894394) (.leaf 81425057)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 81957483) (.leaf 82491672)) (.node (.leaf 83027624) (.leaf 83565339))) (.node (.node (.leaf 84104817) (.leaf 84646058)) (.node (.leaf 85189062) (.leaf 85733829)))) (.node (.node (.node (.leaf 86280359) (.leaf 86828652)) (.node (.leaf 87378708) (.leaf 87930527))) (.node (.node (.leaf 88484109) (.leaf 89039454)) (.node (.leaf 89596562) (.leaf 90155433))))) (.node (.node (.node (.node (.leaf 90716067) (.leaf 91278464)) (.node (.leaf 91842624) (.leaf 92408547))) (.node (.node (.leaf 92976233) (.leaf 93545682)) (.node (.leaf 94116894) (.leaf 94689869)))) (.node (.node (.node (.leaf 95264607) (.leaf 95841108)) (.node (.leaf 96419372) (.leaf 96999399))) (.node (.node (.leaf 97581189) (.leaf 98164742)) (.node (.leaf 98750058) (.leaf 99337137)))))) (.node (.node (.node (.node (.node (.leaf 99925979) (.leaf 100516584)) (.node (.leaf 101108952) (.leaf 101703083))) (.node (.node (.leaf 102298977) (.leaf 102896634)) (.node (.leaf 103496054) (.leaf 104097237)))) (.node (.node (.node (.leaf 104700183) (.leaf 105304892)) (.node (.leaf 105911364) (.leaf 106519599))) (.node (.node (.leaf 107129597) (.leaf 107741358)) (.node (.leaf 108354882) (.leaf 108970169))))) (.node (.node (.node (.node (.leaf 109587219) (.leaf 110206032)) (.node (.leaf 110826608) (.leaf 111448947))) (.node (.node (.leaf 112073049) (.leaf 112698914)) (.node (.leaf 113326542) (.leaf 113955933)))) (.node (.node (.node (.leaf 114587087) (.leaf 115220004)) (.node (.leaf 115854684) (.leaf 116491127))) (.node (.node (.leaf 117129333) (.leaf 117769302)) (.node (.leaf 118411034) (.leaf 119054529))))))) (.node (.node (.node (.node (.node (.node (.leaf 119699787) (.leaf 120346808)) (.node (.leaf 120995592) (.leaf 121646139))) (.node (.node (.leaf 122298449) (.leaf 122952522)) (.node (.leaf 123608358) (.leaf 124265957)))) (.node (.node (.node (.leaf 124925319) (.leaf 125586444)) (.node (.leaf 126249332) (.leaf 126913983))) (.node (.node (.leaf 127580397) (.leaf 128248574)) (.node (.leaf 128918514) (.leaf 129590217))))) (.node (.node (.node (.node (.leaf 130263683) (.leaf 130938912)) (.node (.leaf 131615904) (.leaf 132294659))) (.node (.node (.leaf 132975177) (.leaf 133657458)) (.node (.leaf 134341502) (.leaf 135027309)))) (.node (.node (.node (.leaf 135714879) (.leaf 136404212)) (.node (.leaf 137095308) (.leaf 137788167))) (.node (.node (.leaf 138482789) (.leaf 139179174)) (.node (.leaf 139877322) (.leaf 140577233)))))) (.node (.node (.node (.node (.node (.leaf 141278907) (.leaf 141982344)) (.node (.leaf 142687544) (.leaf 143394507))) (.node (.node (.leaf 144103233) (.leaf 144813722)) (.node (.leaf 145525974) (.leaf 146239989)))) (.node (.node (.node (.leaf 146955767) (.leaf 147673308)) (.node (.leaf 148392612) (.leaf 149113679))) (.node (.node (.leaf 149836509) (.leaf 150561102)) (.node (.leaf 151287458) (.leaf 152015577))))) (.node (.node (.node (.node (.leaf 152745459) (.leaf 153477104)) (.node (.leaf 154210512) (.leaf 154945683))) (.node (.node (.leaf 155682617) (.leaf 156421314)) (.node (.leaf 157161774) (.leaf 157903997)))) (.node (.node (.node (.leaf 158647983) (.leaf 159393732)) (.node (.leaf 160141244) (.leaf 160890519))) (.node (.node (.leaf 161641557) (.leaf 162394358)) (.node (.leaf 163148922) (.leaf 163905249))))))))))
private theorem hpT_g9_2_11 : buildWUTables 82 40 = (pB_g9_2_11, pT_g9_2_11) := by decide +kernel
private def pTbl_g9_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 6 => (pB_g9_2_6, pT_g9_2_6)
  | 11 => (pB_g9_2_11, pT_g9_2_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_2_7_11 : statsWU 267 82 40 = (400201, 61371793, 21287979, 11188637969) := by decide +kernel
private def ivs_g9_2_7 : List AQInterval := [⟨11, 227, 4, 895846, 1235537, 74590594226, 74017695436, 0⟩, ⟨11, 237, 4, 1235538, 2044639, 42358578110, 41785679320, 0⟩, ⟨11, 236, 3, 2044640, 3205429, 92232991905, 91814469741, 0⟩, ⟨11, 168, 0, 3205430, 4410000, 0, 0, 0⟩]
private def mask_g9_2_7 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (400201, 61371793, 21287979, 11188637969)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_7 : checkProfileCanon true 7 9 2 ivs_g9_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_7) (mask := mask_g9_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_7_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_8_11 : statsWU 266 82 40 = (398438, 60901072, 21191916, 11062955462) := by decide +kernel
private def ivs_g9_2_8 : List AQInterval := [⟨11, 229, 4, 1026917, 1552530, 55564610489, 55001944771, 0⟩, ⟨11, 242, 4, 1552531, 2364238, 5090602340, 4534720558, 0⟩, ⟨11, 222, 2, 2364239, 3982033, 202037355270, 201741292917, 0⟩, ⟨11, 158, 0, 3982034, 4410000, 0, 0, 0⟩]
private def mask_g9_2_8 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (398438, 60901072, 21191916, 11062955462)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_8 : checkProfileCanon true 8 9 2 ivs_g9_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_8) (mask := mask_g9_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_8_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_9_11 : statsWU 265 82 40 = (396675, 60432114, 21095853, 10938212634) := by decide +kernel
private def ivs_g9_2_9 : List AQInterval := [⟨11, 233, 4, 1157988, 1808349, 37934610489, 37375444326, 0⟩, ⟨11, 225, 3, 1808350, 2471501, 94739042461, 94340093588, 0⟩, ⟨11, 223, 2, 2471502, 3961225, 204145351035, 203847188949, 0⟩, ⟨11, 161, 0, 3961226, 4410000, 0, 0, 0⟩]
private def mask_g9_2_9 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (396675, 60432114, 21095853, 10938212634)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_9 : checkProfileCanon true 9 9 2 ivs_g9_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_9) (mask := mask_g9_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_9_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_10_11 : statsWU 264 82 40 = (394912, 59964919, 20999790, 10814405959) := by decide +kernel
private def ivs_g9_2_10 : List AQInterval := [⟨11, 238, 4, 1289059, 1999285, 21000602340, 20441562423, 0⟩, ⟨11, 233, 3, 1999286, 2968774, 87593010741, 87182887509, 0⟩, ⟨11, 202, 1, 2968775, 4410000, 302037697928, 301857820801, 0⟩]
private def mask_g9_2_10 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (394912, 59964919, 20999790, 10814405959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_10 : checkProfileCanon true 10 9 2 ivs_g9_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_10) (mask := mask_g9_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_10_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_11_11 : statsWU 263 82 40 = (393149, 59499487, 20903727, 10691531911) := by decide +kernel
private def ivs_g9_2_11 : List AQInterval := [⟨11, 238, 4, 1420130, 1823429, 20298602340, 19739701770, 0⟩, ⟨11, 242, 4, 1823430, 2193574, 0, 0, 0⟩, ⟨11, 239, 3, 2193575, 3304530, 77868991905, 77453320995, 0⟩, ⟨11, 184, 0, 3304531, 4410000, 440750000000, 440662511125, 0⟩]
private def mask_g9_2_11 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (393149, 59499487, 20903727, 10691531911)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_11 : checkProfileCanon true 11 9 2 ivs_g9_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_11) (mask := mask_g9_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_11_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_12_6 : statsWU 234 64 32 = (221067, 29303175, 9198992, 4663377873) := by decide +kernel
private def ivs_g9_2_12 : List AQInterval := [⟨6, 213, 3, 1551201, 2436171, 13261364380, 13006390733, 0⟩, ⟨6, 203, 2, 2436172, 3611897, 71971608009, 71801701140, 0⟩, ⟨6, 161, 0, 3611898, 4410000, 237402000000, 237354875703, 0⟩]
private def mask_g9_2_12 (i : Nat) : Bool := (i == 6)
private def pSt_g9_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (221067, 29303175, 9198992, 4663377873)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_12 : checkProfileCanon true 12 9 2 ivs_g9_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_12) (mask := mask_g9_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_6.symm)
    (by intro i hi; unfold mask_g9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_12_6.symm)
    (by decide +kernel)

private theorem hst_g9_2_13_6 : statsWU 233 64 32 = (219978, 29048349, 9152704, 4603748589) := by decide +kernel
private def ivs_g9_2_13 : List AQInterval := [⟨6, 216, 3, 1682272, 2572807, 4549364380, 4296120065, 0⟩, ⟨6, 206, 2, 2572808, 3887381, 66387605217, 66217698348, 0⟩, ⟨6, 159, 0, 3887382, 4410000, 230868000000, 230822172702, 0⟩]
private def mask_g9_2_13 (i : Nat) : Bool := (i == 6)
private def pSt_g9_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (219978, 29048349, 9152704, 4603748589)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_13 : checkProfileCanon true 13 9 2 ivs_g9_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_13) (mask := mask_g9_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_6.symm)
    (by intro i hi; unfold mask_g9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_13_6.symm)
    (by decide +kernel)

private theorem hst_g9_2_14_6 : statsWU 232 64 32 = (218889, 28794612, 9106416, 4544627868) := by decide +kernel
private def ivs_g9_2_14 : List AQInterval := [⟨6, 216, 3, 1813343, 2546338, 0, 0, 0⟩, ⟨6, 203, 2, 2546339, 3618803, 63553613601, 63387597729, 0⟩, ⟨6, 184, 1, 3618804, 4410000, 128693821500, 128597411241, 0⟩]
private def mask_g9_2_14 (i : Nat) : Bool := (i == 6)
private def pSt_g9_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (218889, 28794612, 9106416, 4544627868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_14 : checkProfileCanon true 14 9 2 ivs_g9_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_14) (mask := mask_g9_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_6.symm)
    (by intro i hi; unfold mask_g9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_14_6.symm)
    (by decide +kernel)

private theorem hst_g9_2_15_6 : statsWU 231 64 32 = (217800, 28541964, 9060128, 4486013532) := by decide +kernel
private theorem hst_g9_2_15_11 : statsWU 259 82 40 = (386097, 57655389, 20519475, 10209291469) := by decide +kernel
private def ivs_g9_2_15 : List AQInterval := [⟨6, 216, 3, 1944414, 2391213, 0, 0, 0⟩, ⟨11, 244, 3, 2391214, 3473902, 66078979446, 65660702628, 0⟩, ⟨11, 227, 2, 3473903, 4410000, 124241385129, 123972619305, 0⟩]
private def mask_g9_2_15 (i : Nat) : Bool := (i == 6) || ((i == 11))
private def pSt_g9_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (217800, 28541964, 9060128, 4486013532)
  | 11 => (386097, 57655389, 20519475, 10209291469)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_15 : checkProfileCanon true 15 9 2 ivs_g9_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_15) (mask := mask_g9_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_6.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_15_6.symm | inr hi => subst hi; exact hst_g9_2_15_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_16_6 : statsWU 230 64 32 = (216711, 28290405, 9013840, 4427903403) := by decide +kernel
private theorem hst_g9_2_16_11 : statsWU 258 82 40 = (384334, 57198772, 20423412, 10091027666) := by decide +kernel
private def ivs_g9_2_16 : List AQInterval := [⟨6, 219, 3, 2075485, 2335572, 0, 0, 0⟩, ⟨11, 242, 3, 2335573, 3350868, 63050991905, 62638262368, 0⟩, ⟨11, 229, 2, 3350869, 4410000, 142925368026, 142646103537, 0⟩]
private def mask_g9_2_16 (i : Nat) : Bool := (i == 6) || ((i == 11))
private def pSt_g9_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (216711, 28290405, 9013840, 4427903403)
  | 11 => (384334, 57198772, 20423412, 10091027666)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_16 : checkProfileCanon true 16 9 2 ivs_g9_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_16) (mask := mask_g9_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_6.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_16_6.symm | inr hi => subst hi; exact hst_g9_2_16_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_17_6 : statsWU 229 64 32 = (215622, 28039935, 8967552, 4370295303) := by decide +kernel
private theorem hst_g9_2_17_11 : statsWU 257 82 40 = (382571, 56743918, 20327349, 9973675334) := by decide +kernel
private def ivs_g9_2_17 : List AQInterval := [⟨6, 221, 3, 2206556, 2329405, 0, 0, 0⟩, ⟨11, 243, 3, 2329406, 3211810, 81706967075, 81280676812, 0⟩, ⟨6, 212, 2, 3211811, 4410000, 46785605217, 46619589345, 0⟩]
private def mask_g9_2_17 (i : Nat) : Bool := (i == 6) || ((i == 11))
private def pSt_g9_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (215622, 28039935, 8967552, 4370295303)
  | 11 => (382571, 56743918, 20327349, 9973675334)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_17 : checkProfileCanon true 17 9 2 ivs_g9_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_17) (mask := mask_g9_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_6.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_17_6.symm | inr hi => subst hi; exact hst_g9_2_17_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_18_11 : statsWU 256 82 40 = (380808, 56290827, 20231286, 9857230947) := by decide +kernel
private def ivs_g9_2_18 : List AQInterval := [⟨11, 248, 3, 2337627, 3479254, 70138954800, 69710087610, 0⟩, ⟨11, 230, 2, 3479255, 4410000, 130303372293, 130028307270, 0⟩]
private def mask_g9_2_18 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (380808, 56290827, 20231286, 9857230947)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_18 : checkProfileCanon true 18 9 2 ivs_g9_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_18) (mask := mask_g9_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_18_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_19_11 : statsWU 255 82 40 = (379045, 55839499, 20135223, 9741690979) := by decide +kernel
private def ivs_g9_2_19 : List AQInterval := [⟨11, 250, 3, 2468698, 3446014, 71884942629, 71450896971, 0⟩, ⟨11, 230, 2, 3446015, 4410000, 130303372293, 130028307270, 0⟩]
private def mask_g9_2_19 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (379045, 55839499, 20135223, 9741690979)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_19 : checkProfileCanon true 19 9 2 ivs_g9_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_19) (mask := mask_g9_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_19_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_20_11 : statsWU 254 82 40 = (377282, 55389934, 20039160, 9627051904) := by decide +kernel
private def ivs_g9_2_20 : List AQInterval := [⟨11, 254, 3, 2599769, 3654023, 58962936585, 58529056476, 0⟩, ⟨11, 230, 2, 3654024, 4410000, 115673380845, 115404615021, 0⟩]
private def mask_g9_2_20 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (377282, 55389934, 20039160, 9627051904)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_20 : checkProfileCanon true 20 9 2 ivs_g9_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_20) (mask := mask_g9_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_20_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_21_11 : statsWU 253 82 40 = (375519, 54942132, 19943097, 9513310196) := by decide +kernel
private def ivs_g9_2_21 : List AQInterval := [⟨11, 257, 3, 2730840, 3843927, 44858936585, 44427856120, 0⟩, ⟨11, 230, 2, 3843928, 4410000, 101083389417, 100820922792, 0⟩]
private def mask_g9_2_21 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (375519, 54942132, 19943097, 9513310196)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_21 : checkProfileCanon true 21 9 2 ivs_g9_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_21) (mask := mask_g9_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_21_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_22_11 : statsWU 252 82 40 = (373756, 54496093, 19847034, 9400462329) := by decide +kernel
private def ivs_g9_2_22 : List AQInterval := [⟨11, 255, 3, 2861911, 3734278, 41716948701, 41291301975, 0⟩, ⟨11, 231, 2, 3734279, 4410000, 117693376566, 117422511009, 0⟩]
private def mask_g9_2_22 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (373756, 54496093, 19847034, 9400462329)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_22 : checkProfileCanon true 22 9 2 ivs_g9_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_22) (mask := mask_g9_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_22_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_23_11 : statsWU 251 82 40 = (371993, 54051817, 19750971, 9288504777) := by decide +kernel
private def ivs_g9_2_23 : List AQInterval := [⟨11, 258, 3, 2992982, 3918123, 27612948701, 27190101619, 0⟩, ⟨11, 231, 2, 3918124, 4410000, 103085385129, 102820818771, 0⟩]
private def mask_g9_2_23 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371993, 54051817, 19750971, 9288504777)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_23 : checkProfileCanon true 23 9 2 ivs_g9_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_23) (mask := mask_g9_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_23_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_24_11 : statsWU 250 82 40 = (370230, 53609304, 19654908, 9177434014) := by decide +kernel
private def ivs_g9_2_24 : List AQInterval := [⟨11, 261, 3, 3124053, 4087796, 13508948701, 13088901263, 0⟩, ⟨11, 231, 2, 4087797, 4410000, 88511393709, 88253126550, 0⟩]
private def mask_g9_2_24 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (370230, 53609304, 19654908, 9177434014)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_24 : checkProfileCanon true 24 9 2 ivs_g9_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_24) (mask := mask_g9_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_24_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_25_11 : statsWU 249 82 40 = (368467, 53168554, 19558845, 9067246514) := by decide +kernel
private def ivs_g9_2_25 : List AQInterval := [⟨11, 265, 3, 3255124, 4228888, 530942629, 111060740, 0⟩, ⟨11, 231, 2, 4228889, 4410000, 73961402301, 73709434341, 0⟩]
private def mask_g9_2_25 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (368467, 53168554, 19558845, 9067246514)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_25 : checkProfileCanon true 25 9 2 ivs_g9_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_25) (mask := mask_g9_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_25_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_26_6 : statsWU 220 64 32 = (205821, 25834710, 8550960, 3874054338) := by decide +kernel
private def ivs_g9_2_26 : List AQInterval := [⟨6, 218, 2, 3386195, 4410000, 43971594093, 43801720572, 0⟩]
private def mask_g9_2_26 (i : Nat) : Bool := (i == 6)
private def pSt_g9_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (205821, 25834710, 8550960, 3874054338)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_26 : checkProfileCanon true 26 9 2 ivs_g9_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_26) (mask := mask_g9_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_6.symm)
    (by intro i hi; unfold mask_g9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_26_6.symm)
    (by decide +kernel)

private theorem hst_g9_2_27_6 : statsWU 219 64 32 = (204732, 25595130, 8504672, 3821346738) := by decide +kernel
private def ivs_g9_2_27 : List AQInterval := [⟨6, 216, 2, 3517266, 4410000, 33697605217, 33534187313, 0⟩]
private def mask_g9_2_27 (i : Nat) : Bool := (i == 6)
private def pSt_g9_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (204732, 25595130, 8504672, 3821346738)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_27 : checkProfileCanon true 27 9 2 ivs_g9_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_27) (mask := mask_g9_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_6.symm)
    (by intro i hi; unfold mask_g9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_27_6.symm)
    (by decide +kernel)

private theorem hst_g9_2_28_6 : statsWU 218 64 32 = (203643, 25356639, 8458384, 3769117209) := by decide +kernel
private def ivs_g9_2_28 : List AQInterval := [⟨6, 216, 2, 3648337, 4410000, 25287610804, 25128080324, 0⟩]
private def mask_g9_2_28 (i : Nat) : Bool := (i == 6)
private def pSt_g9_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (203643, 25356639, 8458384, 3769117209)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_28 : checkProfileCanon true 28 9 2 ivs_g9_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_28) (mask := mask_g9_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_6.symm)
    (by intro i hi; unfold mask_g9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_28_6.symm)
    (by decide +kernel)

private theorem hst_g9_2_29_6 : statsWU 217 64 32 = (202554, 25119237, 8412096, 3717363573) := by decide +kernel
private def ivs_g9_2_29 : List AQInterval := [⟨6, 215, 2, 3779408, 4410000, 15945619200, 15791276319, 0⟩]
private def mask_g9_2_29 (i : Nat) : Bool := (i == 6)
private def pSt_g9_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (202554, 25119237, 8412096, 3717363573)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_29 : checkProfileCanon true 29 9 2 ivs_g9_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_29) (mask := mask_g9_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_6.symm)
    (by intro i hi; unfold mask_g9_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_29_6.symm)
    (by decide +kernel)

private theorem hst_g9_2_30_6 : statsWU 216 64 32 = (201465, 24882924, 8365808, 3666083652) := by decide +kernel
private def ivs_g9_2_30 : List AQInterval := [⟨6, 216, 2, 3910479, 4410000, 16879616400, 16723976520, 0⟩]
private def mask_g9_2_30 (i : Nat) : Bool := (i == 6)
private def pSt_g9_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (201465, 24882924, 8365808, 3666083652)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_30 : checkProfileCanon true 30 9 2 ivs_g9_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_30) (mask := mask_g9_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_6.symm)
    (by intro i hi; unfold mask_g9_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_30_6.symm)
    (by decide +kernel)

private theorem hst_g9_2_31_6 : statsWU 215 64 32 = (200376, 24647700, 8319520, 3615275268) := by decide +kernel
private def ivs_g9_2_31 : List AQInterval := [⟨6, 216, 2, 4041550, 4410000, 8477622000, 8325873117, 0⟩]
private def mask_g9_2_31 (i : Nat) : Bool := (i == 6)
private def pSt_g9_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (200376, 24647700, 8319520, 3615275268)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_31 : checkProfileCanon true 31 9 2 ivs_g9_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_31) (mask := mask_g9_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_6.symm)
    (by intro i hi; unfold mask_g9_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_31_6.symm)
    (by decide +kernel)

private theorem hst_g9_2_32_6 : statsWU 214 64 32 = (199287, 24413565, 8273232, 3564936243) := by decide +kernel
private def ivs_g9_2_32 : List AQInterval := [⟨6, 217, 2, 4172621, 4410000, 1009624800, 860469915, 0⟩]
private def mask_g9_2_32 (i : Nat) : Bool := (i == 6)
private def pSt_g9_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (199287, 24413565, 8273232, 3564936243)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_32 : checkProfileCanon true 32 9 2 ivs_g9_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_32) (mask := mask_g9_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_6.symm)
    (by intro i hi; unfold mask_g9_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_32_6.symm)
    (by decide +kernel)

theorem groupHi_9_2_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 9 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g9_2_7, hpr_g9_2_7⟩
  | 8 => exact ⟨ivs_g9_2_8, hpr_g9_2_8⟩
  | 9 => exact ⟨ivs_g9_2_9, hpr_g9_2_9⟩
  | 10 => exact ⟨ivs_g9_2_10, hpr_g9_2_10⟩
  | 11 => exact ⟨ivs_g9_2_11, hpr_g9_2_11⟩
  | 12 => exact ⟨ivs_g9_2_12, hpr_g9_2_12⟩
  | 13 => exact ⟨ivs_g9_2_13, hpr_g9_2_13⟩
  | 14 => exact ⟨ivs_g9_2_14, hpr_g9_2_14⟩
  | 15 => exact ⟨ivs_g9_2_15, hpr_g9_2_15⟩
  | 16 => exact ⟨ivs_g9_2_16, hpr_g9_2_16⟩
  | 17 => exact ⟨ivs_g9_2_17, hpr_g9_2_17⟩
  | 18 => exact ⟨ivs_g9_2_18, hpr_g9_2_18⟩
  | 19 => exact ⟨ivs_g9_2_19, hpr_g9_2_19⟩
  | 20 => exact ⟨ivs_g9_2_20, hpr_g9_2_20⟩
  | 21 => exact ⟨ivs_g9_2_21, hpr_g9_2_21⟩
  | 22 => exact ⟨ivs_g9_2_22, hpr_g9_2_22⟩
  | 23 => exact ⟨ivs_g9_2_23, hpr_g9_2_23⟩
  | 24 => exact ⟨ivs_g9_2_24, hpr_g9_2_24⟩
  | 25 => exact ⟨ivs_g9_2_25, hpr_g9_2_25⟩
  | 26 => exact ⟨ivs_g9_2_26, hpr_g9_2_26⟩
  | 27 => exact ⟨ivs_g9_2_27, hpr_g9_2_27⟩
  | 28 => exact ⟨ivs_g9_2_28, hpr_g9_2_28⟩
  | 29 => exact ⟨ivs_g9_2_29, hpr_g9_2_29⟩
  | 30 => exact ⟨ivs_g9_2_30, hpr_g9_2_30⟩
  | 31 => exact ⟨ivs_g9_2_31, hpr_g9_2_31⟩
  | 32 => exact ⟨ivs_g9_2_32, hpr_g9_2_32⟩
  | _ + 33 => omega

private def pB_g6_3_6 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1183)) (.node (.leaf 2396) (.leaf 3643))) (.node (.node (.leaf 6065) (.leaf 8548)) (.node (.leaf 11093) (.leaf 14805)))) (.node (.node (.node (.leaf 18604) (.leaf 22492)) (.node (.leaf 27535) (.leaf 32689))) (.node (.node (.leaf 37956) (.leaf 44363)) (.node (.leaf 50902) (.leaf 57575))))) (.node (.node (.node (.node (.leaf 65370) (.leaf 73315)) (.node (.leaf 81412) (.leaf 90610))) (.node (.node (.leaf 99973) (.leaf 109503)) (.node (.leaf 120110) (.leaf 130894)))) (.node (.node (.node (.leaf 141857) (.leaf 153870)) (.node (.leaf 166069) (.leaf 178456))) (.node (.node (.leaf 191863) (.leaf 205462)) (.node (.leaf 219255) (.leaf 234035)))))) (.node (.node (.node (.node (.node (.leaf 249010) (.leaf 264183)) (.node (.leaf 280308) (.leaf 296631))) (.node (.node (.leaf 313154) (.leaf 330595)) (.node (.leaf 348234) (.leaf 366077)))) (.node (.node (.node (.leaf 384800) (.leaf 403724)) (.node (.leaf 422851) (.leaf 442824))) (.node (.node (.leaf 462996) (.leaf 483375)) (.node (.leaf 504561) (.leaf 525949))))) (.node (.node (.node (.node (.leaf 547543) (.leaf 569910)) (.node (.leaf 592477) (.leaf 615254))) (.node (.node (.leaf 638765) (.leaf 662479)) (.node (.leaf 686402) (.leaf 711025)))) (.node (.node (.node (.leaf 735849) (.leaf 760886)) (.node (.leaf 786584) (.leaf 812486))) (.node (.node (.leaf 838600) (.leaf 865341)) (.node (.leaf 892284) (.leaf 919443))))))) (.node (.node (.node (.node (.node (.node (.leaf 947190) (.leaf 975142)) (.node (.leaf 1003309) (.leaf 1032030))) (.node (.node (.leaf 1060954) (.leaf 1090097)) (.node (.leaf 1119755) (.leaf 1149619)))) (.node (.node (.node (.leaf 1179701) (.leaf 1210264)) (.node (.leaf 1241031) (.leaf 1272020))) (.node (.node (.leaf 1303451) (.leaf 1335089)) (.node (.leaf 1366948) (.leaf 1399215))))) (.node (.node (.node (.node (.leaf 1431687) (.leaf 1464384)) (.node (.leaf 1497450) (.leaf 1530724))) (.node (.node (.leaf 1564222) (.leaf 1598055)) (.node (.leaf 1632094) (.leaf 1666361)))) (.node (.node (.node (.leaf 1700924) (.leaf 1735696)) (.node (.leaf 1770695) (.leaf 1805956))) (.node (.node (.leaf 1841424) (.leaf 1877123)) (.node (.leaf 1913045) (.leaf 1949177)))))) (.node (.node (.node (.node (.node (.leaf 1985539) (.leaf 2022090)) (.node (.leaf 2058850) (.leaf 2095807))) (.node (.node (.leaf 2132952) (.leaf 2170273)) (.node (.leaf 2207791) (.leaf 2245464)))) (.node (.node (.node (.leaf 2283313) (.leaf 2321327)) (.node (.leaf 2359496) (.leaf 2397810))) (.node (.node (.leaf 2436259) (.leaf 2474834)) (.node (.leaf 2513526) (.leaf 2552326))))) (.node (.node (.node (.node (.leaf 2591226) (.leaf 2630218)) (.node (.leaf 2669294) (.leaf 2708447))) (.node (.node (.leaf 2747670) (.leaf 2786956)) (.node (.leaf 2826299) (.leaf 2865693)))) (.node (.node (.node (.leaf 2905132) (.leaf 2944611)) (.node (.leaf 2984125) (.leaf 3023669))) (.node (.node (.leaf 3063239) (.leaf 3102831)) (.node (.leaf 3142441) (.leaf 3182066)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3221703) (.leaf 3261349)) (.node (.leaf 3301002) (.leaf 3340660))) (.node (.node (.leaf 3380321) (.leaf 3419984)) (.node (.leaf 3459648) (.leaf 3499312)))) (.node (.node (.node (.leaf 3538976) (.leaf 3578640)) (.node (.leaf 3618304) (.leaf 3657968))) (.node (.node (.leaf 3697632) (.leaf 3737296)) (.node (.leaf 3776960) (.leaf 3816624))))) (.node (.node (.node (.node (.leaf 3856288) (.leaf 3895952)) (.node (.leaf 3935616) (.leaf 3975280))) (.node (.node (.leaf 4014944) (.leaf 4054608)) (.node (.leaf 4094272) (.leaf 4133936)))) (.node (.node (.node (.leaf 4173600) (.leaf 4213264)) (.node (.leaf 4252928) (.leaf 4292592))) (.node (.node (.leaf 4332256) (.leaf 4371920)) (.node (.leaf 4411584) (.leaf 4451248)))))) (.node (.node (.node (.node (.node (.leaf 4490912) (.leaf 4530576)) (.node (.leaf 4570240) (.leaf 4609904))) (.node (.node (.leaf 4649568) (.leaf 4689232)) (.node (.leaf 4728896) (.leaf 4768560)))) (.node (.node (.node (.leaf 4808224) (.leaf 4847888)) (.node (.leaf 4887552) (.leaf 4927216))) (.node (.node (.leaf 4966880) (.leaf 5006544)) (.node (.leaf 5046208) (.leaf 5085872))))) (.node (.node (.node (.node (.leaf 5125536) (.leaf 5165200)) (.node (.leaf 5204864) (.leaf 5244528))) (.node (.node (.leaf 5284192) (.leaf 5323856)) (.node (.leaf 5363520) (.leaf 5403184)))) (.node (.node (.node (.leaf 5442848) (.leaf 5482512)) (.node (.leaf 5522176) (.leaf 5561840))) (.node (.node (.leaf 5601504) (.leaf 5641168)) (.node (.leaf 5680832) (.leaf 5720496))))))) (.node (.node (.node (.node (.node (.node (.leaf 5760160) (.leaf 5799824)) (.node (.leaf 5839488) (.leaf 5879152))) (.node (.node (.leaf 5918816) (.leaf 5958480)) (.node (.leaf 5998144) (.leaf 6037808)))) (.node (.node (.node (.leaf 6077472) (.leaf 6117136)) (.node (.leaf 6156800) (.leaf 6196464))) (.node (.node (.leaf 6236128) (.leaf 6275792)) (.node (.leaf 6315456) (.leaf 6355120))))) (.node (.node (.node (.node (.leaf 6394784) (.leaf 6434448)) (.node (.leaf 6474112) (.leaf 6513776))) (.node (.node (.leaf 6553440) (.leaf 6593104)) (.node (.leaf 6632768) (.leaf 6672432)))) (.node (.node (.node (.leaf 6712096) (.leaf 6751760)) (.node (.leaf 6791424) (.leaf 6831088))) (.node (.node (.leaf 6870752) (.leaf 6910416)) (.node (.leaf 6950080) (.leaf 6989744)))))) (.node (.node (.node (.node (.node (.leaf 7029408) (.leaf 7069072)) (.node (.leaf 7108736) (.leaf 7148400))) (.node (.node (.leaf 7188064) (.leaf 7227728)) (.node (.leaf 7267392) (.leaf 7307056)))) (.node (.node (.node (.leaf 7346720) (.leaf 7386384)) (.node (.leaf 7426048) (.leaf 7465712))) (.node (.node (.leaf 7505376) (.leaf 7545040)) (.node (.leaf 7584704) (.leaf 7624368))))) (.node (.node (.node (.node (.leaf 7664032) (.leaf 7703696)) (.node (.leaf 7743360) (.leaf 7783024))) (.node (.node (.leaf 7822688) (.leaf 7862352)) (.node (.leaf 7902016) (.leaf 7941680)))) (.node (.node (.node (.leaf 7981344) (.leaf 8021008)) (.node (.leaf 8060672) (.leaf 8100336))) (.node (.node (.leaf 8140000) (.leaf 8179664)) (.node (.leaf 8219328) (.leaf 8258992))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 8298656) (.leaf 8338320)) (.node (.leaf 8377984) (.leaf 8417648))) (.node (.node (.leaf 8457312) (.leaf 8496976)) (.node (.leaf 8536640) (.leaf 8576304)))) (.node (.node (.node (.leaf 8615968) (.leaf 8655632)) (.node (.leaf 8695296) (.leaf 8734960))) (.node (.node (.leaf 8774624) (.leaf 8814288)) (.node (.leaf 8853952) (.leaf 8893616))))) (.node (.node (.node (.node (.leaf 8933280) (.leaf 8972944)) (.node (.leaf 9012608) (.leaf 9052272))) (.node (.node (.leaf 9091936) (.leaf 9131600)) (.node (.leaf 9171264) (.leaf 9210928)))) (.node (.node (.node (.leaf 9250592) (.leaf 9290256)) (.node (.leaf 9329920) (.leaf 9369584))) (.node (.node (.leaf 9409248) (.leaf 9448912)) (.node (.leaf 9488576) (.leaf 9528240)))))) (.node (.node (.node (.node (.node (.leaf 9567904) (.leaf 9607568)) (.node (.leaf 9647232) (.leaf 9686896))) (.node (.node (.leaf 9726560) (.leaf 9766224)) (.node (.leaf 9805888) (.leaf 9845552)))) (.node (.node (.node (.leaf 9885216) (.leaf 9924880)) (.node (.leaf 9964544) (.leaf 10004208))) (.node (.node (.leaf 10043872) (.leaf 10083536)) (.node (.leaf 10123200) (.leaf 10162864))))) (.node (.node (.node (.node (.leaf 10202528) (.leaf 10242192)) (.node (.leaf 10281856) (.leaf 10321520))) (.node (.node (.leaf 10361184) (.leaf 10400848)) (.node (.leaf 10440512) (.leaf 10480176)))) (.node (.node (.node (.leaf 10519840) (.leaf 10559504)) (.node (.leaf 10599168) (.leaf 10638832))) (.node (.node (.leaf 10678496) (.leaf 10718160)) (.node (.leaf 10757824) (.leaf 10797488))))))) (.node (.node (.node (.node (.node (.node (.leaf 10837152) (.leaf 10876816)) (.node (.leaf 10916480) (.leaf 10956144))) (.node (.node (.leaf 10995808) (.leaf 11035472)) (.node (.leaf 11075136) (.leaf 11114800)))) (.node (.node (.node (.leaf 11154464) (.leaf 11194128)) (.node (.leaf 11233792) (.leaf 11273456))) (.node (.node (.leaf 11313120) (.leaf 11352784)) (.node (.leaf 11392448) (.leaf 11432112))))) (.node (.node (.node (.node (.leaf 11471776) (.leaf 11511440)) (.node (.leaf 11551104) (.leaf 11590768))) (.node (.node (.leaf 11630432) (.leaf 11670096)) (.node (.leaf 11709760) (.leaf 11749424)))) (.node (.node (.node (.leaf 11789088) (.leaf 11828752)) (.node (.leaf 11868416) (.leaf 11908080))) (.node (.node (.leaf 11947744) (.leaf 11987408)) (.node (.leaf 12027072) (.leaf 12066736)))))) (.node (.node (.node (.node (.node (.leaf 12106400) (.leaf 12146064)) (.node (.leaf 12185728) (.leaf 12225392))) (.node (.node (.leaf 12265056) (.leaf 12304720)) (.node (.leaf 12344384) (.leaf 12384048)))) (.node (.node (.node (.leaf 12423712) (.leaf 12463376)) (.node (.leaf 12503040) (.leaf 12542704))) (.node (.node (.leaf 12582368) (.leaf 12622032)) (.node (.leaf 12661696) (.leaf 12701360))))) (.node (.node (.node (.node (.leaf 12741024) (.leaf 12780688)) (.node (.leaf 12820352) (.leaf 12860016))) (.node (.node (.leaf 12899680) (.leaf 12939344)) (.node (.leaf 12979008) (.leaf 13018672)))) (.node (.node (.node (.leaf 13058336) (.leaf 13098000)) (.node (.leaf 13137664) (.leaf 13177328))) (.node (.node (.leaf 13216992) (.leaf 13256656)) (.node (.leaf 13296320) (.leaf 13335984)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 13375648) (.leaf 13415312)) (.node (.leaf 13454976) (.leaf 13494640))) (.node (.node (.leaf 13534304) (.leaf 13573968)) (.node (.leaf 13613632) (.leaf 13653296)))) (.node (.node (.node (.leaf 13692960) (.leaf 13732624)) (.node (.leaf 13772288) (.leaf 13811952))) (.node (.node (.leaf 13851616) (.leaf 13891280)) (.node (.leaf 13930944) (.leaf 13970608))))) (.node (.node (.node (.node (.leaf 14010272) (.leaf 14049936)) (.node (.leaf 14089600) (.leaf 14129264))) (.node (.node (.leaf 14168928) (.leaf 14208592)) (.node (.leaf 14248256) (.leaf 14287920)))) (.node (.node (.node (.leaf 14327584) (.leaf 14367248)) (.node (.leaf 14406912) (.leaf 14446576))) (.node (.node (.leaf 14486240) (.leaf 14525904)) (.node (.leaf 14565568) (.leaf 14605232)))))) (.node (.node (.node (.node (.node (.leaf 14644896) (.leaf 14684560)) (.node (.leaf 14724224) (.leaf 14763888))) (.node (.node (.leaf 14803552) (.leaf 14843216)) (.node (.leaf 14882880) (.leaf 14922544)))) (.node (.node (.node (.leaf 14962208) (.leaf 15001872)) (.node (.leaf 15041536) (.leaf 15081200))) (.node (.node (.leaf 15120864) (.leaf 15160528)) (.node (.leaf 15200192) (.leaf 15239856))))) (.node (.node (.node (.node (.leaf 15279520) (.leaf 15319184)) (.node (.leaf 15358848) (.leaf 15398512))) (.node (.node (.leaf 15438176) (.leaf 15477840)) (.node (.leaf 15517504) (.leaf 15557168)))) (.node (.node (.node (.leaf 15596832) (.leaf 15636496)) (.node (.leaf 15676160) (.leaf 15715824))) (.node (.node (.leaf 15755488) (.leaf 15795152)) (.node (.leaf 15834816) (.leaf 15874480))))))) (.node (.node (.node (.node (.node (.node (.leaf 15914144) (.leaf 15953808)) (.node (.leaf 15993472) (.leaf 16033136))) (.node (.node (.leaf 16072800) (.leaf 16112464)) (.node (.leaf 16152128) (.leaf 16191792)))) (.node (.node (.node (.leaf 16231456) (.leaf 16271120)) (.node (.leaf 16310784) (.leaf 16350448))) (.node (.node (.leaf 16390112) (.leaf 16429776)) (.node (.leaf 16469440) (.leaf 16509104))))) (.node (.node (.node (.node (.leaf 16548768) (.leaf 16588432)) (.node (.leaf 16628096) (.leaf 16667760))) (.node (.node (.leaf 16707424) (.leaf 16747088)) (.node (.leaf 16786752) (.leaf 16826416)))) (.node (.node (.node (.leaf 16866080) (.leaf 16905744)) (.node (.leaf 16945408) (.leaf 16985072))) (.node (.node (.leaf 17024736) (.leaf 17064400)) (.node (.leaf 17104064) (.leaf 17143728)))))) (.node (.node (.node (.node (.node (.leaf 17183392) (.leaf 17223056)) (.node (.leaf 17262720) (.leaf 17302384))) (.node (.node (.leaf 17342048) (.leaf 17381712)) (.node (.leaf 17421376) (.leaf 17461040)))) (.node (.node (.node (.leaf 17500704) (.leaf 17540368)) (.node (.leaf 17580032) (.leaf 17619696))) (.node (.node (.leaf 17659360) (.leaf 17699024)) (.node (.leaf 17738688) (.leaf 17778352))))) (.node (.node (.node (.node (.leaf 17818016) (.leaf 17857680)) (.node (.leaf 17897344) (.leaf 17937008))) (.node (.node (.leaf 17976672) (.leaf 18016336)) (.node (.leaf 18056000) (.leaf 18095664)))) (.node (.node (.node (.leaf 18135328) (.leaf 18174992)) (.node (.leaf 18214656) (.leaf 18254320))) (.node (.node (.leaf 18293984) (.leaf 18333648)) (.node (.leaf 18373312) (.leaf 18412976))))))))))
private def pT_g6_3_6 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21944)) (.node (.leaf 24528) (.leaf 27331))) (.node (.node (.leaf 30365) (.leaf 33640)) (.node (.leaf 37169) (.leaf 40961)))) (.node (.node (.node (.leaf 45030) (.leaf 49385)) (.node (.leaf 54040) (.leaf 59004))) (.node (.node (.leaf 64291) (.leaf 69910)) (.node (.leaf 75875) (.leaf 82195))))) (.node (.node (.node (.node (.leaf 88884) (.leaf 95951)) (.node (.leaf 103410) (.leaf 111270))) (.node (.node (.leaf 119545) (.leaf 128244)) (.node (.leaf 137381) (.leaf 146965)))) (.node (.node (.node (.leaf 157010) (.leaf 167525)) (.node (.leaf 178524) (.leaf 190016))) (.node (.node (.leaf 202015) (.leaf 214530)) (.node (.leaf 227575) (.leaf 241159))))))) (.node (.node (.node (.node (.node (.node (.leaf 255296) (.leaf 269995)) (.node (.leaf 285270) (.leaf 301130))) (.node (.node (.leaf 317589) (.leaf 334656)) (.node (.leaf 352345) (.leaf 370665)))) (.node (.node (.node (.leaf 389630) (.leaf 409249)) (.node (.leaf 429536) (.leaf 450500))) (.node (.node (.leaf 472155) (.leaf 494510)) (.node (.leaf 517579) (.leaf 541371))))) (.node (.node (.node (.node (.leaf 565900) (.leaf 591175)) (.node (.leaf 617210) (.leaf 644014))) (.node (.node (.leaf 671601) (.leaf 699980)) (.node (.leaf 729165) (.leaf 759165)))) (.node (.node (.node (.leaf 789994) (.leaf 821661)) (.node (.leaf 854180) (.leaf 887560))) (.node (.node (.leaf 921815) (.leaf 956954)) (.node (.leaf 992991) (.leaf 1029935)))))) (.node (.node (.node (.node (.node (.leaf 1067800) (.leaf 1106595)) (.node (.leaf 1146333) (.leaf 1187024))) (.node (.node (.leaf 1228680) (.leaf 1271311)) (.node (.leaf 1314929) (.leaf 1359544)))) (.node (.node (.node (.leaf 1405167) (.leaf 1451809)) (.node (.leaf 1499480) (.leaf 1548190))) (.node (.node (.leaf 1597949) (.leaf 1648766)) (.node (.leaf 1700650) (.leaf 1753610))))) (.node (.node (.node (.node (.leaf 1807654) (.leaf 1862790)) (.node (.leaf 1919026) (.leaf 1976369))) (.node (.node (.leaf 2034826) (.leaf 2094404)) (.node (.leaf 2155109) (.leaf 2216947)))) (.node (.node (.node (.leaf 2279924) (.leaf 2344045)) (.node (.leaf 2409315) (.leaf 2475739))) (.node (.node (.leaf 2543321) (.leaf 2612065)) (.node (.leaf 2681975) (.leaf 2753054)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2825305) (.leaf 2898731)) (.node (.leaf 2973334) (.leaf 3049116))) (.node (.node (.leaf 3126079) (.leaf 3204224)) (.node (.leaf 3283552) (.leaf 3364064)))) (.node (.node (.node (.leaf 3445760) (.leaf 3528640)) (.node (.leaf 3612704) (.leaf 3697952))) (.node (.node (.leaf 3784384) (.leaf 3872000)) (.node (.leaf 3960800) (.leaf 4050784))))) (.node (.node (.node (.node (.leaf 4141952) (.leaf 4234304)) (.node (.leaf 4327840) (.leaf 4422560))) (.node (.node (.leaf 4518464) (.leaf 4615552)) (.node (.leaf 4713824) (.leaf 4813280)))) (.node (.node (.node (.leaf 4913920) (.leaf 5015744)) (.node (.leaf 5118752) (.leaf 5222944))) (.node (.node (.leaf 5328320) (.leaf 5434880)) (.node (.leaf 5542624) (.leaf 5651552)))))) (.node (.node (.node (.node (.node (.leaf 5761664) (.leaf 5872960)) (.node (.leaf 5985440) (.leaf 6099104))) (.node (.node (.leaf 6213952) (.leaf 6329984)) (.node (.leaf 6447200) (.leaf 6565600)))) (.node (.node (.node (.leaf 6685184) (.leaf 6805952)) (.node (.leaf 6927904) (.leaf 7051040))) (.node (.node (.leaf 7175360) (.leaf 7300864)) (.node (.leaf 7427552) (.leaf 7555424))))) (.node (.node (.node (.node (.leaf 7684480) (.leaf 7814720)) (.node (.leaf 7946144) (.leaf 8078752))) (.node (.node (.leaf 8212544) (.leaf 8347520)) (.node (.leaf 8483680) (.leaf 8621024)))) (.node (.node (.node (.leaf 8759552) (.leaf 8899264)) (.node (.leaf 9040160) (.leaf 9182240))) (.node (.node (.leaf 9325504) (.leaf 9469952)) (.node (.leaf 9615584) (.leaf 9762400))))))) (.node (.node (.node (.node (.node (.node (.leaf 9910400) (.leaf 10059584)) (.node (.leaf 10209952) (.leaf 10361504))) (.node (.node (.leaf 10514240) (.leaf 10668160)) (.node (.leaf 10823264) (.leaf 10979552)))) (.node (.node (.node (.leaf 11137024) (.leaf 11295680)) (.node (.leaf 11455520) (.leaf 11616544))) (.node (.node (.leaf 11778752) (.leaf 11942144)) (.node (.leaf 12106720) (.leaf 12272480))))) (.node (.node (.node (.node (.leaf 12439424) (.leaf 12607552)) (.node (.leaf 12776864) (.leaf 12947360))) (.node (.node (.leaf 13119040) (.leaf 13291904)) (.node (.leaf 13465952) (.leaf 13641184)))) (.node (.node (.node (.leaf 13817600) (.leaf 13995200)) (.node (.leaf 14173984) (.leaf 14353952))) (.node (.node (.leaf 14535104) (.leaf 14717440)) (.node (.leaf 14900960) (.leaf 15085664)))))) (.node (.node (.node (.node (.node (.leaf 15271552) (.leaf 15458624)) (.node (.leaf 15646880) (.leaf 15836320))) (.node (.node (.leaf 16026944) (.leaf 16218752)) (.node (.leaf 16411744) (.leaf 16605920)))) (.node (.node (.node (.leaf 16801280) (.leaf 16997824)) (.node (.leaf 17195552) (.leaf 17394464))) (.node (.node (.leaf 17594560) (.leaf 17795840)) (.node (.leaf 17998304) (.leaf 18201952))))) (.node (.node (.node (.node (.leaf 18406784) (.leaf 18612800)) (.node (.leaf 18820000) (.leaf 19028384))) (.node (.node (.leaf 19237952) (.leaf 19448704)) (.node (.leaf 19660640) (.leaf 19873760)))) (.node (.node (.node (.leaf 20088064) (.leaf 20303552)) (.node (.leaf 20520224) (.leaf 20738080))) (.node (.node (.leaf 20957120) (.leaf 21177344)) (.node (.leaf 21398752) (.leaf 21621344))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 21845120) (.leaf 22070080)) (.node (.leaf 22296224) (.leaf 22523552))) (.node (.node (.leaf 22752064) (.leaf 22981760)) (.node (.leaf 23212640) (.leaf 23444704)))) (.node (.node (.node (.leaf 23677952) (.leaf 23912384)) (.node (.leaf 24148000) (.leaf 24384800))) (.node (.node (.leaf 24622784) (.leaf 24861952)) (.node (.leaf 25102304) (.leaf 25343840))))) (.node (.node (.node (.node (.leaf 25586560) (.leaf 25830464)) (.node (.leaf 26075552) (.leaf 26321824))) (.node (.node (.leaf 26569280) (.leaf 26817920)) (.node (.leaf 27067744) (.leaf 27318752)))) (.node (.node (.node (.leaf 27570944) (.leaf 27824320)) (.node (.leaf 28078880) (.leaf 28334624))) (.node (.node (.leaf 28591552) (.leaf 28849664)) (.node (.leaf 29108960) (.leaf 29369440)))))) (.node (.node (.node (.node (.node (.leaf 29631104) (.leaf 29893952)) (.node (.leaf 30157984) (.leaf 30423200))) (.node (.node (.leaf 30689600) (.leaf 30957184)) (.node (.leaf 31225952) (.leaf 31495904)))) (.node (.node (.node (.leaf 31767040) (.leaf 32039360)) (.node (.leaf 32312864) (.leaf 32587552))) (.node (.node (.leaf 32863424) (.leaf 33140480)) (.node (.leaf 33418720) (.leaf 33698144))))) (.node (.node (.node (.node (.leaf 33978752) (.leaf 34260544)) (.node (.leaf 34543520) (.leaf 34827680))) (.node (.node (.leaf 35113024) (.leaf 35399552)) (.node (.leaf 35687264) (.leaf 35976160)))) (.node (.node (.node (.leaf 36266240) (.leaf 36557504)) (.node (.leaf 36849952) (.leaf 37143584))) (.node (.node (.leaf 37438400) (.leaf 37734400)) (.node (.leaf 38031584) (.leaf 38329952))))))) (.node (.node (.node (.node (.node (.node (.leaf 38629504) (.leaf 38930240)) (.node (.leaf 39232160) (.leaf 39535264))) (.node (.node (.leaf 39839552) (.leaf 40145024)) (.node (.leaf 40451680) (.leaf 40759520)))) (.node (.node (.node (.leaf 41068544) (.leaf 41378752)) (.node (.leaf 41690144) (.leaf 42002720))) (.node (.node (.leaf 42316480) (.leaf 42631424)) (.node (.leaf 42947552) (.leaf 43264864))))) (.node (.node (.node (.node (.leaf 43583360) (.leaf 43903040)) (.node (.leaf 44223904) (.leaf 44545952))) (.node (.node (.leaf 44869184) (.leaf 45193600)) (.node (.leaf 45519200) (.leaf 45845984)))) (.node (.node (.node (.leaf 46173952) (.leaf 46503104)) (.node (.leaf 46833440) (.leaf 47164960))) (.node (.node (.leaf 47497664) (.leaf 47831552)) (.node (.leaf 48166624) (.leaf 48502880)))))) (.node (.node (.node (.node (.node (.leaf 48840320) (.leaf 49178944)) (.node (.leaf 49518752) (.leaf 49859744))) (.node (.node (.leaf 50201920) (.leaf 50545280)) (.node (.leaf 50889824) (.leaf 51235552)))) (.node (.node (.node (.leaf 51582464) (.leaf 51930560)) (.node (.leaf 52279840) (.leaf 52630304))) (.node (.node (.leaf 52981952) (.leaf 53334784)) (.node (.leaf 53688800) (.leaf 54044000))))) (.node (.node (.node (.node (.leaf 54400384) (.leaf 54757952)) (.node (.leaf 55116704) (.leaf 55476640))) (.node (.node (.leaf 55837760) (.leaf 56200064)) (.node (.leaf 56563552) (.leaf 56928224)))) (.node (.node (.node (.leaf 57294080) (.leaf 57661120)) (.node (.leaf 58029344) (.leaf 58398752))) (.node (.node (.leaf 58769344) (.leaf 59141120)) (.node (.leaf 59514080) (.leaf 59888224)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 60263552) (.leaf 60640064)) (.node (.leaf 61017760) (.leaf 61396640))) (.node (.node (.leaf 61776704) (.leaf 62157952)) (.node (.leaf 62540384) (.leaf 62924000)))) (.node (.node (.node (.leaf 63308800) (.leaf 63694784)) (.node (.leaf 64081952) (.leaf 64470304))) (.node (.node (.leaf 64859840) (.leaf 65250560)) (.node (.leaf 65642464) (.leaf 66035552))))) (.node (.node (.node (.node (.leaf 66429824) (.leaf 66825280)) (.node (.leaf 67221920) (.leaf 67619744))) (.node (.node (.leaf 68018752) (.leaf 68418944)) (.node (.leaf 68820320) (.leaf 69222880)))) (.node (.node (.node (.leaf 69626624) (.leaf 70031552)) (.node (.leaf 70437664) (.leaf 70844960))) (.node (.node (.leaf 71253440) (.leaf 71663104)) (.node (.leaf 72073952) (.leaf 72485984)))))) (.node (.node (.node (.node (.node (.leaf 72899200) (.leaf 73313600)) (.node (.leaf 73729184) (.leaf 74145952))) (.node (.node (.leaf 74563904) (.leaf 74983040)) (.node (.leaf 75403360) (.leaf 75824864)))) (.node (.node (.node (.leaf 76247552) (.leaf 76671424)) (.node (.leaf 77096480) (.leaf 77522720))) (.node (.node (.leaf 77950144) (.leaf 78378752)) (.node (.leaf 78808544) (.leaf 79239520))))) (.node (.node (.node (.node (.leaf 79671680) (.leaf 80105024)) (.node (.leaf 80539552) (.leaf 80975264))) (.node (.node (.leaf 81412160) (.leaf 81850240)) (.node (.leaf 82289504) (.leaf 82729952)))) (.node (.node (.node (.leaf 83171584) (.leaf 83614400)) (.node (.leaf 84058400) (.leaf 84503584))) (.node (.node (.leaf 84949952) (.leaf 85397504)) (.node (.leaf 85846240) (.leaf 86296160))))))) (.node (.node (.node (.node (.node (.node (.leaf 86747264) (.leaf 87199552)) (.node (.leaf 87653024) (.leaf 88107680))) (.node (.node (.leaf 88563520) (.leaf 89020544)) (.node (.leaf 89478752) (.leaf 89938144)))) (.node (.node (.node (.leaf 90398720) (.leaf 90860480)) (.node (.leaf 91323424) (.leaf 91787552))) (.node (.node (.leaf 92252864) (.leaf 92719360)) (.node (.leaf 93187040) (.leaf 93655904))))) (.node (.node (.node (.node (.leaf 94125952) (.leaf 94597184)) (.node (.leaf 95069600) (.leaf 95543200))) (.node (.node (.leaf 96017984) (.leaf 96493952)) (.node (.leaf 96971104) (.leaf 97449440)))) (.node (.node (.node (.leaf 97928960) (.leaf 98409664)) (.node (.leaf 98891552) (.leaf 99374624))) (.node (.node (.leaf 99858880) (.leaf 100344320)) (.node (.leaf 100830944) (.leaf 101318752)))))) (.node (.node (.node (.node (.node (.leaf 101807744) (.leaf 102297920)) (.node (.leaf 102789280) (.leaf 103281824))) (.node (.node (.leaf 103775552) (.leaf 104270464)) (.node (.leaf 104766560) (.leaf 105263840)))) (.node (.node (.node (.leaf 105762304) (.leaf 106261952)) (.node (.leaf 106762784) (.leaf 107264800))) (.node (.node (.leaf 107768000) (.leaf 108272384)) (.node (.leaf 108777952) (.leaf 109284704))))) (.node (.node (.node (.node (.leaf 109792640) (.leaf 110301760)) (.node (.leaf 110812064) (.leaf 111323552))) (.node (.node (.leaf 111836224) (.leaf 112350080)) (.node (.leaf 112865120) (.leaf 113381344)))) (.node (.node (.node (.leaf 113898752) (.leaf 114417344)) (.node (.leaf 114937120) (.leaf 115458080))) (.node (.node (.leaf 115980224) (.leaf 116503552)) (.node (.leaf 117028064) (.leaf 117553760))))))))))
private theorem hpT_g6_3_6 : buildWUTables 67 31 = (pB_g6_3_6, pT_g6_3_6) := by decide +kernel
private def pB_g6_3_10 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1879)) (.node (.leaf 3796) (.leaf 5757))) (.node (.node (.leaf 9587) (.leaf 13496)) (.node (.leaf 17485) (.leaf 23335)))) (.node (.node (.node (.leaf 29298) (.leaf 35378)) (.node (.leaf 43305) (.leaf 51379))) (.node (.node (.leaf 59602) (.leaf 69657)) (.node (.leaf 79889) (.leaf 90300))))) (.node (.node (.node (.node (.leaf 102525) (.leaf 114954)) (.node (.leaf 127589) (.leaf 142017))) (.node (.node (.leaf 156673) (.leaf 171559)) (.node (.leaf 188214) (.leaf 205118)))) (.node (.node (.node (.leaf 222273) (.leaf 241170)) (.node (.leaf 260334) (.leaf 279767))) (.node (.node (.leaf 300912) (.leaf 322339)) (.node (.leaf 344050) (.leaf 367440)))))) (.node (.node (.node (.node (.node (.leaf 391124) (.leaf 415104)) (.node (.leaf 440727) (.leaf 466653))) (.node (.node (.leaf 492884) (.leaf 520719)) (.node (.leaf 548863) (.leaf 577318)))) (.node (.node (.node (.leaf 607335) (.leaf 637665)) (.node (.leaf 668310) (.leaf 700475))) (.node (.node (.leaf 732955) (.leaf 765755)) (.node (.leaf 800030) (.leaf 834624))))) (.node (.node (.node (.node (.leaf 869539) (.leaf 905887)) (.node (.leaf 942553) (.leaf 979545))) (.node (.node (.leaf 1017922) (.leaf 1056621)) (.node (.leaf 1095644) (.leaf 1136010)))) (.node (.node (.node (.leaf 1176695) (.leaf 1217709)) (.node (.leaf 1260017) (.leaf 1302648))) (.node (.node (.leaf 1345606) (.leaf 1389816)) (.node (.leaf 1434346) (.leaf 1479208))))))) (.node (.node (.node (.node (.node (.node (.leaf 1525273) (.leaf 1571662)) (.node (.leaf 1618381) (.leaf 1666261))) (.node (.node (.leaf 1714462) (.leaf 1762998)) (.node (.leaf 1812646) (.leaf 1862619)))) (.node (.node (.node (.leaf 1912925) (.leaf 1964301)) (.node (.leaf 2015999) (.leaf 2068035))) (.node (.node (.leaf 2121092) (.leaf 2174475)) (.node (.leaf 2228194) (.leaf 2282892))))) (.node (.node (.node (.node (.leaf 2337913) (.leaf 2393275)) (.node (.leaf 2449567) (.leaf 2506186))) (.node (.node (.leaf 2563144) (.leaf 2620990)) (.node (.leaf 2679160) (.leaf 2737674)))) (.node (.node (.node (.leaf 2797027) (.leaf 2856708)) (.node (.leaf 2916731) (.leaf 2977551))) (.node (.node (.leaf 3038696) (.leaf 3100188)) (.node (.leaf 3162428) (.leaf 3224997)))))) (.node (.node (.node (.node (.node (.leaf 3287911) (.leaf 3351531)) (.node (.leaf 3415477) (.leaf 3479773))) (.node (.node (.leaf 3544726) (.leaf 3610009)) (.node (.leaf 3675640) (.leaf 3741886)))) (.node (.node (.node (.leaf 3808459) (.leaf 3875385)) (.node (.leaf 3942877) (.leaf 4010700))) (.node (.node (.leaf 4078874) (.leaf 4147572)) (.node (.leaf 4216598) (.leaf 4285980))))) (.node (.node (.node (.node (.leaf 4355837) (.leaf 4426026)) (.node (.leaf 4496569) (.leaf 4567545))) (.node (.node (.leaf 4638850) (.leaf 4710514)) (.node (.leaf 4782562) (.leaf 4854943)))) (.node (.node (.node (.leaf 4927681) (.leaf 5000761)) (.node (.leaf 5074172) (.leaf 5147898))) (.node (.node (.leaf 5221965) (.leaf 5296321)) (.node (.leaf 5370991) (.leaf 5445961)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 5521219) (.leaf 5596750)) (.node (.leaf 5672581) (.leaf 5748659))) (.node (.node (.leaf 5825010) (.leaf 5901621)) (.node (.leaf 5978479) (.leaf 6055571)))) (.node (.node (.node (.leaf 6132885) (.leaf 6210409)) (.node (.leaf 6288131) (.leaf 6366040))) (.node (.node (.leaf 6444125) (.leaf 6522375)) (.node (.leaf 6600780) (.leaf 6679330))))) (.node (.node (.node (.node (.leaf 6758015) (.leaf 6836826)) (.node (.leaf 6915754) (.leaf 6994790))) (.node (.node (.leaf 7073926) (.leaf 7153154)) (.node (.leaf 7232466) (.leaf 7311855)))) (.node (.node (.node (.leaf 7391314) (.leaf 7470836)) (.node (.leaf 7550415) (.leaf 7630045))) (.node (.node (.leaf 7709720) (.leaf 7789435)) (.node (.leaf 7869185) (.leaf 7948965)))))) (.node (.node (.node (.node (.node (.leaf 8028771) (.leaf 8108599)) (.node (.leaf 8188445) (.leaf 8268306))) (.node (.node (.leaf 8348179) (.leaf 8428061)) (.node (.leaf 8507950) (.leaf 8587844)))) (.node (.node (.node (.leaf 8667741) (.leaf 8747640)) (.node (.leaf 8827540) (.leaf 8907440))) (.node (.node (.leaf 8987340) (.leaf 9067240)) (.node (.leaf 9147140) (.leaf 9227040))))) (.node (.node (.node (.node (.leaf 9306940) (.leaf 9386840)) (.node (.leaf 9466740) (.leaf 9546640))) (.node (.node (.leaf 9626540) (.leaf 9706440)) (.node (.leaf 9786340) (.leaf 9866240)))) (.node (.node (.node (.leaf 9946140) (.leaf 10026040)) (.node (.leaf 10105940) (.leaf 10185840))) (.node (.node (.leaf 10265740) (.leaf 10345640)) (.node (.leaf 10425540) (.leaf 10505440))))))) (.node (.node (.node (.node (.node (.node (.leaf 10585340) (.leaf 10665240)) (.node (.leaf 10745140) (.leaf 10825040))) (.node (.node (.leaf 10904940) (.leaf 10984840)) (.node (.leaf 11064740) (.leaf 11144640)))) (.node (.node (.node (.leaf 11224540) (.leaf 11304440)) (.node (.leaf 11384340) (.leaf 11464240))) (.node (.node (.leaf 11544140) (.leaf 11624040)) (.node (.leaf 11703940) (.leaf 11783840))))) (.node (.node (.node (.node (.leaf 11863740) (.leaf 11943640)) (.node (.leaf 12023540) (.leaf 12103440))) (.node (.node (.leaf 12183340) (.leaf 12263240)) (.node (.leaf 12343140) (.leaf 12423040)))) (.node (.node (.node (.leaf 12502940) (.leaf 12582840)) (.node (.leaf 12662740) (.leaf 12742640))) (.node (.node (.leaf 12822540) (.leaf 12902440)) (.node (.leaf 12982340) (.leaf 13062240)))))) (.node (.node (.node (.node (.node (.leaf 13142140) (.leaf 13222040)) (.node (.leaf 13301940) (.leaf 13381840))) (.node (.node (.leaf 13461740) (.leaf 13541640)) (.node (.leaf 13621540) (.leaf 13701440)))) (.node (.node (.node (.leaf 13781340) (.leaf 13861240)) (.node (.leaf 13941140) (.leaf 14021040))) (.node (.node (.leaf 14100940) (.leaf 14180840)) (.node (.leaf 14260740) (.leaf 14340640))))) (.node (.node (.node (.node (.leaf 14420540) (.leaf 14500440)) (.node (.leaf 14580340) (.leaf 14660240))) (.node (.node (.leaf 14740140) (.leaf 14820040)) (.node (.leaf 14899940) (.leaf 14979840)))) (.node (.node (.node (.leaf 15059740) (.leaf 15139640)) (.node (.leaf 15219540) (.leaf 15299440))) (.node (.node (.leaf 15379340) (.leaf 15459240)) (.node (.leaf 15539140) (.leaf 15619040))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 15698940) (.leaf 15778840)) (.node (.leaf 15858740) (.leaf 15938640))) (.node (.node (.leaf 16018540) (.leaf 16098440)) (.node (.leaf 16178340) (.leaf 16258240)))) (.node (.node (.node (.leaf 16338140) (.leaf 16418040)) (.node (.leaf 16497940) (.leaf 16577840))) (.node (.node (.leaf 16657740) (.leaf 16737640)) (.node (.leaf 16817540) (.leaf 16897440))))) (.node (.node (.node (.node (.leaf 16977340) (.leaf 17057240)) (.node (.leaf 17137140) (.leaf 17217040))) (.node (.node (.leaf 17296940) (.leaf 17376840)) (.node (.leaf 17456740) (.leaf 17536640)))) (.node (.node (.node (.leaf 17616540) (.leaf 17696440)) (.node (.leaf 17776340) (.leaf 17856240))) (.node (.node (.leaf 17936140) (.leaf 18016040)) (.node (.leaf 18095940) (.leaf 18175840)))))) (.node (.node (.node (.node (.node (.leaf 18255740) (.leaf 18335640)) (.node (.leaf 18415540) (.leaf 18495440))) (.node (.node (.leaf 18575340) (.leaf 18655240)) (.node (.leaf 18735140) (.leaf 18815040)))) (.node (.node (.node (.leaf 18894940) (.leaf 18974840)) (.node (.leaf 19054740) (.leaf 19134640))) (.node (.node (.leaf 19214540) (.leaf 19294440)) (.node (.leaf 19374340) (.leaf 19454240))))) (.node (.node (.node (.node (.leaf 19534140) (.leaf 19614040)) (.node (.leaf 19693940) (.leaf 19773840))) (.node (.node (.leaf 19853740) (.leaf 19933640)) (.node (.leaf 20013540) (.leaf 20093440)))) (.node (.node (.node (.leaf 20173340) (.leaf 20253240)) (.node (.leaf 20333140) (.leaf 20413040))) (.node (.node (.leaf 20492940) (.leaf 20572840)) (.node (.leaf 20652740) (.leaf 20732640))))))) (.node (.node (.node (.node (.node (.node (.leaf 20812540) (.leaf 20892440)) (.node (.leaf 20972340) (.leaf 21052240))) (.node (.node (.leaf 21132140) (.leaf 21212040)) (.node (.leaf 21291940) (.leaf 21371840)))) (.node (.node (.node (.leaf 21451740) (.leaf 21531640)) (.node (.leaf 21611540) (.leaf 21691440))) (.node (.node (.leaf 21771340) (.leaf 21851240)) (.node (.leaf 21931140) (.leaf 22011040))))) (.node (.node (.node (.node (.leaf 22090940) (.leaf 22170840)) (.node (.leaf 22250740) (.leaf 22330640))) (.node (.node (.leaf 22410540) (.leaf 22490440)) (.node (.leaf 22570340) (.leaf 22650240)))) (.node (.node (.node (.leaf 22730140) (.leaf 22810040)) (.node (.leaf 22889940) (.leaf 22969840))) (.node (.node (.leaf 23049740) (.leaf 23129640)) (.node (.leaf 23209540) (.leaf 23289440)))))) (.node (.node (.node (.node (.node (.leaf 23369340) (.leaf 23449240)) (.node (.leaf 23529140) (.leaf 23609040))) (.node (.node (.leaf 23688940) (.leaf 23768840)) (.node (.leaf 23848740) (.leaf 23928640)))) (.node (.node (.node (.leaf 24008540) (.leaf 24088440)) (.node (.leaf 24168340) (.leaf 24248240))) (.node (.node (.leaf 24328140) (.leaf 24408040)) (.node (.leaf 24487940) (.leaf 24567840))))) (.node (.node (.node (.node (.leaf 24647740) (.leaf 24727640)) (.node (.leaf 24807540) (.leaf 24887440))) (.node (.node (.leaf 24967340) (.leaf 25047240)) (.node (.leaf 25127140) (.leaf 25207040)))) (.node (.node (.node (.leaf 25286940) (.leaf 25366840)) (.node (.leaf 25446740) (.leaf 25526640))) (.node (.node (.leaf 25606540) (.leaf 25686440)) (.node (.leaf 25766340) (.leaf 25846240)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 25926140) (.leaf 26006040)) (.node (.leaf 26085940) (.leaf 26165840))) (.node (.node (.leaf 26245740) (.leaf 26325640)) (.node (.leaf 26405540) (.leaf 26485440)))) (.node (.node (.node (.leaf 26565340) (.leaf 26645240)) (.node (.leaf 26725140) (.leaf 26805040))) (.node (.node (.leaf 26884940) (.leaf 26964840)) (.node (.leaf 27044740) (.leaf 27124640))))) (.node (.node (.node (.node (.leaf 27204540) (.leaf 27284440)) (.node (.leaf 27364340) (.leaf 27444240))) (.node (.node (.leaf 27524140) (.leaf 27604040)) (.node (.leaf 27683940) (.leaf 27763840)))) (.node (.node (.node (.leaf 27843740) (.leaf 27923640)) (.node (.leaf 28003540) (.leaf 28083440))) (.node (.node (.leaf 28163340) (.leaf 28243240)) (.node (.leaf 28323140) (.leaf 28403040)))))) (.node (.node (.node (.node (.node (.leaf 28482940) (.leaf 28562840)) (.node (.leaf 28642740) (.leaf 28722640))) (.node (.node (.leaf 28802540) (.leaf 28882440)) (.node (.leaf 28962340) (.leaf 29042240)))) (.node (.node (.node (.leaf 29122140) (.leaf 29202040)) (.node (.leaf 29281940) (.leaf 29361840))) (.node (.node (.leaf 29441740) (.leaf 29521640)) (.node (.leaf 29601540) (.leaf 29681440))))) (.node (.node (.node (.node (.leaf 29761340) (.leaf 29841240)) (.node (.leaf 29921140) (.leaf 30001040))) (.node (.node (.leaf 30080940) (.leaf 30160840)) (.node (.leaf 30240740) (.leaf 30320640)))) (.node (.node (.node (.leaf 30400540) (.leaf 30480440)) (.node (.leaf 30560340) (.leaf 30640240))) (.node (.node (.leaf 30720140) (.leaf 30800040)) (.node (.leaf 30879940) (.leaf 30959840))))))) (.node (.node (.node (.node (.node (.node (.leaf 31039740) (.leaf 31119640)) (.node (.leaf 31199540) (.leaf 31279440))) (.node (.node (.leaf 31359340) (.leaf 31439240)) (.node (.leaf 31519140) (.leaf 31599040)))) (.node (.node (.node (.leaf 31678940) (.leaf 31758840)) (.node (.leaf 31838740) (.leaf 31918640))) (.node (.node (.leaf 31998540) (.leaf 32078440)) (.node (.leaf 32158340) (.leaf 32238240))))) (.node (.node (.node (.node (.leaf 32318140) (.leaf 32398040)) (.node (.leaf 32477940) (.leaf 32557840))) (.node (.node (.leaf 32637740) (.leaf 32717640)) (.node (.leaf 32797540) (.leaf 32877440)))) (.node (.node (.node (.leaf 32957340) (.leaf 33037240)) (.node (.leaf 33117140) (.leaf 33197040))) (.node (.node (.leaf 33276940) (.leaf 33356840)) (.node (.leaf 33436740) (.leaf 33516640)))))) (.node (.node (.node (.node (.node (.leaf 33596540) (.leaf 33676440)) (.node (.leaf 33756340) (.leaf 33836240))) (.node (.node (.leaf 33916140) (.leaf 33996040)) (.node (.leaf 34075940) (.leaf 34155840)))) (.node (.node (.node (.leaf 34235740) (.leaf 34315640)) (.node (.leaf 34395540) (.leaf 34475440))) (.node (.node (.leaf 34555340) (.leaf 34635240)) (.node (.leaf 34715140) (.leaf 34795040))))) (.node (.node (.node (.node (.leaf 34874940) (.leaf 34954840)) (.node (.leaf 35034740) (.leaf 35114640))) (.node (.node (.leaf 35194540) (.leaf 35274440)) (.node (.leaf 35354340) (.leaf 35434240)))) (.node (.node (.node (.leaf 35514140) (.leaf 35594040)) (.node (.leaf 35673940) (.leaf 35753840))) (.node (.node (.leaf 35833740) (.leaf 35913640)) (.node (.leaf 35993540) (.leaf 36073440))))))))))
private def pT_g6_3_10 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24531) (.leaf 27339))) (.node (.node (.leaf 30381) (.leaf 33670)) (.node (.leaf 37219) (.leaf 41041)))) (.node (.node (.node (.leaf 45150) (.leaf 49559)) (.node (.leaf 54282) (.leaf 59332))) (.node (.node (.leaf 64724) (.leaf 70470)) (.node (.leaf 76586) (.leaf 83084))))) (.node (.node (.node (.node (.leaf 89980) (.leaf 97286)) (.node (.leaf 105019) (.leaf 113190))) (.node (.node (.leaf 121817) (.leaf 130911)) (.node (.leaf 140490) (.leaf 150565)))) (.node (.node (.node (.leaf 161154) (.leaf 172268)) (.node (.leaf 183925) (.leaf 196136))) (.node (.node (.leaf 208919) (.leaf 222285)) (.node (.leaf 236252) (.leaf 250831))))))) (.node (.node (.node (.node (.node (.node (.leaf 266040) (.leaf 281890)) (.node (.leaf 298399) (.leaf 315578))) (.node (.node (.leaf 333445) (.leaf 352011)) (.node (.leaf 371294) (.leaf 391305)))) (.node (.node (.node (.leaf 412062) (.leaf 433576)) (.node (.leaf 455865) (.leaf 478940))) (.node (.node (.leaf 502819) (.leaf 527513)) (.node (.leaf 553040) (.leaf 579411))))) (.node (.node (.node (.node (.leaf 606644) (.leaf 634750)) (.node (.leaf 663747) (.leaf 693646))) (.node (.node (.leaf 724465) (.leaf 756215)) (.node (.leaf 788914) (.leaf 822573)))) (.node (.node (.node (.leaf 857210) (.leaf 892836)) (.node (.leaf 929469) (.leaf 967120))) (.node (.node (.leaf 1005807) (.leaf 1045541)) (.node (.leaf 1086340) (.leaf 1128215)))))) (.node (.node (.node (.node (.node (.leaf 1171184) (.leaf 1215258)) (.node (.leaf 1260455) (.leaf 1306786))) (.node (.node (.leaf 1354269) (.leaf 1402915)) (.node (.leaf 1452742) (.leaf 1503761)))) (.node (.node (.node (.leaf 1555990) (.leaf 1609440)) (.node (.leaf 1664129) (.leaf 1720068))) (.node (.node (.leaf 1777275) (.leaf 1835761)) (.node (.leaf 1895544) (.leaf 1956635))))) (.node (.node (.node (.node (.leaf 2019052) (.leaf 2082806)) (.node (.leaf 2147915) (.leaf 2214390))) (.node (.node (.leaf 2282249) (.leaf 2351503)) (.node (.leaf 2422170) (.leaf 2494261)))) (.node (.node (.node (.leaf 2567794) (.leaf 2642780)) (.node (.leaf 2719236) (.leaf 2797174))) (.node (.node (.leaf 2876610) (.leaf 2957556)) (.node (.leaf 3040028) (.leaf 3124038)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3209601) (.leaf 3296730)) (.node (.leaf 3385439) (.leaf 3475741))) (.node (.node (.leaf 3567650) (.leaf 3661179)) (.node (.leaf 3756341) (.leaf 3853149)))) (.node (.node (.node (.leaf 3951615) (.leaf 4051751)) (.node (.leaf 4153569) (.leaf 4257080))) (.node (.node (.leaf 4362295) (.leaf 4469225)) (.node (.leaf 4577880) (.leaf 4688270))))) (.node (.node (.node (.node (.leaf 4800405) (.leaf 4914294)) (.node (.leaf 5029946) (.leaf 5147370))) (.node (.node (.leaf 5266574) (.leaf 5387566)) (.node (.leaf 5510354) (.leaf 5634945)))) (.node (.node (.node (.leaf 5761346) (.leaf 5889564)) (.node (.leaf 6019605) (.leaf 6151475))) (.node (.node (.leaf 6285180) (.leaf 6420725)) (.node (.leaf 6558115) (.leaf 6697355)))))) (.node (.node (.node (.node (.node (.leaf 6838449) (.leaf 6981401)) (.node (.leaf 7126215) (.leaf 7272894))) (.node (.node (.leaf 7421441) (.leaf 7571859)) (.node (.leaf 7724150) (.leaf 7878316)))) (.node (.node (.node (.leaf 8034359) (.leaf 8192280)) (.node (.leaf 8352080) (.leaf 8513760))) (.node (.node (.leaf 8677320) (.leaf 8842760)) (.node (.leaf 9010080) (.leaf 9179280))))) (.node (.node (.node (.node (.leaf 9350360) (.leaf 9523320)) (.node (.leaf 9698160) (.leaf 9874880))) (.node (.node (.leaf 10053480) (.leaf 10233960)) (.node (.leaf 10416320) (.leaf 10600560)))) (.node (.node (.node (.leaf 10786680) (.leaf 10974680)) (.node (.leaf 11164560) (.leaf 11356320))) (.node (.node (.leaf 11549960) (.leaf 11745480)) (.node (.leaf 11942880) (.leaf 12142160))))))) (.node (.node (.node (.node (.node (.node (.leaf 12343320) (.leaf 12546360)) (.node (.leaf 12751280) (.leaf 12958080))) (.node (.node (.leaf 13166760) (.leaf 13377320)) (.node (.leaf 13589760) (.leaf 13804080)))) (.node (.node (.node (.leaf 14020280) (.leaf 14238360)) (.node (.leaf 14458320) (.leaf 14680160))) (.node (.node (.leaf 14903880) (.leaf 15129480)) (.node (.leaf 15356960) (.leaf 15586320))))) (.node (.node (.node (.node (.leaf 15817560) (.leaf 16050680)) (.node (.leaf 16285680) (.leaf 16522560))) (.node (.node (.leaf 16761320) (.leaf 17001960)) (.node (.leaf 17244480) (.leaf 17488880)))) (.node (.node (.node (.leaf 17735160) (.leaf 17983320)) (.node (.leaf 18233360) (.leaf 18485280))) (.node (.node (.leaf 18739080) (.leaf 18994760)) (.node (.leaf 19252320) (.leaf 19511760)))))) (.node (.node (.node (.node (.node (.leaf 19773080) (.leaf 20036280)) (.node (.leaf 20301360) (.leaf 20568320))) (.node (.node (.leaf 20837160) (.leaf 21107880)) (.node (.leaf 21380480) (.leaf 21654960)))) (.node (.node (.node (.leaf 21931320) (.leaf 22209560)) (.node (.leaf 22489680) (.leaf 22771680))) (.node (.node (.leaf 23055560) (.leaf 23341320)) (.node (.leaf 23628960) (.leaf 23918480))))) (.node (.node (.node (.node (.leaf 24209880) (.leaf 24503160)) (.node (.leaf 24798320) (.leaf 25095360))) (.node (.node (.leaf 25394280) (.leaf 25695080)) (.node (.leaf 25997760) (.leaf 26302320)))) (.node (.node (.node (.leaf 26608760) (.leaf 26917080)) (.node (.leaf 27227280) (.leaf 27539360))) (.node (.node (.leaf 27853320) (.leaf 28169160)) (.node (.leaf 28486880) (.leaf 28806480))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 29127960) (.leaf 29451320)) (.node (.leaf 29776560) (.leaf 30103680))) (.node (.node (.leaf 30432680) (.leaf 30763560)) (.node (.leaf 31096320) (.leaf 31430960)))) (.node (.node (.node (.leaf 31767480) (.leaf 32105880)) (.node (.leaf 32446160) (.leaf 32788320))) (.node (.node (.leaf 33132360) (.leaf 33478280)) (.node (.leaf 33826080) (.leaf 34175760))))) (.node (.node (.node (.node (.leaf 34527320) (.leaf 34880760)) (.node (.leaf 35236080) (.leaf 35593280))) (.node (.node (.leaf 35952360) (.leaf 36313320)) (.node (.leaf 36676160) (.leaf 37040880)))) (.node (.node (.node (.leaf 37407480) (.leaf 37775960)) (.node (.leaf 38146320) (.leaf 38518560))) (.node (.node (.leaf 38892680) (.leaf 39268680)) (.node (.leaf 39646560) (.leaf 40026320)))))) (.node (.node (.node (.node (.node (.leaf 40407960) (.leaf 40791480)) (.node (.leaf 41176880) (.leaf 41564160))) (.node (.node (.leaf 41953320) (.leaf 42344360)) (.node (.leaf 42737280) (.leaf 43132080)))) (.node (.node (.node (.leaf 43528760) (.leaf 43927320)) (.node (.leaf 44327760) (.leaf 44730080))) (.node (.node (.leaf 45134280) (.leaf 45540360)) (.node (.leaf 45948320) (.leaf 46358160))))) (.node (.node (.node (.node (.leaf 46769880) (.leaf 47183480)) (.node (.leaf 47598960) (.leaf 48016320))) (.node (.node (.leaf 48435560) (.leaf 48856680)) (.node (.leaf 49279680) (.leaf 49704560)))) (.node (.node (.node (.leaf 50131320) (.leaf 50559960)) (.node (.leaf 50990480) (.leaf 51422880))) (.node (.node (.leaf 51857160) (.leaf 52293320)) (.node (.leaf 52731360) (.leaf 53171280))))))) (.node (.node (.node (.node (.node (.node (.leaf 53613080) (.leaf 54056760)) (.node (.leaf 54502320) (.leaf 54949760))) (.node (.node (.leaf 55399080) (.leaf 55850280)) (.node (.leaf 56303360) (.leaf 56758320)))) (.node (.node (.node (.leaf 57215160) (.leaf 57673880)) (.node (.leaf 58134480) (.leaf 58596960))) (.node (.node (.leaf 59061320) (.leaf 59527560)) (.node (.leaf 59995680) (.leaf 60465680))))) (.node (.node (.node (.node (.leaf 60937560) (.leaf 61411320)) (.node (.leaf 61886960) (.leaf 62364480))) (.node (.node (.leaf 62843880) (.leaf 63325160)) (.node (.leaf 63808320) (.leaf 64293360)))) (.node (.node (.node (.leaf 64780280) (.leaf 65269080)) (.node (.leaf 65759760) (.leaf 66252320))) (.node (.node (.leaf 66746760) (.leaf 67243080)) (.node (.leaf 67741280) (.leaf 68241360)))))) (.node (.node (.node (.node (.node (.leaf 68743320) (.leaf 69247160)) (.node (.leaf 69752880) (.leaf 70260480))) (.node (.node (.leaf 70769960) (.leaf 71281320)) (.node (.leaf 71794560) (.leaf 72309680)))) (.node (.node (.node (.leaf 72826680) (.leaf 73345560)) (.node (.leaf 73866320) (.leaf 74388960))) (.node (.node (.leaf 74913480) (.leaf 75439880)) (.node (.leaf 75968160) (.leaf 76498320))))) (.node (.node (.node (.node (.leaf 77030360) (.leaf 77564280)) (.node (.leaf 78100080) (.leaf 78637760))) (.node (.node (.leaf 79177320) (.leaf 79718760)) (.node (.leaf 80262080) (.leaf 80807280)))) (.node (.node (.node (.leaf 81354360) (.leaf 81903320)) (.node (.leaf 82454160) (.leaf 83006880))) (.node (.node (.leaf 83561480) (.leaf 84117960)) (.node (.leaf 84676320) (.leaf 85236560)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 85798680) (.leaf 86362680)) (.node (.leaf 86928560) (.leaf 87496320))) (.node (.node (.leaf 88065960) (.leaf 88637480)) (.node (.leaf 89210880) (.leaf 89786160)))) (.node (.node (.node (.leaf 90363320) (.leaf 90942360)) (.node (.leaf 91523280) (.leaf 92106080))) (.node (.node (.leaf 92690760) (.leaf 93277320)) (.node (.leaf 93865760) (.leaf 94456080))))) (.node (.node (.node (.node (.leaf 95048280) (.leaf 95642360)) (.node (.leaf 96238320) (.leaf 96836160))) (.node (.node (.leaf 97435880) (.leaf 98037480)) (.node (.leaf 98640960) (.leaf 99246320)))) (.node (.node (.node (.leaf 99853560) (.leaf 100462680)) (.node (.leaf 101073680) (.leaf 101686560))) (.node (.node (.leaf 102301320) (.leaf 102917960)) (.node (.leaf 103536480) (.leaf 104156880)))))) (.node (.node (.node (.node (.node (.leaf 104779160) (.leaf 105403320)) (.node (.leaf 106029360) (.leaf 106657280))) (.node (.node (.leaf 107287080) (.leaf 107918760)) (.node (.leaf 108552320) (.leaf 109187760)))) (.node (.node (.node (.leaf 109825080) (.leaf 110464280)) (.node (.leaf 111105360) (.leaf 111748320))) (.node (.node (.leaf 112393160) (.leaf 113039880)) (.node (.leaf 113688480) (.leaf 114338960))))) (.node (.node (.node (.node (.leaf 114991320) (.leaf 115645560)) (.node (.leaf 116301680) (.leaf 116959680))) (.node (.node (.leaf 117619560) (.leaf 118281320)) (.node (.leaf 118944960) (.leaf 119610480)))) (.node (.node (.node (.leaf 120277880) (.leaf 120947160)) (.node (.leaf 121618320) (.leaf 122291360))) (.node (.node (.leaf 122966280) (.leaf 123643080)) (.node (.leaf 124321760) (.leaf 125002320))))))) (.node (.node (.node (.node (.node (.node (.leaf 125684760) (.leaf 126369080)) (.node (.leaf 127055280) (.leaf 127743360))) (.node (.node (.leaf 128433320) (.leaf 129125160)) (.node (.leaf 129818880) (.leaf 130514480)))) (.node (.node (.node (.leaf 131211960) (.leaf 131911320)) (.node (.leaf 132612560) (.leaf 133315680))) (.node (.node (.leaf 134020680) (.leaf 134727560)) (.node (.leaf 135436320) (.leaf 136146960))))) (.node (.node (.node (.node (.leaf 136859480) (.leaf 137573880)) (.node (.leaf 138290160) (.leaf 139008320))) (.node (.node (.leaf 139728360) (.leaf 140450280)) (.node (.leaf 141174080) (.leaf 141899760)))) (.node (.node (.node (.leaf 142627320) (.leaf 143356760)) (.node (.leaf 144088080) (.leaf 144821280))) (.node (.node (.leaf 145556360) (.leaf 146293320)) (.node (.leaf 147032160) (.leaf 147772880)))))) (.node (.node (.node (.node (.node (.leaf 148515480) (.leaf 149259960)) (.node (.leaf 150006320) (.leaf 150754560))) (.node (.node (.leaf 151504680) (.leaf 152256680)) (.node (.leaf 153010560) (.leaf 153766320)))) (.node (.node (.node (.leaf 154523960) (.leaf 155283480)) (.node (.leaf 156044880) (.leaf 156808160))) (.node (.node (.leaf 157573320) (.leaf 158340360)) (.node (.leaf 159109280) (.leaf 159880080))))) (.node (.node (.node (.node (.leaf 160652760) (.leaf 161427320)) (.node (.leaf 162203760) (.leaf 162982080))) (.node (.node (.leaf 163762280) (.leaf 164544360)) (.node (.leaf 165328320) (.leaf 166114160)))) (.node (.node (.node (.leaf 166901880) (.leaf 167691480)) (.node (.leaf 168482960) (.leaf 169276320))) (.node (.node (.leaf 170071560) (.leaf 170868680)) (.node (.leaf 171667680) (.leaf 172468560))))))))))
private theorem hpT_g6_3_10 : buildWUTables 85 39 = (pB_g6_3_10, pT_g6_3_10) := by decide +kernel
private def pTbl_g6_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 6 => (pB_g6_3_6, pT_g6_3_6)
  | 10 => (pB_g6_3_10, pT_g6_3_10)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_3_3_6 : statsWU 243 67 31 = (249232, 34338368, 10827968, 5676075280) := by decide +kernel
private def ivs_g6_3_3 : List AQInterval := [⟨6, 205, 5, 382386, 1189216, 42292907090, 41850626461, 0⟩, ⟨6, 196, 3, 1189217, 2120396, 117503409920, 117245823616, 0⟩, ⟨6, 146, 0, 2120397, 4410000, 0, 0, 0⟩]
private def mask_g6_3_3 (i : Nat) : Bool := (i == 6)
private def pSt_g6_3_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (249232, 34338368, 10827968, 5676075280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_3 : checkProfileCanon true 3 6 3 ivs_g6_3_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_3) (mask := mask_g6_3_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_6.symm)
    (by intro i hi; unfold mask_g6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_3_6.symm)
    (by decide +kernel)

private theorem hst_g6_3_4_6 : statsWU 242 67 31 = (248048, 34050656, 10775408, 5606161264) := by decide +kernel
private def ivs_g6_3_4 : List AQInterval := [⟨6, 202, 5, 513457, 1077548, 40608927135, 40174938645, 0⟩, ⟨6, 204, 4, 1077549, 1835499, 49563204862, 49237696622, 0⟩, ⟨6, 159, 0, 1835500, 4410000, 0, 0, 0⟩]
private def mask_g6_3_4 (i : Nat) : Bool := (i == 6)
private def pSt_g6_3_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (248048, 34050656, 10775408, 5606161264)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_4 : checkProfileCanon true 4 6 3 ivs_g6_3_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_4) (mask := mask_g6_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_6.symm)
    (by intro i hi; unfold mask_g6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_4_6.symm)
    (by decide +kernel)

private theorem hst_g6_3_5_6 : statsWU 241 67 31 = (246864, 33764128, 10722848, 5536821488) := by decide +kernel
private def ivs_g6_3_5 : List AQInterval := [⟨6, 207, 5, 644528, 1252545, 26400927135, 25969758933, 0⟩, ⟨6, 210, 4, 1252546, 2017274, 54073171636, 53733577439, 0⟩, ⟨6, 159, 0, 2017275, 4410000, 0, 0, 0⟩]
private def mask_g6_3_5 (i : Nat) : Bool := (i == 6)
private def pSt_g6_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (246864, 33764128, 10722848, 5536821488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_5 : checkProfileCanon true 5 6 3 ivs_g6_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_5) (mask := mask_g6_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_6.symm)
    (by intro i hi; unfold mask_g6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_5_6.symm)
    (by decide +kernel)

private theorem hst_g6_3_6_6 : statsWU 240 67 31 = (245680, 33478784, 10670288, 5468053584) := by decide +kernel
private def ivs_g6_3_6 : List AQInterval := [⟨6, 211, 5, 775599, 1401977, 11814933879, 11389338366, 0⟩, ⟨6, 214, 4, 1401978, 2200764, 42233171636, 41895927679, 0⟩, ⟨6, 158, 0, 2200765, 4410000, 0, 0, 0⟩]
private def mask_g6_3_6 (i : Nat) : Bool := (i == 6)
private def pSt_g6_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (245680, 33478784, 10670288, 5468053584)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_6 : checkProfileCanon true 6 6 3 ivs_g6_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_6) (mask := mask_g6_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_6.symm)
    (by intro i hi; unfold mask_g6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_6_6.symm)
    (by decide +kernel)

private theorem hst_g6_3_7_6 : statsWU 239 67 31 = (244496, 33194624, 10617728, 5399855184) := by decide +kernel
private def ivs_g6_3_7 : List AQInterval := [⟨6, 213, 5, 906670, 1460743, 0, 0, 0⟩, ⟨6, 216, 4, 1460744, 2316635, 28817182659, 28486977909, 0⟩, ⟨6, 161, 0, 2316636, 4410000, 273504000000, 273449709456, 0⟩]
private def mask_g6_3_7 (i : Nat) : Bool := (i == 6)
private def pSt_g6_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (244496, 33194624, 10617728, 5399855184)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_7 : checkProfileCanon true 7 6 3 ivs_g6_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_7) (mask := mask_g6_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_6.symm)
    (by intro i hi; unfold mask_g6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_7_6.symm)
    (by decide +kernel)

private theorem hst_g6_3_8_6 : statsWU 238 67 31 = (243312, 32911648, 10565168, 5332223920) := by decide +kernel
private def ivs_g6_3_8 : List AQInterval := [⟨6, 213, 5, 1037741, 1300455, 0, 0, 0⟩, ⟨6, 211, 4, 1300456, 2035279, 39861188192, 39530987809, 0⟩, ⟨6, 197, 2, 2035280, 3595434, 147169613601, 146986999953, 0⟩, ⟨6, 137, 0, 3595435, 4410000, 0, 0, 0⟩]
private def mask_g6_3_8 (i : Nat) : Bool := (i == 6)
private def pSt_g6_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (243312, 32911648, 10565168, 5332223920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_8 : checkProfileCanon true 8 6 3 ivs_g6_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_8) (mask := mask_g6_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_6.symm)
    (by intro i hi; unfold mask_g6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_8_6.symm)
    (by decide +kernel)

private theorem hst_g6_3_9_6 : statsWU 237 67 31 = (242128, 32629856, 10512608, 5265157424) := by decide +kernel
private def ivs_g6_3_9 : List AQInterval := [⟨6, 217, 5, 1168812, 1274157, 0, 0, 0⟩, ⟨6, 212, 4, 1274158, 2029185, 40547182659, 40214649504, 0⟩, ⟨6, 212, 3, 2029186, 3018905, 71245405735, 70995340199, 0⟩, ⟨6, 149, 0, 3018906, 4410000, 0, 0, 0⟩]
private def mask_g6_3_9 (i : Nat) : Bool := (i == 6)
private def pSt_g6_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (242128, 32629856, 10512608, 5265157424)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_9 : checkProfileCanon true 9 6 3 ivs_g6_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_9) (mask := mask_g6_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_6.symm)
    (by intro i hi; unfold mask_g6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_9_6.symm)
    (by decide +kernel)

private theorem hst_g6_3_10_6 : statsWU 236 67 31 = (240944, 32349248, 10460048, 5198653328) := by decide +kernel
private def ivs_g6_3_10 : List AQInterval := [⟨6, 216, 4, 1299883, 2095380, 43321160680, 42979351223, 0⟩, ⟨6, 213, 3, 2095381, 3019753, 72359401556, 72107455828, 0⟩, ⟨6, 154, 0, 3019754, 4410000, 0, 0, 0⟩]
private def mask_g6_3_10 (i : Nat) : Bool := (i == 6)
private def pSt_g6_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (240944, 32349248, 10460048, 5198653328)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_10 : checkProfileCanon true 10 6 3 ivs_g6_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_10) (mask := mask_g6_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_6.symm)
    (by intro i hi; unfold mask_g6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_10_6.symm)
    (by decide +kernel)

private theorem hst_g6_3_11_6 : statsWU 235 67 31 = (239760, 32069824, 10407488, 5132709264) := by decide +kernel
private def ivs_g6_3_11 : List AQInterval := [⟨6, 217, 4, 1430954, 2017636, 43777155230, 43433091607, 0⟩, ⟨6, 229, 4, 2017637, 2784180, 0, 0, 0⟩, ⟨6, 166, 0, 2784181, 4410000, 278240000000, 278184769360, 0⟩]
private def mask_g6_3_11 (i : Nat) : Bool := (i == 6)
private def pSt_g6_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (239760, 32069824, 10407488, 5132709264)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_11 : checkProfileCanon true 11 6 3 ivs_g6_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_11) (mask := mask_g6_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_6.symm)
    (by intro i hi; unfold mask_g6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_11_6.symm)
    (by decide +kernel)

private theorem hst_g6_3_12_6 : statsWU 234 67 31 = (238576, 31791584, 10354928, 5067322864) := by decide +kernel
private def ivs_g6_3_12 : List AQInterval := [⟨6, 221, 4, 1562025, 2213285, 31937155230, 31595441847, 0⟩, ⟨6, 214, 3, 2213286, 3081223, 60671409920, 60425104768, 0⟩, ⟨6, 162, 0, 3081224, 4410000, 264032000000, 263979589648, 0⟩]
private def mask_g6_3_12 (i : Nat) : Bool := (i == 6)
private def pSt_g6_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (238576, 31791584, 10354928, 5067322864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_12 : checkProfileCanon true 12 6 3 ivs_g6_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_12) (mask := mask_g6_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_6.symm)
    (by intro i hi; unfold mask_g6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_12_6.symm)
    (by decide +kernel)

private theorem hst_g6_3_13_6 : statsWU 233 67 31 = (237392, 31514528, 10302368, 5002491760) := by decide +kernel
private def ivs_g6_3_13 : List AQInterval := [⟨6, 225, 4, 1693096, 2383403, 20097155230, 19757792087, 0⟩, ⟨6, 219, 3, 2383404, 3369549, 53415401556, 53167216212, 0⟩, ⟨6, 159, 0, 3369550, 4410000, 254560000000, 254509469840, 0⟩]
private def mask_g6_3_13 (i : Nat) : Bool := (i == 6)
private def pSt_g6_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (237392, 31514528, 10302368, 5002491760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_13 : checkProfileCanon true 13 6 3 ivs_g6_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_13) (mask := mask_g6_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_6.symm)
    (by intro i hi; unfold mask_g6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_13_6.symm)
    (by decide +kernel)

private theorem hst_g6_3_14_6 : statsWU 232 67 31 = (236208, 31238656, 10249808, 4938213584) := by decide +kernel
private def ivs_g6_3_14 : List AQInterval := [⟨6, 228, 4, 1824167, 2534280, 7579160680, 7244446010, 0⟩, ⟨6, 223, 3, 2534281, 3600363, 45069397384, 44821212437, 0⟩, ⟨6, 158, 0, 3600364, 4410000, 0, 0, 0⟩]
private def mask_g6_3_14 (i : Nat) : Bool := (i == 6)
private def pSt_g6_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (236208, 31238656, 10249808, 4938213584)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_14 : checkProfileCanon true 14 6 3 ivs_g6_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_14) (mask := mask_g6_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_6.symm)
    (by intro i hi; unfold mask_g6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_14_6.symm)
    (by decide +kernel)

private theorem hst_g6_3_15_6 : statsWU 231 67 31 = (235024, 30963968, 10197248, 4874485968) := by decide +kernel
private def ivs_g6_3_15 : List AQInterval := [⟨6, 225, 4, 1955238, 2371834, 5387177140, 5059432202, 0⟩, ⟨6, 216, 3, 2371835, 3151234, 50107414110, 49864869342, 0⟩, ⟨6, 208, 2, 3151235, 4410000, 103039616400, 102866873760, 0⟩]
private def mask_g6_3_15 (i : Nat) : Bool := (i == 6)
private def pSt_g6_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (235024, 30963968, 10197248, 4874485968)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_15 : checkProfileCanon true 15 6 3 ivs_g6_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_15) (mask := mask_g6_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_6.symm)
    (by intro i hi; unfold mask_g6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_15_6.symm)
    (by decide +kernel)

private theorem hst_g6_3_16_6 : statsWU 230 67 31 = (233840, 30690464, 10144688, 4811306544) := by decide +kernel
private theorem hst_g6_3_16_10 : statsWU 226 85 39 = (346860, 46267740, 18942120, 7210333920) := by decide +kernel
private def ivs_g6_3_16 : List AQInterval := [⟨6, 229, 4, 2086309, 2302693, 0, 0, 0⟩, ⟨10, 231, 4, 2302694, 2981648, 39302837351, 38833463854, 0⟩, ⟨10, 230, 3, 2981649, 4240312, 90305130985, 89942206289, 0⟩, ⟨10, 145, 0, 4240313, 4410000, 0, 0, 0⟩]
private def mask_g6_3_16 (i : Nat) : Bool := (i == 6) || ((i == 10))
private def pSt_g6_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (233840, 30690464, 10144688, 4811306544)
  | 10 => (346860, 46267740, 18942120, 7210333920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_16 : checkProfileCanon true 16 6 3 ivs_g6_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_16) (mask := mask_g6_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_6.symm | inr hi => subst hi; exact hpT_g6_3_10.symm)
    (by intro i hi; unfold mask_g6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_16_6.symm | inr hi => subst hi; exact hst_g6_3_16_10.symm)
    (by decide +kernel)

private theorem hst_g6_3_17_10 : statsWU 225 85 39 = (344980, 45842860, 18836220, 7114311040) := by decide +kernel
private def ivs_g6_3_17 : List AQInterval := [⟨10, 231, 4, 2217380, 2927462, 37850837351, 37381752076, 0⟩, ⟨10, 228, 3, 2927463, 4135155, 84993142985, 84636036721, 0⟩, ⟨10, 152, 0, 4135156, 4410000, 0, 0, 0⟩]
private def mask_g6_3_17 (i : Nat) : Bool := (i == 10)
private def pSt_g6_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (344980, 45842860, 18836220, 7114311040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_17 : checkProfileCanon true 17 6 3 ivs_g6_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_17) (mask := mask_g6_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_10.symm)
    (by intro i hi; unfold mask_g6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_17_10.symm)
    (by decide +kernel)

private theorem hst_g6_3_18_10 : statsWU 224 85 39 = (343100, 45419860, 18730320, 7019136040) := by decide +kernel
private def ivs_g6_3_18 : List AQInterval := [⟨10, 239, 4, 2348451, 3225779, 24602805948, 24123883410, 0⟩, ⟨10, 234, 3, 3225780, 4410000, 76661125031, 76298544931, 0⟩]
private def mask_g6_3_18 (i : Nat) : Bool := (i == 10)
private def pSt_g6_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (343100, 45419860, 18730320, 7019136040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_18 : checkProfileCanon true 18 6 3 ivs_g6_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_18) (mask := mask_g6_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_10.symm)
    (by intro i hi; unfold mask_g6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_18_10.symm)
    (by decide +kernel)

private theorem hst_g6_3_19_10 : statsWU 223 85 39 = (341220, 44998740, 18624420, 6924805160) := by decide +kernel
private def ivs_g6_3_19 : List AQInterval := [⟨10, 239, 4, 2479522, 3123740, 22616805948, 22138277631, 0⟩, ⟨10, 233, 3, 3123741, 4378418, 73529130985, 73169536325, 0⟩, ⟨10, 153, 0, 4378419, 4410000, 325320000000, 325255423980, 0⟩]
private def mask_g6_3_19 (i : Nat) : Bool := (i == 10)
private def pSt_g6_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (341220, 44998740, 18624420, 6924805160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_19 : checkProfileCanon true 19 6 3 ivs_g6_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_19) (mask := mask_g6_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_10.symm)
    (by intro i hi; unfold mask_g6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_19_10.symm)
    (by decide +kernel)

private theorem hst_g6_3_20_10 : statsWU 222 85 39 = (339340, 44579500, 18518520, 6831314640) := by decide +kernel
private def ivs_g6_3_20 : List AQInterval := [⟨10, 243, 4, 2610593, 3322026, 3816805948, 3342009431, 0⟩, ⟨10, 233, 3, 3322027, 4410000, 51961149029, 51612999085, 0⟩]
private def mask_g6_3_20 (i : Nat) : Bool := (i == 10)
private def pSt_g6_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (339340, 44579500, 18518520, 6831314640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_20 : checkProfileCanon true 20 6 3 ivs_g6_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_20) (mask := mask_g6_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_10.symm)
    (by intro i hi; unfold mask_g6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_20_10.symm)
    (by decide +kernel)

private theorem hst_g6_3_21_10 : statsWU 221 85 39 = (337460, 44162140, 18412620, 6738660720) := by decide +kernel
private def ivs_g6_3_21 : List AQInterval := [⟨10, 242, 4, 2741664, 3075457, 0, 0, 0⟩, ⟨10, 231, 3, 3075458, 4241638, 67449142985, 67095519205, 0⟩, ⟨10, 164, 0, 4241639, 4410000, 370338000000, 370264487907, 0⟩]
private def mask_g6_3_21 (i : Nat) : Bool := (i == 10)
private def pSt_g6_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (337460, 44162140, 18412620, 6738660720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_21 : checkProfileCanon true 21 6 3 ivs_g6_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_21) (mask := mask_g6_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_10.symm)
    (by intro i hi; unfold mask_g6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_21_10.symm)
    (by decide +kernel)

private theorem hst_g6_3_22_10 : statsWU 220 85 39 = (335580, 43746660, 18306720, 6646839640) := by decide +kernel
private def ivs_g6_3_22 : List AQInterval := [⟨10, 246, 4, 2872735, 2994959, 0, 0, 0⟩, ⟨10, 229, 3, 2994960, 4013809, 82359136970, 82000165600, 0⟩, ⟨10, 203, 2, 4013810, 4410000, 83009514166, 82800160583, 0⟩]
private def mask_g6_3_22 (i : Nat) : Bool := (i == 10)
private def pSt_g6_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (335580, 43746660, 18306720, 6646839640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_22 : checkProfileCanon true 22 6 3 ivs_g6_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_22) (mask := mask_g6_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_10.symm)
    (by intro i hi; unfold mask_g6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_22_10.symm)
    (by decide +kernel)

private theorem hst_g6_3_23_10 : statsWU 219 85 39 = (333700, 43333060, 18200820, 6555847640) := by decide +kernel
private def ivs_g6_3_23 : List AQInterval := [⟨10, 230, 3, 3003806, 4012813, 82947130985, 82585666852, 0⟩, ⟨10, 204, 2, 4012814, 4410000, 85725509893, 85513920803, 0⟩]
private def mask_g6_3_23 (i : Nat) : Bool := (i == 10)
private def pSt_g6_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (333700, 43333060, 18200820, 6555847640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_23 : checkProfileCanon true 23 6 3 ivs_g6_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_23) (mask := mask_g6_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_10.symm)
    (by intro i hi; unfold mask_g6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_23_10.symm)
    (by decide +kernel)

private theorem hst_g6_3_24_10 : statsWU 218 85 39 = (331820, 42921340, 18094920, 6465680960) := by decide +kernel
private def ivs_g6_3_24 : List AQInterval := [⟨10, 237, 3, 3134877, 4359064, 74833107365, 74463876721, 0⟩, ⟨10, 189, 1, 4359065, 4410000, 223347743260, 223201482902, 0⟩]
private def mask_g6_3_24 (i : Nat) : Bool := (i == 10)
private def pSt_g6_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (331820, 42921340, 18094920, 6465680960)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_24 : checkProfileCanon true 24 6 3 ivs_g6_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_24) (mask := mask_g6_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_10.symm)
    (by intro i hi; unfold mask_g6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_24_10.symm)
    (by decide +kernel)

private theorem hst_g6_3_25_10 : statsWU 217 85 39 = (329940, 42511500, 17989020, 6376335840) := by decide +kernel
private def ivs_g6_3_25 : List AQInterval := [⟨10, 236, 3, 3265948, 4410000, 52867130985, 52511637732, 0⟩]
private def mask_g6_3_25 (i : Nat) : Bool := (i == 10)
private def pSt_g6_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (329940, 42511500, 17989020, 6376335840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_25 : checkProfileCanon true 25 6 3 ivs_g6_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_25) (mask := mask_g6_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_10.symm)
    (by intro i hi; unfold mask_g6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_25_10.symm)
    (by decide +kernel)

private theorem hst_g6_3_26_10 : statsWU 216 85 39 = (328060, 42103540, 17883120, 6287808520) := by decide +kernel
private def ivs_g6_3_26 : List AQInterval := [⟨10, 237, 3, 3397019, 4410000, 53181125031, 52823205711, 0⟩]
private def mask_g6_3_26 (i : Nat) : Bool := (i == 10)
private def pSt_g6_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (328060, 42103540, 17883120, 6287808520)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_26 : checkProfileCanon true 26 6 3 ivs_g6_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_26) (mask := mask_g6_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_10.symm)
    (by intro i hi; unfold mask_g6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_26_10.symm)
    (by decide +kernel)

private theorem hst_g6_3_27_10 : statsWU 215 85 39 = (326180, 41697460, 17777220, 6200095240) := by decide +kernel
private def ivs_g6_3_27 : List AQInterval := [⟨10, 236, 3, 3528090, 4410000, 31277149029, 30933104859, 0⟩]
private def mask_g6_3_27 (i : Nat) : Bool := (i == 10)
private def pSt_g6_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (326180, 41697460, 17777220, 6200095240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_27 : checkProfileCanon true 27 6 3 ivs_g6_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_27) (mask := mask_g6_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_10.symm)
    (by intro i hi; unfold mask_g6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_27_10.symm)
    (by decide +kernel)

private theorem hst_g6_3_28_10 : statsWU 214 85 39 = (324300, 41293260, 17671320, 6113192240) := by decide +kernel
private def ivs_g6_3_28 : List AQInterval := [⟨10, 234, 3, 3659161, 4410000, 7153179649, 6826080233, 0⟩]
private def mask_g6_3_28 (i : Nat) : Bool := (i == 10)
private def pSt_g6_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (324300, 41293260, 17671320, 6113192240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_28 : checkProfileCanon true 28 6 3 ivs_g6_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_28) (mask := mask_g6_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_10.symm)
    (by intro i hi; unfold mask_g6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_28_10.symm)
    (by decide +kernel)

private theorem hst_g6_3_29_10 : statsWU 213 85 39 = (322420, 40890940, 17565420, 6027095760) := by decide +kernel
private def ivs_g6_3_29 : List AQInterval := [⟨10, 235, 3, 3790232, 4410000, 0, 0, 0⟩]
private def mask_g6_3_29 (i : Nat) : Bool := (i == 10)
private def pSt_g6_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (322420, 40890940, 17565420, 6027095760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_29 : checkProfileCanon true 29 6 3 ivs_g6_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_29) (mask := mask_g6_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_10.symm)
    (by intro i hi; unfold mask_g6_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_29_10.symm)
    (by decide +kernel)

private theorem hst_g6_3_30_10 : statsWU 212 85 39 = (320540, 40490500, 17459520, 5941802040) := by decide +kernel
private def ivs_g6_3_30 : List AQInterval := [⟨10, 236, 3, 3921303, 4410000, 0, 0, 0⟩]
private def mask_g6_3_30 (i : Nat) : Bool := (i == 10)
private def pSt_g6_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (320540, 40490500, 17459520, 5941802040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_30 : checkProfileCanon true 30 6 3 ivs_g6_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_30) (mask := mask_g6_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_10.symm)
    (by intro i hi; unfold mask_g6_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_30_10.symm)
    (by decide +kernel)

private theorem hst_g6_3_31_10 : statsWU 211 85 39 = (318660, 40091940, 17353620, 5857307320) := by decide +kernel
private def ivs_g6_3_31 : List AQInterval := [⟨10, 237, 3, 4052374, 4410000, 0, 0, 0⟩]
private def mask_g6_3_31 (i : Nat) : Bool := (i == 10)
private def pSt_g6_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (318660, 40091940, 17353620, 5857307320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_31 : checkProfileCanon true 31 6 3 ivs_g6_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_31) (mask := mask_g6_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_10.symm)
    (by intro i hi; unfold mask_g6_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_31_10.symm)
    (by decide +kernel)

private theorem hst_g6_3_32_10 : statsWU 210 85 39 = (316780, 39695260, 17247720, 5773607840) := by decide +kernel
private def ivs_g6_3_32 : List AQInterval := [⟨10, 212, 2, 4183445, 4410000, 89241484410, 89019080643, 0⟩]
private def mask_g6_3_32 (i : Nat) : Bool := (i == 10)
private def pSt_g6_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (316780, 39695260, 17247720, 5773607840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_32 : checkProfileCanon true 32 6 3 ivs_g6_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_32) (mask := mask_g6_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_10.symm)
    (by intro i hi; unfold mask_g6_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_32_10.symm)
    (by decide +kernel)

theorem groupHi_6_3_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 6 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_g6_3_3, hpr_g6_3_3⟩
  | 4 => exact ⟨ivs_g6_3_4, hpr_g6_3_4⟩
  | 5 => exact ⟨ivs_g6_3_5, hpr_g6_3_5⟩
  | 6 => exact ⟨ivs_g6_3_6, hpr_g6_3_6⟩
  | 7 => exact ⟨ivs_g6_3_7, hpr_g6_3_7⟩
  | 8 => exact ⟨ivs_g6_3_8, hpr_g6_3_8⟩
  | 9 => exact ⟨ivs_g6_3_9, hpr_g6_3_9⟩
  | 10 => exact ⟨ivs_g6_3_10, hpr_g6_3_10⟩
  | 11 => exact ⟨ivs_g6_3_11, hpr_g6_3_11⟩
  | 12 => exact ⟨ivs_g6_3_12, hpr_g6_3_12⟩
  | 13 => exact ⟨ivs_g6_3_13, hpr_g6_3_13⟩
  | 14 => exact ⟨ivs_g6_3_14, hpr_g6_3_14⟩
  | 15 => exact ⟨ivs_g6_3_15, hpr_g6_3_15⟩
  | 16 => exact ⟨ivs_g6_3_16, hpr_g6_3_16⟩
  | 17 => exact ⟨ivs_g6_3_17, hpr_g6_3_17⟩
  | 18 => exact ⟨ivs_g6_3_18, hpr_g6_3_18⟩
  | 19 => exact ⟨ivs_g6_3_19, hpr_g6_3_19⟩
  | 20 => exact ⟨ivs_g6_3_20, hpr_g6_3_20⟩
  | 21 => exact ⟨ivs_g6_3_21, hpr_g6_3_21⟩
  | 22 => exact ⟨ivs_g6_3_22, hpr_g6_3_22⟩
  | 23 => exact ⟨ivs_g6_3_23, hpr_g6_3_23⟩
  | 24 => exact ⟨ivs_g6_3_24, hpr_g6_3_24⟩
  | 25 => exact ⟨ivs_g6_3_25, hpr_g6_3_25⟩
  | 26 => exact ⟨ivs_g6_3_26, hpr_g6_3_26⟩
  | 27 => exact ⟨ivs_g6_3_27, hpr_g6_3_27⟩
  | 28 => exact ⟨ivs_g6_3_28, hpr_g6_3_28⟩
  | 29 => exact ⟨ivs_g6_3_29, hpr_g6_3_29⟩
  | 30 => exact ⟨ivs_g6_3_30, hpr_g6_3_30⟩
  | 31 => exact ⟨ivs_g6_3_31, hpr_g6_3_31⟩
  | 32 => exact ⟨ivs_g6_3_32, hpr_g6_3_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
