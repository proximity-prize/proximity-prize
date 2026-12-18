import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def pB_g2_1_c_10 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 2057)) (.node (.leaf 4154) (.leaf 6297))) (.node (.node (.leaf 10487) (.leaf 14760)) (.node (.leaf 19117) (.leaf 25513)))) (.node (.node (.node (.leaf 32028) (.leaf 38666)) (.node (.leaf 47329) (.leaf 56147))) (.node (.node (.leaf 65122) (.leaf 76107)) (.node (.leaf 87279) (.leaf 98640))))) (.node (.node (.node (.node (.leaf 111993) (.leaf 125562)) (.node (.leaf 139349) (.leaf 155107))) (.node (.node (.leaf 171107) (.leaf 187351)) (.node (.leaf 205542) (.leaf 223998)))) (.node (.node (.node (.leaf 242721) (.leaf 263364)) (.node (.leaf 284292) (.leaf 305507))) (.node (.node (.leaf 328612) (.leaf 352019)) (.node (.leaf 375730) (.leaf 401298)))))) (.node (.node (.node (.node (.node (.leaf 427182) (.leaf 453384)) (.node (.leaf 481407) (.leaf 509757))) (.node (.node (.leaf 538436) (.leaf 568897)) (.node (.leaf 599693) (.leaf 630826)))) (.node (.node (.node (.leaf 663699) (.leaf 696912)) (.node (.leaf 730467) (.leaf 765718))) (.node (.node (.leaf 801312) (.leaf 837253)) (.node (.leaf 874844) (.leaf 912782))))) (.node (.node (.node (.node (.leaf 951069) (.leaf 990962)) (.node (.leaf 1031202) (.leaf 1071796))) (.node (.node (.leaf 1113947) (.leaf 1156449)) (.node (.leaf 1199304) (.leaf 1243672)))) (.node (.node (.node (.leaf 1288388) (.leaf 1333462)) (.node (.leaf 1379998) (.leaf 1426886))) (.node (.node (.leaf 1474130) (.leaf 1522792)) (.node (.leaf 1571803) (.leaf 1621175))))))) (.node (.node (.node (.node (.node (.node (.leaf 1671914) (.leaf 1723006)) (.node (.leaf 1774457) (.leaf 1827231))) (.node (.node (.leaf 1880355) (.leaf 1933843)) (.node (.leaf 1988603) (.leaf 2043717)))) (.node (.node (.node (.leaf 2099193) (.leaf 2155897)) (.node (.leaf 2212952) (.leaf 2270374))) (.node (.node (.leaf 2328973) (.leaf 2387927)) (.node (.leaf 2447246) (.leaf 2507698))))) (.node (.node (.node (.node (.leaf 2568502) (.leaf 2629676)) (.node (.leaf 2691932) (.leaf 2754544))) (.node (.node (.leaf 2817524) (.leaf 2881542)) (.node (.leaf 2945913) (.leaf 3010657)))) (.node (.node (.node (.leaf 3076388) (.leaf 3142476)) (.node (.leaf 3208935) (.leaf 3276337))) (.node (.node (.leaf 3344093) (.leaf 3412225)) (.node (.leaf 3481249) (.leaf 3550631)))))) (.node (.node (.node (.node (.node (.leaf 3620387) (.leaf 3690991)) (.node (.leaf 3761950) (.leaf 3833288))) (.node (.node (.leaf 3905423) (.leaf 3977917)) (.node (.leaf 4050788) (.leaf 4124412)))) (.node (.node (.node (.leaf 4198392) (.leaf 4272754)) (.node (.leaf 4347818) (.leaf 4423242))) (.node (.node (.leaf 4499046) (.leaf 4575508)) (.node (.leaf 4652327) (.leaf 4729531))))) (.node (.node (.node (.node (.leaf 4807342) (.leaf 4885514)) (.node (.leaf 4964069) (.leaf 5043187))) (.node (.node (.leaf 5122663) (.leaf 5202527)) (.node (.leaf 5282903) (.leaf 5363641)))) (.node (.node (.node (.leaf 5444765) (.leaf 5526357)) (.node (.leaf 5608308) (.leaf 5690650))) (.node (.node (.leaf 5773409) (.leaf 5856531)) (.node (.leaf 5940042) (.leaf 6023926)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 6108171) (.leaf 6192761)) (.node (.leaf 6277723) (.leaf 6363002))) (.node (.node (.leaf 6448625) (.leaf 6534577)) (.node (.leaf 6620845) (.leaf 6707414)))) (.node (.node (.node (.leaf 6794312) (.leaf 6881483)) (.node (.leaf 6968955) (.leaf 7056714))) (.node (.node (.leaf 7144746) (.leaf 7233038)) (.node (.leaf 7321577) (.leaf 7410350))))) (.node (.node (.node (.node (.leaf 7499345) (.leaf 7588550)) (.node (.leaf 7677953) (.leaf 7767543))) (.node (.node (.leaf 7857309) (.leaf 7947240)) (.node (.leaf 8037326) (.leaf 8127557)))) (.node (.node (.node (.leaf 8217923) (.leaf 8308415)) (.node (.leaf 8399024) (.leaf 8489741))) (.node (.node (.leaf 8580558) (.leaf 8671467)) (.node (.leaf 8762460) (.leaf 8853530)))))) (.node (.node (.node (.node (.node (.leaf 8944670) (.leaf 9035873)) (.node (.leaf 9127133) (.leaf 9218444))) (.node (.node (.leaf 9309800) (.leaf 9401196)) (.node (.leaf 9492627) (.leaf 9584088)))) (.node (.node (.node (.leaf 9675575) (.leaf 9767084)) (.node (.leaf 9858611) (.leaf 9950153))) (.node (.node (.leaf 10041707) (.leaf 10133270)) (.node (.leaf 10224840) (.leaf 10316415))))) (.node (.node (.node (.node (.leaf 10407993) (.leaf 10499573)) (.node (.leaf 10591154) (.leaf 10682735))) (.node (.node (.leaf 10774316) (.leaf 10865897)) (.node (.leaf 10957478) (.leaf 11049059)))) (.node (.node (.node (.leaf 11140640) (.leaf 11232221)) (.node (.leaf 11323802) (.leaf 11415383))) (.node (.node (.leaf 11506964) (.leaf 11598545)) (.node (.leaf 11690126) (.leaf 11781707))))))) (.node (.node (.node (.node (.node (.node (.leaf 11873288) (.leaf 11964869)) (.node (.leaf 12056450) (.leaf 12148031))) (.node (.node (.leaf 12239612) (.leaf 12331193)) (.node (.leaf 12422774) (.leaf 12514355)))) (.node (.node (.node (.leaf 12605936) (.leaf 12697517)) (.node (.leaf 12789098) (.leaf 12880679))) (.node (.node (.leaf 12972260) (.leaf 13063841)) (.node (.leaf 13155422) (.leaf 13247003))))) (.node (.node (.node (.node (.leaf 13338584) (.leaf 13430165)) (.node (.leaf 13521746) (.leaf 13613327))) (.node (.node (.leaf 13704908) (.leaf 13796489)) (.node (.leaf 13888070) (.leaf 13979651)))) (.node (.node (.node (.leaf 14071232) (.leaf 14162813)) (.node (.leaf 14254394) (.leaf 14345975))) (.node (.node (.leaf 14437556) (.leaf 14529137)) (.node (.leaf 14620718) (.leaf 14712299)))))) (.node (.node (.node (.node (.node (.leaf 14803880) (.leaf 14895461)) (.node (.leaf 14987042) (.leaf 15078623))) (.node (.node (.leaf 15170204) (.leaf 15261785)) (.node (.leaf 15353366) (.leaf 15444947)))) (.node (.node (.node (.leaf 15536528) (.leaf 15628109)) (.node (.leaf 15719690) (.leaf 15811271))) (.node (.node (.leaf 15902852) (.leaf 15994433)) (.node (.leaf 16086014) (.leaf 16177595))))) (.node (.node (.node (.node (.leaf 16269176) (.leaf 16360757)) (.node (.leaf 16452338) (.leaf 16543919))) (.node (.node (.leaf 16635500) (.leaf 16727081)) (.node (.leaf 16818662) (.leaf 16910243)))) (.node (.node (.node (.leaf 17001824) (.leaf 17093405)) (.node (.leaf 17184986) (.leaf 17276567))) (.node (.node (.leaf 17368148) (.leaf 17459729)) (.node (.leaf 17551310) (.leaf 17642891))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 17734472) (.leaf 17826053)) (.node (.leaf 17917634) (.leaf 18009215))) (.node (.node (.leaf 18100796) (.leaf 18192377)) (.node (.leaf 18283958) (.leaf 18375539)))) (.node (.node (.node (.leaf 18467120) (.leaf 18558701)) (.node (.leaf 18650282) (.leaf 18741863))) (.node (.node (.leaf 18833444) (.leaf 18925025)) (.node (.leaf 19016606) (.leaf 19108187))))) (.node (.node (.node (.node (.leaf 19199768) (.leaf 19291349)) (.node (.leaf 19382930) (.leaf 19474511))) (.node (.node (.leaf 19566092) (.leaf 19657673)) (.node (.leaf 19749254) (.leaf 19840835)))) (.node (.node (.node (.leaf 19932416) (.leaf 20023997)) (.node (.leaf 20115578) (.leaf 20207159))) (.node (.node (.leaf 20298740) (.leaf 20390321)) (.node (.leaf 20481902) (.leaf 20573483)))))) (.node (.node (.node (.node (.node (.leaf 20665064) (.leaf 20756645)) (.node (.leaf 20848226) (.leaf 20939807))) (.node (.node (.leaf 21031388) (.leaf 21122969)) (.node (.leaf 21214550) (.leaf 21306131)))) (.node (.node (.node (.leaf 21397712) (.leaf 21489293)) (.node (.leaf 21580874) (.leaf 21672455))) (.node (.node (.leaf 21764036) (.leaf 21855617)) (.node (.leaf 21947198) (.leaf 22038779))))) (.node (.node (.node (.node (.leaf 22130360) (.leaf 22221941)) (.node (.leaf 22313522) (.leaf 22405103))) (.node (.node (.leaf 22496684) (.leaf 22588265)) (.node (.leaf 22679846) (.leaf 22771427)))) (.node (.node (.node (.leaf 22863008) (.leaf 22954589)) (.node (.leaf 23046170) (.leaf 23137751))) (.node (.node (.leaf 23229332) (.leaf 23320913)) (.node (.leaf 23412494) (.leaf 23504075))))))) (.node (.node (.node (.node (.node (.node (.leaf 23595656) (.leaf 23687237)) (.node (.leaf 23778818) (.leaf 23870399))) (.node (.node (.leaf 23961980) (.leaf 24053561)) (.node (.leaf 24145142) (.leaf 24236723)))) (.node (.node (.node (.leaf 24328304) (.leaf 24419885)) (.node (.leaf 24511466) (.leaf 24603047))) (.node (.node (.leaf 24694628) (.leaf 24786209)) (.node (.leaf 24877790) (.leaf 24969371))))) (.node (.node (.node (.node (.leaf 25060952) (.leaf 25152533)) (.node (.leaf 25244114) (.leaf 25335695))) (.node (.node (.leaf 25427276) (.leaf 25518857)) (.node (.leaf 25610438) (.leaf 25702019)))) (.node (.node (.node (.leaf 25793600) (.leaf 25885181)) (.node (.leaf 25976762) (.leaf 26068343))) (.node (.node (.leaf 26159924) (.leaf 26251505)) (.node (.leaf 26343086) (.leaf 26434667)))))) (.node (.node (.node (.node (.node (.leaf 26526248) (.leaf 26617829)) (.node (.leaf 26709410) (.leaf 26800991))) (.node (.node (.leaf 26892572) (.leaf 26984153)) (.node (.leaf 27075734) (.leaf 27167315)))) (.node (.node (.node (.leaf 27258896) (.leaf 27350477)) (.node (.leaf 27442058) (.leaf 27533639))) (.node (.node (.leaf 27625220) (.leaf 27716801)) (.node (.leaf 27808382) (.leaf 27899963))))) (.node (.node (.node (.node (.leaf 27991544) (.leaf 28083125)) (.node (.leaf 28174706) (.leaf 28266287))) (.node (.node (.leaf 28357868) (.leaf 28449449)) (.node (.leaf 28541030) (.leaf 28632611)))) (.node (.node (.node (.leaf 28724192) (.leaf 28815773)) (.node (.leaf 28907354) (.leaf 28998935))) (.node (.node (.leaf 29090516) (.leaf 29182097)) (.node (.leaf 29273678) (.leaf 29365259)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 29456840) (.leaf 29548421)) (.node (.leaf 29640002) (.leaf 29731583))) (.node (.node (.leaf 29823164) (.leaf 29914745)) (.node (.leaf 30006326) (.leaf 30097907)))) (.node (.node (.node (.leaf 30189488) (.leaf 30281069)) (.node (.leaf 30372650) (.leaf 30464231))) (.node (.node (.leaf 30555812) (.leaf 30647393)) (.node (.leaf 30738974) (.leaf 30830555))))) (.node (.node (.node (.node (.leaf 30922136) (.leaf 31013717)) (.node (.leaf 31105298) (.leaf 31196879))) (.node (.node (.leaf 31288460) (.leaf 31380041)) (.node (.leaf 31471622) (.leaf 31563203)))) (.node (.node (.node (.leaf 31654784) (.leaf 31746365)) (.node (.leaf 31837946) (.leaf 31929527))) (.node (.node (.leaf 32021108) (.leaf 32112689)) (.node (.leaf 32204270) (.leaf 32295851)))))) (.node (.node (.node (.node (.node (.leaf 32387432) (.leaf 32479013)) (.node (.leaf 32570594) (.leaf 32662175))) (.node (.node (.leaf 32753756) (.leaf 32845337)) (.node (.leaf 32936918) (.leaf 33028499)))) (.node (.node (.node (.leaf 33120080) (.leaf 33211661)) (.node (.leaf 33303242) (.leaf 33394823))) (.node (.node (.leaf 33486404) (.leaf 33577985)) (.node (.leaf 33669566) (.leaf 33761147))))) (.node (.node (.node (.node (.leaf 33852728) (.leaf 33944309)) (.node (.leaf 34035890) (.leaf 34127471))) (.node (.node (.leaf 34219052) (.leaf 34310633)) (.node (.leaf 34402214) (.leaf 34493795)))) (.node (.node (.node (.leaf 34585376) (.leaf 34676957)) (.node (.leaf 34768538) (.leaf 34860119))) (.node (.node (.leaf 34951700) (.leaf 35043281)) (.node (.leaf 35134862) (.leaf 35226443))))))) (.node (.node (.node (.node (.node (.node (.leaf 35318024) (.leaf 35409605)) (.node (.leaf 35501186) (.leaf 35592767))) (.node (.node (.leaf 35684348) (.leaf 35775929)) (.node (.leaf 35867510) (.leaf 35959091)))) (.node (.node (.node (.leaf 36050672) (.leaf 36142253)) (.node (.leaf 36233834) (.leaf 36325415))) (.node (.node (.leaf 36416996) (.leaf 36508577)) (.node (.leaf 36600158) (.leaf 36691739))))) (.node (.node (.node (.node (.leaf 36783320) (.leaf 36874901)) (.node (.leaf 36966482) (.leaf 37058063))) (.node (.node (.leaf 37149644) (.leaf 37241225)) (.node (.leaf 37332806) (.leaf 37424387)))) (.node (.node (.node (.leaf 37515968) (.leaf 37607549)) (.node (.leaf 37699130) (.leaf 37790711))) (.node (.node (.leaf 37882292) (.leaf 37973873)) (.node (.leaf 38065454) (.leaf 38157035)))))) (.node (.node (.node (.node (.node (.leaf 38248616) (.leaf 38340197)) (.node (.leaf 38431778) (.leaf 38523359))) (.node (.node (.leaf 38614940) (.leaf 38706521)) (.node (.leaf 38798102) (.leaf 38889683)))) (.node (.node (.node (.leaf 38981264) (.leaf 39072845)) (.node (.leaf 39164426) (.leaf 39256007))) (.node (.node (.leaf 39347588) (.leaf 39439169)) (.node (.leaf 39530750) (.leaf 39622331))))) (.node (.node (.node (.node (.leaf 39713912) (.leaf 39805493)) (.node (.leaf 39897074) (.leaf 39988655))) (.node (.node (.leaf 40080236) (.leaf 40171817)) (.node (.leaf 40263398) (.leaf 40354979)))) (.node (.node (.node (.leaf 40446560) (.leaf 40538141)) (.node (.leaf 40629722) (.leaf 40721303))) (.node (.node (.leaf 40812884) (.leaf 40904465)) (.node (.leaf 40996046) (.leaf 41087627))))))))))
private def pT_g2_1_c_10 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24531) (.leaf 27339))) (.node (.node (.leaf 30381) (.leaf 33670)) (.node (.leaf 37219) (.leaf 41041)))) (.node (.node (.node (.leaf 45150) (.leaf 49560)) (.node (.leaf 54285) (.leaf 59339))) (.node (.node (.leaf 64737) (.leaf 70492)) (.node (.leaf 76620) (.leaf 83134))))) (.node (.node (.node (.node (.leaf 90050) (.leaf 97381)) (.node (.leaf 105144) (.leaf 113351))) (.node (.node (.leaf 122020) (.leaf 131163)) (.node (.leaf 140798) (.leaf 150937)))) (.node (.node (.node (.leaf 161599) (.leaf 172795)) (.node (.leaf 184544) (.leaf 196858))) (.node (.node (.leaf 209755) (.leaf 223247)) (.node (.leaf 237353) (.leaf 252084))))))) (.node (.node (.node (.node (.node (.node (.leaf 267459) (.leaf 283490)) (.node (.leaf 300195) (.leaf 317586))) (.node (.node (.leaf 335682) (.leaf 354494)) (.node (.leaf 374041) (.leaf 394335)))) (.node (.node (.node (.leaf 415394) (.leaf 437230)) (.node (.leaf 459862) (.leaf 483301))) (.node (.node (.leaf 507566) (.leaf 532669)) (.node (.leaf 558628) (.leaf 585455))))) (.node (.node (.node (.node (.leaf 613169) (.leaf 641781)) (.node (.leaf 671310) (.leaf 701768))) (.node (.node (.leaf 733173) (.leaf 765537)) (.node (.leaf 798879) (.leaf 833210)))) (.node (.node (.node (.leaf 868549) (.leaf 904908)) (.node (.leaf 942305) (.leaf 980752))) (.node (.node (.leaf 1020268) (.leaf 1060864)) (.node (.leaf 1102559) (.leaf 1145365)))))) (.node (.node (.node (.node (.node (.leaf 1189300) (.leaf 1234376)) (.node (.leaf 1280612) (.leaf 1328019))) (.node (.node (.leaf 1376616) (.leaf 1426415)) (.node (.leaf 1477434) (.leaf 1529685)))) (.node (.node (.node (.leaf 1583187) (.leaf 1637951)) (.node (.leaf 1693996) (.leaf 1751334))) (.node (.node (.leaf 1809983) (.leaf 1869955)) (.node (.leaf 1931269) (.leaf 1993936))))) (.node (.node (.node (.node (.leaf 2057975) (.leaf 2123398)) (.node (.leaf 2190223) (.leaf 2258462))) (.node (.node (.leaf 2328134) (.leaf 2399250)) (.node (.leaf 2471829) (.leaf 2545883)))) (.node (.node (.node (.leaf 2621430) (.leaf 2698482)) (.node (.leaf 2777058) (.leaf 2857169))) (.node (.node (.leaf 2938834) (.leaf 3022065)) (.node (.leaf 3106880) (.leaf 3193291)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3281316) (.leaf 3370967)) (.node (.leaf 3462261) (.leaf 3555211))) (.node (.node (.leaf 3649833) (.leaf 3746140)) (.node (.leaf 3844148) (.leaf 3943870)))) (.node (.node (.node (.leaf 4045321) (.leaf 4148515)) (.node (.leaf 4253466) (.leaf 4360188))) (.node (.node (.leaf 4468695) (.leaf 4579000)) (.node (.leaf 4691116) (.leaf 4805056))))) (.node (.node (.node (.node (.leaf 4920832) (.leaf 5038456)) (.node (.leaf 5157940) (.leaf 5279295))) (.node (.node (.leaf 5402532) (.leaf 5527662)) (.node (.leaf 5654695) (.leaf 5783641)))) (.node (.node (.node (.leaf 5914510) (.leaf 6047311)) (.node (.leaf 6182053) (.leaf 6318745))) (.node (.node (.leaf 6457395) (.leaf 6598011)) (.node (.leaf 6740601) (.leaf 6885172)))))) (.node (.node (.node (.node (.node (.leaf 7031731) (.leaf 7180285)) (.node (.leaf 7330840) (.leaf 7483402))) (.node (.node (.leaf 7637977) (.leaf 7794570)) (.node (.leaf 7953186) (.leaf 8113830)))) (.node (.node (.node (.leaf 8276506) (.leaf 8441218)) (.node (.leaf 8607970) (.leaf 8776765))) (.node (.node (.leaf 8947606) (.leaf 9120496)) (.node (.leaf 9295437) (.leaf 9472431))))) (.node (.node (.node (.node (.leaf 9651480) (.leaf 9832585)) (.node (.leaf 10015747) (.leaf 10200967))) (.node (.node (.leaf 10388245) (.leaf 10577581)) (.node (.leaf 10768975) (.leaf 10962427)))) (.node (.node (.node (.leaf 11157937) (.leaf 11355505)) (.node (.leaf 11555131) (.leaf 11756815))) (.node (.node (.leaf 11960557) (.leaf 12166357)) (.node (.leaf 12374215) (.leaf 12584131))))))) (.node (.node (.node (.node (.node (.node (.leaf 12796105) (.leaf 13010137)) (.node (.leaf 13226227) (.leaf 13444375))) (.node (.node (.leaf 13664581) (.leaf 13886845)) (.node (.leaf 14111167) (.leaf 14337547)))) (.node (.node (.node (.leaf 14565985) (.leaf 14796481)) (.node (.leaf 15029035) (.leaf 15263647))) (.node (.node (.leaf 15500317) (.leaf 15739045)) (.node (.leaf 15979831) (.leaf 16222675))))) (.node (.node (.node (.node (.leaf 16467577) (.leaf 16714537)) (.node (.leaf 16963555) (.leaf 17214631))) (.node (.node (.leaf 17467765) (.leaf 17722957)) (.node (.leaf 17980207) (.leaf 18239515)))) (.node (.node (.node (.leaf 18500881) (.leaf 18764305)) (.node (.leaf 19029787) (.leaf 19297327))) (.node (.node (.leaf 19566925) (.leaf 19838581)) (.node (.leaf 20112295) (.leaf 20388067)))))) (.node (.node (.node (.node (.node (.leaf 20665897) (.leaf 20945785)) (.node (.leaf 21227731) (.leaf 21511735))) (.node (.node (.leaf 21797797) (.leaf 22085917)) (.node (.leaf 22376095) (.leaf 22668331)))) (.node (.node (.node (.leaf 22962625) (.leaf 23258977)) (.node (.leaf 23557387) (.leaf 23857855))) (.node (.node (.leaf 24160381) (.leaf 24464965)) (.node (.leaf 24771607) (.leaf 25080307))))) (.node (.node (.node (.node (.leaf 25391065) (.leaf 25703881)) (.node (.leaf 26018755) (.leaf 26335687))) (.node (.node (.leaf 26654677) (.leaf 26975725)) (.node (.leaf 27298831) (.leaf 27623995)))) (.node (.node (.node (.leaf 27951217) (.leaf 28280497)) (.node (.leaf 28611835) (.leaf 28945231))) (.node (.node (.leaf 29280685) (.leaf 29618197)) (.node (.leaf 29957767) (.leaf 30299395))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 30643081) (.leaf 30988825)) (.node (.leaf 31336627) (.leaf 31686487))) (.node (.node (.leaf 32038405) (.leaf 32392381)) (.node (.leaf 32748415) (.leaf 33106507)))) (.node (.node (.node (.leaf 33466657) (.leaf 33828865)) (.node (.leaf 34193131) (.leaf 34559455))) (.node (.node (.leaf 34927837) (.leaf 35298277)) (.node (.leaf 35670775) (.leaf 36045331))))) (.node (.node (.node (.node (.leaf 36421945) (.leaf 36800617)) (.node (.leaf 37181347) (.leaf 37564135))) (.node (.node (.leaf 37948981) (.leaf 38335885)) (.node (.leaf 38724847) (.leaf 39115867)))) (.node (.node (.node (.leaf 39508945) (.leaf 39904081)) (.node (.leaf 40301275) (.leaf 40700527))) (.node (.node (.leaf 41101837) (.leaf 41505205)) (.node (.leaf 41910631) (.leaf 42318115)))))) (.node (.node (.node (.node (.node (.leaf 42727657) (.leaf 43139257)) (.node (.leaf 43552915) (.leaf 43968631))) (.node (.node (.leaf 44386405) (.leaf 44806237)) (.node (.leaf 45228127) (.leaf 45652075)))) (.node (.node (.node (.leaf 46078081) (.leaf 46506145)) (.node (.leaf 46936267) (.leaf 47368447))) (.node (.node (.leaf 47802685) (.leaf 48238981)) (.node (.leaf 48677335) (.leaf 49117747))))) (.node (.node (.node (.node (.leaf 49560217) (.leaf 50004745)) (.node (.leaf 50451331) (.leaf 50899975))) (.node (.node (.leaf 51350677) (.leaf 51803437)) (.node (.leaf 52258255) (.leaf 52715131)))) (.node (.node (.node (.leaf 53174065) (.leaf 53635057)) (.node (.leaf 54098107) (.leaf 54563215))) (.node (.node (.leaf 55030381) (.leaf 55499605)) (.node (.leaf 55970887) (.leaf 56444227))))))) (.node (.node (.node (.node (.node (.node (.leaf 56919625) (.leaf 57397081)) (.node (.leaf 57876595) (.leaf 58358167))) (.node (.node (.leaf 58841797) (.leaf 59327485)) (.node (.leaf 59815231) (.leaf 60305035)))) (.node (.node (.node (.leaf 60796897) (.leaf 61290817)) (.node (.leaf 61786795) (.leaf 62284831))) (.node (.node (.leaf 62784925) (.leaf 63287077)) (.node (.leaf 63791287) (.leaf 64297555))))) (.node (.node (.node (.node (.leaf 64805881) (.leaf 65316265)) (.node (.leaf 65828707) (.leaf 66343207))) (.node (.node (.leaf 66859765) (.leaf 67378381)) (.node (.leaf 67899055) (.leaf 68421787)))) (.node (.node (.node (.leaf 68946577) (.leaf 69473425)) (.node (.leaf 70002331) (.leaf 70533295))) (.node (.node (.leaf 71066317) (.leaf 71601397)) (.node (.leaf 72138535) (.leaf 72677731)))))) (.node (.node (.node (.node (.node (.leaf 73218985) (.leaf 73762297)) (.node (.leaf 74307667) (.leaf 74855095))) (.node (.node (.leaf 75404581) (.leaf 75956125)) (.node (.leaf 76509727) (.leaf 77065387)))) (.node (.node (.node (.leaf 77623105) (.leaf 78182881)) (.node (.leaf 78744715) (.leaf 79308607))) (.node (.node (.leaf 79874557) (.leaf 80442565)) (.node (.leaf 81012631) (.leaf 81584755))))) (.node (.node (.node (.node (.leaf 82158937) (.leaf 82735177)) (.node (.leaf 83313475) (.leaf 83893831))) (.node (.node (.leaf 84476245) (.leaf 85060717)) (.node (.leaf 85647247) (.leaf 86235835)))) (.node (.node (.node (.leaf 86826481) (.leaf 87419185)) (.node (.leaf 88013947) (.leaf 88610767))) (.node (.node (.leaf 89209645) (.leaf 89810581)) (.node (.leaf 90413575) (.leaf 91018627)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 91625737) (.leaf 92234905)) (.node (.leaf 92846131) (.leaf 93459415))) (.node (.node (.leaf 94074757) (.leaf 94692157)) (.node (.leaf 95311615) (.leaf 95933131)))) (.node (.node (.node (.leaf 96556705) (.leaf 97182337)) (.node (.leaf 97810027) (.leaf 98439775))) (.node (.node (.leaf 99071581) (.leaf 99705445)) (.node (.leaf 100341367) (.leaf 100979347))))) (.node (.node (.node (.node (.leaf 101619385) (.leaf 102261481)) (.node (.leaf 102905635) (.leaf 103551847))) (.node (.node (.leaf 104200117) (.leaf 104850445)) (.node (.leaf 105502831) (.leaf 106157275)))) (.node (.node (.node (.leaf 106813777) (.leaf 107472337)) (.node (.leaf 108132955) (.leaf 108795631))) (.node (.node (.leaf 109460365) (.leaf 110127157)) (.node (.leaf 110796007) (.leaf 111466915)))))) (.node (.node (.node (.node (.node (.leaf 112139881) (.leaf 112814905)) (.node (.leaf 113491987) (.leaf 114171127))) (.node (.node (.leaf 114852325) (.leaf 115535581)) (.node (.leaf 116220895) (.leaf 116908267)))) (.node (.node (.node (.leaf 117597697) (.leaf 118289185)) (.node (.leaf 118982731) (.leaf 119678335))) (.node (.node (.leaf 120375997) (.leaf 121075717)) (.node (.leaf 121777495) (.leaf 122481331))))) (.node (.node (.node (.node (.leaf 123187225) (.leaf 123895177)) (.node (.leaf 124605187) (.leaf 125317255))) (.node (.node (.leaf 126031381) (.leaf 126747565)) (.node (.leaf 127465807) (.leaf 128186107)))) (.node (.node (.node (.leaf 128908465) (.leaf 129632881)) (.node (.leaf 130359355) (.leaf 131087887))) (.node (.node (.leaf 131818477) (.leaf 132551125)) (.node (.leaf 133285831) (.leaf 134022595))))))) (.node (.node (.node (.node (.node (.node (.leaf 134761417) (.leaf 135502297)) (.node (.leaf 136245235) (.leaf 136990231))) (.node (.node (.leaf 137737285) (.leaf 138486397)) (.node (.leaf 139237567) (.leaf 139990795)))) (.node (.node (.node (.leaf 140746081) (.leaf 141503425)) (.node (.leaf 142262827) (.leaf 143024287))) (.node (.node (.leaf 143787805) (.leaf 144553381)) (.node (.leaf 145321015) (.leaf 146090707))))) (.node (.node (.node (.node (.leaf 146862457) (.leaf 147636265)) (.node (.leaf 148412131) (.leaf 149190055))) (.node (.node (.leaf 149970037) (.leaf 150752077)) (.node (.leaf 151536175) (.leaf 152322331)))) (.node (.node (.node (.leaf 153110545) (.leaf 153900817)) (.node (.leaf 154693147) (.leaf 155487535))) (.node (.node (.leaf 156283981) (.leaf 157082485)) (.node (.leaf 157883047) (.leaf 158685667)))))) (.node (.node (.node (.node (.node (.leaf 159490345) (.leaf 160297081)) (.node (.leaf 161105875) (.leaf 161916727))) (.node (.node (.leaf 162729637) (.leaf 163544605)) (.node (.leaf 164361631) (.leaf 165180715)))) (.node (.node (.node (.leaf 166001857) (.leaf 166825057)) (.node (.leaf 167650315) (.leaf 168477631))) (.node (.node (.leaf 169307005) (.leaf 170138437)) (.node (.leaf 170971927) (.leaf 171807475))))) (.node (.node (.node (.node (.leaf 172645081) (.leaf 173484745)) (.node (.leaf 174326467) (.leaf 175170247))) (.node (.node (.leaf 176016085) (.leaf 176863981)) (.node (.leaf 177713935) (.leaf 178565947)))) (.node (.node (.node (.leaf 179420017) (.leaf 180276145)) (.node (.leaf 181134331) (.leaf 181994575))) (.node (.node (.leaf 182856877) (.leaf 183721237)) (.node (.leaf 184587655) (.leaf 185456131))))))))))
private theorem hpT_g2_1_c_10 : buildWUTables 89 41 = (pB_g2_1_c_10, pT_g2_1_c_10) := by decide +kernel
private def pTbl_g2_1_c (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 10 => (pB_g2_1_c_10, pT_g2_1_c_10)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g2_1_c_8_10 : statsWU 234 89 41 = (392049, 54235846, 22418270, 8756233654) := by decide +kernel
private def ivs_g2_1_c_8 : List AQInterval := [⟨10, 247, 12, 1051367, 1075676, 12614512725, 11227559877, 0⟩, ⟨10, 242, 11, 1075677, 1295238, 0, 0, 0⟩, ⟨10, 244, 9, 1295239, 1682605, 57049465546, 56031962486, 0⟩, ⟨10, 160, 0, 1682606, 4410000, 438318000000, 438230993877, 0⟩]
private def mask_g2_1_c_8 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (392049, 54235846, 22418270, 8756233654)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_8 : checkProfileCanon true 8 2 1 ivs_g2_1_c_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_8) (mask := mask_g2_1_c_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_8_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_9_10 : statsWU 233 89 41 = (389991, 53754274, 22296841, 8643545806) := by decide +kernel
private def ivs_g2_1_c_9 : List AQInterval := [⟨10, 249, 10, 1182438, 1521893, 60245034730, 59055863312, 0⟩, ⟨10, 248, 8, 1521894, 1989746, 79791690783, 78859092525, 0⟩, ⟨10, 155, 0, 1989747, 4410000, 0, 0, 0⟩]
private def mask_g2_1_c_9 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (389991, 53754274, 22296841, 8643545806)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_9 : checkProfileCanon true 9 2 1 ivs_g2_1_c_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_9) (mask := mask_g2_1_c_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_9_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_10_10 : statsWU 232 89 41 = (387933, 53274760, 22175412, 8531819044) := by decide +kernel
private def ivs_g2_1_c_10 : List AQInterval := [⟨10, 261, 10, 1313509, 1732044, 18400995956, 17204737294, 0⟩, ⟨10, 248, 7, 1732045, 2287577, 106275958530, 105444398757, 0⟩, ⟨10, 150, 0, 2287578, 4410000, 0, 0, 0⟩]
private def mask_g2_1_c_10 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (387933, 53274760, 22175412, 8531819044)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_10 : checkProfileCanon true 10 2 1 ivs_g2_1_c_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_10) (mask := mask_g2_1_c_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_10_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_11_10 : statsWU 231 89 41 = (385875, 52797304, 22053983, 8421049252) := by decide +kernel
private def ivs_g2_1_c_11 : List AQInterval := [⟨10, 259, 9, 1444580, 1929092, 23463357624, 22409676351, 0⟩, ⟨10, 199, 3, 1929093, 2756716, 280117210844, 279748312489, 0⟩, ⟨10, 142, 0, 2756717, 4410000, 0, 0, 0⟩]
private def mask_g2_1_c_11 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (385875, 52797304, 22053983, 8421049252)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_11 : checkProfileCanon true 11 2 1 ivs_g2_1_c_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_11) (mask := mask_g2_1_c_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_11_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_12_10 : statsWU 230 89 41 = (383817, 52321906, 21932554, 8311232314) := by decide +kernel
private def ivs_g2_1_c_12 : List AQInterval := [⟨10, 256, 8, 1575651, 2062296, 86741565981, 85758041754, 0⟩, ⟨10, 202, 3, 2062297, 2960382, 263653210844, 263287580593, 0⟩, ⟨10, 141, 0, 2960383, 4410000, 0, 0, 0⟩]
private def mask_g2_1_c_12 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (383817, 52321906, 21932554, 8311232314)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_12 : checkProfileCanon true 12 2 1 ivs_g2_1_c_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_12) (mask := mask_g2_1_c_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_12_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_13_10 : statsWU 229 89 41 = (381759, 51848566, 21811125, 8202364114) := by decide +kernel
private def ivs_g2_1_c_13 : List AQInterval := [⟨10, 266, 8, 1706722, 2278904, 53215535754, 52226666319, 0⟩, ⟨10, 194, 2, 2278905, 4090360, 322449467619, 322174106037, 0⟩, ⟨10, 128, 0, 4090361, 4410000, 0, 0, 0⟩]
private def mask_g2_1_c_13 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (381759, 51848566, 21811125, 8202364114)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_13 : checkProfileCanon true 13 2 1 ivs_g2_1_c_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_13) (mask := mask_g2_1_c_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_13_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_14_10 : statsWU 228 89 41 = (379701, 51377284, 21689696, 8094440536) := by decide +kernel
private def ivs_g2_1_c_14 : List AQInterval := [⟨10, 259, 7, 1837793, 2495416, 73755903745, 72909049547, 0⟩, ⟨10, 176, 1, 2495417, 4410000, 359017747495, 358846237937, 0⟩]
private def mask_g2_1_c_14 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (379701, 51377284, 21689696, 8094440536)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_14 : checkProfileCanon true 14 2 1 ivs_g2_1_c_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_14) (mask := mask_g2_1_c_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_14_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_15_10 : statsWU 227 89 41 = (377643, 50908060, 21568267, 7987457464) := by decide +kernel
private def ivs_g2_1_c_15 : List AQInterval := [⟨10, 267, 7, 1968864, 2591491, 83895798353, 83005090741, 0⟩, ⟨10, 198, 2, 2591492, 4410000, 297753467619, 297483008193, 0⟩]
private def mask_g2_1_c_15 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (377643, 50908060, 21568267, 7987457464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_15 : checkProfileCanon true 15 2 1 ivs_g2_1_c_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_15) (mask := mask_g2_1_c_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_15_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_16_10 : statsWU 226 89 41 = (375585, 50440894, 21446838, 7881410782) := by decide +kernel
private def ivs_g2_1_c_16 : List AQInterval := [⟨10, 256, 6, 2099935, 2814648, 110418185850, 109676049930, 0⟩, ⟨10, 176, 1, 2814649, 4410000, 334739751747, 334574749416, 0⟩]
private def mask_g2_1_c_16 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (375585, 50440894, 21446838, 7881410782)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_16 : checkProfileCanon true 16 2 1 ivs_g2_1_c_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_16) (mask := mask_g2_1_c_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_16_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_17_10 : statsWU 225 89 41 = (373527, 49975786, 21325409, 7776296374) := by decide +kernel
private def ivs_g2_1_c_17 : List AQInterval := [⟨10, 264, 6, 2231006, 3043175, 85710163019, 84963867730, 0⟩, ⟨10, 160, 0, 3043176, 4410000, 409464000000, 409382721396, 0⟩]
private def mask_g2_1_c_17 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (373527, 49975786, 21325409, 7776296374)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_17 : checkProfileCanon true 17 2 1 ivs_g2_1_c_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_17) (mask := mask_g2_1_c_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_17_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_18_10 : statsWU 224 89 41 = (371469, 49512736, 21203980, 7672110124) := by decide +kernel
private def ivs_g2_1_c_18 : List AQInterval := [⟨10, 271, 6, 2362077, 3243994, 58896151721, 58150693705, 0⟩, ⟨10, 158, 0, 3243995, 4410000, 393056000000, 392977978384, 0⟩]
private def mask_g2_1_c_18 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (371469, 49512736, 21203980, 7672110124)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_18 : checkProfileCanon true 18 2 1 ivs_g2_1_c_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_18) (mask := mask_g2_1_c_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_18_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_19_10 : statsWU 223 89 41 = (369411, 49051744, 21082551, 7568847916) := by decide +kernel
private def ivs_g2_1_c_19 : List AQInterval := [⟨10, 255, 5, 2493148, 3358195, 129468483399, 128840693007, 0⟩, ⟨10, 159, 0, 3358196, 4410000, 397140000000, 397061167710, 0⟩]
private def mask_g2_1_c_19 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (369411, 49051744, 21082551, 7568847916)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_19 : checkProfileCanon true 19 2 1 ivs_g2_1_c_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_19) (mask := mask_g2_1_c_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_19_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_20_10 : statsWU 222 89 41 = (367353, 48592810, 20961122, 7466505634) := by decide +kernel
private def ivs_g2_1_c_20 : List AQInterval := [⟨10, 262, 5, 2624219, 3594493, 109010464436, 108379206646, 0⟩, ⟨10, 156, 0, 3594494, 4410000, 376692000000, 376617226638, 0⟩]
private def mask_g2_1_c_20 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (367353, 48592810, 20961122, 7466505634)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_20 : checkProfileCanon true 20 2 1 ivs_g2_1_c_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_20) (mask := mask_g2_1_c_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_20_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_21_10 : statsWU 221 89 41 = (365295, 48135934, 20839693, 7365079162) := by decide +kernel
private def ivs_g2_1_c_21 : List AQInterval := [⟨10, 268, 5, 2755290, 3801082, 86380455054, 85749964665, 0⟩, ⟨10, 155, 0, 3801083, 4410000, 368550000000, 368476842825, 0⟩]
private def mask_g2_1_c_21 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (365295, 48135934, 20839693, 7365079162)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_21 : checkProfileCanon true 21 2 1 ivs_g2_1_c_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_21) (mask := mask_g2_1_c_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_21_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_22_10 : statsWU 220 89 41 = (363237, 47681116, 20718264, 7264564384) := by decide +kernel
private def ivs_g2_1_c_22 : List AQInterval := [⟨10, 273, 5, 2886361, 3984525, 61684455054, 61058866821, 0⟩, ⟨10, 154, 0, 3984526, 4410000, 360490000000, 360418442735, 0⟩]
private def mask_g2_1_c_22 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (363237, 47681116, 20718264, 7264564384)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_22 : checkProfileCanon true 22 2 1 ivs_g2_1_c_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_22) (mask := mask_g2_1_c_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_22_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_23_10 : statsWU 219 89 41 = (361179, 47228356, 20596835, 7164957184) := by decide +kernel
private def ivs_g2_1_c_23 : List AQInterval := [⟨10, 252, 4, 3017432, 4132357, 140854798212, 140349728460, 0⟩, ⟨10, 154, 0, 4132358, 4410000, 356458000000, 356387243087, 0⟩]
private def mask_g2_1_c_23 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (361179, 47228356, 20596835, 7164957184)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_23 : checkProfileCanon true 23 2 1 ivs_g2_1_c_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_23) (mask := mask_g2_1_c_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_23_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_24_10 : statsWU 218 89 41 = (359121, 46777654, 20475406, 7066253446) := by decide +kernel
private def ivs_g2_1_c_24 : List AQInterval := [⟨10, 258, 4, 3148503, 4379343, 124904782888, 124396795583, 0⟩, ⟨10, 152, 0, 4379344, 4410000, 344540000000, 344471608810, 0⟩]
private def mask_g2_1_c_24 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (359121, 46777654, 20475406, 7066253446)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_24 : checkProfileCanon true 24 2 1 ivs_g2_1_c_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_24) (mask := mask_g2_1_c_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_24_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_25_10 : statsWU 217 89 41 = (357063, 46329010, 20353977, 6968449054) := by decide +kernel
private def ivs_g2_1_c_25 : List AQInterval := [⟨10, 257, 4, 3279574, 4410000, 92460821560, 91974627173, 0⟩]
private def mask_g2_1_c_25 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (357063, 46329010, 20353977, 6968449054)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_25 : checkProfileCanon true 25 2 1 ivs_g2_1_c_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_25) (mask := mask_g2_1_c_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_25_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_26_10 : statsWU 216 89 41 = (355005, 45882424, 20232548, 6871539892) := by decide +kernel
private def ivs_g2_1_c_26 : List AQInterval := [⟨10, 228, 3, 3410645, 4410000, 135249198305, 134904078265, 0⟩]
private def mask_g2_1_c_26 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (355005, 45882424, 20232548, 6871539892)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_26 : checkProfileCanon true 26 2 1 ivs_g2_1_c_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_26) (mask := mask_g2_1_c_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_26_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_27_10 : statsWU 215 89 41 = (352947, 45437896, 20111119, 6775521844) := by decide +kernel
private def ivs_g2_1_c_27 : List AQInterval := [⟨10, 228, 3, 3541716, 4410000, 134415198305, 134070243814, 0⟩]
private def mask_g2_1_c_27 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (352947, 45437896, 20111119, 6775521844)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_27 : checkProfileCanon true 27 2 1 ivs_g2_1_c_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_27) (mask := mask_g2_1_c_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_27_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_28_10 : statsWU 214 89 41 = (350889, 44995426, 19989690, 6680390794) := by decide +kernel
private def ivs_g2_1_c_28 : List AQInterval := [⟨10, 227, 3, 3672787, 4410000, 105349223455, 105020023115, 0⟩]
private def mask_g2_1_c_28 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (350889, 44995426, 19989690, 6680390794)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_28 : checkProfileCanon true 28 2 1 ivs_g2_1_c_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_28) (mask := mask_g2_1_c_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_28_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_29_10 : statsWU 213 89 41 = (348831, 44555014, 19868261, 6586142626) := by decide +kernel
private def ivs_g2_1_c_29 : List AQInterval := [⟨10, 227, 3, 3803858, 4410000, 79165242489, 78848796171, 0⟩]
private def mask_g2_1_c_29 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (348831, 44555014, 19868261, 6586142626)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_29 : checkProfileCanon true 29 2 1 ivs_g2_1_c_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_29) (mask := mask_g2_1_c_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_29_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_30_10 : statsWU 212 89 41 = (346773, 44116660, 19746832, 6492773224) := by decide +kernel
private def ivs_g2_1_c_30 : List AQInterval := [⟨10, 227, 3, 3934929, 4410000, 78683242489, 78366891848, 0⟩]
private def mask_g2_1_c_30 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (346773, 44116660, 19746832, 6492773224)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_30 : checkProfileCanon true 30 2 1 ivs_g2_1_c_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_30) (mask := mask_g2_1_c_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_30_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_31_10 : statsWU 211 89 41 = (344715, 43680364, 19625403, 6400278472) := by decide +kernel
private def ivs_g2_1_c_31 : List AQInterval := [⟨10, 227, 3, 4066000, 4410000, 52513261640, 52209708691, 0⟩]
private def mask_g2_1_c_31 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (344715, 43680364, 19625403, 6400278472)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_31 : checkProfileCanon true 31 2 1 ivs_g2_1_c_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_31) (mask := mask_g2_1_c_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_31_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_32_10 : statsWU 210 89 41 = (342657, 43246126, 19503974, 6308654254) := by decide +kernel
private def ivs_g2_1_c_32 : List AQInterval := [⟨10, 207, 2, 4197071, 4410000, 151893505626, 151667088189, 0⟩]
private def mask_g2_1_c_32 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (342657, 43246126, 19503974, 6308654254)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_32 : checkProfileCanon true 32 2 1 ivs_g2_1_c_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_32) (mask := mask_g2_1_c_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_32_10.symm)
    (by decide +kernel)

theorem groupHi_2_1_c_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 2 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g2_1_c_8, hpr_g2_1_c_8⟩
  | 9 => exact ⟨ivs_g2_1_c_9, hpr_g2_1_c_9⟩
  | 10 => exact ⟨ivs_g2_1_c_10, hpr_g2_1_c_10⟩
  | 11 => exact ⟨ivs_g2_1_c_11, hpr_g2_1_c_11⟩
  | 12 => exact ⟨ivs_g2_1_c_12, hpr_g2_1_c_12⟩
  | 13 => exact ⟨ivs_g2_1_c_13, hpr_g2_1_c_13⟩
  | 14 => exact ⟨ivs_g2_1_c_14, hpr_g2_1_c_14⟩
  | 15 => exact ⟨ivs_g2_1_c_15, hpr_g2_1_c_15⟩
  | 16 => exact ⟨ivs_g2_1_c_16, hpr_g2_1_c_16⟩
  | 17 => exact ⟨ivs_g2_1_c_17, hpr_g2_1_c_17⟩
  | 18 => exact ⟨ivs_g2_1_c_18, hpr_g2_1_c_18⟩
  | 19 => exact ⟨ivs_g2_1_c_19, hpr_g2_1_c_19⟩
  | 20 => exact ⟨ivs_g2_1_c_20, hpr_g2_1_c_20⟩
  | 21 => exact ⟨ivs_g2_1_c_21, hpr_g2_1_c_21⟩
  | 22 => exact ⟨ivs_g2_1_c_22, hpr_g2_1_c_22⟩
  | 23 => exact ⟨ivs_g2_1_c_23, hpr_g2_1_c_23⟩
  | 24 => exact ⟨ivs_g2_1_c_24, hpr_g2_1_c_24⟩
  | 25 => exact ⟨ivs_g2_1_c_25, hpr_g2_1_c_25⟩
  | 26 => exact ⟨ivs_g2_1_c_26, hpr_g2_1_c_26⟩
  | 27 => exact ⟨ivs_g2_1_c_27, hpr_g2_1_c_27⟩
  | 28 => exact ⟨ivs_g2_1_c_28, hpr_g2_1_c_28⟩
  | 29 => exact ⟨ivs_g2_1_c_29, hpr_g2_1_c_29⟩
  | 30 => exact ⟨ivs_g2_1_c_30, hpr_g2_1_c_30⟩
  | 31 => exact ⟨ivs_g2_1_c_31, hpr_g2_1_c_31⟩
  | 32 => exact ⟨ivs_g2_1_c_32, hpr_g2_1_c_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
