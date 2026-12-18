import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def pB_g5_1_7 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1405)) (.node (.leaf 2845) (.leaf 4320))) (.node (.node (.leaf 7196) (.leaf 10139)) (.node (.leaf 13149) (.leaf 17553)))) (.node (.node (.node (.leaf 22053) (.leaf 26649)) (.node (.leaf 32629) (.leaf 38731))) (.node (.node (.leaf 44955) (.leaf 52550)) (.node (.leaf 60290) (.leaf 68175))))) (.node (.node (.node (.node (.leaf 77415) (.leaf 86820)) (.node (.leaf 96390) (.leaf 107296))) (.node (.node (.leaf 118384) (.leaf 129654)) (.node (.leaf 142238) (.leaf 155018)))) (.node (.node (.node (.leaf 167994) (.leaf 182259)) (.node (.leaf 196731) (.leaf 211410))) (.node (.node (.leaf 227350) (.leaf 243505)) (.node (.leaf 259875) (.leaf 277475)))))) (.node (.node (.node (.node (.node (.leaf 295295) (.leaf 313335)) (.node (.leaf 332571) (.leaf 352029))) (.node (.node (.leaf 371709) (.leaf 392548)) (.node (.leaf 413609) (.leaf 434892)))) (.node (.node (.node (.leaf 457297) (.leaf 479923)) (.node (.leaf 502772) (.leaf 526705))) (.node (.node (.leaf 550859) (.leaf 575236)) (.node (.leaf 600660) (.leaf 626304))))) (.node (.node (.node (.node (.leaf 652172) (.leaf 679049)) (.node (.leaf 706146) (.leaf 733467))) (.node (.node (.leaf 761760) (.leaf 790272)) (.node (.leaf 819009) (.leaf 848680)))) (.node (.node (.node (.leaf 878570) (.leaf 908685)) (.node (.leaf 939697) (.leaf 970927))) (.node (.node (.leaf 1002383) (.leaf 1034698)) (.node (.leaf 1067231) (.leaf 1099990))))))) (.node (.node (.node (.node (.node (.node (.leaf 1133571) (.leaf 1167369)) (.node (.leaf 1201394) (.leaf 1236203))) (.node (.node (.leaf 1271229) (.leaf 1306482)) (.node (.leaf 1342482) (.leaf 1378698)))) (.node (.node (.node (.leaf 1415142) (.leaf 1452295)) (.node (.leaf 1489664) (.leaf 1527261))) (.node (.node (.leaf 1565530) (.leaf 1604014)) (.node (.leaf 1642727) (.leaf 1682074))))) (.node (.node (.node (.node (.leaf 1721636) (.leaf 1761427)) (.node (.leaf 1801815) (.leaf 1842417))) (.node (.node (.leaf 1883249) (.leaf 1924640)) (.node (.leaf 1966245) (.leaf 2008080)))) (.node (.node (.node (.leaf 2050437) (.leaf 2093007)) (.node (.leaf 2135808) (.leaf 2179093))) (.node (.node (.leaf 2222591) (.leaf 2266320)) (.node (.leaf 2310496) (.leaf 2354884)))))) (.node (.node (.node (.node (.node (.leaf 2399504) (.leaf 2444533)) (.node (.leaf 2489774) (.leaf 2535247))) (.node (.node (.leaf 2581092) (.leaf 2627148)) (.node (.leaf 2673437) (.leaf 2720060)))) (.node (.node (.node (.leaf 2766894) (.leaf 2813961)) (.node (.leaf 2861325) (.leaf 2908899))) (.node (.node (.leaf 2956707) (.leaf 3004774)) (.node (.leaf 3053051) (.leaf 3101562))))) (.node (.node (.node (.node (.leaf 3150295) (.leaf 3199238)) (.node (.leaf 3248379) (.leaf 3297707))) (.node (.node (.leaf 3347211) (.leaf 3396880)) (.node (.leaf 3446704) (.leaf 3496673)))) (.node (.node (.node (.leaf 3546777) (.leaf 3597007)) (.node (.leaf 3647354) (.leaf 3697809))) (.node (.node (.leaf 3748364) (.leaf 3799011)) (.node (.leaf 3849742) (.leaf 3900550)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3951428) (.leaf 4002369)) (.node (.leaf 4053367) (.leaf 4104416))) (.node (.node (.leaf 4155510) (.leaf 4206644)) (.node (.leaf 4257813) (.leaf 4309012)))) (.node (.node (.node (.leaf 4360237) (.leaf 4411484)) (.node (.leaf 4462749) (.leaf 4514029))) (.node (.node (.leaf 4565321) (.leaf 4616622)) (.node (.leaf 4667930) (.leaf 4719243))))) (.node (.node (.node (.node (.leaf 4770559) (.leaf 4821877)) (.node (.leaf 4873196) (.leaf 4924515))) (.node (.node (.leaf 4975834) (.leaf 5027153)) (.node (.leaf 5078472) (.leaf 5129791)))) (.node (.node (.node (.leaf 5181110) (.leaf 5232429)) (.node (.leaf 5283748) (.leaf 5335067))) (.node (.node (.leaf 5386386) (.leaf 5437705)) (.node (.leaf 5489024) (.leaf 5540343)))))) (.node (.node (.node (.node (.node (.leaf 5591662) (.leaf 5642981)) (.node (.leaf 5694300) (.leaf 5745619))) (.node (.node (.leaf 5796938) (.leaf 5848257)) (.node (.leaf 5899576) (.leaf 5950895)))) (.node (.node (.node (.leaf 6002214) (.leaf 6053533)) (.node (.leaf 6104852) (.leaf 6156171))) (.node (.node (.leaf 6207490) (.leaf 6258809)) (.node (.leaf 6310128) (.leaf 6361447))))) (.node (.node (.node (.node (.leaf 6412766) (.leaf 6464085)) (.node (.leaf 6515404) (.leaf 6566723))) (.node (.node (.leaf 6618042) (.leaf 6669361)) (.node (.leaf 6720680) (.leaf 6771999)))) (.node (.node (.node (.leaf 6823318) (.leaf 6874637)) (.node (.leaf 6925956) (.leaf 6977275))) (.node (.node (.leaf 7028594) (.leaf 7079913)) (.node (.leaf 7131232) (.leaf 7182551))))))) (.node (.node (.node (.node (.node (.node (.leaf 7233870) (.leaf 7285189)) (.node (.leaf 7336508) (.leaf 7387827))) (.node (.node (.leaf 7439146) (.leaf 7490465)) (.node (.leaf 7541784) (.leaf 7593103)))) (.node (.node (.node (.leaf 7644422) (.leaf 7695741)) (.node (.leaf 7747060) (.leaf 7798379))) (.node (.node (.leaf 7849698) (.leaf 7901017)) (.node (.leaf 7952336) (.leaf 8003655))))) (.node (.node (.node (.node (.leaf 8054974) (.leaf 8106293)) (.node (.leaf 8157612) (.leaf 8208931))) (.node (.node (.leaf 8260250) (.leaf 8311569)) (.node (.leaf 8362888) (.leaf 8414207)))) (.node (.node (.node (.leaf 8465526) (.leaf 8516845)) (.node (.leaf 8568164) (.leaf 8619483))) (.node (.node (.leaf 8670802) (.leaf 8722121)) (.node (.leaf 8773440) (.leaf 8824759)))))) (.node (.node (.node (.node (.node (.leaf 8876078) (.leaf 8927397)) (.node (.leaf 8978716) (.leaf 9030035))) (.node (.node (.leaf 9081354) (.leaf 9132673)) (.node (.leaf 9183992) (.leaf 9235311)))) (.node (.node (.node (.leaf 9286630) (.leaf 9337949)) (.node (.leaf 9389268) (.leaf 9440587))) (.node (.node (.leaf 9491906) (.leaf 9543225)) (.node (.leaf 9594544) (.leaf 9645863))))) (.node (.node (.node (.node (.leaf 9697182) (.leaf 9748501)) (.node (.leaf 9799820) (.leaf 9851139))) (.node (.node (.leaf 9902458) (.leaf 9953777)) (.node (.leaf 10005096) (.leaf 10056415)))) (.node (.node (.node (.leaf 10107734) (.leaf 10159053)) (.node (.leaf 10210372) (.leaf 10261691))) (.node (.node (.leaf 10313010) (.leaf 10364329)) (.node (.leaf 10415648) (.leaf 10466967))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 10518286) (.leaf 10569605)) (.node (.leaf 10620924) (.leaf 10672243))) (.node (.node (.leaf 10723562) (.leaf 10774881)) (.node (.leaf 10826200) (.leaf 10877519)))) (.node (.node (.node (.leaf 10928838) (.leaf 10980157)) (.node (.leaf 11031476) (.leaf 11082795))) (.node (.node (.leaf 11134114) (.leaf 11185433)) (.node (.leaf 11236752) (.leaf 11288071))))) (.node (.node (.node (.node (.leaf 11339390) (.leaf 11390709)) (.node (.leaf 11442028) (.leaf 11493347))) (.node (.node (.leaf 11544666) (.leaf 11595985)) (.node (.leaf 11647304) (.leaf 11698623)))) (.node (.node (.node (.leaf 11749942) (.leaf 11801261)) (.node (.leaf 11852580) (.leaf 11903899))) (.node (.node (.leaf 11955218) (.leaf 12006537)) (.node (.leaf 12057856) (.leaf 12109175)))))) (.node (.node (.node (.node (.node (.leaf 12160494) (.leaf 12211813)) (.node (.leaf 12263132) (.leaf 12314451))) (.node (.node (.leaf 12365770) (.leaf 12417089)) (.node (.leaf 12468408) (.leaf 12519727)))) (.node (.node (.node (.leaf 12571046) (.leaf 12622365)) (.node (.leaf 12673684) (.leaf 12725003))) (.node (.node (.leaf 12776322) (.leaf 12827641)) (.node (.leaf 12878960) (.leaf 12930279))))) (.node (.node (.node (.node (.leaf 12981598) (.leaf 13032917)) (.node (.leaf 13084236) (.leaf 13135555))) (.node (.node (.leaf 13186874) (.leaf 13238193)) (.node (.leaf 13289512) (.leaf 13340831)))) (.node (.node (.node (.leaf 13392150) (.leaf 13443469)) (.node (.leaf 13494788) (.leaf 13546107))) (.node (.node (.leaf 13597426) (.leaf 13648745)) (.node (.leaf 13700064) (.leaf 13751383))))))) (.node (.node (.node (.node (.node (.node (.leaf 13802702) (.leaf 13854021)) (.node (.leaf 13905340) (.leaf 13956659))) (.node (.node (.leaf 14007978) (.leaf 14059297)) (.node (.leaf 14110616) (.leaf 14161935)))) (.node (.node (.node (.leaf 14213254) (.leaf 14264573)) (.node (.leaf 14315892) (.leaf 14367211))) (.node (.node (.leaf 14418530) (.leaf 14469849)) (.node (.leaf 14521168) (.leaf 14572487))))) (.node (.node (.node (.node (.leaf 14623806) (.leaf 14675125)) (.node (.leaf 14726444) (.leaf 14777763))) (.node (.node (.leaf 14829082) (.leaf 14880401)) (.node (.leaf 14931720) (.leaf 14983039)))) (.node (.node (.node (.leaf 15034358) (.leaf 15085677)) (.node (.leaf 15136996) (.leaf 15188315))) (.node (.node (.leaf 15239634) (.leaf 15290953)) (.node (.leaf 15342272) (.leaf 15393591)))))) (.node (.node (.node (.node (.node (.leaf 15444910) (.leaf 15496229)) (.node (.leaf 15547548) (.leaf 15598867))) (.node (.node (.leaf 15650186) (.leaf 15701505)) (.node (.leaf 15752824) (.leaf 15804143)))) (.node (.node (.node (.leaf 15855462) (.leaf 15906781)) (.node (.leaf 15958100) (.leaf 16009419))) (.node (.node (.leaf 16060738) (.leaf 16112057)) (.node (.leaf 16163376) (.leaf 16214695))))) (.node (.node (.node (.node (.leaf 16266014) (.leaf 16317333)) (.node (.leaf 16368652) (.leaf 16419971))) (.node (.node (.leaf 16471290) (.leaf 16522609)) (.node (.leaf 16573928) (.leaf 16625247)))) (.node (.node (.node (.leaf 16676566) (.leaf 16727885)) (.node (.leaf 16779204) (.leaf 16830523))) (.node (.node (.leaf 16881842) (.leaf 16933161)) (.node (.leaf 16984480) (.leaf 17035799)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 17087118) (.leaf 17138437)) (.node (.leaf 17189756) (.leaf 17241075))) (.node (.node (.leaf 17292394) (.leaf 17343713)) (.node (.leaf 17395032) (.leaf 17446351)))) (.node (.node (.node (.leaf 17497670) (.leaf 17548989)) (.node (.leaf 17600308) (.leaf 17651627))) (.node (.node (.leaf 17702946) (.leaf 17754265)) (.node (.leaf 17805584) (.leaf 17856903))))) (.node (.node (.node (.node (.leaf 17908222) (.leaf 17959541)) (.node (.leaf 18010860) (.leaf 18062179))) (.node (.node (.leaf 18113498) (.leaf 18164817)) (.node (.leaf 18216136) (.leaf 18267455)))) (.node (.node (.node (.leaf 18318774) (.leaf 18370093)) (.node (.leaf 18421412) (.leaf 18472731))) (.node (.node (.leaf 18524050) (.leaf 18575369)) (.node (.leaf 18626688) (.leaf 18678007)))))) (.node (.node (.node (.node (.node (.leaf 18729326) (.leaf 18780645)) (.node (.leaf 18831964) (.leaf 18883283))) (.node (.node (.leaf 18934602) (.leaf 18985921)) (.node (.leaf 19037240) (.leaf 19088559)))) (.node (.node (.node (.leaf 19139878) (.leaf 19191197)) (.node (.leaf 19242516) (.leaf 19293835))) (.node (.node (.leaf 19345154) (.leaf 19396473)) (.node (.leaf 19447792) (.leaf 19499111))))) (.node (.node (.node (.node (.leaf 19550430) (.leaf 19601749)) (.node (.leaf 19653068) (.leaf 19704387))) (.node (.node (.leaf 19755706) (.leaf 19807025)) (.node (.leaf 19858344) (.leaf 19909663)))) (.node (.node (.node (.leaf 19960982) (.leaf 20012301)) (.node (.leaf 20063620) (.leaf 20114939))) (.node (.node (.leaf 20166258) (.leaf 20217577)) (.node (.leaf 20268896) (.leaf 20320215))))))) (.node (.node (.node (.node (.node (.node (.leaf 20371534) (.leaf 20422853)) (.node (.leaf 20474172) (.leaf 20525491))) (.node (.node (.leaf 20576810) (.leaf 20628129)) (.node (.leaf 20679448) (.leaf 20730767)))) (.node (.node (.node (.leaf 20782086) (.leaf 20833405)) (.node (.leaf 20884724) (.leaf 20936043))) (.node (.node (.leaf 20987362) (.leaf 21038681)) (.node (.leaf 21090000) (.leaf 21141319))))) (.node (.node (.node (.node (.leaf 21192638) (.leaf 21243957)) (.node (.leaf 21295276) (.leaf 21346595))) (.node (.node (.leaf 21397914) (.leaf 21449233)) (.node (.leaf 21500552) (.leaf 21551871)))) (.node (.node (.node (.leaf 21603190) (.leaf 21654509)) (.node (.leaf 21705828) (.leaf 21757147))) (.node (.node (.leaf 21808466) (.leaf 21859785)) (.node (.leaf 21911104) (.leaf 21962423)))))) (.node (.node (.node (.node (.node (.leaf 22013742) (.leaf 22065061)) (.node (.leaf 22116380) (.leaf 22167699))) (.node (.node (.leaf 22219018) (.leaf 22270337)) (.node (.leaf 22321656) (.leaf 22372975)))) (.node (.node (.node (.leaf 22424294) (.leaf 22475613)) (.node (.leaf 22526932) (.leaf 22578251))) (.node (.node (.leaf 22629570) (.leaf 22680889)) (.node (.leaf 22732208) (.leaf 22783527))))) (.node (.node (.node (.node (.leaf 22834846) (.leaf 22886165)) (.node (.leaf 22937484) (.leaf 22988803))) (.node (.node (.leaf 23040122) (.leaf 23091441)) (.node (.leaf 23142760) (.leaf 23194079)))) (.node (.node (.node (.leaf 23245398) (.leaf 23296717)) (.node (.leaf 23348036) (.leaf 23399355))) (.node (.node (.leaf 23450674) (.leaf 23501993)) (.node (.leaf 23553312) (.leaf 23604631))))))))))
private def pT_g5_1_7 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24531) (.leaf 27339))) (.node (.node (.leaf 30381) (.leaf 33670)) (.node (.leaf 37218) (.leaf 41038)))) (.node (.node (.node (.leaf 45142) (.leaf 49543)) (.node (.leaf 54253) (.leaf 59285))) (.node (.node (.leaf 64651) (.leaf 70364)) (.node (.leaf 76436) (.leaf 82880))))) (.node (.node (.node (.node (.leaf 89708) (.leaf 96933)) (.node (.leaf 104567) (.leaf 112623))) (.node (.node (.leaf 121113) (.leaf 130050)) (.node (.leaf 139446) (.leaf 149314)))) (.node (.node (.node (.leaf 159666) (.leaf 170515)) (.node (.leaf 181873) (.leaf 193753))) (.node (.node (.leaf 206167) (.leaf 219128)) (.node (.leaf 232648) (.leaf 246740))))))) (.node (.node (.node (.node (.node (.node (.leaf 261416) (.leaf 276689)) (.node (.leaf 292571) (.leaf 309075))) (.node (.node (.leaf 326213) (.leaf 343998)) (.node (.leaf 362442) (.leaf 381558)))) (.node (.node (.node (.leaf 401358) (.leaf 421855)) (.node (.leaf 443061) (.leaf 464989))) (.node (.node (.leaf 487651) (.leaf 511060)) (.node (.leaf 535228) (.leaf 560168))))) (.node (.node (.node (.node (.leaf 585892) (.leaf 612413)) (.node (.leaf 639743) (.leaf 667895))) (.node (.node (.leaf 696881) (.leaf 726714)) (.node (.leaf 757406) (.leaf 788970)))) (.node (.node (.node (.leaf 821418) (.leaf 854763)) (.node (.leaf 889017) (.leaf 924193))) (.node (.node (.leaf 960303) (.leaf 997360)) (.node (.leaf 1035376) (.leaf 1074364)))))) (.node (.node (.node (.node (.node (.leaf 1114336) (.leaf 1155305)) (.node (.leaf 1197283) (.leaf 1240283))) (.node (.node (.leaf 1284317) (.leaf 1329398)) (.node (.leaf 1375538) (.leaf 1422750)))) (.node (.node (.node (.leaf 1471046) (.leaf 1520439)) (.node (.leaf 1570941) (.leaf 1622565))) (.node (.node (.leaf 1675323) (.leaf 1729228)) (.node (.leaf 1784292) (.leaf 1840528))))) (.node (.node (.node (.node (.leaf 1897948) (.leaf 1956564)) (.node (.leaf 2016388) (.leaf 2077431))) (.node (.node (.leaf 2139704) (.leaf 2203218)) (.node (.leaf 2267983) (.leaf 2334009)))) (.node (.node (.node (.leaf 2401306) (.leaf 2469883)) (.node (.leaf 2539749) (.leaf 2610913))) (.node (.node (.leaf 2683383) (.leaf 2757167)) (.node (.leaf 2832273) (.leaf 2908708)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2986479) (.leaf 3065593)) (.node (.leaf 3146056) (.leaf 3227874))) (.node (.node (.leaf 3311053) (.leaf 3395598)) (.node (.leaf 3481514) (.leaf 3568806)))) (.node (.node (.node (.leaf 3657478) (.leaf 3747534)) (.node (.leaf 3838978) (.leaf 3931813))) (.node (.node (.leaf 4026042) (.leaf 4121668)) (.node (.leaf 4218693) (.leaf 4317119))))) (.node (.node (.node (.node (.leaf 4416948) (.leaf 4518181)) (.node (.leaf 4620819) (.leaf 4724863))) (.node (.node (.leaf 4830313) (.leaf 4937169)) (.node (.leaf 5045431) (.leaf 5155099)))) (.node (.node (.node (.leaf 5266173) (.leaf 5378653)) (.node (.leaf 5492539) (.leaf 5607831))) (.node (.node (.leaf 5724529) (.leaf 5842633)) (.node (.leaf 5962143) (.leaf 6083059)))))) (.node (.node (.node (.node (.node (.leaf 6205381) (.leaf 6329109)) (.node (.leaf 6454243) (.leaf 6580783))) (.node (.node (.leaf 6708729) (.leaf 6838081)) (.node (.leaf 6968839) (.leaf 7101003)))) (.node (.node (.node (.leaf 7234573) (.leaf 7369549)) (.node (.leaf 7505931) (.leaf 7643719))) (.node (.node (.leaf 7782913) (.leaf 7923513)) (.node (.leaf 8065519) (.leaf 8208931))))) (.node (.node (.node (.node (.leaf 8353749) (.leaf 8499973)) (.node (.leaf 8647603) (.leaf 8796639))) (.node (.node (.leaf 8947081) (.leaf 9098929)) (.node (.leaf 9252183) (.leaf 9406843)))) (.node (.node (.node (.leaf 9562909) (.leaf 9720381)) (.node (.leaf 9879259) (.leaf 10039543))) (.node (.node (.leaf 10201233) (.leaf 10364329)) (.node (.leaf 10528831) (.leaf 10694739))))))) (.node (.node (.node (.node (.node (.node (.leaf 10862053) (.leaf 11030773)) (.node (.leaf 11200899) (.leaf 11372431))) (.node (.node (.leaf 11545369) (.leaf 11719713)) (.node (.leaf 11895463) (.leaf 12072619)))) (.node (.node (.node (.leaf 12251181) (.leaf 12431149)) (.node (.leaf 12612523) (.leaf 12795303))) (.node (.node (.leaf 12979489) (.leaf 13165081)) (.node (.leaf 13352079) (.leaf 13540483))))) (.node (.node (.node (.node (.leaf 13730293) (.leaf 13921509)) (.node (.leaf 14114131) (.leaf 14308159))) (.node (.node (.leaf 14503593) (.leaf 14700433)) (.node (.leaf 14898679) (.leaf 15098331)))) (.node (.node (.node (.leaf 15299389) (.leaf 15501853)) (.node (.leaf 15705723) (.leaf 15910999))) (.node (.node (.leaf 16117681) (.leaf 16325769)) (.node (.leaf 16535263) (.leaf 16746163)))))) (.node (.node (.node (.node (.node (.leaf 16958469) (.leaf 17172181)) (.node (.leaf 17387299) (.leaf 17603823))) (.node (.node (.leaf 17821753) (.leaf 18041089)) (.node (.leaf 18261831) (.leaf 18483979)))) (.node (.node (.node (.leaf 18707533) (.leaf 18932493)) (.node (.leaf 19158859) (.leaf 19386631))) (.node (.node (.leaf 19615809) (.leaf 19846393)) (.node (.leaf 20078383) (.leaf 20311779))))) (.node (.node (.node (.node (.leaf 20546581) (.leaf 20782789)) (.node (.leaf 21020403) (.leaf 21259423))) (.node (.node (.leaf 21499849) (.leaf 21741681)) (.node (.leaf 21984919) (.leaf 22229563)))) (.node (.node (.node (.leaf 22475613) (.leaf 22723069)) (.node (.leaf 22971931) (.leaf 23222199))) (.node (.node (.leaf 23473873) (.leaf 23726953)) (.node (.leaf 23981439) (.leaf 24237331))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 24494629) (.leaf 24753333)) (.node (.leaf 25013443) (.leaf 25274959))) (.node (.node (.leaf 25537881) (.leaf 25802209)) (.node (.leaf 26067943) (.leaf 26335083)))) (.node (.node (.node (.leaf 26603629) (.leaf 26873581)) (.node (.leaf 27144939) (.leaf 27417703))) (.node (.node (.leaf 27691873) (.leaf 27967449)) (.node (.leaf 28244431) (.leaf 28522819))))) (.node (.node (.node (.node (.leaf 28802613) (.leaf 29083813)) (.node (.leaf 29366419) (.leaf 29650431))) (.node (.node (.leaf 29935849) (.leaf 30222673)) (.node (.leaf 30510903) (.leaf 30800539)))) (.node (.node (.node (.leaf 31091581) (.leaf 31384029)) (.node (.leaf 31677883) (.leaf 31973143))) (.node (.node (.leaf 32269809) (.leaf 32567881)) (.node (.leaf 32867359) (.leaf 33168243)))))) (.node (.node (.node (.node (.node (.leaf 33470533) (.leaf 33774229)) (.node (.leaf 34079331) (.leaf 34385839))) (.node (.node (.leaf 34693753) (.leaf 35003073)) (.node (.leaf 35313799) (.leaf 35625931)))) (.node (.node (.node (.leaf 35939469) (.leaf 36254413)) (.node (.leaf 36570763) (.leaf 36888519))) (.node (.node (.leaf 37207681) (.leaf 37528249)) (.node (.leaf 37850223) (.leaf 38173603))))) (.node (.node (.node (.node (.leaf 38498389) (.leaf 38824581)) (.node (.leaf 39152179) (.leaf 39481183))) (.node (.node (.leaf 39811593) (.leaf 40143409)) (.node (.leaf 40476631) (.leaf 40811259)))) (.node (.node (.node (.leaf 41147293) (.leaf 41484733)) (.node (.leaf 41823579) (.leaf 42163831))) (.node (.node (.leaf 42505489) (.leaf 42848553)) (.node (.leaf 43193023) (.leaf 43538899))))))) (.node (.node (.node (.node (.node (.node (.leaf 43886181) (.leaf 44234869)) (.node (.leaf 44584963) (.leaf 44936463))) (.node (.node (.leaf 45289369) (.leaf 45643681)) (.node (.leaf 45999399) (.leaf 46356523)))) (.node (.node (.node (.leaf 46715053) (.leaf 47074989)) (.node (.leaf 47436331) (.leaf 47799079))) (.node (.node (.leaf 48163233) (.leaf 48528793)) (.node (.leaf 48895759) (.leaf 49264131))))) (.node (.node (.node (.node (.leaf 49633909) (.leaf 50005093)) (.node (.leaf 50377683) (.leaf 50751679))) (.node (.node (.leaf 51127081) (.leaf 51503889)) (.node (.leaf 51882103) (.leaf 52261723)))) (.node (.node (.node (.leaf 52642749) (.leaf 53025181)) (.node (.leaf 53409019) (.leaf 53794263))) (.node (.node (.leaf 54180913) (.leaf 54568969)) (.node (.leaf 54958431) (.leaf 55349299)))))) (.node (.node (.node (.node (.node (.leaf 55741573) (.leaf 56135253)) (.node (.leaf 56530339) (.leaf 56926831))) (.node (.node (.leaf 57324729) (.leaf 57724033)) (.node (.leaf 58124743) (.leaf 58526859)))) (.node (.node (.node (.leaf 58930381) (.leaf 59335309)) (.node (.leaf 59741643) (.leaf 60149383))) (.node (.node (.leaf 60558529) (.leaf 60969081)) (.node (.leaf 61381039) (.leaf 61794403))))) (.node (.node (.node (.node (.leaf 62209173) (.leaf 62625349)) (.node (.leaf 63042931) (.leaf 63461919))) (.node (.node (.leaf 63882313) (.leaf 64304113)) (.node (.leaf 64727319) (.leaf 65151931)))) (.node (.node (.node (.leaf 65577949) (.leaf 66005373)) (.node (.leaf 66434203) (.leaf 66864439))) (.node (.node (.leaf 67296081) (.leaf 67729129)) (.node (.leaf 68163583) (.leaf 68599443)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 69036709) (.leaf 69475381)) (.node (.leaf 69915459) (.leaf 70356943))) (.node (.node (.leaf 70799833) (.leaf 71244129)) (.node (.leaf 71689831) (.leaf 72136939)))) (.node (.node (.node (.leaf 72585453) (.leaf 73035373)) (.node (.leaf 73486699) (.leaf 73939431))) (.node (.node (.leaf 74393569) (.leaf 74849113)) (.node (.leaf 75306063) (.leaf 75764419))))) (.node (.node (.node (.node (.leaf 76224181) (.leaf 76685349)) (.node (.leaf 77147923) (.leaf 77611903))) (.node (.node (.leaf 78077289) (.leaf 78544081)) (.node (.leaf 79012279) (.leaf 79481883)))) (.node (.node (.node (.leaf 79952893) (.leaf 80425309)) (.node (.leaf 80899131) (.leaf 81374359))) (.node (.node (.leaf 81850993) (.leaf 82329033)) (.node (.leaf 82808479) (.leaf 83289331)))))) (.node (.node (.node (.node (.node (.leaf 83771589) (.leaf 84255253)) (.node (.leaf 84740323) (.leaf 85226799))) (.node (.node (.leaf 85714681) (.leaf 86203969)) (.node (.leaf 86694663) (.leaf 87186763)))) (.node (.node (.node (.leaf 87680269) (.leaf 88175181)) (.node (.leaf 88671499) (.leaf 89169223))) (.node (.node (.leaf 89668353) (.leaf 90168889)) (.node (.leaf 90670831) (.leaf 91174179))))) (.node (.node (.node (.node (.leaf 91678933) (.leaf 92185093)) (.node (.leaf 92692659) (.leaf 93201631))) (.node (.node (.leaf 93712009) (.leaf 94223793)) (.node (.leaf 94736983) (.leaf 95251579)))) (.node (.node (.node (.leaf 95767581) (.leaf 96284989)) (.node (.leaf 96803803) (.leaf 97324023))) (.node (.node (.leaf 97845649) (.leaf 98368681)) (.node (.leaf 98893119) (.leaf 99418963))))))) (.node (.node (.node (.node (.node (.node (.leaf 99946213) (.leaf 100474869)) (.node (.leaf 101004931) (.leaf 101536399))) (.node (.node (.leaf 102069273) (.leaf 102603553)) (.node (.leaf 103139239) (.leaf 103676331)))) (.node (.node (.node (.leaf 104214829) (.leaf 104754733)) (.node (.leaf 105296043) (.leaf 105838759))) (.node (.node (.leaf 106382881) (.leaf 106928409)) (.node (.leaf 107475343) (.leaf 108023683))))) (.node (.node (.node (.node (.leaf 108573429) (.leaf 109124581)) (.node (.leaf 109677139) (.leaf 110231103))) (.node (.node (.leaf 110786473) (.leaf 111343249)) (.node (.leaf 111901431) (.leaf 112461019)))) (.node (.node (.node (.leaf 113022013) (.leaf 113584413)) (.node (.leaf 114148219) (.leaf 114713431))) (.node (.node (.leaf 115280049) (.leaf 115848073)) (.node (.leaf 116417503) (.leaf 116988339)))))) (.node (.node (.node (.node (.node (.leaf 117560581) (.leaf 118134229)) (.node (.leaf 118709283) (.leaf 119285743))) (.node (.node (.leaf 119863609) (.leaf 120442881)) (.node (.leaf 121023559) (.leaf 121605643)))) (.node (.node (.node (.leaf 122189133) (.leaf 122774029)) (.node (.leaf 123360331) (.leaf 123948039))) (.node (.node (.leaf 124537153) (.leaf 125127673)) (.node (.leaf 125719599) (.leaf 126312931))))) (.node (.node (.node (.node (.leaf 126907669) (.leaf 127503813)) (.node (.leaf 128101363) (.leaf 128700319))) (.node (.node (.leaf 129300681) (.leaf 129902449)) (.node (.leaf 130505623) (.leaf 131110203)))) (.node (.node (.node (.leaf 131716189) (.leaf 132323581)) (.node (.leaf 132932379) (.leaf 133542583))) (.node (.node (.leaf 134154193) (.leaf 134767209)) (.node (.leaf 135381631) (.leaf 135997459))))))))))
private theorem hpT_g5_1_7 : buildWUTables 73 41 = (pB_g5_1_7, pT_g5_1_7) := by decide +kernel
private def pB_g5_1_10 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1931)) (.node (.leaf 3902) (.leaf 5916))) (.node (.node (.leaf 9854) (.leaf 13872)) (.node (.leaf 17971) (.leaf 23986)))) (.node (.node (.node (.leaf 30117) (.leaf 36365)) (.node (.leaf 44518) (.leaf 52820))) (.node (.node (.leaf 61272) (.leaf 71615)) (.node (.leaf 82137) (.leaf 92839))))) (.node (.node (.node (.node (.leaf 105415) (.leaf 118197)) (.node (.leaf 131186) (.leaf 146029))) (.node (.node (.leaf 161102) (.leaf 176406)) (.node (.leaf 193541) (.leaf 210927)))) (.node (.node (.node (.leaf 228565) (.leaf 248008)) (.node (.leaf 267720) (.leaf 287702))) (.node (.node (.leaf 309460) (.leaf 331502)) (.node (.leaf 353829) (.leaf 377900)))))) (.node (.node (.node (.node (.node (.leaf 402267) (.leaf 426931)) (.node (.leaf 453304) (.leaf 479982))) (.node (.node (.leaf 506966) (.leaf 535621)) (.node (.leaf 564587) (.leaf 593865)))) (.node (.node (.node (.leaf 624773) (.leaf 655995)) (.node (.leaf 687532) (.leaf 720656))) (.node (.node (.leaf 754095) (.leaf 787852)) (.node (.leaf 823151) (.leaf 858767))))) (.node (.node (.node (.node (.leaf 894701) (.leaf 932134)) (.node (.leaf 969882) (.leaf 1007951))) (.node (.node (.leaf 1047472) (.leaf 1087310)) (.node (.leaf 1127468) (.leaf 1169035)))) (.node (.node (.node (.leaf 1210917) (.leaf 1253122)) (.node (.leaf 1296689) (.leaf 1340573))) (.node (.node (.leaf 1384779) (.leaf 1430304)) (.node (.leaf 1476144) (.leaf 1522309))))))) (.node (.node (.node (.node (.node (.node (.leaf 1569746) (.leaf 1617500)) (.node (.leaf 1665578) (.leaf 1714885))) (.node (.node (.leaf 1764507) (.leaf 1814456)) (.node (.leaf 1865587) (.leaf 1917035)))) (.node (.node (.node (.leaf 1968809) (.leaf 2021722)) (.node (.leaf 2074950) (.leaf 2128507))) (.node (.node (.leaf 2183156) (.leaf 2238122)) (.node (.leaf 2293416) (.leaf 2349759))))) (.node (.node (.node (.node (.leaf 2406417) (.leaf 2463406)) (.node (.leaf 2521397) (.leaf 2579705))) (.node (.node (.leaf 2638343) (.leaf 2697940)) (.node (.leaf 2757852) (.leaf 2818097)))) (.node (.node (.node (.leaf 2879254) (.leaf 2940728)) (.node (.leaf 3002534) (.leaf 3065209))) (.node (.node (.leaf 3128199) (.leaf 3191524)) (.node (.leaf 3255671) (.leaf 3320135)))))) (.node (.node (.node (.node (.node (.leaf 3384933) (.leaf 3450510)) (.node (.leaf 3516402) (.leaf 3582631))) (.node (.node (.leaf 3649592) (.leaf 3716870)) (.node (.leaf 3784484) (.leaf 3852787)))) (.node (.node (.node (.leaf 3921405) (.leaf 3990362)) (.node (.leaf 4059961) (.leaf 4129877))) (.node (.node (.leaf 4200131) (.leaf 4270984)) (.node (.leaf 4342152) (.leaf 4413661))))) (.node (.node (.node (.node (.leaf 4485722) (.leaf 4558100)) (.node (.leaf 4630818) (.leaf 4704045))) (.node (.node (.leaf 4777587) (.leaf 4851472)) (.node (.leaf 4925819) (.leaf 5000483)))) (.node (.node (.node (.leaf 5075489) (.leaf 5150914)) (.node (.leaf 5226654) (.leaf 5302739))) (.node (.node (.leaf 5379196) (.leaf 5455970)) (.node (.leaf 5533088) (.leaf 5610535)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 5688298) (.leaf 5766362)) (.node (.leaf 5844755) (.leaf 5923421))) (.node (.node (.leaf 6002388) (.leaf 6081642)) (.node (.leaf 6161169) (.leaf 6240956)))) (.node (.node (.node (.leaf 6320990) (.leaf 6401258)) (.node (.leaf 6481748) (.leaf 6562448))) (.node (.node (.leaf 6643346) (.leaf 6724431)) (.node (.leaf 6805692) (.leaf 6887118))))) (.node (.node (.node (.node (.leaf 6968699) (.leaf 7050425)) (.node (.leaf 7132286) (.leaf 7214273))) (.node (.node (.leaf 7296377) (.leaf 7378589)) (.node (.leaf 7460901) (.leaf 7543305)))) (.node (.node (.node (.leaf 7625793) (.leaf 7708358)) (.node (.leaf 7790993) (.leaf 7873691))) (.node (.node (.leaf 7956446) (.leaf 8039252)) (.node (.leaf 8122103) (.leaf 8204994)))))) (.node (.node (.node (.node (.node (.leaf 8287920) (.leaf 8370876)) (.node (.leaf 8453858) (.leaf 8536862))) (.node (.node (.leaf 8619884) (.leaf 8702921)) (.node (.leaf 8785970) (.leaf 8869028)))) (.node (.node (.node (.leaf 8952093) (.leaf 9035163)) (.node (.leaf 9118236) (.leaf 9201311))) (.node (.node (.leaf 9284387) (.leaf 9367463)) (.node (.leaf 9450539) (.leaf 9533615))))) (.node (.node (.node (.node (.leaf 9616691) (.leaf 9699767)) (.node (.leaf 9782843) (.leaf 9865919))) (.node (.node (.leaf 9948995) (.leaf 10032071)) (.node (.leaf 10115147) (.leaf 10198223)))) (.node (.node (.node (.leaf 10281299) (.leaf 10364375)) (.node (.leaf 10447451) (.leaf 10530527))) (.node (.node (.leaf 10613603) (.leaf 10696679)) (.node (.leaf 10779755) (.leaf 10862831))))))) (.node (.node (.node (.node (.node (.node (.leaf 10945907) (.leaf 11028983)) (.node (.leaf 11112059) (.leaf 11195135))) (.node (.node (.leaf 11278211) (.leaf 11361287)) (.node (.leaf 11444363) (.leaf 11527439)))) (.node (.node (.node (.leaf 11610515) (.leaf 11693591)) (.node (.leaf 11776667) (.leaf 11859743))) (.node (.node (.leaf 11942819) (.leaf 12025895)) (.node (.leaf 12108971) (.leaf 12192047))))) (.node (.node (.node (.node (.leaf 12275123) (.leaf 12358199)) (.node (.leaf 12441275) (.leaf 12524351))) (.node (.node (.leaf 12607427) (.leaf 12690503)) (.node (.leaf 12773579) (.leaf 12856655)))) (.node (.node (.node (.leaf 12939731) (.leaf 13022807)) (.node (.leaf 13105883) (.leaf 13188959))) (.node (.node (.leaf 13272035) (.leaf 13355111)) (.node (.leaf 13438187) (.leaf 13521263)))))) (.node (.node (.node (.node (.node (.leaf 13604339) (.leaf 13687415)) (.node (.leaf 13770491) (.leaf 13853567))) (.node (.node (.leaf 13936643) (.leaf 14019719)) (.node (.leaf 14102795) (.leaf 14185871)))) (.node (.node (.node (.leaf 14268947) (.leaf 14352023)) (.node (.leaf 14435099) (.leaf 14518175))) (.node (.node (.leaf 14601251) (.leaf 14684327)) (.node (.leaf 14767403) (.leaf 14850479))))) (.node (.node (.node (.node (.leaf 14933555) (.leaf 15016631)) (.node (.leaf 15099707) (.leaf 15182783))) (.node (.node (.leaf 15265859) (.leaf 15348935)) (.node (.leaf 15432011) (.leaf 15515087)))) (.node (.node (.node (.leaf 15598163) (.leaf 15681239)) (.node (.leaf 15764315) (.leaf 15847391))) (.node (.node (.leaf 15930467) (.leaf 16013543)) (.node (.leaf 16096619) (.leaf 16179695))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 16262771) (.leaf 16345847)) (.node (.leaf 16428923) (.leaf 16511999))) (.node (.node (.leaf 16595075) (.leaf 16678151)) (.node (.leaf 16761227) (.leaf 16844303)))) (.node (.node (.node (.leaf 16927379) (.leaf 17010455)) (.node (.leaf 17093531) (.leaf 17176607))) (.node (.node (.leaf 17259683) (.leaf 17342759)) (.node (.leaf 17425835) (.leaf 17508911))))) (.node (.node (.node (.node (.leaf 17591987) (.leaf 17675063)) (.node (.leaf 17758139) (.leaf 17841215))) (.node (.node (.leaf 17924291) (.leaf 18007367)) (.node (.leaf 18090443) (.leaf 18173519)))) (.node (.node (.node (.leaf 18256595) (.leaf 18339671)) (.node (.leaf 18422747) (.leaf 18505823))) (.node (.node (.leaf 18588899) (.leaf 18671975)) (.node (.leaf 18755051) (.leaf 18838127)))))) (.node (.node (.node (.node (.node (.leaf 18921203) (.leaf 19004279)) (.node (.leaf 19087355) (.leaf 19170431))) (.node (.node (.leaf 19253507) (.leaf 19336583)) (.node (.leaf 19419659) (.leaf 19502735)))) (.node (.node (.node (.leaf 19585811) (.leaf 19668887)) (.node (.leaf 19751963) (.leaf 19835039))) (.node (.node (.leaf 19918115) (.leaf 20001191)) (.node (.leaf 20084267) (.leaf 20167343))))) (.node (.node (.node (.node (.leaf 20250419) (.leaf 20333495)) (.node (.leaf 20416571) (.leaf 20499647))) (.node (.node (.leaf 20582723) (.leaf 20665799)) (.node (.leaf 20748875) (.leaf 20831951)))) (.node (.node (.node (.leaf 20915027) (.leaf 20998103)) (.node (.leaf 21081179) (.leaf 21164255))) (.node (.node (.leaf 21247331) (.leaf 21330407)) (.node (.leaf 21413483) (.leaf 21496559))))))) (.node (.node (.node (.node (.node (.node (.leaf 21579635) (.leaf 21662711)) (.node (.leaf 21745787) (.leaf 21828863))) (.node (.node (.leaf 21911939) (.leaf 21995015)) (.node (.leaf 22078091) (.leaf 22161167)))) (.node (.node (.node (.leaf 22244243) (.leaf 22327319)) (.node (.leaf 22410395) (.leaf 22493471))) (.node (.node (.leaf 22576547) (.leaf 22659623)) (.node (.leaf 22742699) (.leaf 22825775))))) (.node (.node (.node (.node (.leaf 22908851) (.leaf 22991927)) (.node (.leaf 23075003) (.leaf 23158079))) (.node (.node (.leaf 23241155) (.leaf 23324231)) (.node (.leaf 23407307) (.leaf 23490383)))) (.node (.node (.node (.leaf 23573459) (.leaf 23656535)) (.node (.leaf 23739611) (.leaf 23822687))) (.node (.node (.leaf 23905763) (.leaf 23988839)) (.node (.leaf 24071915) (.leaf 24154991)))))) (.node (.node (.node (.node (.node (.leaf 24238067) (.leaf 24321143)) (.node (.leaf 24404219) (.leaf 24487295))) (.node (.node (.leaf 24570371) (.leaf 24653447)) (.node (.leaf 24736523) (.leaf 24819599)))) (.node (.node (.node (.leaf 24902675) (.leaf 24985751)) (.node (.leaf 25068827) (.leaf 25151903))) (.node (.node (.leaf 25234979) (.leaf 25318055)) (.node (.leaf 25401131) (.leaf 25484207))))) (.node (.node (.node (.node (.leaf 25567283) (.leaf 25650359)) (.node (.leaf 25733435) (.leaf 25816511))) (.node (.node (.leaf 25899587) (.leaf 25982663)) (.node (.leaf 26065739) (.leaf 26148815)))) (.node (.node (.node (.leaf 26231891) (.leaf 26314967)) (.node (.leaf 26398043) (.leaf 26481119))) (.node (.node (.leaf 26564195) (.leaf 26647271)) (.node (.leaf 26730347) (.leaf 26813423)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 26896499) (.leaf 26979575)) (.node (.leaf 27062651) (.leaf 27145727))) (.node (.node (.leaf 27228803) (.leaf 27311879)) (.node (.leaf 27394955) (.leaf 27478031)))) (.node (.node (.node (.leaf 27561107) (.leaf 27644183)) (.node (.leaf 27727259) (.leaf 27810335))) (.node (.node (.leaf 27893411) (.leaf 27976487)) (.node (.leaf 28059563) (.leaf 28142639))))) (.node (.node (.node (.node (.leaf 28225715) (.leaf 28308791)) (.node (.leaf 28391867) (.leaf 28474943))) (.node (.node (.leaf 28558019) (.leaf 28641095)) (.node (.leaf 28724171) (.leaf 28807247)))) (.node (.node (.node (.leaf 28890323) (.leaf 28973399)) (.node (.leaf 29056475) (.leaf 29139551))) (.node (.node (.leaf 29222627) (.leaf 29305703)) (.node (.leaf 29388779) (.leaf 29471855)))))) (.node (.node (.node (.node (.node (.leaf 29554931) (.leaf 29638007)) (.node (.leaf 29721083) (.leaf 29804159))) (.node (.node (.leaf 29887235) (.leaf 29970311)) (.node (.leaf 30053387) (.leaf 30136463)))) (.node (.node (.node (.leaf 30219539) (.leaf 30302615)) (.node (.leaf 30385691) (.leaf 30468767))) (.node (.node (.leaf 30551843) (.leaf 30634919)) (.node (.leaf 30717995) (.leaf 30801071))))) (.node (.node (.node (.node (.leaf 30884147) (.leaf 30967223)) (.node (.leaf 31050299) (.leaf 31133375))) (.node (.node (.leaf 31216451) (.leaf 31299527)) (.node (.leaf 31382603) (.leaf 31465679)))) (.node (.node (.node (.leaf 31548755) (.leaf 31631831)) (.node (.leaf 31714907) (.leaf 31797983))) (.node (.node (.leaf 31881059) (.leaf 31964135)) (.node (.leaf 32047211) (.leaf 32130287))))))) (.node (.node (.node (.node (.node (.node (.leaf 32213363) (.leaf 32296439)) (.node (.leaf 32379515) (.leaf 32462591))) (.node (.node (.leaf 32545667) (.leaf 32628743)) (.node (.leaf 32711819) (.leaf 32794895)))) (.node (.node (.node (.leaf 32877971) (.leaf 32961047)) (.node (.leaf 33044123) (.leaf 33127199))) (.node (.node (.leaf 33210275) (.leaf 33293351)) (.node (.leaf 33376427) (.leaf 33459503))))) (.node (.node (.node (.node (.leaf 33542579) (.leaf 33625655)) (.node (.leaf 33708731) (.leaf 33791807))) (.node (.node (.leaf 33874883) (.leaf 33957959)) (.node (.leaf 34041035) (.leaf 34124111)))) (.node (.node (.node (.leaf 34207187) (.leaf 34290263)) (.node (.leaf 34373339) (.leaf 34456415))) (.node (.node (.leaf 34539491) (.leaf 34622567)) (.node (.leaf 34705643) (.leaf 34788719)))))) (.node (.node (.node (.node (.node (.leaf 34871795) (.leaf 34954871)) (.node (.leaf 35037947) (.leaf 35121023))) (.node (.node (.leaf 35204099) (.leaf 35287175)) (.node (.leaf 35370251) (.leaf 35453327)))) (.node (.node (.node (.leaf 35536403) (.leaf 35619479)) (.node (.leaf 35702555) (.leaf 35785631))) (.node (.node (.leaf 35868707) (.leaf 35951783)) (.node (.leaf 36034859) (.leaf 36117935))))) (.node (.node (.node (.node (.leaf 36201011) (.leaf 36284087)) (.node (.leaf 36367163) (.leaf 36450239))) (.node (.node (.leaf 36533315) (.leaf 36616391)) (.node (.leaf 36699467) (.leaf 36782543)))) (.node (.node (.node (.leaf 36865619) (.leaf 36948695)) (.node (.leaf 37031771) (.leaf 37114847))) (.node (.node (.leaf 37197923) (.leaf 37280999)) (.node (.leaf 37364075) (.leaf 37447151))))))))))
private def pT_g5_1_10 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24531) (.leaf 27339))) (.node (.node (.leaf 30381) (.leaf 33670)) (.node (.leaf 37219) (.leaf 41041)))) (.node (.node (.node (.leaf 45150) (.leaf 49560)) (.node (.leaf 54285) (.leaf 59339))) (.node (.node (.leaf 64737) (.leaf 70492)) (.node (.leaf 76620) (.leaf 83134))))) (.node (.node (.node (.node (.leaf 90050) (.leaf 97381)) (.node (.leaf 105144) (.leaf 113351))) (.node (.node (.leaf 122019) (.leaf 131161)) (.node (.leaf 140793) (.leaf 150928)))) (.node (.node (.node (.leaf 161583) (.leaf 172770)) (.node (.leaf 184506) (.leaf 196804))) (.node (.node (.leaf 209680) (.leaf 223147)) (.node (.leaf 237222) (.leaf 251917))))))) (.node (.node (.node (.node (.node (.node (.leaf 267249) (.leaf 283231)) (.node (.leaf 299879) (.leaf 317206))) (.node (.node (.leaf 335229) (.leaf 353960)) (.node (.leaf 373416) (.leaf 393610)))) (.node (.node (.node (.leaf 414558) (.leaf 436273)) (.node (.leaf 458772) (.leaf 482067))) (.node (.node (.leaf 506175) (.leaf 531109)) (.node (.leaf 556885) (.leaf 583516))))) (.node (.node (.node (.node (.leaf 611019) (.leaf 639406)) (.node (.leaf 668694) (.leaf 698896))) (.node (.node (.leaf 730028) (.leaf 762103)) (.node (.leaf 795138) (.leaf 829145)))) (.node (.node (.node (.leaf 864141) (.leaf 900139)) (.node (.leaf 937155) (.leaf 975202))) (.node (.node (.leaf 1014297) (.leaf 1054452)) (.node (.leaf 1095684) (.leaf 1138006)))))) (.node (.node (.node (.node (.node (.leaf 1181434) (.leaf 1225981)) (.node (.leaf 1271664) (.leaf 1318495))) (.node (.node (.leaf 1366491) (.leaf 1415665)) (.node (.leaf 1466033) (.leaf 1517608)))) (.node (.node (.node (.leaf 1570407) (.leaf 1624442)) (.node (.leaf 1679730) (.leaf 1736284))) (.node (.node (.leaf 1794120) (.leaf 1853251)) (.node (.leaf 1913694) (.leaf 1975461))))) (.node (.node (.node (.node (.leaf 2038569) (.leaf 2103031)) (.node (.leaf 2168863) (.leaf 2236078))) (.node (.node (.leaf 2304693) (.leaf 2374720)) (.node (.leaf 2446176) (.leaf 2519074)))) (.node (.node (.node (.leaf 2593430) (.leaf 2669257)) (.node (.leaf 2746572) (.leaf 2825387))) (.node (.node (.leaf 2905719) (.leaf 2987581)) (.node (.leaf 3070989) (.leaf 3155956)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3242498) (.leaf 3330628)) (.node (.leaf 3420361) (.leaf 3511711))) (.node (.node (.leaf 3604692) (.leaf 3699318)) (.node (.leaf 3795603) (.leaf 3893560)))) (.node (.node (.node (.leaf 3993202) (.leaf 4094542)) (.node (.leaf 4197592) (.leaf 4302364))) (.node (.node (.leaf 4408870) (.leaf 4517121)) (.node (.leaf 4627128) (.leaf 4738902))))) (.node (.node (.node (.node (.leaf 4852453) (.leaf 4967791)) (.node (.leaf 5084926) (.leaf 5203867))) (.node (.node (.leaf 5324623) (.leaf 5447203)) (.node (.leaf 5571615) (.leaf 5697867)))) (.node (.node (.node (.leaf 5825967) (.leaf 5955922)) (.node (.leaf 6087739) (.leaf 6221425))) (.node (.node (.leaf 6356986) (.leaf 6494428)) (.node (.leaf 6633757) (.leaf 6774978)))))) (.node (.node (.node (.node (.node (.leaf 6918096) (.leaf 7063116)) (.node (.leaf 7210042) (.leaf 7358878))) (.node (.node (.leaf 7509628) (.leaf 7662295)) (.node (.leaf 7816882) (.leaf 7973392)))) (.node (.node (.node (.leaf 8131827) (.leaf 8292189)) (.node (.leaf 8454480) (.leaf 8618701))) (.node (.node (.leaf 8784853) (.leaf 8952937)) (.node (.leaf 9122953) (.leaf 9294901))))) (.node (.node (.node (.node (.leaf 9468781) (.leaf 9644593)) (.node (.leaf 9822337) (.leaf 10002013))) (.node (.node (.leaf 10183621) (.leaf 10367161)) (.node (.leaf 10552633) (.leaf 10740037)))) (.node (.node (.node (.leaf 10929373) (.leaf 11120641)) (.node (.leaf 11313841) (.leaf 11508973))) (.node (.node (.leaf 11706037) (.leaf 11905033)) (.node (.leaf 12105961) (.leaf 12308821))))))) (.node (.node (.node (.node (.node (.node (.leaf 12513613) (.leaf 12720337)) (.node (.leaf 12928993) (.leaf 13139581))) (.node (.node (.leaf 13352101) (.leaf 13566553)) (.node (.leaf 13782937) (.leaf 14001253)))) (.node (.node (.node (.leaf 14221501) (.leaf 14443681)) (.node (.leaf 14667793) (.leaf 14893837))) (.node (.node (.leaf 15121813) (.leaf 15351721)) (.node (.leaf 15583561) (.leaf 15817333))))) (.node (.node (.node (.node (.leaf 16053037) (.leaf 16290673)) (.node (.leaf 16530241) (.leaf 16771741))) (.node (.node (.leaf 17015173) (.leaf 17260537)) (.node (.leaf 17507833) (.leaf 17757061)))) (.node (.node (.node (.leaf 18008221) (.leaf 18261313)) (.node (.leaf 18516337) (.leaf 18773293))) (.node (.node (.leaf 19032181) (.leaf 19293001)) (.node (.leaf 19555753) (.leaf 19820437)))))) (.node (.node (.node (.node (.node (.leaf 20087053) (.leaf 20355601)) (.node (.leaf 20626081) (.leaf 20898493))) (.node (.node (.leaf 21172837) (.leaf 21449113)) (.node (.leaf 21727321) (.leaf 22007461)))) (.node (.node (.node (.leaf 22289533) (.leaf 22573537)) (.node (.leaf 22859473) (.leaf 23147341))) (.node (.node (.leaf 23437141) (.leaf 23728873)) (.node (.leaf 24022537) (.leaf 24318133))))) (.node (.node (.node (.node (.leaf 24615661) (.leaf 24915121)) (.node (.leaf 25216513) (.leaf 25519837))) (.node (.node (.leaf 25825093) (.leaf 26132281)) (.node (.leaf 26441401) (.leaf 26752453)))) (.node (.node (.node (.leaf 27065437) (.leaf 27380353)) (.node (.leaf 27697201) (.leaf 28015981))) (.node (.node (.leaf 28336693) (.leaf 28659337)) (.node (.leaf 28983913) (.leaf 29310421))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 29638861) (.leaf 29969233)) (.node (.leaf 30301537) (.leaf 30635773))) (.node (.node (.leaf 30971941) (.leaf 31310041)) (.node (.leaf 31650073) (.leaf 31992037)))) (.node (.node (.node (.leaf 32335933) (.leaf 32681761)) (.node (.leaf 33029521) (.leaf 33379213))) (.node (.node (.leaf 33730837) (.leaf 34084393)) (.node (.leaf 34439881) (.leaf 34797301))))) (.node (.node (.node (.node (.leaf 35156653) (.leaf 35517937)) (.node (.leaf 35881153) (.leaf 36246301))) (.node (.node (.leaf 36613381) (.leaf 36982393)) (.node (.leaf 37353337) (.leaf 37726213)))) (.node (.node (.node (.leaf 38101021) (.leaf 38477761)) (.node (.leaf 38856433) (.leaf 39237037))) (.node (.node (.leaf 39619573) (.leaf 40004041)) (.node (.leaf 40390441) (.leaf 40778773)))))) (.node (.node (.node (.node (.node (.leaf 41169037) (.leaf 41561233)) (.node (.leaf 41955361) (.leaf 42351421))) (.node (.node (.leaf 42749413) (.leaf 43149337)) (.node (.leaf 43551193) (.leaf 43954981)))) (.node (.node (.node (.leaf 44360701) (.leaf 44768353)) (.node (.leaf 45177937) (.leaf 45589453))) (.node (.node (.leaf 46002901) (.leaf 46418281)) (.node (.leaf 46835593) (.leaf 47254837))))) (.node (.node (.node (.node (.leaf 47676013) (.leaf 48099121)) (.node (.leaf 48524161) (.leaf 48951133))) (.node (.node (.leaf 49380037) (.leaf 49810873)) (.node (.leaf 50243641) (.leaf 50678341)))) (.node (.node (.node (.leaf 51114973) (.leaf 51553537)) (.node (.leaf 51994033) (.leaf 52436461))) (.node (.node (.leaf 52880821) (.leaf 53327113)) (.node (.leaf 53775337) (.leaf 54225493))))))) (.node (.node (.node (.node (.node (.node (.leaf 54677581) (.leaf 55131601)) (.node (.leaf 55587553) (.leaf 56045437))) (.node (.node (.leaf 56505253) (.leaf 56967001)) (.node (.leaf 57430681) (.leaf 57896293)))) (.node (.node (.node (.leaf 58363837) (.leaf 58833313)) (.node (.leaf 59304721) (.leaf 59778061))) (.node (.node (.leaf 60253333) (.leaf 60730537)) (.node (.leaf 61209673) (.leaf 61690741))))) (.node (.node (.node (.node (.leaf 62173741) (.leaf 62658673)) (.node (.leaf 63145537) (.leaf 63634333))) (.node (.node (.leaf 64125061) (.leaf 64617721)) (.node (.leaf 65112313) (.leaf 65608837)))) (.node (.node (.node (.leaf 66107293) (.leaf 66607681)) (.node (.leaf 67110001) (.leaf 67614253))) (.node (.node (.leaf 68120437) (.leaf 68628553)) (.node (.leaf 69138601) (.leaf 69650581)))))) (.node (.node (.node (.node (.node (.leaf 70164493) (.leaf 70680337)) (.node (.leaf 71198113) (.leaf 71717821))) (.node (.node (.leaf 72239461) (.leaf 72763033)) (.node (.leaf 73288537) (.leaf 73815973)))) (.node (.node (.node (.leaf 74345341) (.leaf 74876641)) (.node (.leaf 75409873) (.leaf 75945037))) (.node (.node (.leaf 76482133) (.leaf 77021161)) (.node (.leaf 77562121) (.leaf 78105013))))) (.node (.node (.node (.node (.leaf 78649837) (.leaf 79196593)) (.node (.leaf 79745281) (.leaf 80295901))) (.node (.node (.leaf 80848453) (.leaf 81402937)) (.node (.leaf 81959353) (.leaf 82517701)))) (.node (.node (.node (.leaf 83077981) (.leaf 83640193)) (.node (.leaf 84204337) (.leaf 84770413))) (.node (.node (.leaf 85338421) (.leaf 85908361)) (.node (.leaf 86480233) (.leaf 87054037)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 87629773) (.leaf 88207441)) (.node (.leaf 88787041) (.leaf 89368573))) (.node (.node (.leaf 89952037) (.leaf 90537433)) (.node (.leaf 91124761) (.leaf 91714021)))) (.node (.node (.node (.leaf 92305213) (.leaf 92898337)) (.node (.leaf 93493393) (.leaf 94090381))) (.node (.node (.leaf 94689301) (.leaf 95290153)) (.node (.leaf 95892937) (.leaf 96497653))))) (.node (.node (.node (.node (.leaf 97104301) (.leaf 97712881)) (.node (.leaf 98323393) (.leaf 98935837))) (.node (.node (.leaf 99550213) (.leaf 100166521)) (.node (.leaf 100784761) (.leaf 101404933)))) (.node (.node (.node (.leaf 102027037) (.leaf 102651073)) (.node (.leaf 103277041) (.leaf 103904941))) (.node (.node (.leaf 104534773) (.leaf 105166537)) (.node (.leaf 105800233) (.leaf 106435861)))))) (.node (.node (.node (.node (.node (.leaf 107073421) (.leaf 107712913)) (.node (.leaf 108354337) (.leaf 108997693))) (.node (.node (.leaf 109642981) (.leaf 110290201)) (.node (.leaf 110939353) (.leaf 111590437)))) (.node (.node (.node (.leaf 112243453) (.leaf 112898401)) (.node (.leaf 113555281) (.leaf 114214093))) (.node (.node (.leaf 114874837) (.leaf 115537513)) (.node (.leaf 116202121) (.leaf 116868661))))) (.node (.node (.node (.node (.leaf 117537133) (.leaf 118207537)) (.node (.leaf 118879873) (.leaf 119554141))) (.node (.node (.leaf 120230341) (.leaf 120908473)) (.node (.leaf 121588537) (.leaf 122270533)))) (.node (.node (.node (.leaf 122954461) (.leaf 123640321)) (.node (.leaf 124328113) (.leaf 125017837))) (.node (.node (.leaf 125709493) (.leaf 126403081)) (.node (.leaf 127098601) (.leaf 127796053))))))) (.node (.node (.node (.node (.node (.node (.leaf 128495437) (.leaf 129196753)) (.node (.leaf 129900001) (.leaf 130605181))) (.node (.node (.leaf 131312293) (.leaf 132021337)) (.node (.leaf 132732313) (.leaf 133445221)))) (.node (.node (.node (.leaf 134160061) (.leaf 134876833)) (.node (.leaf 135595537) (.leaf 136316173))) (.node (.node (.leaf 137038741) (.leaf 137763241)) (.node (.leaf 138489673) (.leaf 139218037))))) (.node (.node (.node (.node (.leaf 139948333) (.leaf 140680561)) (.node (.leaf 141414721) (.leaf 142150813))) (.node (.node (.leaf 142888837) (.leaf 143628793)) (.node (.leaf 144370681) (.leaf 145114501)))) (.node (.node (.node (.leaf 145860253) (.leaf 146607937)) (.node (.leaf 147357553) (.leaf 148109101))) (.node (.node (.leaf 148862581) (.leaf 149617993)) (.node (.leaf 150375337) (.leaf 151134613)))))) (.node (.node (.node (.node (.node (.leaf 151895821) (.leaf 152658961)) (.node (.leaf 153424033) (.leaf 154191037))) (.node (.node (.leaf 154959973) (.leaf 155730841)) (.node (.leaf 156503641) (.leaf 157278373)))) (.node (.node (.node (.leaf 158055037) (.leaf 158833633)) (.node (.leaf 159614161) (.leaf 160396621))) (.node (.node (.leaf 161181013) (.leaf 161967337)) (.node (.leaf 162755593) (.leaf 163545781))))) (.node (.node (.node (.node (.leaf 164337901) (.leaf 165131953)) (.node (.leaf 165927937) (.leaf 166725853))) (.node (.node (.leaf 167525701) (.leaf 168327481)) (.node (.leaf 169131193) (.leaf 169936837)))) (.node (.node (.node (.leaf 170744413) (.leaf 171553921)) (.node (.leaf 172365361) (.leaf 173178733))) (.node (.node (.leaf 173994037) (.leaf 174811273)) (.node (.leaf 175630441) (.leaf 176451541))))))))))
private theorem hpT_g5_1_10 : buildWUTables 86 41 = (pB_g5_1_10, pT_g5_1_10) := by decide +kernel
private def pTbl_g5_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 7 => (pB_g5_1_7, pT_g5_1_7)
  | 10 => (pB_g5_1_10, pT_g5_1_10)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g5_1_4_7 : statsWU 270 73 41 = (329707, 50362920, 15661434, 9242359278) := by decide +kernel
private def ivs_g5_1_4 : List AQInterval := [⟨7, 226, 6, 517065, 1015065, 84746345529, 84072698064, 0⟩, ⟨7, 240, 6, 1015066, 1617759, 23640383075, 22993770913, 0⟩, ⟨7, 181, 0, 1617760, 4410000, 0, 0, 0⟩]
private def mask_g5_1_4 (i : Nat) : Bool := (i == 7)
private def pSt_g5_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (329707, 50362920, 15661434, 9242359278)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_4 : checkProfileCanon true 4 5 1 ivs_g5_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_4) (mask := mask_g5_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_7.symm)
    (by intro i hi; unfold mask_g5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_4_7.symm)
    (by decide +kernel)

private theorem hst_g5_1_5_7 : statsWU 269 73 41 = (328301, 49983300, 15593243, 9139861878) := by decide +kernel
private def ivs_g5_1_5 : List AQInterval := [⟨7, 233, 6, 648136, 1235990, 65696336220, 65022774507, 0⟩, ⟨7, 235, 5, 1235991, 1824047, 75808688149, 75272835017, 0⟩, ⟨7, 179, 0, 1824048, 4410000, 0, 0, 0⟩]
private def mask_g5_1_5 (i : Nat) : Bool := (i == 7)
private def pSt_g5_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (328301, 49983300, 15593243, 9139861878)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_5 : checkProfileCanon true 5 5 1 ivs_g5_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_5) (mask := mask_g5_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_7.symm)
    (by intro i hi; unfold mask_g5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_5_7.symm)
    (by decide +kernel)

private theorem hst_g5_1_6_7 : statsWU 268 73 41 = (326895, 49605086, 15525052, 9038122312) := by decide +kernel
private def ivs_g5_1_6 : List AQInterval := [⟨7, 239, 6, 779207, 1416131, 46012336220, 45342681781, 0⟩, ⟨7, 242, 5, 1416132, 2064982, 60920672286, 60381476811, 0⟩, ⟨7, 176, 0, 2064983, 4410000, 0, 0, 0⟩]
private def mask_g5_1_6 (i : Nat) : Bool := (i == 7)
private def pSt_g5_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (326895, 49605086, 15525052, 9038122312)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_6 : checkProfileCanon true 6 5 1 ivs_g5_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_6) (mask := mask_g5_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_7.symm)
    (by intro i hi; unfold mask_g5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_6_7.symm)
    (by decide +kernel)

private theorem hst_g5_1_7_7 : statsWU 267 73 41 = (325489, 49228278, 15456861, 8937137768) := by decide +kernel
private def ivs_g5_1_7 : List AQInterval := [⟨7, 244, 6, 910278, 1570580, 25694345529, 25032419886, 0⟩, ⟨7, 247, 5, 1570581, 2244546, 44048672286, 43512825903, 0⟩, ⟨7, 176, 0, 2244547, 4410000, 0, 0, 0⟩]
private def mask_g5_1_7 (i : Nat) : Bool := (i == 7)
private def pSt_g5_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (325489, 49228278, 15456861, 8937137768)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_7 : checkProfileCanon true 7 5 1 ivs_g5_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_7) (mask := mask_g5_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_7.symm)
    (by intro i hi; unfold mask_g5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_7_7.symm)
    (by decide +kernel)

private theorem hst_g5_1_8_7 : statsWU 266 73 41 = (324083, 48852876, 15388670, 8836905434) := by decide +kernel
private def ivs_g5_1_8 : List AQInterval := [⟨7, 241, 6, 1041349, 1465031, 23564373646, 22914033257, 0⟩, ⟨7, 243, 5, 1465032, 2109330, 40158704065, 39636246110, 0⟩, ⟨7, 190, 0, 2109331, 4410000, 400710000000, 400630459065, 0⟩]
private def mask_g5_1_8 (i : Nat) : Bool := (i == 7)
private def pSt_g5_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (324083, 48852876, 15388670, 8836905434)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_8 : checkProfileCanon true 8 5 1 ivs_g5_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_8) (mask := mask_g5_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_7.symm)
    (by intro i hi; unfold mask_g5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_8_7.symm)
    (by decide +kernel)

private theorem hst_g5_1_9_7 : statsWU 265 73 41 = (322677, 48478880, 15320479, 8737422498) := by decide +kernel
private def ivs_g5_1_9 : List AQInterval := [⟨7, 245, 6, 1172420, 1600800, 2760392529, 2121678285, 0⟩, ⟨7, 248, 5, 1600801, 2212820, 44940664379, 44401501855, 0⟩, ⟨7, 221, 2, 2212821, 4257403, 236309496000, 236062500465, 0⟩, ⟨7, 146, 0, 4257404, 4410000, 0, 0, 0⟩]
private def mask_g5_1_9 (i : Nat) : Bool := (i == 7)
private def pSt_g5_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (322677, 48478880, 15320479, 8737422498)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_9 : checkProfileCanon true 9 5 1 ivs_g5_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_9) (mask := mask_g5_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_7.symm)
    (by intro i hi; unfold mask_g5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_9_7.symm)
    (by decide +kernel)

private theorem hst_g5_1_10_7 : statsWU 264 73 41 = (321271, 48106290, 15252288, 8638686148) := by decide +kernel
private def ivs_g5_1_10 : List AQInterval := [⟨7, 247, 6, 1303491, 1472474, 0, 0, 0⟩, ⟨7, 244, 5, 1472475, 2076304, 41062696101, 40536896994, 0⟩, ⟨7, 246, 4, 2076305, 2845673, 77024966438, 76599352663, 0⟩, ⟨7, 173, 0, 2845674, 4410000, 0, 0, 0⟩]
private def mask_g5_1_10 (i : Nat) : Bool := (i == 7)
private def pSt_g5_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (321271, 48106290, 15252288, 8638686148)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_10 : checkProfileCanon true 10 5 1 ivs_g5_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_10) (mask := mask_g5_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_7.symm)
    (by intro i hi; unfold mask_g5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_10_7.symm)
    (by decide +kernel)

private theorem hst_g5_1_11_7 : statsWU 263 73 41 = (319865, 47735106, 15184097, 8540693572) := by decide +kernel
private def ivs_g5_1_11 : List AQInterval := [⟨7, 245, 5, 1434562, 2064670, 41940688149, 41411557815, 0⟩, ⟨7, 244, 4, 2064671, 2743231, 74448979210, 74028947255, 0⟩, ⟨7, 183, 0, 2743232, 4410000, 369778000000, 369704599067, 0⟩]
private def mask_g5_1_11 (i : Nat) : Bool := (i == 7)
private def pSt_g5_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (319865, 47735106, 15184097, 8540693572)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_11 : checkProfileCanon true 11 5 1 ivs_g5_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_11) (mask := mask_g5_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_7.symm)
    (by intro i hi; unfold mask_g5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_11_7.symm)
    (by decide +kernel)

private theorem hst_g5_1_12_7 : statsWU 262 73 41 = (318459, 47365328, 15115906, 8443441958) := by decide +kernel
private def ivs_g5_1_12 : List AQInterval := [⟨7, 250, 5, 1565633, 2100852, 46318648621, 45772956638, 0⟩, ⟨7, 245, 4, 2100853, 2747939, 75730972821, 75308149956, 0⟩, ⟨7, 203, 1, 2747940, 4410000, 288063761600, 287911936096, 0⟩]
private def mask_g5_1_12 (i : Nat) : Bool := (i == 7)
private def pSt_g5_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (318459, 47365328, 15115906, 8443441958)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_12 : checkProfileCanon true 12 5 1 ivs_g5_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_12) (mask := mask_g5_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_7.symm)
    (by intro i hi; unfold mask_g5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_12_7.symm)
    (by decide +kernel)

private theorem hst_g5_1_13_7 : statsWU 261 73 41 = (317053, 46996956, 15047715, 8346928494) := by decide +kernel
private def ivs_g5_1_13 : List AQInterval := [⟨7, 255, 5, 1696704, 2273918, 29446648621, 28904305730, 0⟩, ⟨7, 250, 4, 2273919, 2973859, 62962966438, 62540143970, 0⟩, ⟨7, 188, 0, 2973860, 4410000, 381026000000, 380950366339, 0⟩]
private def mask_g5_1_13 (i : Nat) : Bool := (i == 7)
private def pSt_g5_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (317053, 46996956, 15047715, 8346928494)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_13 : checkProfileCanon true 13 5 1 ivs_g5_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_13) (mask := mask_g5_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_7.symm)
    (by intro i hi; unfold mask_g5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_13_7.symm)
    (by decide +kernel)

private theorem hst_g5_1_14_7 : statsWU 260 73 41 = (315647, 46629990, 14979524, 8251150368) := by decide +kernel
private def ivs_g5_1_14 : List AQInterval := [⟨7, 259, 5, 1827775, 2425455, 11686656490, 11150962952, 0⟩, ⟨7, 255, 4, 2425456, 3192096, 50204960062, 49782138785, 0⟩, ⟨7, 185, 0, 3192097, 4410000, 369778000000, 369704599067, 0⟩]
private def mask_g5_1_14 (i : Nat) : Bool := (i == 7)
private def pSt_g5_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (315647, 46629990, 14979524, 8251150368)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_14 : checkProfileCanon true 14 5 1 ivs_g5_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_14) (mask := mask_g5_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_7.symm)
    (by intro i hi; unfold mask_g5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_14_7.symm)
    (by decide +kernel)

private theorem hst_g5_1_15_10 : statsWU 227 86 41 = (357420, 47939521, 19788727, 7506806125) := by decide +kernel
private def ivs_g5_1_15 : List AQInterval := [⟨10, 235, 5, 1958846, 2396935, 43086531885, 42495137262, 0⟩, ⟨10, 232, 4, 2396936, 3239486, 71014861349, 70548720226, 0⟩, ⟨10, 161, 0, 3239487, 4410000, 386398000000, 386321299997, 0⟩]
private def mask_g5_1_15 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (357420, 47939521, 19788727, 7506806125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_15 : checkProfileCanon true 15 5 1 ivs_g5_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_15) (mask := mask_g5_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_15_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_16_10 : statsWU 226 86 41 = (355488, 47500957, 19678386, 7407252097) := by decide +kernel
private def ivs_g5_1_16 : List AQInterval := [⟨10, 243, 5, 2089917, 2657076, 23962502615, 23363283916, 0⟩, ⟨10, 241, 4, 2657077, 3586606, 62388821560, 61908596465, 0⟩, ⟨10, 156, 0, 3586607, 4410000, 359352000000, 359280668628, 0⟩]
private def mask_g5_1_16 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (355488, 47500957, 19678386, 7407252097)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_16 : checkProfileCanon true 16 5 1 ivs_g5_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_16) (mask := mask_g5_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_16_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_17_10 : statsWU 225 86 41 = (353556, 47064325, 19568045, 7308573265) := by decide +kernel
private def ivs_g5_1_17 : List AQInterval := [⟨10, 248, 5, 2220988, 2854975, 778502615, 183885940, 0⟩, ⟨10, 223, 3, 2854976, 3890169, 135961155101, 135598741741, 0⟩, ⟨10, 153, 0, 3890170, 4410000, 343896000000, 343827736644, 0⟩]
private def mask_g5_1_17 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (353556, 47064325, 19568045, 7308573265)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_17 : checkProfileCanon true 17 5 1 ivs_g5_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_17) (mask := mask_g5_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_17_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_18_10 : statsWU 224 86 41 = (351624, 46629625, 19457704, 7210765765) := by decide +kernel
private def ivs_g5_1_18 : List AQInterval := [⟨10, 249, 5, 2352059, 2546850, 0, 0, 0⟩, ⟨10, 239, 4, 2546851, 3472966, 55330837351, 54858282296, 0⟩, ⟨10, 183, 1, 3472967, 4410000, 275051745375, 274896061428, 0⟩]
private def mask_g5_1_18 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (351624, 46629625, 19457704, 7210765765)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_18 : checkProfileCanon true 18 5 1 ivs_g5_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_18) (mask := mask_g5_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_18_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_19_10 : statsWU 223 86 41 = (349692, 46196857, 19347363, 7113825733) := by decide +kernel
private def ivs_g5_1_19 : List AQInterval := [⟨10, 239, 4, 2483130, 3318608, 78194805948, 77705245398, 0⟩, ⟨10, 203, 2, 3318609, 4410000, 176977480195, 176735987477, 0⟩]
private def mask_g5_1_19 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (349692, 46196857, 19347363, 7113825733)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_19 : checkProfileCanon true 19 5 1 ivs_g5_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_19) (mask := mask_g5_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_19_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_20_10 : statsWU 222 86 41 = (347760, 45766021, 19237022, 7017749305) := by decide +kernel
private def ivs_g5_1_20 : List AQInterval := [⟨10, 245, 4, 2614201, 3563200, 62100790525, 61608301703, 0⟩, ⟨10, 203, 2, 3563201, 4410000, 159323488635, 159088850916, 0⟩]
private def mask_g5_1_20 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (347760, 45766021, 19237022, 7017749305)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_20 : checkProfileCanon true 20 5 1 ivs_g5_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_20) (mask := mask_g5_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_20_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_21_10 : statsWU 221 86 41 = (345828, 45337117, 19126681, 6922532617) := by decide +kernel
private def ivs_g5_1_21 : List AQInterval := [⟨10, 251, 4, 2745272, 3791713, 45900775302, 45405458649, 0⟩, ⟨10, 202, 2, 3791714, 4410000, 121005509893, 120786917723, 0⟩]
private def mask_g5_1_21 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (345828, 45337117, 19126681, 6922532617)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_21 : checkProfileCanon true 21 5 1 ivs_g5_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_21) (mask := mask_g5_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_21_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_22_10 : statsWU 220 86 41 = (343896, 44910145, 19016340, 6828171805) := by decide +kernel
private def ivs_g5_1_22 : List AQInterval := [⟨10, 255, 4, 2876343, 3973163, 26580775302, 26089293669, 0⟩, ⟨10, 202, 2, 3973164, 4410000, 103351518445, 103139825738, 0⟩]
private def mask_g5_1_22 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (343896, 44910145, 19016340, 6828171805)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_22 : checkProfileCanon true 22 5 1 ivs_g5_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_22) (mask := mask_g5_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_22_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_23_10 : statsWU 219 86 41 = (341964, 44485105, 18905999, 6734663005) := by decide +kernel
private def ivs_g5_1_23 : List AQInterval := [⟨10, 256, 4, 3007414, 3930994, 25226767769, 24732564304, 0⟩, ⟨10, 203, 2, 3930995, 4410000, 123971505626, 123750630706, 0⟩]
private def mask_g5_1_23 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (341964, 44485105, 18905999, 6734663005)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_23 : checkProfileCanon true 23 5 1 ivs_g5_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_23) (mask := mask_g5_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_23_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_24_10 : statsWU 218 86 41 = (340032, 44061997, 18795658, 6642002353) := by decide +kernel
private def ivs_g5_1_24 : List AQInterval := [⟨10, 229, 3, 3138485, 4142811, 100527155101, 100171775390, 0⟩, ⟨10, 203, 2, 4142812, 4410000, 88735522729, 88528432046, 0⟩]
private def mask_g5_1_24 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (340032, 44061997, 18795658, 6642002353)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_24 : checkProfileCanon true 24 5 1 ivs_g5_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_24) (mask := mask_g5_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_24_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_25_10 : statsWU 217 86 41 = (338100, 43640821, 18685317, 6550185985) := by decide +kernel
private def ivs_g5_1_25 : List AQInterval := [⟨10, 234, 3, 3269556, 4410000, 89429142985, 89071156175, 0⟩]
private def mask_g5_1_25 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (338100, 43640821, 18685317, 6550185985)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_25 : checkProfileCanon true 25 5 1 ivs_g5_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_25) (mask := mask_g5_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_25_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_26_10 : statsWU 216 86 41 = (336168, 43221577, 18574976, 6459210037) := by decide +kernel
private def ivs_g5_1_26 : List AQInterval := [⟨10, 235, 3, 3400627, 4410000, 90207136970, 89846607772, 0⟩]
private def mask_g5_1_26 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (336168, 43221577, 18574976, 6459210037)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_26 : checkProfileCanon true 26 5 1 ivs_g5_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_26) (mask := mask_g5_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_26_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_27_10 : statsWU 215 86 41 = (334236, 42804265, 18464635, 6369070645) := by decide +kernel
private def ivs_g5_1_27 : List AQInterval := [⟨10, 233, 3, 3531698, 4410000, 64197167325, 63853852047, 0⟩]
private def mask_g5_1_27 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (334236, 42804265, 18464635, 6369070645)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_27 : checkProfileCanon true 27 5 1 ivs_g5_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_27) (mask := mask_g5_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_27_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_28_10 : statsWU 214 86 41 = (332304, 42388885, 18354294, 6279763945) := by decide +kernel
private def ivs_g5_1_28 : List AQInterval := [⟨10, 232, 3, 3662769, 4410000, 39873192065, 39544526881, 0⟩]
private def mask_g5_1_28 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (332304, 42388885, 18354294, 6279763945)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_28 : checkProfileCanon true 28 5 1 ivs_g5_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_28) (mask := mask_g5_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_28_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_29_10 : statsWU 213 86 41 = (330372, 41975437, 18243953, 6191286073) := by decide +kernel
private def ivs_g5_1_29 : List AQInterval := [⟨10, 231, 3, 3793840, 4410000, 15219217141, 14905400948, 0⟩]
private def mask_g5_1_29 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (330372, 41975437, 18243953, 6191286073)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_29 : checkProfileCanon true 29 5 1 ivs_g5_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_29) (mask := mask_g5_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_29_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_30_10 : statsWU 212 86 41 = (328440, 41563921, 18133612, 6103633165) := by decide +kernel
private def ivs_g5_1_30 : List AQInterval := [⟨10, 232, 3, 3924911, 4410000, 16959210844, 16642549352, 0⟩]
private def mask_g5_1_30 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (328440, 41563921, 18133612, 6103633165)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_30 : checkProfileCanon true 30 5 1 ivs_g5_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_30) (mask := mask_g5_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_30_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_31_10 : statsWU 211 86 41 = (326508, 41154337, 18023271, 6016801357) := by decide +kernel
private def ivs_g5_1_31 : List AQInterval := [⟨10, 232, 3, 4055982, 4410000, 0, 0, 0⟩]
private def mask_g5_1_31 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (326508, 41154337, 18023271, 6016801357)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_31 : checkProfileCanon true 31 5 1 ivs_g5_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_31) (mask := mask_g5_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_31_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_32_10 : statsWU 210 86 41 = (324576, 40746685, 17912930, 5930786785) := by decide +kernel
private def ivs_g5_1_32 : List AQInterval := [⟨10, 211, 2, 4187053, 4410000, 111347488635, 111122374152, 0⟩]
private def mask_g5_1_32 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (324576, 40746685, 17912930, 5930786785)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_32 : checkProfileCanon true 32 5 1 ivs_g5_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_32) (mask := mask_g5_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_32_10.symm)
    (by decide +kernel)

theorem groupHi_5_1_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 5 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g5_1_4, hpr_g5_1_4⟩
  | 5 => exact ⟨ivs_g5_1_5, hpr_g5_1_5⟩
  | 6 => exact ⟨ivs_g5_1_6, hpr_g5_1_6⟩
  | 7 => exact ⟨ivs_g5_1_7, hpr_g5_1_7⟩
  | 8 => exact ⟨ivs_g5_1_8, hpr_g5_1_8⟩
  | 9 => exact ⟨ivs_g5_1_9, hpr_g5_1_9⟩
  | 10 => exact ⟨ivs_g5_1_10, hpr_g5_1_10⟩
  | 11 => exact ⟨ivs_g5_1_11, hpr_g5_1_11⟩
  | 12 => exact ⟨ivs_g5_1_12, hpr_g5_1_12⟩
  | 13 => exact ⟨ivs_g5_1_13, hpr_g5_1_13⟩
  | 14 => exact ⟨ivs_g5_1_14, hpr_g5_1_14⟩
  | 15 => exact ⟨ivs_g5_1_15, hpr_g5_1_15⟩
  | 16 => exact ⟨ivs_g5_1_16, hpr_g5_1_16⟩
  | 17 => exact ⟨ivs_g5_1_17, hpr_g5_1_17⟩
  | 18 => exact ⟨ivs_g5_1_18, hpr_g5_1_18⟩
  | 19 => exact ⟨ivs_g5_1_19, hpr_g5_1_19⟩
  | 20 => exact ⟨ivs_g5_1_20, hpr_g5_1_20⟩
  | 21 => exact ⟨ivs_g5_1_21, hpr_g5_1_21⟩
  | 22 => exact ⟨ivs_g5_1_22, hpr_g5_1_22⟩
  | 23 => exact ⟨ivs_g5_1_23, hpr_g5_1_23⟩
  | 24 => exact ⟨ivs_g5_1_24, hpr_g5_1_24⟩
  | 25 => exact ⟨ivs_g5_1_25, hpr_g5_1_25⟩
  | 26 => exact ⟨ivs_g5_1_26, hpr_g5_1_26⟩
  | 27 => exact ⟨ivs_g5_1_27, hpr_g5_1_27⟩
  | 28 => exact ⟨ivs_g5_1_28, hpr_g5_1_28⟩
  | 29 => exact ⟨ivs_g5_1_29, hpr_g5_1_29⟩
  | 30 => exact ⟨ivs_g5_1_30, hpr_g5_1_30⟩
  | 31 => exact ⟨ivs_g5_1_31, hpr_g5_1_31⟩
  | 32 => exact ⟨ivs_g5_1_32, hpr_g5_1_32⟩
  | _ + 33 => omega

private def pB_g6_1_6 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1189)) (.node (.leaf 2410) (.leaf 3663))) (.node (.node (.leaf 6101) (.leaf 8600)) (.node (.leaf 11160) (.leaf 14898)))) (.node (.node (.node (.leaf 18723) (.leaf 22635)) (.node (.leaf 27715) (.leaf 32905))) (.node (.node (.leaf 38205) (.leaf 44660)) (.node (.leaf 51245) (.leaf 57960))))) (.node (.node (.node (.node (.leaf 65814) (.leaf 73815)) (.node (.leaf 81963) (.leaf 91231))) (.node (.node (.leaf 100660) (.leaf 110250)) (.node (.leaf 120938) (.leaf 131798)))) (.node (.node (.node (.leaf 142830) (.leaf 154935)) (.node (.leaf 167220) (.leaf 179685))) (.node (.node (.leaf 193195) (.leaf 206890)) (.node (.leaf 220770) (.leaf 235664)))))) (.node (.node (.node (.node (.node (.leaf 250745) (.leaf 266013)) (.node (.leaf 282261) (.leaf 298696))) (.node (.node (.leaf 315318) (.leaf 332886)) (.node (.leaf 350640) (.leaf 368582)))) (.node (.node (.node (.leaf 387435) (.leaf 406474)) (.node (.leaf 425701) (.leaf 445805))) (.node (.node (.leaf 466094) (.leaf 486572)) (.node (.leaf 507892) (.leaf 529397))))) (.node (.node (.node (.node (.leaf 551091) (.leaf 573593)) (.node (.leaf 596279) (.leaf 619155))) (.node (.node (.leaf 642804) (.leaf 666637)) (.node (.leaf 690660) (.leaf 715422)))) (.node (.node (.node (.leaf 740367) (.leaf 765503)) (.node (.leaf 791343) (.leaf 817366))) (.node (.node (.leaf 843580) (.leaf 870464)) (.node (.leaf 897530) (.leaf 924788))))))) (.node (.node (.node (.node (.node (.node (.leaf 952681) (.leaf 980756)) (.node (.leaf 1009023) (.leaf 1037891))) (.node (.node (.leaf 1066940) (.leaf 1096182)) (.node (.leaf 1125990) (.leaf 1155979)))) (.node (.node (.node (.leaf 1186161) (.leaf 1216875)) (.node (.leaf 1247769) (.leaf 1278857))) (.node (.node (.leaf 1310442) (.leaf 1342207)) (.node (.leaf 1374166) (.leaf 1406588))))) (.node (.node (.node (.node (.leaf 1439189) (.leaf 1471985)) (.node (.leaf 1505209) (.leaf 1538612))) (.node (.node (.leaf 1572210) (.leaf 1606202)) (.node (.leaf 1640372) (.leaf 1674738)))) (.node (.node (.node (.leaf 1709463) (.leaf 1744366)) (.node (.leaf 1779465) (.leaf 1814889))) (.node (.node (.leaf 1850490) (.leaf 1886288)) (.node (.leaf 1922376) (.leaf 1958641)))))) (.node (.node (.node (.node (.node (.leaf 1995103) (.leaf 2031821)) (.node (.leaf 2068715) (.leaf 2105807))) (.node (.node (.leaf 2143120) (.leaf 2180609)) (.node (.leaf 2218296) (.leaf 2256170)))) (.node (.node (.node (.leaf 2294220) (.leaf 2332435)) (.node (.leaf 2370805) (.leaf 2409320))) (.node (.node (.leaf 2447970) (.leaf 2486746)) (.node (.leaf 2525639) (.leaf 2564640))))) (.node (.node (.node (.node (.leaf 2603741) (.leaf 2642934)) (.node (.leaf 2682211) (.leaf 2721565))) (.node (.node (.leaf 2760989) (.leaf 2800476)) (.node (.leaf 2840020) (.leaf 2879615)))) (.node (.node (.node (.leaf 2919255) (.leaf 2958935)) (.node (.leaf 2998650) (.leaf 3038395))) (.node (.node (.leaf 3078166) (.leaf 3117959)) (.node (.leaf 3157770) (.leaf 3197596)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3237434) (.leaf 3277281)) (.node (.leaf 3317135) (.leaf 3356994))) (.node (.node (.leaf 3396856) (.leaf 3436720)) (.node (.leaf 3476585) (.leaf 3516450)))) (.node (.node (.node (.leaf 3556315) (.leaf 3596180)) (.node (.leaf 3636045) (.leaf 3675910))) (.node (.node (.leaf 3715775) (.leaf 3755640)) (.node (.leaf 3795505) (.leaf 3835370))))) (.node (.node (.node (.node (.leaf 3875235) (.leaf 3915100)) (.node (.leaf 3954965) (.leaf 3994830))) (.node (.node (.leaf 4034695) (.leaf 4074560)) (.node (.leaf 4114425) (.leaf 4154290)))) (.node (.node (.node (.leaf 4194155) (.leaf 4234020)) (.node (.leaf 4273885) (.leaf 4313750))) (.node (.node (.leaf 4353615) (.leaf 4393480)) (.node (.leaf 4433345) (.leaf 4473210)))))) (.node (.node (.node (.node (.node (.leaf 4513075) (.leaf 4552940)) (.node (.leaf 4592805) (.leaf 4632670))) (.node (.node (.leaf 4672535) (.leaf 4712400)) (.node (.leaf 4752265) (.leaf 4792130)))) (.node (.node (.node (.leaf 4831995) (.leaf 4871860)) (.node (.leaf 4911725) (.leaf 4951590))) (.node (.node (.leaf 4991455) (.leaf 5031320)) (.node (.leaf 5071185) (.leaf 5111050))))) (.node (.node (.node (.node (.leaf 5150915) (.leaf 5190780)) (.node (.leaf 5230645) (.leaf 5270510))) (.node (.node (.leaf 5310375) (.leaf 5350240)) (.node (.leaf 5390105) (.leaf 5429970)))) (.node (.node (.node (.leaf 5469835) (.leaf 5509700)) (.node (.leaf 5549565) (.leaf 5589430))) (.node (.node (.leaf 5629295) (.leaf 5669160)) (.node (.leaf 5709025) (.leaf 5748890))))))) (.node (.node (.node (.node (.node (.node (.leaf 5788755) (.leaf 5828620)) (.node (.leaf 5868485) (.leaf 5908350))) (.node (.node (.leaf 5948215) (.leaf 5988080)) (.node (.leaf 6027945) (.leaf 6067810)))) (.node (.node (.node (.leaf 6107675) (.leaf 6147540)) (.node (.leaf 6187405) (.leaf 6227270))) (.node (.node (.leaf 6267135) (.leaf 6307000)) (.node (.leaf 6346865) (.leaf 6386730))))) (.node (.node (.node (.node (.leaf 6426595) (.leaf 6466460)) (.node (.leaf 6506325) (.leaf 6546190))) (.node (.node (.leaf 6586055) (.leaf 6625920)) (.node (.leaf 6665785) (.leaf 6705650)))) (.node (.node (.node (.leaf 6745515) (.leaf 6785380)) (.node (.leaf 6825245) (.leaf 6865110))) (.node (.node (.leaf 6904975) (.leaf 6944840)) (.node (.leaf 6984705) (.leaf 7024570)))))) (.node (.node (.node (.node (.node (.leaf 7064435) (.leaf 7104300)) (.node (.leaf 7144165) (.leaf 7184030))) (.node (.node (.leaf 7223895) (.leaf 7263760)) (.node (.leaf 7303625) (.leaf 7343490)))) (.node (.node (.node (.leaf 7383355) (.leaf 7423220)) (.node (.leaf 7463085) (.leaf 7502950))) (.node (.node (.leaf 7542815) (.leaf 7582680)) (.node (.leaf 7622545) (.leaf 7662410))))) (.node (.node (.node (.node (.leaf 7702275) (.leaf 7742140)) (.node (.leaf 7782005) (.leaf 7821870))) (.node (.node (.leaf 7861735) (.leaf 7901600)) (.node (.leaf 7941465) (.leaf 7981330)))) (.node (.node (.node (.leaf 8021195) (.leaf 8061060)) (.node (.leaf 8100925) (.leaf 8140790))) (.node (.node (.leaf 8180655) (.leaf 8220520)) (.node (.leaf 8260385) (.leaf 8300250))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 8340115) (.leaf 8379980)) (.node (.leaf 8419845) (.leaf 8459710))) (.node (.node (.leaf 8499575) (.leaf 8539440)) (.node (.leaf 8579305) (.leaf 8619170)))) (.node (.node (.node (.leaf 8659035) (.leaf 8698900)) (.node (.leaf 8738765) (.leaf 8778630))) (.node (.node (.leaf 8818495) (.leaf 8858360)) (.node (.leaf 8898225) (.leaf 8938090))))) (.node (.node (.node (.node (.leaf 8977955) (.leaf 9017820)) (.node (.leaf 9057685) (.leaf 9097550))) (.node (.node (.leaf 9137415) (.leaf 9177280)) (.node (.leaf 9217145) (.leaf 9257010)))) (.node (.node (.node (.leaf 9296875) (.leaf 9336740)) (.node (.leaf 9376605) (.leaf 9416470))) (.node (.node (.leaf 9456335) (.leaf 9496200)) (.node (.leaf 9536065) (.leaf 9575930)))))) (.node (.node (.node (.node (.node (.leaf 9615795) (.leaf 9655660)) (.node (.leaf 9695525) (.leaf 9735390))) (.node (.node (.leaf 9775255) (.leaf 9815120)) (.node (.leaf 9854985) (.leaf 9894850)))) (.node (.node (.node (.leaf 9934715) (.leaf 9974580)) (.node (.leaf 10014445) (.leaf 10054310))) (.node (.node (.leaf 10094175) (.leaf 10134040)) (.node (.leaf 10173905) (.leaf 10213770))))) (.node (.node (.node (.node (.leaf 10253635) (.leaf 10293500)) (.node (.leaf 10333365) (.leaf 10373230))) (.node (.node (.leaf 10413095) (.leaf 10452960)) (.node (.leaf 10492825) (.leaf 10532690)))) (.node (.node (.node (.leaf 10572555) (.leaf 10612420)) (.node (.leaf 10652285) (.leaf 10692150))) (.node (.node (.leaf 10732015) (.leaf 10771880)) (.node (.leaf 10811745) (.leaf 10851610))))))) (.node (.node (.node (.node (.node (.node (.leaf 10891475) (.leaf 10931340)) (.node (.leaf 10971205) (.leaf 11011070))) (.node (.node (.leaf 11050935) (.leaf 11090800)) (.node (.leaf 11130665) (.leaf 11170530)))) (.node (.node (.node (.leaf 11210395) (.leaf 11250260)) (.node (.leaf 11290125) (.leaf 11329990))) (.node (.node (.leaf 11369855) (.leaf 11409720)) (.node (.leaf 11449585) (.leaf 11489450))))) (.node (.node (.node (.node (.leaf 11529315) (.leaf 11569180)) (.node (.leaf 11609045) (.leaf 11648910))) (.node (.node (.leaf 11688775) (.leaf 11728640)) (.node (.leaf 11768505) (.leaf 11808370)))) (.node (.node (.node (.leaf 11848235) (.leaf 11888100)) (.node (.leaf 11927965) (.leaf 11967830))) (.node (.node (.leaf 12007695) (.leaf 12047560)) (.node (.leaf 12087425) (.leaf 12127290)))))) (.node (.node (.node (.node (.node (.leaf 12167155) (.leaf 12207020)) (.node (.leaf 12246885) (.leaf 12286750))) (.node (.node (.leaf 12326615) (.leaf 12366480)) (.node (.leaf 12406345) (.leaf 12446210)))) (.node (.node (.node (.leaf 12486075) (.leaf 12525940)) (.node (.leaf 12565805) (.leaf 12605670))) (.node (.node (.leaf 12645535) (.leaf 12685400)) (.node (.leaf 12725265) (.leaf 12765130))))) (.node (.node (.node (.node (.leaf 12804995) (.leaf 12844860)) (.node (.leaf 12884725) (.leaf 12924590))) (.node (.node (.leaf 12964455) (.leaf 13004320)) (.node (.leaf 13044185) (.leaf 13084050)))) (.node (.node (.node (.leaf 13123915) (.leaf 13163780)) (.node (.leaf 13203645) (.leaf 13243510))) (.node (.node (.leaf 13283375) (.leaf 13323240)) (.node (.leaf 13363105) (.leaf 13402970)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 13442835) (.leaf 13482700)) (.node (.leaf 13522565) (.leaf 13562430))) (.node (.node (.leaf 13602295) (.leaf 13642160)) (.node (.leaf 13682025) (.leaf 13721890)))) (.node (.node (.node (.leaf 13761755) (.leaf 13801620)) (.node (.leaf 13841485) (.leaf 13881350))) (.node (.node (.leaf 13921215) (.leaf 13961080)) (.node (.leaf 14000945) (.leaf 14040810))))) (.node (.node (.node (.node (.leaf 14080675) (.leaf 14120540)) (.node (.leaf 14160405) (.leaf 14200270))) (.node (.node (.leaf 14240135) (.leaf 14280000)) (.node (.leaf 14319865) (.leaf 14359730)))) (.node (.node (.node (.leaf 14399595) (.leaf 14439460)) (.node (.leaf 14479325) (.leaf 14519190))) (.node (.node (.leaf 14559055) (.leaf 14598920)) (.node (.leaf 14638785) (.leaf 14678650)))))) (.node (.node (.node (.node (.node (.leaf 14718515) (.leaf 14758380)) (.node (.leaf 14798245) (.leaf 14838110))) (.node (.node (.leaf 14877975) (.leaf 14917840)) (.node (.leaf 14957705) (.leaf 14997570)))) (.node (.node (.node (.leaf 15037435) (.leaf 15077300)) (.node (.leaf 15117165) (.leaf 15157030))) (.node (.node (.leaf 15196895) (.leaf 15236760)) (.node (.leaf 15276625) (.leaf 15316490))))) (.node (.node (.node (.node (.leaf 15356355) (.leaf 15396220)) (.node (.leaf 15436085) (.leaf 15475950))) (.node (.node (.leaf 15515815) (.leaf 15555680)) (.node (.leaf 15595545) (.leaf 15635410)))) (.node (.node (.node (.leaf 15675275) (.leaf 15715140)) (.node (.leaf 15755005) (.leaf 15794870))) (.node (.node (.leaf 15834735) (.leaf 15874600)) (.node (.leaf 15914465) (.leaf 15954330))))))) (.node (.node (.node (.node (.node (.node (.leaf 15994195) (.leaf 16034060)) (.node (.leaf 16073925) (.leaf 16113790))) (.node (.node (.leaf 16153655) (.leaf 16193520)) (.node (.leaf 16233385) (.leaf 16273250)))) (.node (.node (.node (.leaf 16313115) (.leaf 16352980)) (.node (.leaf 16392845) (.leaf 16432710))) (.node (.node (.leaf 16472575) (.leaf 16512440)) (.node (.leaf 16552305) (.leaf 16592170))))) (.node (.node (.node (.node (.leaf 16632035) (.leaf 16671900)) (.node (.leaf 16711765) (.leaf 16751630))) (.node (.node (.leaf 16791495) (.leaf 16831360)) (.node (.leaf 16871225) (.leaf 16911090)))) (.node (.node (.node (.leaf 16950955) (.leaf 16990820)) (.node (.leaf 17030685) (.leaf 17070550))) (.node (.node (.leaf 17110415) (.leaf 17150280)) (.node (.leaf 17190145) (.leaf 17230010)))))) (.node (.node (.node (.node (.node (.leaf 17269875) (.leaf 17309740)) (.node (.leaf 17349605) (.leaf 17389470))) (.node (.node (.leaf 17429335) (.leaf 17469200)) (.node (.leaf 17509065) (.leaf 17548930)))) (.node (.node (.node (.leaf 17588795) (.leaf 17628660)) (.node (.leaf 17668525) (.leaf 17708390))) (.node (.node (.leaf 17748255) (.leaf 17788120)) (.node (.leaf 17827985) (.leaf 17867850))))) (.node (.node (.node (.node (.leaf 17907715) (.leaf 17947580)) (.node (.leaf 17987445) (.leaf 18027310))) (.node (.node (.leaf 18067175) (.leaf 18107040)) (.node (.leaf 18146905) (.leaf 18186770)))) (.node (.node (.node (.leaf 18226635) (.leaf 18266500)) (.node (.leaf 18306365) (.leaf 18346230))) (.node (.node (.leaf 18386095) (.leaf 18425960)) (.node (.leaf 18465825) (.leaf 18505690))))))))))
private def pT_g6_1_6 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24531) (.leaf 27338))) (.node (.node (.leaf 30378) (.leaf 33662)) (.node (.leaf 37202) (.leaf 41009)))) (.node (.node (.node (.leaf 45095) (.leaf 49471)) (.node (.leaf 54149) (.leaf 59140))) (.node (.node (.leaf 64456) (.leaf 70108)) (.node (.leaf 76108) (.leaf 82467))))) (.node (.node (.node (.node (.leaf 89197) (.leaf 96309)) (.node (.leaf 103815) (.leaf 111726))) (.node (.node (.leaf 120054) (.leaf 128810)) (.node (.leaf 138006) (.leaf 147653)))) (.node (.node (.node (.leaf 157763) (.leaf 168347)) (.node (.leaf 179417) (.leaf 190984))) (.node (.node (.leaf 203060) (.leaf 215656)) (.node (.leaf 228784) (.leaf 242455))))))) (.node (.node (.node (.node (.node (.node (.leaf 256681) (.leaf 271473)) (.node (.leaf 286843) (.leaf 302802))) (.node (.node (.leaf 319362) (.leaf 336534)) (.node (.leaf 354330) (.leaf 372761)))) (.node (.node (.node (.leaf 391839) (.leaf 411575)) (.node (.leaf 431981) (.leaf 453068))) (.node (.node (.leaf 474848) (.leaf 497332)) (.node (.leaf 520532) (.leaf 544459))))) (.node (.node (.node (.node (.leaf 569125) (.leaf 594541)) (.node (.leaf 620719) (.leaf 647670))) (.node (.node (.leaf 675406) (.leaf 703938)) (.node (.leaf 733278) (.leaf 763437)))) (.node (.node (.node (.leaf 794427) (.leaf 826259)) (.node (.leaf 858945) (.leaf 892496))) (.node (.node (.leaf 926924) (.leaf 962240)) (.node (.leaf 998456) (.leaf 1035583)))))) (.node (.node (.node (.node (.node (.leaf 1073633) (.leaf 1112617)) (.node (.leaf 1152547) (.leaf 1193434))) (.node (.node (.leaf 1235290) (.leaf 1278126)) (.node (.leaf 1321954) (.leaf 1366785)))) (.node (.node (.node (.leaf 1412630) (.leaf 1459500)) (.node (.leaf 1507405) (.leaf 1556355))) (.node (.node (.leaf 1606360) (.leaf 1657429)) (.node (.leaf 1709571) (.leaf 1762795))))) (.node (.node (.node (.node (.leaf 1817109) (.leaf 1872521)) (.node (.leaf 1929039) (.leaf 1986670))) (.node (.node (.leaf 2045421) (.leaf 2105299)) (.node (.leaf 2166310) (.leaf 2228460)))) (.node (.node (.node (.leaf 2291755) (.leaf 2356200)) (.node (.leaf 2421800) (.leaf 2488560))) (.node (.node (.leaf 2556484) (.leaf 2625576)) (.node (.leaf 2695840) (.leaf 2767279)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2839896) (.leaf 2913694)) (.node (.leaf 2988675) (.leaf 3064841))) (.node (.node (.leaf 3142194) (.leaf 3220735)) (.node (.leaf 3300465) (.leaf 3381385)))) (.node (.node (.node (.leaf 3463495) (.leaf 3546795)) (.node (.leaf 3631285) (.leaf 3716965))) (.node (.node (.leaf 3803835) (.leaf 3891895)) (.node (.leaf 3981145) (.leaf 4071585))))) (.node (.node (.node (.node (.leaf 4163215) (.leaf 4256035)) (.node (.leaf 4350045) (.leaf 4445245))) (.node (.node (.leaf 4541635) (.leaf 4639215)) (.node (.leaf 4737985) (.leaf 4837945)))) (.node (.node (.node (.leaf 4939095) (.leaf 5041435)) (.node (.leaf 5144965) (.leaf 5249685))) (.node (.node (.leaf 5355595) (.leaf 5462695)) (.node (.leaf 5570985) (.leaf 5680465)))))) (.node (.node (.node (.node (.node (.leaf 5791135) (.leaf 5902995)) (.node (.leaf 6016045) (.leaf 6130285))) (.node (.node (.leaf 6245715) (.leaf 6362335)) (.node (.leaf 6480145) (.leaf 6599145)))) (.node (.node (.node (.leaf 6719335) (.leaf 6840715)) (.node (.leaf 6963285) (.leaf 7087045))) (.node (.node (.leaf 7211995) (.leaf 7338135)) (.node (.leaf 7465465) (.leaf 7593985))))) (.node (.node (.node (.node (.leaf 7723695) (.leaf 7854595)) (.node (.leaf 7986685) (.leaf 8119965))) (.node (.node (.leaf 8254435) (.leaf 8390095)) (.node (.leaf 8526945) (.leaf 8664985)))) (.node (.node (.node (.leaf 8804215) (.leaf 8944635)) (.node (.leaf 9086245) (.leaf 9229045))) (.node (.node (.leaf 9373035) (.leaf 9518215)) (.node (.leaf 9664585) (.leaf 9812145))))))) (.node (.node (.node (.node (.node (.node (.leaf 9960895) (.leaf 10110835)) (.node (.leaf 10261965) (.leaf 10414285))) (.node (.node (.leaf 10567795) (.leaf 10722495)) (.node (.leaf 10878385) (.leaf 11035465)))) (.node (.node (.node (.leaf 11193735) (.leaf 11353195)) (.node (.leaf 11513845) (.leaf 11675685))) (.node (.node (.leaf 11838715) (.leaf 12002935)) (.node (.leaf 12168345) (.leaf 12334945))))) (.node (.node (.node (.node (.leaf 12502735) (.leaf 12671715)) (.node (.leaf 12841885) (.leaf 13013245))) (.node (.node (.leaf 13185795) (.leaf 13359535)) (.node (.leaf 13534465) (.leaf 13710585)))) (.node (.node (.node (.leaf 13887895) (.leaf 14066395)) (.node (.leaf 14246085) (.leaf 14426965))) (.node (.node (.leaf 14609035) (.leaf 14792295)) (.node (.leaf 14976745) (.leaf 15162385)))))) (.node (.node (.node (.node (.node (.leaf 15349215) (.leaf 15537235)) (.node (.leaf 15726445) (.leaf 15916845))) (.node (.node (.leaf 16108435) (.leaf 16301215)) (.node (.leaf 16495185) (.leaf 16690345)))) (.node (.node (.node (.leaf 16886695) (.leaf 17084235)) (.node (.leaf 17282965) (.leaf 17482885))) (.node (.node (.leaf 17683995) (.leaf 17886295)) (.node (.leaf 18089785) (.leaf 18294465))))) (.node (.node (.node (.node (.leaf 18500335) (.leaf 18707395)) (.node (.leaf 18915645) (.leaf 19125085))) (.node (.node (.leaf 19335715) (.leaf 19547535)) (.node (.leaf 19760545) (.leaf 19974745)))) (.node (.node (.node (.leaf 20190135) (.leaf 20406715)) (.node (.leaf 20624485) (.leaf 20843445))) (.node (.node (.leaf 21063595) (.leaf 21284935)) (.node (.leaf 21507465) (.leaf 21731185))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 21956095) (.leaf 22182195)) (.node (.leaf 22409485) (.leaf 22637965))) (.node (.node (.leaf 22867635) (.leaf 23098495)) (.node (.leaf 23330545) (.leaf 23563785)))) (.node (.node (.node (.leaf 23798215) (.leaf 24033835)) (.node (.leaf 24270645) (.leaf 24508645))) (.node (.node (.leaf 24747835) (.leaf 24988215)) (.node (.leaf 25229785) (.leaf 25472545))))) (.node (.node (.node (.node (.leaf 25716495) (.leaf 25961635)) (.node (.leaf 26207965) (.leaf 26455485))) (.node (.node (.leaf 26704195) (.leaf 26954095)) (.node (.leaf 27205185) (.leaf 27457465)))) (.node (.node (.node (.leaf 27710935) (.leaf 27965595)) (.node (.leaf 28221445) (.leaf 28478485))) (.node (.node (.leaf 28736715) (.leaf 28996135)) (.node (.leaf 29256745) (.leaf 29518545)))))) (.node (.node (.node (.node (.node (.leaf 29781535) (.leaf 30045715)) (.node (.leaf 30311085) (.leaf 30577645))) (.node (.node (.leaf 30845395) (.leaf 31114335)) (.node (.leaf 31384465) (.leaf 31655785)))) (.node (.node (.node (.leaf 31928295) (.leaf 32201995)) (.node (.leaf 32476885) (.leaf 32752965))) (.node (.node (.leaf 33030235) (.leaf 33308695)) (.node (.leaf 33588345) (.leaf 33869185))))) (.node (.node (.node (.node (.leaf 34151215) (.leaf 34434435)) (.node (.leaf 34718845) (.leaf 35004445))) (.node (.node (.leaf 35291235) (.leaf 35579215)) (.node (.leaf 35868385) (.leaf 36158745)))) (.node (.node (.node (.leaf 36450295) (.leaf 36743035)) (.node (.leaf 37036965) (.leaf 37332085))) (.node (.node (.leaf 37628395) (.leaf 37925895)) (.node (.leaf 38224585) (.leaf 38524465))))))) (.node (.node (.node (.node (.node (.node (.leaf 38825535) (.leaf 39127795)) (.node (.leaf 39431245) (.leaf 39735885))) (.node (.node (.leaf 40041715) (.leaf 40348735)) (.node (.leaf 40656945) (.leaf 40966345)))) (.node (.node (.node (.leaf 41276935) (.leaf 41588715)) (.node (.leaf 41901685) (.leaf 42215845))) (.node (.node (.leaf 42531195) (.leaf 42847735)) (.node (.leaf 43165465) (.leaf 43484385))))) (.node (.node (.node (.node (.leaf 43804495) (.leaf 44125795)) (.node (.leaf 44448285) (.leaf 44771965))) (.node (.node (.leaf 45096835) (.leaf 45422895)) (.node (.leaf 45750145) (.leaf 46078585)))) (.node (.node (.node (.leaf 46408215) (.leaf 46739035)) (.node (.leaf 47071045) (.leaf 47404245))) (.node (.node (.leaf 47738635) (.leaf 48074215)) (.node (.leaf 48410985) (.leaf 48748945)))))) (.node (.node (.node (.node (.node (.leaf 49088095) (.leaf 49428435)) (.node (.leaf 49769965) (.leaf 50112685))) (.node (.node (.leaf 50456595) (.leaf 50801695)) (.node (.leaf 51147985) (.leaf 51495465)))) (.node (.node (.node (.leaf 51844135) (.leaf 52193995)) (.node (.leaf 52545045) (.leaf 52897285))) (.node (.node (.leaf 53250715) (.leaf 53605335)) (.node (.leaf 53961145) (.leaf 54318145))))) (.node (.node (.node (.node (.leaf 54676335) (.leaf 55035715)) (.node (.leaf 55396285) (.leaf 55758045))) (.node (.node (.leaf 56120995) (.leaf 56485135)) (.node (.leaf 56850465) (.leaf 57216985)))) (.node (.node (.node (.leaf 57584695) (.leaf 57953595)) (.node (.leaf 58323685) (.leaf 58694965))) (.node (.node (.leaf 59067435) (.leaf 59441095)) (.node (.leaf 59815945) (.leaf 60191985)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 60569215) (.leaf 60947635)) (.node (.leaf 61327245) (.leaf 61708045))) (.node (.node (.leaf 62090035) (.leaf 62473215)) (.node (.leaf 62857585) (.leaf 63243145)))) (.node (.node (.node (.leaf 63629895) (.leaf 64017835)) (.node (.leaf 64406965) (.leaf 64797285))) (.node (.node (.leaf 65188795) (.leaf 65581495)) (.node (.leaf 65975385) (.leaf 66370465))))) (.node (.node (.node (.node (.leaf 66766735) (.leaf 67164195)) (.node (.leaf 67562845) (.leaf 67962685))) (.node (.node (.leaf 68363715) (.leaf 68765935)) (.node (.leaf 69169345) (.leaf 69573945)))) (.node (.node (.node (.leaf 69979735) (.leaf 70386715)) (.node (.leaf 70794885) (.leaf 71204245))) (.node (.node (.leaf 71614795) (.leaf 72026535)) (.node (.leaf 72439465) (.leaf 72853585)))))) (.node (.node (.node (.node (.node (.leaf 73268895) (.leaf 73685395)) (.node (.leaf 74103085) (.leaf 74521965))) (.node (.node (.leaf 74942035) (.leaf 75363295)) (.node (.leaf 75785745) (.leaf 76209385)))) (.node (.node (.node (.leaf 76634215) (.leaf 77060235)) (.node (.leaf 77487445) (.leaf 77915845))) (.node (.node (.leaf 78345435) (.leaf 78776215)) (.node (.leaf 79208185) (.leaf 79641345))))) (.node (.node (.node (.node (.leaf 80075695) (.leaf 80511235)) (.node (.leaf 80947965) (.leaf 81385885))) (.node (.node (.leaf 81824995) (.leaf 82265295)) (.node (.leaf 82706785) (.leaf 83149465)))) (.node (.node (.node (.leaf 83593335) (.leaf 84038395)) (.node (.leaf 84484645) (.leaf 84932085))) (.node (.node (.leaf 85380715) (.leaf 85830535)) (.node (.leaf 86281545) (.leaf 86733745))))))) (.node (.node (.node (.node (.node (.node (.leaf 87187135) (.leaf 87641715)) (.node (.leaf 88097485) (.leaf 88554445))) (.node (.node (.leaf 89012595) (.leaf 89471935)) (.node (.leaf 89932465) (.leaf 90394185)))) (.node (.node (.node (.leaf 90857095) (.leaf 91321195)) (.node (.leaf 91786485) (.leaf 92252965))) (.node (.node (.leaf 92720635) (.leaf 93189495)) (.node (.leaf 93659545) (.leaf 94130785))))) (.node (.node (.node (.node (.leaf 94603215) (.leaf 95076835)) (.node (.leaf 95551645) (.leaf 96027645))) (.node (.node (.leaf 96504835) (.leaf 96983215)) (.node (.leaf 97462785) (.leaf 97943545)))) (.node (.node (.node (.leaf 98425495) (.leaf 98908635)) (.node (.leaf 99392965) (.leaf 99878485))) (.node (.node (.leaf 100365195) (.leaf 100853095)) (.node (.leaf 101342185) (.leaf 101832465)))))) (.node (.node (.node (.node (.node (.leaf 102323935) (.leaf 102816595)) (.node (.leaf 103310445) (.leaf 103805485))) (.node (.node (.leaf 104301715) (.leaf 104799135)) (.node (.leaf 105297745) (.leaf 105797545)))) (.node (.node (.node (.leaf 106298535) (.leaf 106800715)) (.node (.leaf 107304085) (.leaf 107808645))) (.node (.node (.leaf 108314395) (.leaf 108821335)) (.node (.leaf 109329465) (.leaf 109838785))))) (.node (.node (.node (.node (.leaf 110349295) (.leaf 110860995)) (.node (.leaf 111373885) (.leaf 111887965))) (.node (.node (.leaf 112403235) (.leaf 112919695)) (.node (.leaf 113437345) (.leaf 113956185)))) (.node (.node (.node (.leaf 114476215) (.leaf 114997435)) (.node (.leaf 115519845) (.leaf 116043445))) (.node (.node (.leaf 116568235) (.leaf 117094215)) (.node (.leaf 117621385) (.leaf 118149745))))))))))
private theorem hpT_g6_1_6 : buildWUTables 67 33 = (pB_g6_1_6, pT_g6_1_6) := by decide +kernel
private def pB_g6_1_10 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1889)) (.node (.leaf 3818) (.leaf 5789))) (.node (.node (.leaf 9643) (.leaf 13576)) (.node (.leaf 17589) (.leaf 23477)))) (.node (.node (.node (.leaf 29480) (.leaf 35598)) (.node (.leaf 43580) (.leaf 51710))) (.node (.node (.leaf 59987) (.leaf 70114)) (.node (.leaf 80419) (.leaf 90900))))) (.node (.node (.node (.node (.leaf 103214) (.leaf 115733)) (.node (.leaf 128454) (.leaf 142988))) (.node (.node (.leaf 157751) (.leaf 172739)) (.node (.leaf 189517) (.leaf 206545)))) (.node (.node (.node (.leaf 223818) (.leaf 242855)) (.node (.leaf 262160) (.leaf 281727))) (.node (.node (.leaf 303029) (.leaf 324614)) (.node (.leaf 346475) (.leaf 370039)))))) (.node (.node (.node (.node (.node (.leaf 393898) (.leaf 418044)) (.node (.leaf 443858) (.leaf 469976))) (.node (.node (.leaf 496389) (.leaf 524432)) (.node (.leaf 552785) (.leaf 581438)))) (.node (.node (.node (.leaf 611680) (.leaf 642235)) (.node (.leaf 673092) (.leaf 705495))) (.node (.node (.leaf 738212) (.leaf 771233)) (.node (.leaf 805755) (.leaf 840593))))) (.node (.node (.node (.node (.leaf 875734) (.leaf 912333)) (.node (.leaf 949247) (.leaf 986466))) (.node (.node (.leaf 1025097) (.leaf 1064045)) (.node (.leaf 1103297) (.leaf 1143918)))) (.node (.node (.node (.leaf 1184855) (.leaf 1226098)) (.node (.leaf 1268664) (.leaf 1311548))) (.node (.node (.leaf 1354737) (.leaf 1399206)) (.node (.leaf 1443992) (.leaf 1489085))))))) (.node (.node (.node (.node (.node (.node (.leaf 1535412) (.leaf 1582058)) (.node (.leaf 1629010) (.leaf 1677153))) (.node (.node (.leaf 1725614) (.leaf 1774383)) (.node (.leaf 1824297) (.leaf 1874531)))) (.node (.node (.node (.leaf 1925072) (.leaf 1976715)) (.node (.leaf 2028677) (.leaf 2080948))) (.node (.node (.leaf 2134275) (.leaf 2187923)) (.node (.leaf 2241879) (.leaf 2296848))))) (.node (.node (.node (.node (.leaf 2352137) (.leaf 2407736)) (.node (.leaf 2464302) (.leaf 2521190))) (.node (.node (.leaf 2578387) (.leaf 2636508)) (.node (.leaf 2694950) (.leaf 2753703)))) (.node (.node (.node (.leaf 2813334) (.leaf 2873288)) (.node (.leaf 2933552) (.leaf 2994651))) (.node (.node (.leaf 3056072) (.leaf 3117805)) (.node (.leaf 3180327) (.leaf 3243173)))))) (.node (.node (.node (.node (.node (.leaf 3306330) (.leaf 3370233)) (.node (.leaf 3434459) (.leaf 3498998))) (.node (.node (.leaf 3564237) (.leaf 3629801)) (.node (.leaf 3695677) (.leaf 3762210)))) (.node (.node (.node (.leaf 3829067) (.leaf 3896238)) (.node (.leaf 3964020) (.leaf 4032128))) (.node (.node (.leaf 4100549) (.leaf 4169538)) (.node (.leaf 4238852) (.leaf 4308481))))) (.node (.node (.node (.node (.leaf 4378632) (.leaf 4449110)) (.node (.leaf 4519902) (.leaf 4591173))) (.node (.node (.leaf 4662770) (.leaf 4734683)) (.node (.leaf 4807029) (.leaf 4879703)))) (.node (.node (.node (.leaf 4952692) (.leaf 5026071)) (.node (.leaf 5099777) (.leaf 5173800))) (.node (.node (.leaf 5248167) (.leaf 5322863)) (.node (.leaf 5397875) (.leaf 5473188)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 5548830) (.leaf 5624745)) (.node (.leaf 5700961) (.leaf 5777464))) (.node (.node (.leaf 5854240) (.leaf 5931276)) (.node (.leaf 6008559) (.leaf 6086076)))) (.node (.node (.node (.leaf 6163815) (.leaf 6241764)) (.node (.leaf 6319911) (.leaf 6398245))) (.node (.node (.leaf 6476755) (.leaf 6555430)) (.node (.leaf 6634260) (.leaf 6713235))))) (.node (.node (.node (.node (.leaf 6792345) (.leaf 6871581)) (.node (.leaf 6950934) (.leaf 7030395))) (.node (.node (.leaf 7109956) (.leaf 7189609)) (.node (.leaf 7269346) (.leaf 7349160)))) (.node (.node (.node (.leaf 7429044) (.leaf 7508991)) (.node (.leaf 7588995) (.leaf 7669050))) (.node (.node (.leaf 7749150) (.leaf 7829290)) (.node (.leaf 7909465) (.leaf 7989670)))))) (.node (.node (.node (.node (.node (.leaf 8069901) (.leaf 8150154)) (.node (.leaf 8230425) (.leaf 8310711))) (.node (.node (.leaf 8391009) (.leaf 8471316)) (.node (.leaf 8551630) (.leaf 8631949)))) (.node (.node (.node (.leaf 8712271) (.leaf 8792595)) (.node (.leaf 8872920) (.leaf 8953245))) (.node (.node (.leaf 9033570) (.leaf 9113895)) (.node (.leaf 9194220) (.leaf 9274545))))) (.node (.node (.node (.node (.leaf 9354870) (.leaf 9435195)) (.node (.leaf 9515520) (.leaf 9595845))) (.node (.node (.leaf 9676170) (.leaf 9756495)) (.node (.leaf 9836820) (.leaf 9917145)))) (.node (.node (.node (.leaf 9997470) (.leaf 10077795)) (.node (.leaf 10158120) (.leaf 10238445))) (.node (.node (.leaf 10318770) (.leaf 10399095)) (.node (.leaf 10479420) (.leaf 10559745))))))) (.node (.node (.node (.node (.node (.node (.leaf 10640070) (.leaf 10720395)) (.node (.leaf 10800720) (.leaf 10881045))) (.node (.node (.leaf 10961370) (.leaf 11041695)) (.node (.leaf 11122020) (.leaf 11202345)))) (.node (.node (.node (.leaf 11282670) (.leaf 11362995)) (.node (.leaf 11443320) (.leaf 11523645))) (.node (.node (.leaf 11603970) (.leaf 11684295)) (.node (.leaf 11764620) (.leaf 11844945))))) (.node (.node (.node (.node (.leaf 11925270) (.leaf 12005595)) (.node (.leaf 12085920) (.leaf 12166245))) (.node (.node (.leaf 12246570) (.leaf 12326895)) (.node (.leaf 12407220) (.leaf 12487545)))) (.node (.node (.node (.leaf 12567870) (.leaf 12648195)) (.node (.leaf 12728520) (.leaf 12808845))) (.node (.node (.leaf 12889170) (.leaf 12969495)) (.node (.leaf 13049820) (.leaf 13130145)))))) (.node (.node (.node (.node (.node (.leaf 13210470) (.leaf 13290795)) (.node (.leaf 13371120) (.leaf 13451445))) (.node (.node (.leaf 13531770) (.leaf 13612095)) (.node (.leaf 13692420) (.leaf 13772745)))) (.node (.node (.node (.leaf 13853070) (.leaf 13933395)) (.node (.leaf 14013720) (.leaf 14094045))) (.node (.node (.leaf 14174370) (.leaf 14254695)) (.node (.leaf 14335020) (.leaf 14415345))))) (.node (.node (.node (.node (.leaf 14495670) (.leaf 14575995)) (.node (.leaf 14656320) (.leaf 14736645))) (.node (.node (.leaf 14816970) (.leaf 14897295)) (.node (.leaf 14977620) (.leaf 15057945)))) (.node (.node (.node (.leaf 15138270) (.leaf 15218595)) (.node (.leaf 15298920) (.leaf 15379245))) (.node (.node (.leaf 15459570) (.leaf 15539895)) (.node (.leaf 15620220) (.leaf 15700545))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 15780870) (.leaf 15861195)) (.node (.leaf 15941520) (.leaf 16021845))) (.node (.node (.leaf 16102170) (.leaf 16182495)) (.node (.leaf 16262820) (.leaf 16343145)))) (.node (.node (.node (.leaf 16423470) (.leaf 16503795)) (.node (.leaf 16584120) (.leaf 16664445))) (.node (.node (.leaf 16744770) (.leaf 16825095)) (.node (.leaf 16905420) (.leaf 16985745))))) (.node (.node (.node (.node (.leaf 17066070) (.leaf 17146395)) (.node (.leaf 17226720) (.leaf 17307045))) (.node (.node (.leaf 17387370) (.leaf 17467695)) (.node (.leaf 17548020) (.leaf 17628345)))) (.node (.node (.node (.leaf 17708670) (.leaf 17788995)) (.node (.leaf 17869320) (.leaf 17949645))) (.node (.node (.leaf 18029970) (.leaf 18110295)) (.node (.leaf 18190620) (.leaf 18270945)))))) (.node (.node (.node (.node (.node (.leaf 18351270) (.leaf 18431595)) (.node (.leaf 18511920) (.leaf 18592245))) (.node (.node (.leaf 18672570) (.leaf 18752895)) (.node (.leaf 18833220) (.leaf 18913545)))) (.node (.node (.node (.leaf 18993870) (.leaf 19074195)) (.node (.leaf 19154520) (.leaf 19234845))) (.node (.node (.leaf 19315170) (.leaf 19395495)) (.node (.leaf 19475820) (.leaf 19556145))))) (.node (.node (.node (.node (.leaf 19636470) (.leaf 19716795)) (.node (.leaf 19797120) (.leaf 19877445))) (.node (.node (.leaf 19957770) (.leaf 20038095)) (.node (.leaf 20118420) (.leaf 20198745)))) (.node (.node (.node (.leaf 20279070) (.leaf 20359395)) (.node (.leaf 20439720) (.leaf 20520045))) (.node (.node (.leaf 20600370) (.leaf 20680695)) (.node (.leaf 20761020) (.leaf 20841345))))))) (.node (.node (.node (.node (.node (.node (.leaf 20921670) (.leaf 21001995)) (.node (.leaf 21082320) (.leaf 21162645))) (.node (.node (.leaf 21242970) (.leaf 21323295)) (.node (.leaf 21403620) (.leaf 21483945)))) (.node (.node (.node (.leaf 21564270) (.leaf 21644595)) (.node (.leaf 21724920) (.leaf 21805245))) (.node (.node (.leaf 21885570) (.leaf 21965895)) (.node (.leaf 22046220) (.leaf 22126545))))) (.node (.node (.node (.node (.leaf 22206870) (.leaf 22287195)) (.node (.leaf 22367520) (.leaf 22447845))) (.node (.node (.leaf 22528170) (.leaf 22608495)) (.node (.leaf 22688820) (.leaf 22769145)))) (.node (.node (.node (.leaf 22849470) (.leaf 22929795)) (.node (.leaf 23010120) (.leaf 23090445))) (.node (.node (.leaf 23170770) (.leaf 23251095)) (.node (.leaf 23331420) (.leaf 23411745)))))) (.node (.node (.node (.node (.node (.leaf 23492070) (.leaf 23572395)) (.node (.leaf 23652720) (.leaf 23733045))) (.node (.node (.leaf 23813370) (.leaf 23893695)) (.node (.leaf 23974020) (.leaf 24054345)))) (.node (.node (.node (.leaf 24134670) (.leaf 24214995)) (.node (.leaf 24295320) (.leaf 24375645))) (.node (.node (.leaf 24455970) (.leaf 24536295)) (.node (.leaf 24616620) (.leaf 24696945))))) (.node (.node (.node (.node (.leaf 24777270) (.leaf 24857595)) (.node (.leaf 24937920) (.leaf 25018245))) (.node (.node (.leaf 25098570) (.leaf 25178895)) (.node (.leaf 25259220) (.leaf 25339545)))) (.node (.node (.node (.leaf 25419870) (.leaf 25500195)) (.node (.leaf 25580520) (.leaf 25660845))) (.node (.node (.leaf 25741170) (.leaf 25821495)) (.node (.leaf 25901820) (.leaf 25982145)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 26062470) (.leaf 26142795)) (.node (.leaf 26223120) (.leaf 26303445))) (.node (.node (.leaf 26383770) (.leaf 26464095)) (.node (.leaf 26544420) (.leaf 26624745)))) (.node (.node (.node (.leaf 26705070) (.leaf 26785395)) (.node (.leaf 26865720) (.leaf 26946045))) (.node (.node (.leaf 27026370) (.leaf 27106695)) (.node (.leaf 27187020) (.leaf 27267345))))) (.node (.node (.node (.node (.leaf 27347670) (.leaf 27427995)) (.node (.leaf 27508320) (.leaf 27588645))) (.node (.node (.leaf 27668970) (.leaf 27749295)) (.node (.leaf 27829620) (.leaf 27909945)))) (.node (.node (.node (.leaf 27990270) (.leaf 28070595)) (.node (.leaf 28150920) (.leaf 28231245))) (.node (.node (.leaf 28311570) (.leaf 28391895)) (.node (.leaf 28472220) (.leaf 28552545)))))) (.node (.node (.node (.node (.node (.leaf 28632870) (.leaf 28713195)) (.node (.leaf 28793520) (.leaf 28873845))) (.node (.node (.leaf 28954170) (.leaf 29034495)) (.node (.leaf 29114820) (.leaf 29195145)))) (.node (.node (.node (.leaf 29275470) (.leaf 29355795)) (.node (.leaf 29436120) (.leaf 29516445))) (.node (.node (.leaf 29596770) (.leaf 29677095)) (.node (.leaf 29757420) (.leaf 29837745))))) (.node (.node (.node (.node (.leaf 29918070) (.leaf 29998395)) (.node (.leaf 30078720) (.leaf 30159045))) (.node (.node (.leaf 30239370) (.leaf 30319695)) (.node (.leaf 30400020) (.leaf 30480345)))) (.node (.node (.node (.leaf 30560670) (.leaf 30640995)) (.node (.leaf 30721320) (.leaf 30801645))) (.node (.node (.leaf 30881970) (.leaf 30962295)) (.node (.leaf 31042620) (.leaf 31122945))))))) (.node (.node (.node (.node (.node (.node (.leaf 31203270) (.leaf 31283595)) (.node (.leaf 31363920) (.leaf 31444245))) (.node (.node (.leaf 31524570) (.leaf 31604895)) (.node (.leaf 31685220) (.leaf 31765545)))) (.node (.node (.node (.leaf 31845870) (.leaf 31926195)) (.node (.leaf 32006520) (.leaf 32086845))) (.node (.node (.leaf 32167170) (.leaf 32247495)) (.node (.leaf 32327820) (.leaf 32408145))))) (.node (.node (.node (.node (.leaf 32488470) (.leaf 32568795)) (.node (.leaf 32649120) (.leaf 32729445))) (.node (.node (.leaf 32809770) (.leaf 32890095)) (.node (.leaf 32970420) (.leaf 33050745)))) (.node (.node (.node (.leaf 33131070) (.leaf 33211395)) (.node (.leaf 33291720) (.leaf 33372045))) (.node (.node (.leaf 33452370) (.leaf 33532695)) (.node (.leaf 33613020) (.leaf 33693345)))))) (.node (.node (.node (.node (.node (.leaf 33773670) (.leaf 33853995)) (.node (.leaf 33934320) (.leaf 34014645))) (.node (.node (.leaf 34094970) (.leaf 34175295)) (.node (.leaf 34255620) (.leaf 34335945)))) (.node (.node (.node (.leaf 34416270) (.leaf 34496595)) (.node (.leaf 34576920) (.leaf 34657245))) (.node (.node (.leaf 34737570) (.leaf 34817895)) (.node (.leaf 34898220) (.leaf 34978545))))) (.node (.node (.node (.node (.leaf 35058870) (.leaf 35139195)) (.node (.leaf 35219520) (.leaf 35299845))) (.node (.node (.leaf 35380170) (.leaf 35460495)) (.node (.leaf 35540820) (.leaf 35621145)))) (.node (.node (.node (.leaf 35701470) (.leaf 35781795)) (.node (.leaf 35862120) (.leaf 35942445))) (.node (.node (.leaf 36022770) (.leaf 36103095)) (.node (.leaf 36183420) (.leaf 36263745))))))))))
private def pT_g6_1_10 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24531) (.leaf 27339))) (.node (.node (.leaf 30381) (.leaf 33670)) (.node (.leaf 37219) (.leaf 41041)))) (.node (.node (.node (.leaf 45150) (.leaf 49560)) (.node (.leaf 54285) (.leaf 59339))) (.node (.node (.leaf 64737) (.leaf 70492)) (.node (.leaf 76620) (.leaf 83134))))) (.node (.node (.node (.node (.leaf 90050) (.leaf 97381)) (.node (.leaf 105143) (.leaf 113349))) (.node (.node (.leaf 122015) (.leaf 131154)) (.node (.leaf 140782) (.leaf 150912)))) (.node (.node (.node (.leaf 161560) (.leaf 172739)) (.node (.leaf 184465) (.leaf 196751))) (.node (.node (.leaf 209613) (.leaf 223064)) (.node (.leaf 237120) (.leaf 251794))))))) (.node (.node (.node (.node (.node (.node (.leaf 267102) (.leaf 283057)) (.node (.leaf 299675) (.leaf 316969))) (.node (.node (.leaf 334955) (.leaf 353646)) (.node (.leaf 373058) (.leaf 393204)))) (.node (.node (.node (.leaf 414100) (.leaf 435759)) (.node (.leaf 458197) (.leaf 481427))) (.node (.node (.leaf 505465) (.leaf 530324)) (.node (.leaf 556020) (.leaf 582566))))) (.node (.node (.node (.node (.leaf 609978) (.leaf 638269)) (.node (.leaf 667455) (.leaf 697549))) (.node (.node (.leaf 728567) (.leaf 760522)) (.node (.leaf 793430) (.leaf 827304)))) (.node (.node (.node (.leaf 862160) (.leaf 898011)) (.node (.leaf 934873) (.leaf 972759))) (.node (.node (.leaf 1011685) (.leaf 1051664)) (.node (.leaf 1092712) (.leaf 1134842)))))) (.node (.node (.node (.node (.node (.leaf 1178070) (.leaf 1222409)) (.node (.leaf 1267875) (.leaf 1314481))) (.node (.node (.leaf 1362243) (.leaf 1411174)) (.node (.leaf 1461290) (.leaf 1512604)))) (.node (.node (.node (.leaf 1565132) (.leaf 1618887)) (.node (.leaf 1673885) (.leaf 1730139))) (.node (.node (.leaf 1787665) (.leaf 1846476)) (.node (.leaf 1906588) (.leaf 1968014))))) (.node (.node (.node (.node (.leaf 2030770) (.leaf 2094869)) (.node (.leaf 2160327) (.leaf 2227157))) (.node (.node (.leaf 2295375) (.leaf 2364994)) (.node (.leaf 2436030) (.leaf 2508496)))) (.node (.node (.node (.leaf 2582408) (.leaf 2657779)) (.node (.leaf 2734625) (.leaf 2812959))) (.node (.node (.leaf 2892797) (.leaf 2974152)) (.node (.leaf 3057040) (.leaf 3141474)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3227469) (.leaf 3315039)) (.node (.leaf 3404198) (.leaf 3494960))) (.node (.node (.leaf 3587339) (.leaf 3681348)) (.node (.leaf 3777000) (.leaf 3874308)))) (.node (.node (.node (.leaf 3973284) (.leaf 4073940)) (.node (.leaf 4176288) (.leaf 4280339))) (.node (.node (.leaf 4386104) (.leaf 4493594)) (.node (.leaf 4602819) (.leaf 4713789))))) (.node (.node (.node (.node (.leaf 4826514) (.leaf 4941003)) (.node (.leaf 5057265) (.leaf 5175309))) (.node (.node (.leaf 5295143) (.leaf 5416775)) (.node (.leaf 5540213) (.leaf 5665464)))) (.node (.node (.node (.leaf 5792535) (.leaf 5921433)) (.node (.leaf 6052164) (.leaf 6184734))) (.node (.node (.leaf 6319149) (.leaf 6455414)) (.node (.leaf 6593534) (.leaf 6733514)))))) (.node (.node (.node (.node (.node (.leaf 6875358) (.leaf 7019070)) (.node (.leaf 7164654) (.leaf 7312113))) (.node (.node (.leaf 7461450) (.leaf 7612668)) (.node (.leaf 7765769) (.leaf 7920755)))) (.node (.node (.node (.leaf 8077628) (.leaf 8236389)) (.node (.leaf 8397039) (.leaf 8559579))) (.node (.node (.leaf 8724009) (.leaf 8890329)) (.node (.leaf 9058539) (.leaf 9228639))))) (.node (.node (.node (.node (.leaf 9400629) (.leaf 9574509)) (.node (.leaf 9750279) (.leaf 9927939))) (.node (.node (.leaf 10107489) (.leaf 10288929)) (.node (.leaf 10472259) (.leaf 10657479)))) (.node (.node (.node (.leaf 10844589) (.leaf 11033589)) (.node (.leaf 11224479) (.leaf 11417259))) (.node (.node (.leaf 11611929) (.leaf 11808489)) (.node (.leaf 12006939) (.leaf 12207279))))))) (.node (.node (.node (.node (.node (.node (.leaf 12409509) (.leaf 12613629)) (.node (.leaf 12819639) (.leaf 13027539))) (.node (.node (.leaf 13237329) (.leaf 13449009)) (.node (.leaf 13662579) (.leaf 13878039)))) (.node (.node (.node (.leaf 14095389) (.leaf 14314629)) (.node (.leaf 14535759) (.leaf 14758779))) (.node (.node (.leaf 14983689) (.leaf 15210489)) (.node (.leaf 15439179) (.leaf 15669759))))) (.node (.node (.node (.node (.leaf 15902229) (.leaf 16136589)) (.node (.leaf 16372839) (.leaf 16610979))) (.node (.node (.leaf 16851009) (.leaf 17092929)) (.node (.leaf 17336739) (.leaf 17582439)))) (.node (.node (.node (.leaf 17830029) (.leaf 18079509)) (.node (.leaf 18330879) (.leaf 18584139))) (.node (.node (.leaf 18839289) (.leaf 19096329)) (.node (.leaf 19355259) (.leaf 19616079)))))) (.node (.node (.node (.node (.node (.leaf 19878789) (.leaf 20143389)) (.node (.leaf 20409879) (.leaf 20678259))) (.node (.node (.leaf 20948529) (.leaf 21220689)) (.node (.leaf 21494739) (.leaf 21770679)))) (.node (.node (.node (.leaf 22048509) (.leaf 22328229)) (.node (.leaf 22609839) (.leaf 22893339))) (.node (.node (.leaf 23178729) (.leaf 23466009)) (.node (.leaf 23755179) (.leaf 24046239))))) (.node (.node (.node (.node (.leaf 24339189) (.leaf 24634029)) (.node (.leaf 24930759) (.leaf 25229379))) (.node (.node (.leaf 25529889) (.leaf 25832289)) (.node (.leaf 26136579) (.leaf 26442759)))) (.node (.node (.node (.leaf 26750829) (.leaf 27060789)) (.node (.leaf 27372639) (.leaf 27686379))) (.node (.node (.leaf 28002009) (.leaf 28319529)) (.node (.leaf 28638939) (.leaf 28960239))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 29283429) (.leaf 29608509)) (.node (.leaf 29935479) (.leaf 30264339))) (.node (.node (.leaf 30595089) (.leaf 30927729)) (.node (.leaf 31262259) (.leaf 31598679)))) (.node (.node (.node (.leaf 31936989) (.leaf 32277189)) (.node (.leaf 32619279) (.leaf 32963259))) (.node (.node (.leaf 33309129) (.leaf 33656889)) (.node (.leaf 34006539) (.leaf 34358079))))) (.node (.node (.node (.node (.leaf 34711509) (.leaf 35066829)) (.node (.leaf 35424039) (.leaf 35783139))) (.node (.node (.leaf 36144129) (.leaf 36507009)) (.node (.leaf 36871779) (.leaf 37238439)))) (.node (.node (.node (.leaf 37606989) (.leaf 37977429)) (.node (.leaf 38349759) (.leaf 38723979))) (.node (.node (.leaf 39100089) (.leaf 39478089)) (.node (.leaf 39857979) (.leaf 40239759)))))) (.node (.node (.node (.node (.node (.leaf 40623429) (.leaf 41008989)) (.node (.leaf 41396439) (.leaf 41785779))) (.node (.node (.leaf 42177009) (.leaf 42570129)) (.node (.leaf 42965139) (.leaf 43362039)))) (.node (.node (.node (.leaf 43760829) (.leaf 44161509)) (.node (.leaf 44564079) (.leaf 44968539))) (.node (.node (.leaf 45374889) (.leaf 45783129)) (.node (.leaf 46193259) (.leaf 46605279))))) (.node (.node (.node (.node (.leaf 47019189) (.leaf 47434989)) (.node (.leaf 47852679) (.leaf 48272259))) (.node (.node (.leaf 48693729) (.leaf 49117089)) (.node (.leaf 49542339) (.leaf 49969479)))) (.node (.node (.node (.leaf 50398509) (.leaf 50829429)) (.node (.leaf 51262239) (.leaf 51696939))) (.node (.node (.leaf 52133529) (.leaf 52572009)) (.node (.leaf 53012379) (.leaf 53454639))))))) (.node (.node (.node (.node (.node (.node (.leaf 53898789) (.leaf 54344829)) (.node (.leaf 54792759) (.leaf 55242579))) (.node (.node (.leaf 55694289) (.leaf 56147889)) (.node (.leaf 56603379) (.leaf 57060759)))) (.node (.node (.node (.leaf 57520029) (.leaf 57981189)) (.node (.leaf 58444239) (.leaf 58909179))) (.node (.node (.leaf 59376009) (.leaf 59844729)) (.node (.leaf 60315339) (.leaf 60787839))))) (.node (.node (.node (.node (.leaf 61262229) (.leaf 61738509)) (.node (.leaf 62216679) (.leaf 62696739))) (.node (.node (.leaf 63178689) (.leaf 63662529)) (.node (.leaf 64148259) (.leaf 64635879)))) (.node (.node (.node (.leaf 65125389) (.leaf 65616789)) (.node (.leaf 66110079) (.leaf 66605259))) (.node (.node (.leaf 67102329) (.leaf 67601289)) (.node (.leaf 68102139) (.leaf 68604879)))))) (.node (.node (.node (.node (.node (.leaf 69109509) (.leaf 69616029)) (.node (.leaf 70124439) (.leaf 70634739))) (.node (.node (.leaf 71146929) (.leaf 71661009)) (.node (.leaf 72176979) (.leaf 72694839)))) (.node (.node (.node (.leaf 73214589) (.leaf 73736229)) (.node (.leaf 74259759) (.leaf 74785179))) (.node (.node (.leaf 75312489) (.leaf 75841689)) (.node (.leaf 76372779) (.leaf 76905759))))) (.node (.node (.node (.node (.leaf 77440629) (.leaf 77977389)) (.node (.leaf 78516039) (.leaf 79056579))) (.node (.node (.leaf 79599009) (.leaf 80143329)) (.node (.leaf 80689539) (.leaf 81237639)))) (.node (.node (.node (.leaf 81787629) (.leaf 82339509)) (.node (.leaf 82893279) (.leaf 83448939))) (.node (.node (.leaf 84006489) (.leaf 84565929)) (.node (.leaf 85127259) (.leaf 85690479)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 86255589) (.leaf 86822589)) (.node (.leaf 87391479) (.leaf 87962259))) (.node (.node (.leaf 88534929) (.leaf 89109489)) (.node (.leaf 89685939) (.leaf 90264279)))) (.node (.node (.node (.leaf 90844509) (.leaf 91426629)) (.node (.leaf 92010639) (.leaf 92596539))) (.node (.node (.leaf 93184329) (.leaf 93774009)) (.node (.leaf 94365579) (.leaf 94959039))))) (.node (.node (.node (.node (.leaf 95554389) (.leaf 96151629)) (.node (.leaf 96750759) (.leaf 97351779))) (.node (.node (.leaf 97954689) (.leaf 98559489)) (.node (.leaf 99166179) (.leaf 99774759)))) (.node (.node (.node (.leaf 100385229) (.leaf 100997589)) (.node (.leaf 101611839) (.leaf 102227979))) (.node (.node (.leaf 102846009) (.leaf 103465929)) (.node (.leaf 104087739) (.leaf 104711439)))))) (.node (.node (.node (.node (.node (.leaf 105337029) (.leaf 105964509)) (.node (.leaf 106593879) (.leaf 107225139))) (.node (.node (.leaf 107858289) (.leaf 108493329)) (.node (.leaf 109130259) (.leaf 109769079)))) (.node (.node (.node (.leaf 110409789) (.leaf 111052389)) (.node (.leaf 111696879) (.leaf 112343259))) (.node (.node (.leaf 112991529) (.leaf 113641689)) (.node (.leaf 114293739) (.leaf 114947679))))) (.node (.node (.node (.node (.leaf 115603509) (.leaf 116261229)) (.node (.leaf 116920839) (.leaf 117582339))) (.node (.node (.leaf 118245729) (.leaf 118911009)) (.node (.leaf 119578179) (.leaf 120247239)))) (.node (.node (.node (.leaf 120918189) (.leaf 121591029)) (.node (.leaf 122265759) (.leaf 122942379))) (.node (.node (.leaf 123620889) (.leaf 124301289)) (.node (.leaf 124983579) (.leaf 125667759))))))) (.node (.node (.node (.node (.node (.node (.leaf 126353829) (.leaf 127041789)) (.node (.leaf 127731639) (.leaf 128423379))) (.node (.node (.leaf 129117009) (.leaf 129812529)) (.node (.leaf 130509939) (.leaf 131209239)))) (.node (.node (.node (.leaf 131910429) (.leaf 132613509)) (.node (.leaf 133318479) (.leaf 134025339))) (.node (.node (.leaf 134734089) (.leaf 135444729)) (.node (.leaf 136157259) (.leaf 136871679))))) (.node (.node (.node (.node (.leaf 137587989) (.leaf 138306189)) (.node (.leaf 139026279) (.leaf 139748259))) (.node (.node (.leaf 140472129) (.leaf 141197889)) (.node (.leaf 141925539) (.leaf 142655079)))) (.node (.node (.node (.leaf 143386509) (.leaf 144119829)) (.node (.leaf 144855039) (.leaf 145592139))) (.node (.node (.leaf 146331129) (.leaf 147072009)) (.node (.leaf 147814779) (.leaf 148559439)))))) (.node (.node (.node (.node (.node (.leaf 149305989) (.leaf 150054429)) (.node (.leaf 150804759) (.leaf 151556979))) (.node (.node (.leaf 152311089) (.leaf 153067089)) (.node (.leaf 153824979) (.leaf 154584759)))) (.node (.node (.node (.leaf 155346429) (.leaf 156109989)) (.node (.leaf 156875439) (.leaf 157642779))) (.node (.node (.leaf 158412009) (.leaf 159183129)) (.node (.leaf 159956139) (.leaf 160731039))))) (.node (.node (.node (.node (.leaf 161507829) (.leaf 162286509)) (.node (.leaf 163067079) (.leaf 163849539))) (.node (.node (.leaf 164633889) (.leaf 165420129)) (.node (.leaf 166208259) (.leaf 166998279)))) (.node (.node (.node (.leaf 167790189) (.leaf 168583989)) (.node (.leaf 169379679) (.leaf 170177259))) (.node (.node (.leaf 170976729) (.leaf 171778089)) (.node (.leaf 172581339) (.leaf 173386479))))))))))
private theorem hpT_g6_1_10 : buildWUTables 85 41 = (pB_g6_1_10, pT_g6_1_10) := by decide +kernel
private def pTbl_g6_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 6 => (pB_g6_1_6, pT_g6_1_6)
  | 10 => (pB_g6_1_10, pT_g6_1_10)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_1_5_6 : statsWU 241 67 33 = (248115, 33935825, 10805200, 5564918975) := by decide +kernel
private def ivs_g6_1_5 : List AQInterval := [⟨6, 207, 5, 644528, 1276729, 37416927135, 36983572257, 0⟩, ⟨6, 209, 4, 1276730, 2065711, 46739199295, 46412041520, 0⟩, ⟨6, 156, 0, 2065712, 4410000, 0, 0, 0⟩]
private def mask_g6_1_5 (i : Nat) : Bool := (i == 6)
private def pSt_g6_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (248115, 33935825, 10805200, 5564918975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_5 : checkProfileCanon true 5 6 1 ivs_g6_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_5) (mask := mask_g6_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_6.symm)
    (by intro i hi; unfold mask_g6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_5_6.symm)
    (by decide +kernel)

private theorem hst_g6_1_6_6 : statsWU 240 67 33 = (246925, 33649035, 10752245, 5495802585) := by decide +kernel
private def ivs_g6_1_6 : List AQInterval := [⟨6, 212, 5, 775599, 1442863, 23136927135, 22706406837, 0⟩, ⟨6, 214, 4, 1442864, 2285380, 35625193738, 35298035963, 0⟩, ⟨6, 155, 0, 2285381, 4410000, 0, 0, 0⟩]
private def mask_g6_1_6 (i : Nat) : Bool := (i == 6)
private def pSt_g6_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (246925, 33649035, 10752245, 5495802585)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_6 : checkProfileCanon true 6 6 1 ivs_g6_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_6) (mask := mask_g6_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_6.symm)
    (by intro i hi; unfold mask_g6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_6_6.symm)
    (by decide +kernel)

private theorem hst_g6_1_7_6 : statsWU 239 67 33 = (245735, 33363435, 10699290, 5427258585) := by decide +kernel
private def ivs_g6_1_7 : List AQInterval := [⟨6, 216, 5, 906670, 1588024, 8406933879, 7982014854, 0⟩, ⟨6, 218, 4, 1588025, 2387315, 38943171636, 38606580744, 0⟩, ⟨6, 157, 0, 2387316, 4410000, 0, 0, 0⟩]
private def mask_g6_1_7 (i : Nat) : Bool := (i == 6)
private def pSt_g6_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (245735, 33363435, 10699290, 5427258585)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_7 : checkProfileCanon true 7 6 1 ivs_g6_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_7) (mask := mask_g6_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_6.symm)
    (by intro i hi; unfold mask_g6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_7_6.symm)
    (by decide +kernel)

private theorem hst_g6_1_8_6 : statsWU 238 67 33 = (244545, 33079025, 10646335, 5359284595) := by decide +kernel
private def ivs_g6_1_8 : List AQInterval := [⟨6, 212, 5, 1037741, 1450552, 6512961121, 6099233129, 0⟩, ⟨6, 214, 4, 1450553, 2225968, 35617193738, 35290037551, 0⟩, ⟨6, 178, 1, 2225969, 4410000, 208599818700, 208486435500, 0⟩]
private def mask_g6_1_8 (i : Nat) : Bool := (i == 6)
private def pSt_g6_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (244545, 33079025, 10646335, 5359284595)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_8 : checkProfileCanon true 8 6 1 ivs_g6_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_8) (mask := mask_g6_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_6.symm)
    (by intro i hi; unfold mask_g6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_8_6.symm)
    (by decide +kernel)

private theorem hst_g6_1_9_6 : statsWU 237 67 33 = (243355, 32795805, 10593380, 5291878235) := by decide +kernel
private def ivs_g6_1_9 : List AQInterval := [⟨6, 217, 5, 1168812, 1412953, 0, 0, 0⟩, ⟨6, 213, 4, 1412954, 2065593, 49827177140, 49490610862, 0⟩, ⟨6, 213, 3, 2065594, 3074770, 78791401556, 78538179076, 0⟩, ⟨6, 148, 0, 3074771, 4410000, 0, 0, 0⟩]
private def mask_g6_1_9 (i : Nat) : Bool := (i == 6)
private def pSt_g6_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (243355, 32795805, 10593380, 5291878235)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_9 : checkProfileCanon true 9 6 1 ivs_g6_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_9) (mask := mask_g6_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_6.symm)
    (by intro i hi; unfold mask_g6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_9_6.symm)
    (by decide +kernel)

private theorem hst_g6_1_10_6 : statsWU 236 67 33 = (242165, 32513775, 10540425, 5225037125) := by decide +kernel
private def ivs_g6_1_10 : List AQInterval := [⟨6, 221, 5, 1299883, 1391168, 0, 0, 0⟩, ⟨6, 214, 4, 1391169, 2045458, 50501171636, 50162286481, 0⟩, ⟨6, 229, 4, 2045459, 2874355, 2387177140, 2060027702, 0⟩, ⟨6, 159, 0, 2874356, 4410000, 0, 0, 0⟩]
private def mask_g6_1_10 (i : Nat) : Bool := (i == 6)
private def pSt_g6_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (242165, 32513775, 10540425, 5225037125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_10 : checkProfileCanon true 10 6 1 ivs_g6_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_10) (mask := mask_g6_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_6.symm)
    (by intro i hi; unfold mask_g6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_10_6.symm)
    (by decide +kernel)

private theorem hst_g6_1_11_6 : statsWU 235 67 33 = (240975, 32232935, 10487470, 5158758885) := by decide +kernel
private def ivs_g6_1_11 : List AQInterval := [⟨6, 216, 4, 1430954, 2010562, 51829160680, 51485662385, 0⟩, ⟨6, 229, 4, 2010563, 2844167, 2351177140, 2024034848, 0⟩, ⟨6, 164, 0, 2844168, 4410000, 274890000000, 274835434335, 0⟩]
private def mask_g6_1_11 (i : Nat) : Bool := (i == 6)
private def pSt_g6_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (240975, 32232935, 10487470, 5158758885)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_11 : checkProfileCanon true 11 6 1 ivs_g6_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_11) (mask := mask_g6_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_6.symm)
    (by intro i hi; unfold mask_g6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_11_6.symm)
    (by decide +kernel)

private theorem hst_g6_1_12_6 : statsWU 234 67 33 = (239785, 31953285, 10434515, 5093041135) := by decide +kernel
private def ivs_g6_1_12 : List AQInterval := [⟨6, 221, 4, 1562025, 2230311, 40667155230, 40323708942, 0⟩, ⟨6, 214, 3, 2230312, 3081803, 66959409920, 66711856600, 0⟩, ⟨6, 162, 0, 3081804, 4410000, 265370000000, 265317324055, 0⟩]
private def mask_g6_1_12 (i : Nat) : Bool := (i == 6)
private def pSt_g6_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (239785, 31953285, 10434515, 5093041135)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_12 : checkProfileCanon true 12 6 1 ivs_g6_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_12) (mask := mask_g6_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_6.symm)
    (by intro i hi; unfold mask_g6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_12_6.symm)
    (by decide +kernel)

private theorem hst_g6_1_13_6 : statsWU 233 67 33 = (238595, 31674825, 10381560, 5027881495) := by decide +kernel
private def ivs_g6_1_13 : List AQInterval := [⟨6, 226, 4, 1693096, 2419480, 29503149801, 29159764254, 0⟩, ⟨6, 219, 3, 2419481, 3373227, 59751401556, 59501958516, 0⟩, ⟨6, 159, 0, 3373228, 4410000, 255850000000, 255799213775, 0⟩]
private def mask_g6_1_13 (i : Nat) : Bool := (i == 6)
private def pSt_g6_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (238595, 31674825, 10381560, 5027881495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_13 : checkProfileCanon true 13 6 1 ivs_g6_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_13) (mask := mask_g6_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_6.symm)
    (by intro i hi; unfold mask_g6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_13_6.symm)
    (by decide +kernel)

private theorem hst_g6_1_14_6 : statsWU 232 67 33 = (237405, 31397555, 10328605, 4963277585) := by decide +kernel
private def ivs_g6_1_14 : List AQInterval := [⟨6, 229, 4, 1824167, 2582678, 16867155230, 16528433242, 0⟩, ⟨6, 223, 3, 2582679, 3607725, 51405397384, 51155954741, 0⟩, ⟨6, 157, 0, 3607726, 4410000, 0, 0, 0⟩]
private def mask_g6_1_14 (i : Nat) : Bool := (i == 6)
private def pSt_g6_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (237405, 31397555, 10328605, 4963277585)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_14 : checkProfileCanon true 14 6 1 ivs_g6_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_14) (mask := mask_g6_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_6.symm)
    (by intro i hi; unfold mask_g6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_14_6.symm)
    (by decide +kernel)

private theorem hst_g6_1_15_6 : statsWU 231 67 33 = (236215, 31121475, 10275650, 4899227025) := by decide +kernel
private def ivs_g6_1_15 : List AQInterval := [⟨6, 226, 4, 1955238, 2444094, 14463171636, 14131440024, 0⟩, ⟨6, 218, 3, 2444095, 3251014, 58587405735, 58339852812, 0⟩, ⟨6, 188, 1, 3251015, 4410000, 187879813100, 187768319620, 0⟩]
private def mask_g6_1_15 (i : Nat) : Bool := (i == 6)
private def pSt_g6_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (236215, 31121475, 10275650, 4899227025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_15 : checkProfileCanon true 15 6 1 ivs_g6_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_15) (mask := mask_g6_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_6.symm)
    (by intro i hi; unfold mask_g6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_15_6.symm)
    (by decide +kernel)

private theorem hst_g6_1_16_6 : statsWU 230 67 33 = (235025, 30846585, 10222695, 4835727435) := by decide +kernel
private def ivs_g6_1_16 : List AQInterval := [⟨6, 229, 4, 2086309, 2590426, 1857177140, 1530132907, 0⟩, ⟨6, 222, 3, 2590427, 3493452, 50223401556, 49975849824, 0⟩, ⟨6, 185, 1, 3493453, 4410000, 175279818700, 175173049520, 0⟩]
private def mask_g6_1_16 (i : Nat) : Bool := (i == 6)
private def pSt_g6_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (235025, 30846585, 10222695, 4835727435)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_16 : checkProfileCanon true 16 6 1 ivs_g6_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_16) (mask := mask_g6_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_6.symm)
    (by intro i hi; unfold mask_g6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_16_6.symm)
    (by decide +kernel)

private theorem hst_g6_1_17_6 : statsWU 229 67 33 = (233835, 30572885, 10169740, 4772776435) := by decide +kernel
private theorem hst_g6_1_17_10 : statsWU 225 85 41 = (346815, 46088280, 18988319, 7152285420) := by decide +kernel
private def ivs_g6_1_17 : List AQInterval := [⟨6, 231, 4, 2217380, 2419845, 0, 0, 0⟩, ⟨10, 235, 4, 2419846, 3190623, 33052837351, 32584704479, 0⟩, ⟨10, 204, 2, 3190624, 4410000, 176239467619, 175993128722, 0⟩]
private def mask_g6_1_17 (i : Nat) : Bool := (i == 6) || ((i == 10))
private def pSt_g6_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (233835, 30572885, 10169740, 4772776435)
  | 10 => (346815, 46088280, 18988319, 7152285420)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_17 : checkProfileCanon true 17 6 1 ivs_g6_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_17) (mask := mask_g6_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_6.symm | inr hi => subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_17_6.symm | inr hi => subst hi; exact hst_g6_1_17_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_18_10 : statsWU 224 85 41 = (344925, 45663030, 18881590, 7056604170) := by decide +kernel
private def ivs_g6_1_18 : List AQInterval := [⟨10, 237, 4, 2348451, 3201953, 34610821560, 34136110398, 0⟩, ⟨10, 233, 3, 3201954, 4410000, 84111130985, 83749435798, 0⟩]
private def mask_g6_1_18 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (344925, 45663030, 18881590, 7056604170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_18 : checkProfileCanon true 18 6 1 ivs_g6_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_18) (mask := mask_g6_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_18_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_19_10 : statsWU 223 85 41 = (343035, 45239670, 18774861, 6961771530) := by decide +kernel
private def ivs_g6_1_19 : List AQInterval := [⟨10, 240, 4, 2479522, 3176087, 36892798212, 36408364917, 0⟩, ⟨10, 233, 3, 3176088, 4388772, 83209130985, 82847614845, 0⟩, ⟨10, 153, 0, 4388773, 4410000, 326970000000, 326905096455, 0⟩]
private def mask_g6_1_19 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (343035, 45239670, 18774861, 6961771530)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_19 : checkProfileCanon true 19 6 1 ivs_g6_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_19) (mask := mask_g6_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_19_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_20_10 : statsWU 222 85 41 = (341145, 44818200, 18668132, 6867783720) := by decide +kernel
private def ivs_g6_1_20 : List AQInterval := [⟨10, 244, 4, 2610593, 3383827, 17992798212, 17512116567, 0⟩, ⟨10, 232, 3, 3383828, 4410000, 59051155101, 58704008376, 0⟩]
private def mask_g6_1_20 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (341145, 44818200, 18668132, 6867783720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_20 : checkProfileCanon true 20 6 1 ivs_g6_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_20) (mask := mask_g6_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_20_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_21_10 : statsWU 221 85 41 = (339255, 44398620, 18561403, 6774636960) := by decide +kernel
private def ivs_g6_1_21 : List AQInterval := [⟨10, 249, 4, 2741664, 3563395, 396790525, 0, 0⟩, ⟨10, 205, 2, 3563396, 4410000, 144847480195, 144612365282, 0⟩]
private def mask_g6_1_21 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (339255, 44398620, 18561403, 6774636960)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_21 : checkProfileCanon true 21 6 1 ivs_g6_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_21) (mask := mask_g6_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_21_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_22_10 : statsWU 220 85 41 = (337365, 43980930, 18454674, 6682327470) := by decide +kernel
private def ivs_g6_1_22 : List AQInterval := [⟨10, 246, 4, 2872735, 3221310, 0, 0, 0⟩, ⟨10, 235, 3, 3221311, 4373989, 84075119109, 83708716296, 0⟩, ⟨10, 165, 0, 4373990, 4410000, 372294000000, 372220099641, 0⟩]
private def mask_g6_1_22 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (337365, 43980930, 18454674, 6682327470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_22 : checkProfileCanon true 22 6 1 ivs_g6_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_22) (mask := mask_g6_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_22_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_23_10 : statsWU 219 85 41 = (335475, 43565130, 18347945, 6590851470) := by decide +kernel
private def ivs_g6_1_23 : List AQInterval := [⟨10, 250, 4, 3003806, 3139199, 0, 0, 0⟩, ⟨10, 233, 3, 3139200, 4265174, 78869130985, 78508476335, 0⟩, ⟨10, 187, 1, 4265175, 4410000, 231539745375, 231392698560, 0⟩]
private def mask_g6_1_23 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (335475, 43565130, 18347945, 6590851470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_23 : checkProfileCanon true 23 6 1 ivs_g6_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_23) (mask := mask_g6_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_23_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_24_10 : statsWU 218 85 41 = (333585, 43151220, 18241216, 6500205180) := by decide +kernel
private def ivs_g6_1_24 : List AQInterval := [⟨10, 234, 3, 3134877, 4266341, 79433125031, 79069994689, 0⟩, ⟨10, 204, 2, 4266342, 4410000, 74497518445, 74291553257, 0⟩]
private def mask_g6_1_24 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (333585, 43151220, 18241216, 6500205180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_24 : checkProfileCanon true 24 6 1 ivs_g6_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_24) (mask := mask_g6_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_24_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_25_10 : statsWU 217 85 41 = (331695, 42739200, 18134487, 6410384820) := by decide +kernel
private def ivs_g6_1_25 : List AQInterval := [⟨10, 236, 3, 3265948, 4410000, 62467130985, 62109732132, 0⟩]
private def mask_g6_1_25 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (331695, 42739200, 18134487, 6410384820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_25 : checkProfileCanon true 25 6 1 ivs_g6_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_25) (mask := mask_g6_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_25_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_26_10 : statsWU 216 85 41 = (329805, 42329070, 18027758, 6321386610) := by decide +kernel
private def ivs_g6_1_26 : List AQInterval := [⟨10, 237, 3, 3397019, 4410000, 62861125031, 62501284231, 0⟩]
private def mask_g6_1_26 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (329805, 42329070, 18027758, 6321386610)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_26 : checkProfileCanon true 26 6 1 ivs_g6_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_26) (mask := mask_g6_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_26_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_27_10 : statsWU 215 85 41 = (327915, 41920830, 17921029, 6233206770) := by decide +kernel
private def ivs_g6_1_27 : List AQInterval := [⟨10, 235, 3, 3528090, 4410000, 38703155101, 38360047454, 0⟩]
private def mask_g6_1_27 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (327915, 41920830, 17921029, 6233206770)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_27 : checkProfileCanon true 27 6 1 ivs_g6_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_27) (mask := mask_g6_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_27_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_28_10 : statsWU 214 85 41 = (326025, 41514480, 17814300, 6145841520) := by decide +kernel
private def ivs_g6_1_28 : List AQInterval := [⟨10, 234, 3, 3659161, 4410000, 15953179649, 15624333433, 0⟩]
private def mask_g6_1_28 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (326025, 41514480, 17814300, 6145841520)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_28 : checkProfileCanon true 28 6 1 ivs_g6_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_28) (mask := mask_g6_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_28_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_29_10 : statsWU 213 85 41 = (324135, 41110020, 17707571, 6059287080) := by decide +kernel
private def ivs_g6_1_29 : List AQInterval := [⟨10, 234, 3, 3790232, 4410000, 0, 0, 0⟩]
private def mask_g6_1_29 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (324135, 41110020, 17707571, 6059287080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_29 : checkProfileCanon true 29 6 1 ivs_g6_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_29) (mask := mask_g6_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_29_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_30_10 : statsWU 212 85 41 = (322245, 40707450, 17600842, 5973539670) := by decide +kernel
private def ivs_g6_1_30 : List AQInterval := [⟨10, 235, 3, 3921303, 4410000, 0, 0, 0⟩]
private def mask_g6_1_30 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (322245, 40707450, 17600842, 5973539670)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_30 : checkProfileCanon true 30 6 1 ivs_g6_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_30) (mask := mask_g6_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_30_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_31_10 : statsWU 211 85 41 = (320355, 40306770, 17494113, 5888595510) := by decide +kernel
private def ivs_g6_1_31 : List AQInterval := [⟨10, 236, 3, 4052374, 4410000, 0, 0, 0⟩]
private def mask_g6_1_31 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (320355, 40306770, 17494113, 5888595510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_31 : checkProfileCanon true 31 6 1 ivs_g6_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_31) (mask := mask_g6_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_31_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_32_10 : statsWU 210 85 41 = (318465, 39907980, 17387384, 5804450820) := by decide +kernel
private def ivs_g6_1_32 : List AQInterval := [⟨10, 213, 2, 4183445, 4410000, 97779480195, 97553708280, 0⟩]
private def mask_g6_1_32 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (318465, 39907980, 17387384, 5804450820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_32 : checkProfileCanon true 32 6 1 ivs_g6_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_32) (mask := mask_g6_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_32_10.symm)
    (by decide +kernel)

theorem groupHi_6_1_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 6 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g6_1_5, hpr_g6_1_5⟩
  | 6 => exact ⟨ivs_g6_1_6, hpr_g6_1_6⟩
  | 7 => exact ⟨ivs_g6_1_7, hpr_g6_1_7⟩
  | 8 => exact ⟨ivs_g6_1_8, hpr_g6_1_8⟩
  | 9 => exact ⟨ivs_g6_1_9, hpr_g6_1_9⟩
  | 10 => exact ⟨ivs_g6_1_10, hpr_g6_1_10⟩
  | 11 => exact ⟨ivs_g6_1_11, hpr_g6_1_11⟩
  | 12 => exact ⟨ivs_g6_1_12, hpr_g6_1_12⟩
  | 13 => exact ⟨ivs_g6_1_13, hpr_g6_1_13⟩
  | 14 => exact ⟨ivs_g6_1_14, hpr_g6_1_14⟩
  | 15 => exact ⟨ivs_g6_1_15, hpr_g6_1_15⟩
  | 16 => exact ⟨ivs_g6_1_16, hpr_g6_1_16⟩
  | 17 => exact ⟨ivs_g6_1_17, hpr_g6_1_17⟩
  | 18 => exact ⟨ivs_g6_1_18, hpr_g6_1_18⟩
  | 19 => exact ⟨ivs_g6_1_19, hpr_g6_1_19⟩
  | 20 => exact ⟨ivs_g6_1_20, hpr_g6_1_20⟩
  | 21 => exact ⟨ivs_g6_1_21, hpr_g6_1_21⟩
  | 22 => exact ⟨ivs_g6_1_22, hpr_g6_1_22⟩
  | 23 => exact ⟨ivs_g6_1_23, hpr_g6_1_23⟩
  | 24 => exact ⟨ivs_g6_1_24, hpr_g6_1_24⟩
  | 25 => exact ⟨ivs_g6_1_25, hpr_g6_1_25⟩
  | 26 => exact ⟨ivs_g6_1_26, hpr_g6_1_26⟩
  | 27 => exact ⟨ivs_g6_1_27, hpr_g6_1_27⟩
  | 28 => exact ⟨ivs_g6_1_28, hpr_g6_1_28⟩
  | 29 => exact ⟨ivs_g6_1_29, hpr_g6_1_29⟩
  | 30 => exact ⟨ivs_g6_1_30, hpr_g6_1_30⟩
  | 31 => exact ⟨ivs_g6_1_31, hpr_g6_1_31⟩
  | 32 => exact ⟨ivs_g6_1_32, hpr_g6_1_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
