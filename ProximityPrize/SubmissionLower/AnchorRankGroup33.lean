import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_62_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1022 2073 3154) (quad 5252 7406 9617 12837)) (n (quad 16137 19518 23897 28377) (quad 32959 38525 44210 50015))) (n (n (quad 56787 63693 70734 78722) (quad 86856 95137 104342 113702)) (n (quad 123218 133632 144207 154944) (quad 166550 178320 190255 203027)))) (n (n (n (quad 215964 229067 242975 257047) (quad 271287 286298 301474 316818)) (n (quad 332901 349148 365565 382687) (quad 399974 417431 435561 453855))) (n (n (quad 472321 491426 510696 530138) (quad 550187 570400 590787 611747)) (n (quad 632872 654171 676011 698015) (quad 720195 742882 765734 788762))))) (n (n (n (n (quad 812265 835932 859777 884063) (quad 908514 933143 958181 983383)) (n (quad 1008765 1034522 1060444 1086546) (quad 1112991 1139600 1166391 1193491))) (n (n (quad 1220756 1248203 1275927 1303815) (quad 1331887 1360202 1388682 1417346)) (n (quad 1446221 1475260 1504485 1533887) (quad 1563454 1593207 1623105 1653168)))) (n (n (n (quad 1683386 1713749 1744247 1774871) (quad 1805612 1836461 1867410 1898451)) (n (quad 1929576 1960778 1992050 2023385) (quad 2054777 2086220 2117708 2149236))) (n (n (quad 2180799 2212392 2244011 2275652) (quad 2307311 2338985 2370671 2402366)) (n (quad 2434068 2465775 2497485 2529197) (quad 2560910 2592623 2624336 2656049)))))) (quadraticTree 7 2687762 31713 0)) (quadraticTree 8 6747026 31713 0)) (quadraticTree 9 14865554 31713 0))
def tailRank_62_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19568 21942 24523 27323) (quad 30351 33619 37137 40916)) (n (quad 44966 49299 53924 58853) (quad 64096 69664 75567 81817))) (n (n (quad 88423 95397 102749 110490) (quad 118630 127181 136152 145555)) (n (quad 155400 165698 176459 187695) (quad 199415 211631 224353 237592))))) (n (n (n (n (quad 251358 265663 280516 295929) (quad 311912 328476 345631 363389)) (n (quad 381759 400753 420381 440654) (quad 461582 483177 505448 528407))) (n (n (quad 552064 576430 601515 627331) (quad 653887 681195 709265 738108)) (n (quad 767734 798155 829380 861421) (quad 894288 927992 962543 997952)))) (n (n (n (quad 1034229 1071384 1109427 1148367) (quad 1188213 1228974 1270658 1313273)) (n (quad 1356827 1401327 1446780 1493193) (quad 1540572 1588923 1638252 1688564))) (n (n (quad 1739864 1792157 1845447 1899738) (quad 1955034 2011338 2068653 2126982)) (n (quad 2186327 2246690 2308073 2370477) (quad 2433903 2498352 2563824 2630319)))))) (quadraticTree 7 2697837 68541 1023)) (quadraticTree 8 19786029 199485 1023)) (quadraticTree 9 104244909 461373 1023))
theorem rank_eq_62_30 : buildWUTables 62 30 = (baseRank_62_30, tailRank_62_30) := by decide +kernel
private theorem baseStats_62_30 : tailBase 62 30 = (31713, 1371502, 1130446, 64316692) := by decide +kernel
private theorem plateStats_62_30 : tailPlate 62 30 = (1023, 42098) := by decide +kernel
theorem groupStats_242_62_30 : statsWU 242 62 30 = (216876, 29516278, 8750184, 4847817634) :=
  statsWU_of_cached (by decide) baseStats_62_30 plateStats_62_30 (by decide +kernel)

def baseRank_63_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1055 2140 3255) (quad 5421 7644 9924 13248)) (n (quad 16653 20139 24659 29281) (quad 34005 39750 45615 51600))) (n (n (quad 58590 65715 72975 81221) (quad 89614 98154 107658 117318)) (n (quad 127134 137889 148806 159885) (quad 171875 184030 196350 209550)))) (n (n (n (quad 222915 236446 250824 265367) (quad 280076 295600 311288 327143)) (n (quad 343780 360581 377549 395267) (quad 413148 431197 449963 468892))) (n (n (quad 487989 507771 527715 547828) (quad 568593 589520 610616 632332)) (n (quad 654209 676256 698890 721685) (quad 744650 768170 791850 815701))))) (n (n (n (n (quad 840074 864607 889311 914505) (quad 939858 965383 991365 1017506)) (n (quad 1043819 1070557 1097453 1124522) (quad 1151983 1179602 1207394 1235546))) (n (n (quad 1263855 1292338 1321148 1350115) (quad 1379256 1408692 1438284 1468051)) (n (quad 1498080 1528265 1558625 1589215) (quad 1619960 1650881 1681999 1713272)))) (n (n (n (quad 1744721 1776335 1808104 1840018) (quad 1872067 1904242 1936534 1968934)) (n (quad 2001434 2034026 2066702 2099455) (quad 2132278 2165164 2198107 2231101))) (n (n (quad 2264140 2297219 2330333 2363477) (quad 2396647 2429839 2463049 2496274)) (n (quad 2529511 2562757 2596010 2629268) (quad 2662529 2695792 2729056 2762320)))))) (quadraticTree 7 2795584 33264 0)) (quadraticTree 8 7053376 33264 0)) (quadraticTree 9 15568960 33264 0))
def tailRank_63_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21944 24528 27331) (quad 30364 33638 37164 40952)) (n (quad 45014 49360 54001 58948) (quad 64212 69803 75733 82012))) (n (n (quad 88651 95661 103053 110837) (quad 119025 127627 136654 146117)) (n (quad 156027 166394 177230 188545) (quad 200350 212656 225474 238814))))) (n (n (n (n (quad 252688 267106 282079 297618) (quad 313734 330437 347739 365650)) (n (quad 384181 403343 423147 443603) (quad 464723 486517 508996 532171))) (n (n (quad 556053 580652 605980 632047) (quad 658864 686442 714792 743924)) (n (quad 773850 804580 836125 868496) (quad 901704 935759 970673 1006456)))) (n (n (n (quad 1043119 1080673 1119128 1158494) (quad 1198781 1239998 1282154 1325258)) (n (quad 1369318 1414342 1460338 1507313) (quad 1555274 1604228 1654181 1705139))) (n (n (quad 1757108 1810093 1864099 1919131) (quad 1975193 2032289 2090423 2149598)) (n (quad 2209817 2271083 2333398 2396764) (quad 2461183 2526656 2593184 2660768)))))) (quadraticTree 7 2729408 69696 1056)) (quadraticTree 8 20233664 204864 1056)) (quadraticTree 9 107146688 475200 1056))
theorem rank_eq_63_33 : buildWUTables 63 33 = (baseRank_63_33, tailRank_63_33) := by decide +kernel
private theorem baseStats_63_33 : tailBase 63 33 = (33264, 1462208, 1205776, 69689488) := by decide +kernel
private theorem plateStats_63_33 : tailPlate 63 33 = (1056, 44176) := by decide +kernel
theorem groupStats_230_63_33 : statsWU 230 63 33 = (210672, 27452480, 8627344, 4294513168) :=
  statsWU_of_cached (by decide) baseStats_63_33 plateStats_63_33 (by decide +kernel)
theorem groupStats_231_63_33 : statsWU 231 63 33 = (211728, 27696416, 8671520, 4350862384) :=
  statsWU_of_cached (by decide) baseStats_63_33 plateStats_63_33 (by decide +kernel)
theorem groupStats_232_63_33 : statsWU 232 63 33 = (212784, 27941408, 8715696, 4407700528) :=
  statsWU_of_cached (by decide) baseStats_63_33 plateStats_63_33 (by decide +kernel)
theorem groupStats_236_63_33 : statsWU 236 63 33 = (217008, 28931936, 8892400, 4639984624) :=
  statsWU_of_cached (by decide) baseStats_63_33 plateStats_63_33 (by decide +kernel)
theorem groupStats_237_63_33 : statsWU 237 63 33 = (218064, 29182208, 8936576, 4699299088) :=
  statsWU_of_cached (by decide) baseStats_63_33 plateStats_63_33 (by decide +kernel)

def baseRank_81_38 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1715 3467 5260) (quad 8760 12335 15986 21336)) (n (quad 26794 32362 39617 47011) (quad 54546 63753 73127 82670))) (n (n (quad 93867 105256 116839 130055) (quad 143485 157131 172386 187874)) (n (quad 203597 220902 238456 256261) (quad 275618 295237 315120 336522)))) (n (n (n (quad 358196 380144 403575 427285) (quad 451276 476711 502429 528432)) (n (quad 555838 583529 611509 640849) (quad 670477 700395 731632 763156))) (n (n (quad 794974 828065 861446 895120) (quad 930026 965220 1000711 1037388)) (n (quad 1074356 1111620 1150029 1188727) (quad 1227725 1267822 1308211 1348899))))) (n (n (n (n (quad 1390645 1432681 1475020 1518371) (quad 1562015 1605961 1650878 1696086)) (n (quad 1741600 1788039 1834772 1881810) (quad 1929732 1977946 2026469 2075830))) (n (n (quad 2125486 2175450 2226211 2277265) (quad 2328631 2380748 2433161 2485885)) (n (quad 2539319 2593047 2647090 2701797) (quad 2756801 2812119 2868060 2924296)))) (n (n (n (quad 2980850 3037981 3095410 3153156) (quad 3211438 3270016 3328915 3388304)) (n (quad 3447992 3508000 3568457 3629211) (quad 3690289 3751770 3813551 3875655))) (n (n (quad 3938121 4000885 4063976 4127383) (quad 4191091 4255125 4319434 4384043)) (n (quad 4448938 4514107 4579536 4645251) (quad 4711200 4777409 4843865 4910555)))))) (n (n (n (n (n (quad 4977467 5044589 5111909 5179416) (quad 5247099 5314947 5382950 5451098)) (n (quad 5519381 5587790 5656316 5724950) (quad 5793684 5862510 5931420 6000407))) (n (n (quad 6069464 6138584 6207761 6276989) (quad 6346262 6415575 6484923 6554301)) (n (quad 6623705 6693131 6762575 6832034) (quad 6901505 6970985 7040472 7109964)))) (n (n (n (quad 7179459 7248956 7318454 7387952) (quad 7457450 7526948 7596446 7665944)) (n (quad 7735442 7804940 7874438 7943936) (quad 8013434 8082932 8152430 8221928))) (quadraticTree 4 8291426 69498 0))) (quadraticTree 6 9403394 69498 0))) (quadraticTree 8 13851266 69498 0)) (quadraticTree 9 31642754 69498 0))
def tailRank_81_38 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45149 49557 54277 59324) (quad 64710 70450 76556 83044))) (n (n (quad 89925 97216 104928 113077) (quad 121675 130738 140277 150309)) (n (quad 160845 171901 183489 195625) (quad 208320 221591 235449 249910))))) (n (n (n (n (quad 264986 280693 297042 314050) (quad 331728 350092 369154 388930)) (n (quad 409431 430674 452670 475435) (quad 498981 523324 548475 574451))) (n (n (quad 601263 628927 657455 686863) (quad 717162 748369 780495 813556)) (n (quad 847564 882535 918480 955416) (quad 993354 1032310 1072296 1113328)))) (n (n (n (quad 1155417 1198580 1242828 1288177) (quad 1334639 1382230 1430961 1480849)) (n (quad 1531905 1584145 1637581 1692229) (quad 1748100 1805211 1863573 1923202))) (n (n (quad 1984110 2046313 2109822 2174654) (quad 2240820 2308336 2377214 2447469)) (n (quad 2519113 2592161 2666625 2742519) (quad 2819856 2898649 2978911 3060655)))))) (n (n (n (n (n (quad 3143893 3228637 3314899 3402690) (quad 3492021 3582903 3675346 3769360)) (n (quad 3864955 3962140 4060924 4161316) (quad 4263324 4366956 4472220 4579123))) (n (n (quad 4687672 4797874 4909735 5023261) (quad 5138458 5255331 5373885 5494125)) (n (quad 5616055 5739679 5865001 5992024) (quad 6120751 6251185 6383328 6517182)))) (n (n (n (quad 6652749 6790030 6929026 7069738) (quad 7212166 7356310 7502170 7649746)) (n (quad 7799038 7950046 8102770 8257210) (quad 8413366 8571238 8730826 8892130))) (quadraticTree 4 9055150 164736 1716))) (quadraticTree 6 11896846 192192 1716))) (quadraticTree 8 27656590 302016 1716)) (quadraticTree 9 160982926 741312 1716))
theorem rank_eq_81_38 : buildWUTables 81 38 = (baseRank_81_38, tailRank_81_38) := by decide +kernel
private theorem baseStats_81_38 : tailBase 81 38 = (69498, 3940222, 3240926, 242013200) := by decide +kernel
private theorem plateStats_81_38 : tailPlate 81 38 = (1716, 92222) := by decide +kernel
theorem groupStats_239_81_38 : statsWU 239 81 38 = (342342, 47595262, 17904224, 7801610960) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_261_81_38 : statsWU 261 81 38 = (380094, 57052138, 19933108, 10172077916) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_262_81_38 : statsWU 262 81 38 = (381810, 57501730, 20025330, 10289871020) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_263_81_38 : statsWU 263 81 38 = (383526, 57953038, 20117552, 10408565024) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_264_81_38 : statsWU 264 81 38 = (385242, 58406062, 20209774, 10528163360) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_265_81_38 : statsWU 265 81 38 = (386958, 58860802, 20301996, 10648669460) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_266_81_38 : statsWU 266 81 38 = (388674, 59317258, 20394218, 10770086756) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_267_81_38 : statsWU 267 81 38 = (390390, 59775430, 20486440, 10892418680) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_268_81_38 : statsWU 268 81 38 = (392106, 60235318, 20578662, 11015668664) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_269_81_38 : statsWU 269 81 38 = (393822, 60696922, 20670884, 11139840140) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_270_81_38 : statsWU 270 81 38 = (395538, 61160242, 20763106, 11264936540) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_273_81_38 : statsWU 273 81 38 = (400686, 62560498, 21039772, 11645809604) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_274_81_38 : statsWU 274 81 38 = (402402, 63030682, 21131994, 11774640020) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_276_81_38 : statsWU 276 81 38 = (405834, 63976198, 21316438, 12035130536) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_277_81_38 : statsWU 277 81 38 = (407550, 64451530, 21408660, 12166797500) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_278_81_38 : statsWU 278 81 38 = (409266, 64928578, 21500882, 12299416844) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_287_81_38 : statsWU 287 81 38 = (424710, 69299230, 22330880, 13536414320) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_288_81_38 : statsWU 288 81 38 = (426426, 69793438, 22423102, 13678746224) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_289_81_38 : statsWU 289 81 38 = (428142, 70289362, 22515324, 13822068260) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_290_81_38 : statsWU 290 81 38 = (429858, 70787002, 22607546, 13966383860) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_291_81_38 : statsWU 291 81 38 = (431574, 71286358, 22699768, 14111696456) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_292_81_38 : statsWU 292 81 38 = (433290, 71787430, 22791990, 14258009480) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_293_81_38 : statsWU 293 81 38 = (435006, 72290218, 22884212, 14405326364) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)

def baseRank_82_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1763 3566 5408) (quad 9009 12687 16440 21945)) (n (quad 27561 33285 40751 48359) (quad 56105 65580 75225 85035))) (n (n (quad 96558 108276 120183 133784) (quad 147602 161630 177330 193266)) (n (quad 209430 227241 245304 263610) (quad 283535 303725 324170 346203)))) (n (n (n (quad 368511 391083 415209 439617) (quad 464295 490490 516971 543725)) (n (quad 571956 600474 629265 659491) (quad 690004 720790 752969 785435))) (n (n (quad 818174 852264 886641 921291) (quad 957250 993496 1030015 1067801)) (n (quad 1105874 1144220 1183791 1223649) (quad 1263780 1305094 1346695 1388569))))) (n (n (n (n (quad 1431584 1474886 1518461 1563135) (quad 1608096 1653330 1699621 1746199)) (n (quad 1793050 1840916 1889069 1937495) (quad 1986894 2036580 2086539 2137429))) (n (n (quad 2188606 2240056 2292395 2345021) (quad 2397920 2451666 2505699 2560005)) (n (quad 2615116 2670514 2726185 2782619) (quad 2839340 2896334 2954049 3012051)))) (n (n (n (quad 3070326 3129280 3188521 3248035) (quad 3308186 3368624 3429335 3490641)) (n (quad 3552234 3614100 3676519 3739225) (quad 3802204 3865694 3929471 3993521))) (n (n (quad 4058040 4122846 4187925 4253431) (quad 4319224 4385290 4451741 4518479)) (n (quad 4585490 4652844 4720485 4788399) (quad 4856614 4925116 4993891 5062926)))))) (n (n (n (n (n (quad 5132208 5201724 5271462 5341410) (quad 5411556 5481889 5552398 5623072)) (n (quad 5693901 5764875 5835984 5907219) (quad 5978571 6050031 6121591 6193243))) (n (n (quad 6264979 6336792 6408675 6480621) (quad 6552624 6624678 6696777 6768916)) (n (quad 6841090 6913294 6985524 7057776) (quad 7130046 7202331 7274628 7346934)))) (n (n (n (quad 7419247 7491565 7563886 7636209) (quad 7708533 7780857 7853181 7925505)) (n (quad 7997829 8070153 8142477 8214801) (quad 8287125 8359449 8431773 8504097))) (quadraticTree 4 8576421 72324 0))) (quadraticTree 6 9733605 72324 0))) (quadraticTree 8 14362341 72324 0)) (quadraticTree 9 32877285 72324 0))
def tailRank_82_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64736 70490 76615 83125))) (n (n (quad 90034 97356 105105 113295) (quad 121940 131054 140651 150745)) (n (quad 161350 172480 184149 196371) (quad 209160 222530 236495 251069))))) (n (n (n (n (quad 266266 282100 298585 315735) (quad 333564 352086 371315 391265)) (n (quad 411950 433384 455581 478555) (quad 502320 526890 552279 578501))) (n (n (quad 605570 633500 662305 691999) (quad 722596 754110 786555 819945)) (n (quad 854294 889616 925925 963235) (quad 1001560 1040914 1081311 1122765)))) (n (n (n (quad 1165290 1208900 1253609 1299431) (quad 1346380 1394470 1443715 1494129)) (n (quad 1545726 1598520 1652525 1707755) (quad 1764224 1821946 1880935 1941205))) (n (n (quad 2002770 2065644 2129841 2195375) (quad 2262260 2330510 2400139 2471161)) (n (quad 2543590 2617440 2692725 2769459) (quad 2847656 2927330 3008495 3091164)))))) (n (n (n (n (n (quad 3175350 3261066 3348324 3437136) (quad 3527514 3619469 3713012 3808154)) (n (quad 3904905 4003275 4103274 4204911) (quad 4308195 4413135 4519739 4628015))) (n (n (quad 4737971 4849614 4962951 5077989) (quad 5194734 5313192 5433369 5555270)) (n (quad 5678900 5804264 5931366 6060210) (quad 6190800 6323139 6457230 6593076)))) (n (n (n (quad 6730679 6870041 7011164 7154049) (quad 7298697 7445109 7593285 7743225)) (n (quad 7894929 8048397 8203629 8360625) (quad 8519385 8679909 8842197 9006249))) (quadraticTree 4 9172065 167580 1764))) (quadraticTree 6 12065025 195804 1764))) (quadraticTree 8 28152705 308700 1764)) (quadraticTree 9 164756865 760284 1764))
theorem rank_eq_82_41 : buildWUTables 82 41 = (baseRank_82_41, tailRank_82_41) := by decide +kernel
private theorem baseStats_82_41 : tailBase 82 41 = (72324, 4152603, 3423623, 258250923) := by decide +kernel
private theorem plateStats_82_41 : tailPlate 82 41 = (1764, 96145) := by decide +kernel
theorem groupStats_235_82_41 : statsWU 235 82 41 = (343980, 47210079, 18229953, 7619721039) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_236_82_41 : statsWU 236 82 41 = (345744, 47626383, 18326098, 7717968783) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_253_82_41 : statsWU 253 82 41 = (375732, 54973443, 19960563, 9518718195) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_255_82_41 : statsWU 255 82 41 = (379260, 55871319, 20152853, 9747228519) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_256_82_41 : statsWU 256 82 41 = (381024, 56322903, 20248998, 9862834023) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_257_82_41 : statsWU 257 82 41 = (382788, 56776251, 20345143, 9979344459) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_258_82_41 : statsWU 258 82 41 = (384552, 57231363, 20441288, 10096763355) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_259_82_41 : statsWU 259 82 41 = (386316, 57688239, 20537433, 10215094239) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_260_82_41 : statsWU 260 82 41 = (388080, 58146879, 20633578, 10334340639) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_261_82_41 : statsWU 261 82 41 = (389844, 58607283, 20729723, 10454506083) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_262_82_41 : statsWU 262 82 41 = (391608, 59069451, 20825868, 10575594099) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_263_82_41 : statsWU 263 82 41 = (393372, 59533383, 20922013, 10697608215) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_264_82_41 : statsWU 264 82 41 = (395136, 59999079, 21018158, 10820551959) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_265_82_41 : statsWU 265 82 41 = (396900, 60466539, 21114303, 10944428859) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_266_82_41 : statsWU 266 82 41 = (398664, 60935763, 21210448, 11069242443) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_267_82_41 : statsWU 267 82 41 = (400428, 61406751, 21306593, 11194996239) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_268_82_41 : statsWU 268 82 41 = (402192, 61879503, 21402738, 11321693775) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_269_82_41 : statsWU 269 82 41 = (403956, 62354019, 21498883, 11449338579) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_270_82_41 : statsWU 270 82 41 = (405720, 62830299, 21595028, 11577934179) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_271_82_41 : statsWU 271 82 41 = (407484, 63308343, 21691173, 11707484103) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_272_82_41 : statsWU 272 82 41 = (409248, 63788151, 21787318, 11837991879) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_273_82_41 : statsWU 273 82 41 = (411012, 64269723, 21883463, 11969461035) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_274_82_41 : statsWU 274 82 41 = (412776, 64753059, 21979608, 12101895099) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_275_82_41 : statsWU 275 82 41 = (414540, 65238159, 22075753, 12235297599) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_276_82_41 : statsWU 276 82 41 = (416304, 65725023, 22171898, 12369672063) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_277_82_41 : statsWU 277 82 41 = (418068, 66213651, 22268043, 12505022019) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_278_82_41 : statsWU 278 82 41 = (419832, 66704043, 22364188, 12641350995) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_279_82_41 : statsWU 279 82 41 = (421596, 67196199, 22460333, 12778662519) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_280_82_41 : statsWU 280 82 41 = (423360, 67690119, 22556478, 12916960119) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_282_82_41 : statsWU 282 82 41 = (426888, 68683251, 22748768, 13196527659) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_283_82_41 : statsWU 283 82 41 = (428652, 69182463, 22844913, 13337804655) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_284_82_41 : statsWU 284 82 41 = (430416, 69683439, 22941058, 13480081839) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_285_82_41 : statsWU 285 82 41 = (432180, 70186179, 23037203, 13623362739) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_286_82_41 : statsWU 286 82 41 = (433944, 70690683, 23133348, 13767650883) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_287_82_41 : statsWU 287 82 41 = (435708, 71196951, 23229493, 13912949799) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_288_82_41 : statsWU 288 82 41 = (437472, 71704983, 23325638, 14059263015) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_289_82_41 : statsWU 289 82 41 = (439236, 72214779, 23421783, 14206594059) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_290_82_41 : statsWU 290 82 41 = (441000, 72726339, 23517928, 14354946459) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_291_82_41 : statsWU 291 82 41 = (442764, 73239663, 23614073, 14504323743) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)

end Koala7000.Anchor25QCert
