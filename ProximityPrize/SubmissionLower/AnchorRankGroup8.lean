import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_47_23 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 599 1220 1863) (quad 3101 4380 5700 7608)) (n (quad 9573 11595 14195 16865) (quad 19605 22910 26295 29760))) (n (n (quad 33774 37875 42063 46781) (quad 51590 56490 61898 67398)) (n (quad 72990 79066 85233 91493) (quad 98212 105022 111925 119263)))) (n (n (n (quad 126691 134213 142145 150167) (quad 158283 166785 175376 184062)) (n (quad 193109 202245 211476 221044) (quad 230700 240452 250516 260668))) (n (n (quad 270916 281452 292075 302795) (quad 313778 324848 336015 347421)) (n (quad 358913 370503 382307 394197) (quad 406185 418363 430626 442988))))) (n (n (n (n (quad 455515 468127 480838 493690) (quad 506626 519662 532814 546050)) (n (quad 559386 572814 586326 599915) (quad 613574 627296 641075 654905))) (n (n (quad 668780 682695 696645 710625) (quad 724631 738659 752705 766766)) (n (quad 780839 794921 809010 823104) (quad 837201 851300 865400 879500)))) (quadraticTree 5 893600 14100 0))) (quadraticTree 7 1344800 14100 0)) (quadraticTree 8 3149600 14100 0)) (quadraticTree 9 6759200 14100 0))
def tailRank_47_23 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7874 9087 10432) (quad 11918 13553 15345 17302)))) (n (n (n (quad 19433 21745 24247 26947) (quad 29853 32973 36316 39889)) (n (quad 43701 47760 52074 56651) (quad 61500 66628 72044 77756))) (n (n (quad 83772 90100 96749 103726) (quad 111040 118699 126711 135084)) (n (quad 143827 152947 162453 172353) (quad 182655 193367 204498 216055))))) (n (n (n (n (quad 228047 240482 253368 266713) (quad 280526 294814 309586 324850)) (n (quad 340614 356886 373674 390985) (quad 408826 427204 446125 465595))) (n (n (quad 485620 506205 527355 549075) (quad 571369 594241 617695 641734)) (n (quad 666361 691579 717390 743796) (quad 770799 798400 826600 855400)))) (quadraticTree 5 884800 30000 600))) (quadraticTree 7 2142400 49200 600)) (quadraticTree 8 13316800 126000 600)) (quadraticTree 9 65156800 279600 600))
theorem rank_eq_47_23 : buildWUTables 47 23 = (baseRank_47_23, tailRank_47_23) := by
  decide +kernel
private theorem baseStats_47_23 : tailBase 47 23 = (14100, 460000, 379500, 16295500) := by decide +kernel
private theorem plateStats_47_23 : tailPlate 47 23 = (600, 18700) := by decide +kernel
theorem groupStats_185_47_23 : statsWU 185 47 23 = (97500, 10134400, 2978800, 1272799900) :=
  statsWU_of_cached (by decide) baseStats_47_23 plateStats_47_23 (by decide +kernel)
theorem groupStats_186_47_23 : statsWU 186 47 23 = (98100, 10246000, 2997500, 1293557500) :=
  statsWU_of_cached (by decide) baseStats_47_23 plateStats_47_23 (by decide +kernel)
theorem groupStats_187_47_23 : statsWU 187 47 23 = (98700, 10358200, 3016200, 1314538900) :=
  statsWU_of_cached (by decide) baseStats_47_23 plateStats_47_23 (by decide +kernel)
theorem groupStats_188_47_23 : statsWU 188 47 23 = (99300, 10471000, 3034900, 1335745300) :=
  statsWU_of_cached (by decide) baseStats_47_23 plateStats_47_23 (by decide +kernel)
theorem groupStats_189_47_23 : statsWU 189 47 23 = (99900, 10584400, 3053600, 1357177900) :=
  statsWU_of_cached (by decide) baseStats_47_23 plateStats_47_23 (by decide +kernel)

def baseRank_48_26 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 624 1271 1940) (quad 3229 4561 5934 7920)) (n (quad 9966 12069 14775 17555) (quad 20405 23845 27370 30975))) (n (n (quad 35154 39426 43785 48699) (quad 53711 58814 64450 70186)) (n (quad 76014 82350 88786 95314) (quad 102325 109436 116639 124300)))) (n (n (n (quad 132061 139914 148200 156586) (quad 165064 173950 182936 192014)) (n (quad 201475 211036 220689 230700) (quad 240811 251014 261550 272186))) (n (n (quad 282914 293950 305086 316314) (quad 327825 339436 351139 363100)) (n (quad 375161 387314 399700 412186) (quad 424764 437550 450436 463414))))) (n (n (n (n (quad 476575 489836 503189 516700) (quad 530311 544014 557850 571786)) (n (quad 585814 599950 614186 628514) (quad 642926 657415 671974 686596))) (n (n (quad 701275 716005 730780 745595) (quad 760445 775325 790231 805159)) (n (quad 820105 835066 850039 865021) (quad 880010 895004 910001 925000)))) (quadraticTree 5 940000 15000 0))) (quadraticTree 7 1420000 15000 0)) (quadraticTree 8 3340000 15000 0)) (quadraticTree 9 7180000 15000 0))
def tailRank_48_26 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9089 10436) (quad 11925 13564 15361 17325)))) (n (n (n (quad 19464 21786 24300 27014) (quad 29936 33075 36439 40036)) (n (quad 43875 47964 52311 56925) (quad 61814 66986 72450 78214))) (n (n (quad 84286 90675 97389 104436) (quad 111825 119564 127661 136125)) (n (quad 144964 154186 163800 173814) (quad 184236 195075 206339 218036))))) (n (n (n (n (quad 230175 242764 255811 269325) (quad 283314 297786 312750 328214)) (n (quad 344186 360675 377689 395236) (quad 413324 431960 451151 470904))) (n (n (quad 491225 512120 533595 555655) (quad 578305 601550 625394 649841)) (n (quad 674895 700559 726836 753729) (quad 781240 809371 838124 867500)))) (quadraticTree 5 897500 30625 625))) (quadraticTree 7 2187500 50625 625)) (quadraticTree 8 13747500 130625 625)) (quadraticTree 9 67587500 290625 625))
theorem rank_eq_48_26 : buildWUTables 48 26 = (baseRank_48_26, tailRank_48_26) := by
  decide +kernel
private theorem baseStats_48_26 : tailBase 48 26 = (15000, 500000, 412600, 18095000) := by decide +kernel
private theorem plateStats_48_26 : tailPlate 48 26 = (625, 19900) := by decide +kernel
theorem groupStats_183_48_26 : statsWU 183 48 26 = (100000, 10317500, 3119000, 1283022500) :=
  statsWU_of_cached (by decide) baseStats_48_26 plateStats_48_26 (by decide +kernel)
theorem groupStats_184_48_26 : statsWU 184 48 26 = (100625, 10432500, 3138900, 1304182500) :=
  statsWU_of_cached (by decide) baseStats_48_26 plateStats_48_26 (by decide +kernel)
theorem groupStats_185_48_26 : statsWU 185 48 26 = (101250, 10548125, 3158800, 1325573125) :=
  statsWU_of_cached (by decide) baseStats_48_26 plateStats_48_26 (by decide +kernel)

def baseRank_65_28 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1101 2229 3392) (quad 5644 7955 10326 13778)) (n (quad 17312 20934 25621 30415) (quad 35318 41271 47350 53559))) (n (n (quad 60798 68181 75711 84249) (quad 92946 101804 111645 121657)) (n (quad 131841 142980 154299 165798) (quad 178221 190830 203625 217311)))) (n (n (n (quad 231189 245257 260184 275306) (quad 290624 306765 323107 339646)) (n (quad 356976 374507 392241 410727) (quad 429420 448314 467928 487746))) (n (n (quad 507771 528475 549389 570507) (quad 592272 614244 636426 659214)) (n (quad 682215 705423 729205 753197) (quad 777402 802140 827094 852258))))) (n (n (n (n (quad 877923 903801 929895 956449) (quad 983222 1010208 1037622 1065252)) (n (quad 1093101 1121337 1149795 1178469) (quad 1207498 1236746 1266216 1296000))) (n (n (quad 1326009 1356237 1386747 1417479) (quad 1448436 1479634 1511060 1542708)) (n (quad 1574565 1606648 1638921 1671401) (quad 1704076 1736939 1769978 1803211)))) (n (n (n (quad 1836601 1870166 1903895 1937780) (quad 1971810 2006004 2040324 2074789)) (n (quad 2109389 2144115 2178958 2213909) (quad 2248960 2284103 2319330 2354634))) (n (n (quad 2390008 2425445 2460939 2496484) (quad 2532074 2567704 2603369 2639064)) (n (quad 2674785 2710528 2746289 2782065) (quad 2817853 2853650 2889454 2925263)))))) (n (n (n (n (n (quad 2961075 2996889 3032704 3068519) (quad 3104334 3140149 3175964 3211779)) (n (quad 3247594 3283409 3319224 3355039) (quad 3390854 3426669 3462484 3498299))) (quadraticTree 4 3534114 35815 0)) (quadraticTree 5 4107154 35815 0)) (quadraticTree 6 5253234 35815 0))) (quadraticTree 8 7545394 35815 0)) (quadraticTree 9 16714034 35815 0))
def tailRank_65_28 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15399 17388)))) (n (n (n (quad 19561 21929 24501 27289) (quad 30301 33550 37044 40796)) (n (quad 44814 49112 53697 58584) (quad 63780 69300 75151 81349))) (n (n (quad 87900 94820 102116 109803) (quad 117888 126387 135306 144661)) (n (quad 154459 164715 175436 186638) (quad 198327 210519 223221 236448))))) (n (n (n (n (quad 250207 264514 279375 294806) (quad 310814 327414 344613 362427)) (n (quad 380862 399934 419650 440025) (quad 461066 482789 505200 528315))) (n (n (quad 552141 576693 601978 628012) (quad 654801 682361 710699 739830)) (n (quad 769761 800507 832075 864479) (quad 897727 931832 966802 1002650)))) (n (n (n (quad 1039384 1077016 1115555 1155012) (quad 1195396 1236718 1278987 1322213)) (n (quad 1366406 1411575 1457729 1504877) (quad 1553027 1602187 1652365 1703568))) (n (n (quad 1755803 1809077 1863396 1918766) (quad 1975193 2032682 2091238 2150866)) (n (quad 2211570 2273354 2336222 2400177) (quad 2465222 2531360 2598593 2666923)))))) (n (n (n (n (n (quad 2736352 2806881 2878511 2951243) (quad 3025077 3100013 3176051 3253191)) (n (quad 3331433 3410777 3491223 3572771) (quad 3655421 3739173 3824027 3909983))) (quadraticTree 4 3997041 88160 1102)) (quadraticTree 5 5539841 105792 1102)) (quadraticTree 6 9471777 141056 1102))) (quadraticTree 8 20720993 211584 1102)) (quadraticTree 9 110855777 493696 1102))
theorem rank_eq_65_28 : buildWUTables 65 28 = (baseRank_65_28, tailRank_65_28) := by
  decide +kernel
private theorem baseStats_65_28 : tailBase 65 28 = (35815, 1623246, 1323792, 79820064) := by decide +kernel
private theorem plateStats_65_28 : tailPlate 65 28 = (1102, 47183) := by decide +kernel
theorem groupStats_183_65_28 : statsWU 183 65 28 = (166953, 17884358, 6938569, 2250940792) :=
  statsWU_of_cached (by decide) baseStats_65_28 plateStats_65_28 (by decide +kernel)
theorem groupStats_184_65_28 : statsWU 184 65 28 = (168055, 18087126, 6985752, 2288250104) :=
  statsWU_of_cached (by decide) baseStats_65_28 plateStats_65_28 (by decide +kernel)
theorem groupStats_185_65_28 : statsWU 185 65 28 = (169157, 18290996, 7032935, 2325966054) :=
  statsWU_of_cached (by decide) baseStats_65_28 plateStats_65_28 (by decide +kernel)
theorem groupStats_186_65_28 : statsWU 186 65 28 = (170259, 18495968, 7080118, 2364090846) :=
  statsWU_of_cached (by decide) baseStats_65_28 plateStats_65_28 (by decide +kernel)
theorem groupStats_188_65_28 : statsWU 188 65 28 = (172463, 18909218, 7174484, 2441575772) :=
  statsWU_of_cached (by decide) baseStats_65_28 plateStats_65_28 (by decide +kernel)

def baseRank_66_31 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1151 2332 3546) (quad 5904 8322 10801 14416)) (n (quad 18117 21905 26818 31840) (quad 36972 43215 49587 56089))) (n (n (quad 63685 71427 79316 88279) (quad 97402 106686 117021 127527)) (n (quad 138205 149908 161790 173852) (quad 186910 200152 213579 227970)))) (n (n (n (quad 242547 257312 273007 288890) (quad 304962 321931 339087 356435)) (n (quad 374643 393040 411628 431043) (quad 450645 470441 491027 511802))) (n (n (quad 532770 554495 576407 598515) (quad 621343 644360 667572 691471)) (n (quad 715557 739841 764775 789898) (quad 815218 841155 867279 893603))))) (n (n (n (n (quad 920507 947600 974892 1002731) (quad 1030757 1058985 1087723 1116650)) (n (quad 1145778 1175383 1205175 1235171) (quad 1265607 1296232 1327060 1358295))) (n (n (quad 1389717 1421345 1453343 1485530) (quad 1517922 1550651 1583567 1616691)) (n (quad 1650115 1683728 1717548 1751635) (quad 1785909 1820393 1855107 1890010)))) (n (n (n (quad 1925122 1960431 1995928 2031601) (quad 2067471 2103496 2139697 2176063)) (n (quad 2212584 2249250 2286051 2322978) (quad 2360022 2397174 2434426 2471770))) (n (n (quad 2509198 2546703 2584278 2621916) (quad 2659611 2697357 2735148 2772979)) (n (quad 2810845 2848741 2886663 2924607) (quad 2962569 3000546 3038535 3076533)))))) (n (n (n (n (n (quad 3114538 3152548 3190561 3228576) (quad 3266592 3304608 3342624 3380640)) (n (quad 3418656 3456672 3494688 3532704) (quad 3570720 3608736 3646752 3684768))) (quadraticTree 4 3722784 38016 0)) (quadraticTree 5 4331040 38016 0)) (quadraticTree 6 5547552 38016 0))) (quadraticTree 8 7980576 38016 0)) (quadraticTree 9 17712672 38016 0))
def tailRank_66_31 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21944 24528 27331) (quad 30365 33640 37169 40961)) (n (quad 45030 49385 54039 59002) (quad 64287 69903 75864 82179))) (n (n (quad 88861 95920 103369 111217) (quad 119478 128161 137279 146842)) (n (quad 156863 167351 178320 189779) (quad 201741 214216 227217 240753))))) (n (n (n (n (quad 254838 269481 284695 300490) (quad 316879 333871 351480 369715)) (n (quad 388589 408112 428297 449153) (quad 470694 492929 515871 539530))) (n (n (quad 563919 589047 614928 641571) (quad 668989 697192 726193 756001)) (n (quad 786630 818089 850391 883546) (quad 917567 952463 988248 1024931)))) (n (n (n (quad 1062525 1101040 1140488 1180879) (quad 1222225 1264536 1307823 1352097)) (n (quad 1397368 1443646 1490941 1539262) (quad 1588618 1639018 1690470 1742982))) (n (n (quad 1796562 1851217 1906954 1963780) (quad 2021701 2080723 2140852 2202093)) (n (quad 2264451 2327931 2392537 2458273) (quad 2525143 2593150 2662297 2732587)))))) (n (n (n (n (n (quad 2804022 2876604 2950335 3025216) (quad 3101248 3178432 3256768 3336256)) (n (quad 3416896 3498688 3581632 3665728) (quad 3750976 3837376 3924928 4013632))) (quadraticTree 4 4103488 91008 1152)) (quadraticTree 5 5697856 109440 1152)) (quadraticTree 6 9771328 146304 1152))) (quadraticTree 8 21457216 220032 1152)) (quadraticTree 9 115386688 514944 1152))
theorem rank_eq_66_31 : buildWUTables 66 31 = (baseRank_66_31, tailRank_66_31) := by
  decide +kernel
private theorem baseStats_66_31 : tailBase 66 31 = (38016, 1751520, 1441200, 87491040) := by decide +kernel
private theorem plateStats_66_31 : tailPlate 66 31 = (1152, 50416) := by decide +kernel
theorem groupStats_141_66_31 : statsWU 141 66 31 = (125568, 10813152, 5272816, 1067504352) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_142_66_31 : statsWU 142 66 31 = (126720, 10976736, 5323232, 1090733280) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_143_66_31 : statsWU 143 66 31 = (127872, 11141472, 5373648, 1114290528) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_144_66_31 : statsWU 144 66 31 = (129024, 11307360, 5424064, 1138178400) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_145_66_31 : statsWU 145 66 31 = (130176, 11474400, 5474480, 1162399200) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_146_66_31 : statsWU 146 66 31 = (131328, 11642592, 5524896, 1186955232) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_147_66_31 : statsWU 147 66 31 = (132480, 11811936, 5575312, 1211848800) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_148_66_31 : statsWU 148 66 31 = (133632, 11982432, 5625728, 1237082208) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_149_66_31 : statsWU 149 66 31 = (134784, 12154080, 5676144, 1262657760) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_150_66_31 : statsWU 150 66 31 = (135936, 12326880, 5726560, 1288577760) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_151_66_31 : statsWU 151 66 31 = (137088, 12500832, 5776976, 1314844512) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_152_66_31 : statsWU 152 66 31 = (138240, 12675936, 5827392, 1341460320) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_153_66_31 : statsWU 153 66 31 = (139392, 12852192, 5877808, 1368427488) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_154_66_31 : statsWU 154 66 31 = (140544, 13029600, 5928224, 1395748320) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_155_66_31 : statsWU 155 66 31 = (141696, 13208160, 5978640, 1423425120) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_156_66_31 : statsWU 156 66 31 = (142848, 13387872, 6029056, 1451460192) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_157_66_31 : statsWU 157 66 31 = (144000, 13568736, 6079472, 1479855840) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_158_66_31 : statsWU 158 66 31 = (145152, 13750752, 6129888, 1508614368) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_159_66_31 : statsWU 159 66 31 = (146304, 13933920, 6180304, 1537738080) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_160_66_31 : statsWU 160 66 31 = (147456, 14118240, 6230720, 1567229280) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_161_66_31 : statsWU 161 66 31 = (148608, 14303712, 6281136, 1597090272) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_162_66_31 : statsWU 162 66 31 = (149760, 14490336, 6331552, 1627323360) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_163_66_31 : statsWU 163 66 31 = (150912, 14678112, 6381968, 1657930848) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_166_66_31 : statsWU 166 66 31 = (154368, 15248352, 6533216, 1752022752) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_167_66_31 : statsWU 167 66 31 = (155520, 15440736, 6583632, 1784150880) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_168_66_31 : statsWU 168 66 31 = (156672, 15634272, 6634048, 1816664928) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_169_66_31 : statsWU 169 66 31 = (157824, 15828960, 6684464, 1849567200) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_170_66_31 : statsWU 170 66 31 = (158976, 16024800, 6734880, 1882860000) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_171_66_31 : statsWU 171 66 31 = (160128, 16221792, 6785296, 1916545632) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_172_66_31 : statsWU 172 66 31 = (161280, 16419936, 6835712, 1950626400) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_173_66_31 : statsWU 173 66 31 = (162432, 16619232, 6886128, 1985104608) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_174_66_31 : statsWU 174 66 31 = (163584, 16819680, 6936544, 2019982560) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_175_66_31 : statsWU 175 66 31 = (164736, 17021280, 6986960, 2055262560) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_176_66_31 : statsWU 176 66 31 = (165888, 17224032, 7037376, 2090946912) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_177_66_31 : statsWU 177 66 31 = (167040, 17427936, 7087792, 2127037920) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_178_66_31 : statsWU 178 66 31 = (168192, 17632992, 7138208, 2163537888) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_180_66_31 : statsWU 180 66 31 = (170496, 18046560, 7239040, 2237773920) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_181_66_31 : statsWU 181 66 31 = (171648, 18255072, 7289456, 2275514592) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_182_66_31 : statsWU 182 66 31 = (172800, 18464736, 7339872, 2313673440) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_253_66_31 : statsWU 253 66 31 = (254592, 36295392, 10919408, 6235109088) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_254_66_31 : statsWU 254 66 31 = (255744, 36588000, 10969824, 6309431520) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_255_66_31 : statsWU 255 66 31 = (256896, 36881760, 11020240, 6384340320) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_256_66_31 : statsWU 256 66 31 = (258048, 37176672, 11070656, 6459837792) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_257_66_31 : statsWU 257 66 31 = (259200, 37472736, 11121072, 6535926240) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_258_66_31 : statsWU 258 66 31 = (260352, 37769952, 11171488, 6612607968) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_259_66_31 : statsWU 259 66 31 = (261504, 38068320, 11221904, 6689885280) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_260_66_31 : statsWU 260 66 31 = (262656, 38367840, 11272320, 6767760480) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_261_66_31 : statsWU 261 66 31 = (263808, 38668512, 11322736, 6846235872) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_262_66_31 : statsWU 262 66 31 = (264960, 38970336, 11373152, 6925313760) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_263_66_31 : statsWU 263 66 31 = (266112, 39273312, 11423568, 7004996448) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_264_66_31 : statsWU 264 66 31 = (267264, 39577440, 11473984, 7085286240) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_265_66_31 : statsWU 265 66 31 = (268416, 39882720, 11524400, 7166185440) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_266_66_31 : statsWU 266 66 31 = (269568, 40189152, 11574816, 7247696352) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)

def baseRank_67_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1189 2410 3663) (quad 6101 8600 11160 14898)) (n (quad 18723 22635 27715 32905) (quad 38205 44660 51245 57960))) (n (n (quad 65814 73815 81963 91231) (quad 100660 110250 120938 131798)) (n (quad 142830 154935 167220 179685) (quad 193195 206890 220770 235664)))) (n (n (n (quad 250745 266013 282261 298696) (quad 315318 332886 350640 368582)) (n (quad 387435 406474 425701 445805) (quad 466094 486572 507892 529397))) (n (n (quad 551091 573593 596279 619155) (quad 642804 666637 690660 715422)) (n (quad 740367 765503 791343 817366) (quad 843580 870464 897530 924788))))) (n (n (n (n (quad 952681 980756 1009023 1037891) (quad 1066940 1096182 1125990 1155979)) (n (quad 1186161 1216875 1247769 1278857) (quad 1310442 1342207 1374166 1406588))) (n (n (quad 1439189 1471985 1505209 1538612) (quad 1572210 1606202 1640372 1674738)) (n (quad 1709463 1744366 1779465 1814889) (quad 1850490 1886288 1922376 1958641)))) (n (n (n (quad 1995103 2031821 2068715 2105807) (quad 2143120 2180609 2218296 2256170)) (n (quad 2294220 2332435 2370805 2409320) (quad 2447970 2486746 2525639 2564640))) (n (n (quad 2603741 2642934 2682211 2721565) (quad 2760989 2800476 2840020 2879615)) (n (quad 2919255 2958935 2998650 3038395) (quad 3078166 3117959 3157770 3197596)))))) (n (n (n (n (n (quad 3237434 3277281 3317135 3356994) (quad 3396856 3436720 3476585 3516450)) (n (quad 3556315 3596180 3636045 3675910) (quad 3715775 3755640 3795505 3835370))) (quadraticTree 4 3875235 39865 0)) (quadraticTree 5 4513075 39865 0)) (quadraticTree 6 5788755 39865 0))) (quadraticTree 8 8340115 39865 0)) (quadraticTree 9 18545555 39865 0))
def tailRank_67_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27338) (quad 30378 33662 37202 41009)) (n (quad 45095 49471 54149 59140) (quad 64456 70108 76108 82467))) (n (n (quad 89197 96309 103815 111726) (quad 120054 128810 138006 147653)) (n (quad 157763 168347 179417 190984) (quad 203060 215656 228784 242455))))) (n (n (n (n (quad 256681 271473 286843 302802) (quad 319362 336534 354330 372761)) (n (quad 391839 411575 431981 453068) (quad 474848 497332 520532 544459))) (n (n (quad 569125 594541 620719 647670) (quad 675406 703938 733278 763437)) (n (quad 794427 826259 858945 892496) (quad 926924 962240 998456 1035583)))) (n (n (n (quad 1073633 1112617 1152547 1193434) (quad 1235290 1278126 1321954 1366785)) (n (quad 1412630 1459500 1507405 1556355) (quad 1606360 1657429 1709571 1762795))) (n (n (quad 1817109 1872521 1929039 1986670) (quad 2045421 2105299 2166310 2228460)) (n (quad 2291755 2356200 2421800 2488560) (quad 2556484 2625576 2695840 2767279)))))) (n (n (n (n (n (quad 2839896 2913694 2988675 3064841) (quad 3142194 3220735 3300465 3381385)) (n (quad 3463495 3546795 3631285 3716965) (quad 3803835 3891895 3981145 4071585))) (quadraticTree 4 4163215 92820 1190)) (quadraticTree 5 5791135 111860 1190)) (quadraticTree 6 9960895 149940 1190))) (quadraticTree 8 21956095 226100 1190)) (quadraticTree 9 118679295 530740 1190))
theorem rank_eq_67_34 : buildWUTables 67 34 = (baseRank_67_34, tailRank_67_34) := by
  decide +kernel
private theorem baseStats_67_34 : tailBase 67 34 = (39865, 1865325, 1538075, 94607975) := by decide +kernel
private theorem plateStats_67_34 : tailPlate 67 34 = (1190, 52955) := by decide +kernel
theorem groupStats_247_67_34 : statsWU 247 67 34 = (255255, 35681555, 11122930, 5991770785) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_248_67_34 : statsWU 248 67 34 = (256445, 35976675, 11175885, 6064960545) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_249_67_34 : statsWU 249 67 34 = (257635, 36272985, 11228840, 6138741735) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_250_67_34 : statsWU 250 67 34 = (258825, 36570485, 11281795, 6213116735) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_251_67_34 : statsWU 251 67 34 = (260015, 36869175, 11334750, 6288087925) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_252_67_34 : statsWU 252 67 34 = (261205, 37169055, 11387705, 6363657685) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_253_67_34 : statsWU 253 67 34 = (262395, 37470125, 11440660, 6439828395) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_254_67_34 : statsWU 254 67 34 = (263585, 37772385, 11493615, 6516602435) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_255_67_34 : statsWU 255 67 34 = (264775, 38075835, 11546570, 6593982185) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_256_67_34 : statsWU 256 67 34 = (265965, 38380475, 11599525, 6671970025) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_257_67_34 : statsWU 257 67 34 = (267155, 38686305, 11652480, 6750568335) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_258_67_34 : statsWU 258 67 34 = (268345, 38993325, 11705435, 6829779495) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_259_67_34 : statsWU 259 67 34 = (269535, 39301535, 11758390, 6909605885) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_260_67_34 : statsWU 260 67 34 = (270725, 39610935, 11811345, 6990049885) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_261_67_34 : statsWU 261 67 34 = (271915, 39921525, 11864300, 7071113875) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_262_67_34 : statsWU 262 67 34 = (273105, 40233305, 11917255, 7152800235) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_263_67_34 : statsWU 263 67 34 = (274295, 40546275, 11970210, 7235111345) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)

def baseRank_68_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1224 2481 3770) (quad 6279 8851 11484 15330)) (n (quad 19266 23289 28515 33855) (quad 39305 45945 52720 59625))) (n (n (quad 67704 75936 84315 93849) (quad 103551 113414 124410 135586)) (n (quad 146934 159390 172035 184860) (quad 198765 212865 227150 242484)))) (n (n (n (quad 258016 273735 290469 307401) (quad 324520 342619 360916 379400)) (n (quad 398829 418456 438270 458994) (quad 479916 501025 523009 545191))) (n (n (quad 567560 590769 614176 637770) (quad 662169 686766 711550 737104)) (n (quad 762856 788795 815469 842341) (quad 869400 897159 925116 953260))))) (n (n (n (n (quad 982069 1011076 1040270 1070094) (quad 1100116 1130325 1161129 1192131)) (n (quad 1223320 1255069 1287016 1319150) (quad 1351809 1384666 1417710 1451244))) (n (n (quad 1484976 1518895 1553269 1587841) (quad 1622600 1657779 1693156 1728720)) (n (quad 1764669 1800816 1837150 1873834) (quad 1910716 1947785 1985169 2022751)))) (n (n (n (quad 2060520 2098569 2136816 2175250) (quad 2213929 2252806 2291870 2331144)) (n (quad 2370616 2410275 2450110 2490110) (quad 2530265 2570565 2611000 2651561))) (n (n (quad 2692239 2733025 2773911 2814889) (quad 2855951 2897090 2938299 2979571)) (n (quad 3020900 3062280 3103705 3145170) (quad 3186670 3228200 3269756 3311334)))))) (n (n (n (n (n (quad 3352930 3394541 3436164 3477796) (quad 3519435 3561079 3602726 3644375)) (n (quad 3686025 3727675 3769325 3810975) (quad 3852625 3894275 3935925 3977575))) (quadraticTree 4 4019225 41650 0)) (quadraticTree 5 4685625 41650 0)) (quadraticTree 6 6018425 41650 0))) (quadraticTree 8 8684025 41650 0)) (quadraticTree 9 19346425 41650 0))
def tailRank_68_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30380 33666 37209 41020)) (n (quad 45111 49494 54180 59181) (quad 64509 70175 76191 82569))) (n (n (quad 89320 96456 103989 111930) (quad 120291 129084 138320 148011)) (n (quad 158169 168805 179931 191559) (quad 203700 216366 229569 243320))))) (n (n (n (n (quad 257631 272514 287980 304041) (quad 320709 337995 355911 374469)) (n (quad 393680 413556 434109 455350) (quad 477291 499944 523320 547431))) (n (n (quad 572289 597905 624291 651459) (quad 679420 708186 737769 768180)) (n (quad 799431 831534 864500 898341) (quad 933069 968695 1005231 1042689)))) (n (n (n (quad 1081080 1120416 1160709 1201970) (quad 1244211 1287444 1331680 1376931)) (n (quad 1423209 1470525 1518890 1568315) (quad 1618810 1670385 1723050 1776814))) (n (n (quad 1831686 1887675 1944789 2003036) (quad 2062424 2122960 2184651 2247504)) (n (quad 2311525 2376720 2443095 2510655) (quad 2579405 2649350 2720494 2792841)))))) (n (n (n (n (n (quad 2866395 2941159 3017136 3094329) (quad 3172740 3252371 3333224 3415300)) (n (quad 3498600 3583125 3668875 3755850) (quad 3844050 3933475 4024125 4116000))) (quadraticTree 4 4209100 94325 1225)) (quadraticTree 5 5865300 113925 1225)) (quadraticTree 6 10118500 153125 1225))) (quadraticTree 8 22388100 231525 1225)) (quadraticTree 9 121642500 545125 1225))
theorem rank_eq_68_37 : buildWUTables 68 37 = (baseRank_68_37, tailRank_68_37) := by
  decide +kernel
private theorem baseStats_68_37 : tailBase 68 37 = (41650, 1978375, 1631490, 101855075) := by decide +kernel
private theorem plateStats_68_37 : tailPlate 68 37 = (1225, 55335) := by decide +kernel
theorem groupStats_256_68_37 : statsWU 256 68 37 = (273175, 39485425, 12089805, 6867169925) :=
  statsWU_of_cached (by decide) baseStats_68_37 plateStats_68_37 (by decide +kernel)

def baseRank_85_39 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1879 3796 5757) (quad 9587 13496 17485 23335)) (n (quad 29298 35378 43305 51379) (quad 59602 69657 79889 90300))) (n (n (quad 102525 114954 127589 142017) (quad 156673 171559 188214 205118)) (n (quad 222273 241170 260334 279767) (quad 300912 322339 344050 367440)))) (n (n (n (quad 391124 415104 440727 466653) (quad 492884 520719 548863 577318)) (n (quad 607335 637665 668310 700475) (quad 732955 765755 800030 834624))) (n (n (quad 869539 905887 942553 979545) (quad 1017922 1056621 1095644 1136010)) (n (quad 1176695 1217709 1260017 1302648) (quad 1345606 1389816 1434346 1479208))))) (n (n (n (n (quad 1525273 1571662 1618381 1666261) (quad 1714462 1762998 1812646 1862619)) (n (quad 1912925 1964301 2015999 2068035) (quad 2121092 2174475 2228194 2282892))) (n (n (quad 2337913 2393275 2449567 2506186) (quad 2563144 2620990 2679160 2737674)) (n (quad 2797027 2856708 2916731 2977551) (quad 3038696 3100188 3162428 3224997)))) (n (n (n (quad 3287911 3351531 3415477 3479773) (quad 3544726 3610009 3675640 3741886)) (n (quad 3808459 3875385 3942877 4010700) (quad 4078874 4147572 4216598 4285980))) (n (n (quad 4355837 4426026 4496569 4567545) (quad 4638850 4710514 4782562 4854943)) (n (quad 4927681 5000761 5074172 5147898) (quad 5221965 5296321 5370991 5445961)))))) (n (n (n (n (n (quad 5521219 5596750 5672581 5748659) (quad 5825010 5901621 5978479 6055571)) (n (quad 6132885 6210409 6288131 6366040) (quad 6444125 6522375 6600780 6679330))) (n (n (quad 6758015 6836826 6915754 6994790) (quad 7073926 7153154 7232466 7311855)) (n (quad 7391314 7470836 7550415 7630045) (quad 7709720 7789435 7869185 7948965)))) (n (n (n (quad 8028771 8108599 8188445 8268306) (quad 8348179 8428061 8507950 8587844)) (n (quad 8667741 8747640 8827540 8907440) (quad 8987340 9067240 9147140 9227040))) (quadraticTree 4 9306940 79900 0))) (quadraticTree 6 10585340 79900 0))) (quadraticTree 8 15698940 79900 0)) (quadraticTree 9 36153340 79900 0))
def tailRank_85_39 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49559 54282 59332) (quad 64724 70470 76586 83084))) (n (n (quad 89980 97286 105019 113190) (quad 121817 130911 140490 150565)) (n (quad 161154 172268 183925 196136) (quad 208919 222285 236252 250831))))) (n (n (n (n (quad 266040 281890 298399 315578) (quad 333445 352011 371294 391305)) (n (quad 412062 433576 455865 478940) (quad 502819 527513 553040 579411))) (n (n (quad 606644 634750 663747 693646) (quad 724465 756215 788914 822573)) (n (quad 857210 892836 929469 967120) (quad 1005807 1045541 1086340 1128215)))) (n (n (n (quad 1171184 1215258 1260455 1306786) (quad 1354269 1402915 1452742 1503761)) (n (quad 1555990 1609440 1664129 1720068) (quad 1777275 1835761 1895544 1956635))) (n (n (quad 2019052 2082806 2147915 2214390) (quad 2282249 2351503 2422170 2494261)) (n (quad 2567794 2642780 2719236 2797174) (quad 2876610 2957556 3040028 3124038)))))) (n (n (n (n (n (quad 3209601 3296730 3385439 3475741) (quad 3567650 3661179 3756341 3853149)) (n (quad 3951615 4051751 4153569 4257080) (quad 4362295 4469225 4577880 4688270))) (n (n (quad 4800405 4914294 5029946 5147370) (quad 5266574 5387566 5510354 5634945)) (n (quad 5761346 5889564 6019605 6151475) (quad 6285180 6420725 6558115 6697355)))) (n (n (n (quad 6838449 6981401 7126215 7272894) (quad 7421441 7571859 7724150 7878316)) (n (quad 8034359 8192280 8352080 8513760) (quad 8677320 8842760 9010080 9179280))) (quadraticTree 4 9350360 172960 1880))) (quadraticTree 6 12343320 203040 1880))) (quadraticTree 8 29127960 323360 1880)) (quadraticTree 9 173271320 804640 1880))
theorem rank_eq_85_39 : buildWUTables 85 39 = (baseRank_85_39, tailRank_85_39) := by
  decide +kernel
private theorem baseStats_85_39 : tailBase 85 39 = (79900, 4755460, 3904320, 306614840) := by decide +kernel
private theorem plateStats_85_39 : tailPlate 85 39 = (1880, 105900) := by decide +kernel
theorem groupStats_253_85_39 : statsWU 253 85 39 = (397620, 58450140, 21801420, 10137189360) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_254_85_39 : statsWU 254 85 39 = (399500, 58927660, 21907320, 10258479440) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_270_85_39 : statsWU 270 85 39 = (429580, 66823660, 23601720, 12331818640) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_271_85_39 : statsWU 271 85 39 = (431460, 67333140, 23707620, 12469887720) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_272_85_39 : statsWU 272 85 39 = (433340, 67844500, 23813520, 12608977640) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_284_85_39 : statsWU 284 85 39 = (455900, 74127460, 25084320, 14359050840) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_285_85_39 : statsWU 285 85 39 = (457780, 74663260, 25190220, 14511753840) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_286_85_39 : statsWU 286 85 39 = (459660, 75200940, 25296120, 14665530320) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_287_85_39 : statsWU 287 85 39 = (461540, 75740500, 25402020, 14820384040) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_288_85_39 : statsWU 288 85 39 = (463420, 76281940, 25507920, 14976318760) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_289_85_39 : statsWU 289 85 39 = (465300, 76825260, 25613820, 15133338240) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_290_85_39 : statsWU 290 85 39 = (467180, 77370460, 25719720, 15291446240) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_291_85_39 : statsWU 291 85 39 = (469060, 77917540, 25825620, 15450646520) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_292_85_39 : statsWU 292 85 39 = (470940, 78466500, 25931520, 15610942840) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_293_85_39 : statsWU 293 85 39 = (472820, 79017340, 26037420, 15772338960) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_294_85_39 : statsWU 294 85 39 = (474700, 79570060, 26143320, 15934838640) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_295_85_39 : statsWU 295 85 39 = (476580, 80124660, 26249220, 16098445640) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)

def baseRank_86_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1934 3909 5926) (quad 9872 13898 18005 24033)) (n (quad 30177 36438 44609 52929) (quad 61399 71765 82310 93035))) (n (n (quad 105639 118449 131466 146342) (quad 161448 176785 193958 211382)) (n (quad 229058 248544 268299 288324) (quad 310130 332220 354595 378719)))) (n (n (n (quad 403139 427856 454287 481023) (quad 508065 536783 565812 595153)) (n (quad 626129 657419 689024 722220) (quad 755731 789558 824932 860620))) (n (n (quad 896626 934133 971955 1010095) (quad 1049692 1089603 1129834 1171476)) (n (quad 1213433 1255710 1299354 1343312) (quad 1387592 1433193 1479109 1525347))))) (n (n (n (n (quad 1572862 1620691 1668844 1718228) (quad 1767927 1817950 1869160 1920684)) (n (quad 1972534 2025525 2078831 2132463) (quad 2187192 2242235 2297606 2354028))) (n (n (quad 2410765 2467830 2525902 2584288) (quad 2643004 2702681 2762673 2822995)) (n (quad 2884234 2945787 3007672 3070428) (quad 3133499 3196902 3261132 3325676)))) (n (n (n (quad 3390554 3456213 3522187 3588495) (quad 3655540 3722899 3790594 3858980)) (n (quad 3927681 3996718 4066402 4136400) (quad 4206736 4277673 4348925 4420515))) (n (n (quad 4492662 4565123 4637924 4711236) (quad 4784863 4858830 4933264 5008012)) (n (quad 5083102 5158613 5234439 5310607) (quad 5387152 5464011 5541214 5618748)))))) (n (n (n (n (n (quad 5696597 5774790 5853270 5932065) (quad 6011161 6090544 6170200 6250116)) (n (quad 6330279 6410676 6491295 6572124) (quad 6653151 6734365 6815755 6897310))) (n (n (quad 6979020 7060875 7142865 7224981) (quad 7307214 7389555 7471996 7554529)) (n (quad 7637146 7719840 7802604 7885431) (quad 7968315 8051250 8134230 8217250)))) (n (n (n (quad 8300305 8383390 8466501 8549634) (quad 8632785 8715951 8799129 8882316)) (n (quad 8965510 9048709 9131911 9215115) (quad 9298320 9381525 9464730 9547935))) (quadraticTree 4 9631140 83205 0))) (quadraticTree 6 10962420 83205 0))) (quadraticTree 8 16287540 83205 0)) (quadraticTree 9 37588020 83205 0))
def tailRank_86_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64739 70497 76628 83148))) (n (n (quad 90070 97410 105182 113401) (quad 122081 131238 140885 151038)) (n (quad 161711 172919 184676 196998) (quad 209898 223392 237494 252219))))) (n (n (n (n (quad 267581 283596 300277 317640) (quad 335699 354469 373964 394200)) (n (quad 415190 436950 459494 482837) (quad 506993 531978 557805 584490))) (n (n (quad 612047 640491 669836 700098) (quad 731290 763428 796526 830599)) (n (quad 865661 901728 938813 976932) (quad 1016099 1056329 1097636 1140036)))) (n (n (n (quad 1183542 1228170 1273934 1320849) (quad 1368929 1418190 1468645 1520310)) (n (quad 1573199 1627327 1682708 1739358) (quad 1797290 1856520 1917062 1978931))) (n (n (quad 2042141 2106708 2172645 2239968) (quad 2308691 2378829 2450396 2523408)) (n (quad 2597878 2673822 2751254 2830189) (quad 2910641 2992626 3076157 3161250)))))) (n (n (n (n (n (quad 3247919 3336179 3426044 3517529) (quad 3610648 3705415 3801844 3899948)) (n (quad 3999740 4101233 4204439 4309370) (quad 4416038 4524454 4634629 4746574))) (n (n (quad 4860299 4975814 5093129 5212253) (quad 5333195 5455964 5580568 5707015)) (n (quad 5835313 5965469 6097490 6231383) (quad 6367154 6504809 6644354 6785794)))) (n (n (n (quad 6929134 7074379 7221533 7370600) (quad 7521584 7674488 7829315 7986068)) (n (quad 8144749 8305360 8467903 8632379) (quad 8798789 8967134 9137414 9309629))) (quadraticTree 4 9483779 176085 1935))) (quadraticTree 6 12533339 207045 1935))) (quadraticTree 8 29685179 330885 1935)) (quadraticTree 9 177550139 826245 1935))
theorem rank_eq_86_42 : buildWUTables 86 42 = (baseRank_86_42, tailRank_86_42) := by
  decide +kernel
private theorem baseStats_86_42 : tailBase 86 42 = (83205, 5012940, 4131268, 327085950) := by decide +kernel
private theorem plateStats_86_42 : tailPlate 86 42 = (1935, 110596) := by decide +kernel
theorem groupStats_256_86_42 : statsWU 256 86 42 = (414090, 61594275, 23043184, 10808750685) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_257_86_42 : statsWU 257 86 42 = (416025, 62091570, 23153780, 10936555500) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_258_86_42 : statsWU 258 86 42 = (417960, 62590800, 23264376, 11065356840) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_260_86_42 : statsWU 260 86 42 = (421830, 63595065, 23485568, 11325964575) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_264_86_42 : statsWU 264 86 42 = (429570, 65626815, 23927952, 11859308625) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_265_86_42 : statsWU 265 86 42 = (431505, 66139590, 24038548, 11995194000) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_269_86_42 : statsWU 269 86 42 = (439245, 68210040, 24480932, 12549049050) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_270_86_42 : statsWU 270 86 42 = (441180, 68732490, 24591528, 12690110550) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_271_86_42 : statsWU 271 86 42 = (443115, 69256875, 24702124, 12832218885) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_272_86_42 : statsWU 272 86 42 = (445050, 69783195, 24812720, 12975377925) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_273_86_42 : statsWU 273 86 42 = (446985, 70311450, 24923316, 13119591540) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_274_86_42 : statsWU 274 86 42 = (448920, 70841640, 25033912, 13264863600) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_275_86_42 : statsWU 275 86 42 = (450855, 71373765, 25144508, 13411197975) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_276_86_42 : statsWU 276 86 42 = (452790, 71907825, 25255104, 13558598535) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_279_86_42 : statsWU 279 86 42 = (458595, 73521615, 25586892, 14007236025) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_280_86_42 : statsWU 280 86 42 = (460530, 74063415, 25697488, 14158940025) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_281_86_42 : statsWU 281 86 42 = (462465, 74607150, 25808084, 14311729560) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_282_86_42 : statsWU 282 86 42 = (464400, 75152820, 25918680, 14465608500) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_283_86_42 : statsWU 283 86 42 = (466335, 75700425, 26029276, 14620580715) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_284_86_42 : statsWU 284 86 42 = (468270, 76249965, 26139872, 14776650075) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_285_86_42 : statsWU 285 86 42 = (470205, 76801440, 26250468, 14933820450) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_286_86_42 : statsWU 286 86 42 = (472140, 77354850, 26361064, 15092095710) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_290_86_42 : statsWU 290 86 42 = (479880, 79587840, 26803448, 15736323000) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_291_86_42 : statsWU 291 86 42 = (481815, 80150925, 26914044, 15900180735) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_292_86_42 : statsWU 292 86 42 = (483750, 80715945, 27024640, 16065166575) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)

def baseRank_87_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1979 4000 6063) (quad 10101 14220 18420 24588)) (n (quad 30873 37275 45635 54145) (quad 62805 73410 84195 95160))) (n (n (quad 108054 121155 134463 149681) (quad 165130 180810 198378 216198)) (n (quad 234270 254205 274410 294885) (quad 317195 339790 362670 387354)))) (n (n (n (quad 412335 437613 464661 492015) (quad 519675 549068 578773 608790)) (n (quad 640500 672525 704865 738855) (quad 773160 807781 844007 880548))) (n (n (quad 917405 955823 994555 1033604) (quad 1074169 1115048 1156244 1198912)) (n (quad 1241893 1285192 1329918 1374957) (quad 1420314 1467054 1514106 1561477))))) (n (n (n (n (quad 1610186 1659207 1708547 1759181) (quad 1810126 1861391 1913905 1966730)) (n (quad 2019875 2074225 2128885 2183866) (quad 2240007 2296458 2353230 2411118))) (n (n (quad 2469315 2527834 2587424 2647323) (quad 2707544 2768792 2830348 2892227)) (n (quad 2955088 3018257 3081749 3146179) (quad 3210916 3275977 3341931 3408192)))) (n (n (n (quad 3474777 3542211 3609951 3678016) (quad 3746885 3816060 3885560 3955820)) (n (quad 4026385 4097276 4168882 4240793) (quad 4313030 4385938 4459150 4532689))) (n (n (quad 4606854 4681323 4756119 4831497) (quad 4907178 4983187 5059733 5136582)) (n (quad 5213759 5291429 5369401 5447702) (quad 5526451 5605502 5684882 5764666)))))) (n (n (n (n (n (quad 5844751 5925166 6005940 6087015) (quad 6168420 6250140 6332161 6414469)) (n (quad 6497050 6579891 6662979 6746301) (quad 6829845 6913599 6997551 7081690))) (n (n (quad 7166005 7250485 7335120 7419900) (quad 7504815 7589856 7675014 7760280)) (n (quad 7845646 7931104 8016646 8102265) (quad 8187954 8273706 8359515 8445375)))) (n (n (n (quad 8531280 8617225 8703205 8789215) (quad 8875251 8961309 9047385 9133476)) (n (quad 9219579 9305691 9391810 9477934) (quad 9564061 9650190 9736320 9822450))) (quadraticTree 4 9908580 86130 0))) (quadraticTree 6 11286660 86130 0))) (quadraticTree 8 16798980 86130 0)) (quadraticTree 9 38848260 86130 0))
def tailRank_87_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70499 76633 83156))) (n (n (quad 90083 97429 105209 113437) (quad 122129 131299 140962 151133)) (n (quad 161827 173058 184842 197193) (quad 210126 223656 237798 252566))))) (n (n (n (n (quad 267976 284042 300779 318202) (quad 336326 355165 374735 395050)) (n (quad 416125 437975 460615 484059) (quad 508323 533421 559368 586179))) (n (n (quad 613869 642452 671944 702359) (quad 733712 766018 799292 833548)) (n (quad 868802 905068 942361 980696) (quad 1020088 1060551 1102101 1144752)))) (n (n (n (quad 1188519 1233417 1279461 1326665) (quad 1375045 1424615 1475390 1527385)) (n (quad 1580615 1635094 1690838 1747861) (quad 1806178 1865804 1926754 1989042))) (n (n (quad 2052684 2117694 2184087 2251878) (quad 2321082 2391713 2463787 2537318)) (n (quad 2612321 2688811 2766803 2846311) (quad 2927351 3009937 3094084 3179807)))))) (n (n (n (n (n (quad 3267121 3356040 3446580 3538755) (quad 3632580 3728070 3825239 3924101)) (n (quad 4024670 4126959 4230981 4336749) (quad 4444275 4553571 4664649 4777520))) (n (n (quad 4892195 5008685 5127000 5247150) (quad 5369145 5492994 5618706 5746290)) (n (quad 5875754 6007106 6140354 6275505) (quad 6412566 6551544 6692445 6835275)))) (n (n (n (quad 6980040 7126745 7275395 7425995) (quad 7578549 7733061 7889535 8047974)) (n (quad 8208381 8370759 8535110 8701436) (quad 8869739 9040020 9212280 9386520))) (quadraticTree 4 9562740 178200 1980))) (quadraticTree 6 12651540 209880 1980))) (quadraticTree 8 30075540 336600 1980)) (quadraticTree 9 180872340 843480 1980))
theorem rank_eq_87_45 : buildWUTables 87 45 = (baseRank_87_45, tailRank_87_45) := by
  decide +kernel
private theorem baseStats_87_45 : tailBase 87 45 = (86130, 5250300, 4327950, 346590750) := by decide +kernel
private theorem plateStats_87_45 : tailPlate 87 45 = (1980, 114510) := by decide +kernel
theorem groupStats_264_87_45 : statsWU 264 87 45 = (438570, 67103520, 24710730, 12132360570) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_265_87_45 : statsWU 265 87 45 = (440550, 67628220, 24825240, 12271406070) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_266_87_45 : statsWU 266 87 45 = (442530, 68154900, 24939750, 12411502950) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_267_87_45 : statsWU 267 87 45 = (444510, 68683560, 25054260, 12552655170) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_268_87_45 : statsWU 268 87 45 = (446490, 69214200, 25168770, 12694866690) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_269_87_45 : statsWU 269 87 45 = (448470, 69746820, 25283280, 12838141470) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_270_87_45 : statsWU 270 87 45 = (450450, 70281420, 25397790, 12982483470) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_271_87_45 : statsWU 271 87 45 = (452430, 70818000, 25512300, 13127896650) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_272_87_45 : statsWU 272 87 45 = (454410, 71356560, 25626810, 13274384970) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_273_87_45 : statsWU 273 87 45 = (456390, 71897100, 25741320, 13421952390) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_274_87_45 : statsWU 274 87 45 = (458370, 72439620, 25855830, 13570602870) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_275_87_45 : statsWU 275 87 45 = (460350, 72984120, 25970340, 13720340370) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_276_87_45 : statsWU 276 87 45 = (462330, 73530600, 26084850, 13871168850) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_277_87_45 : statsWU 277 87 45 = (464310, 74079060, 26199360, 14023092270) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_278_87_45 : statsWU 278 87 45 = (466290, 74629500, 26313870, 14176114590) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_279_87_45 : statsWU 279 87 45 = (468270, 75181920, 26428380, 14330239770) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_280_87_45 : statsWU 280 87 45 = (470250, 75736320, 26542890, 14485471770) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_281_87_45 : statsWU 281 87 45 = (472230, 76292700, 26657400, 14641814550) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_282_87_45 : statsWU 282 87 45 = (474210, 76851060, 26771910, 14799272070) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_283_87_45 : statsWU 283 87 45 = (476190, 77411400, 26886420, 14957848290) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_284_87_45 : statsWU 284 87 45 = (478170, 77973720, 27000930, 15117547170) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_285_87_45 : statsWU 285 87 45 = (480150, 78538020, 27115440, 15278372670) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_286_87_45 : statsWU 286 87 45 = (482130, 79104300, 27229950, 15440328750) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_287_87_45 : statsWU 287 87 45 = (484110, 79672560, 27344460, 15603419370) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_294_87_45 : statsWU 294 87 45 = (497970, 83705820, 28146030, 16777153470) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)

def baseRank_104_47 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2783 5612 8496) (quad 14150 19902 25753 34366)) (n (quad 43119 52019 63664 75494) (quad 87511 102258 117228 132426))) (n (n (quad 150333 168501 186933 208052) (quad 229466 251178 275552 300252)) (n (quad 325281 352944 380961 409335) (quad 440312 471668 503406 537713)))) (n (n (n (quad 572421 607533 645177 683241) (quad 721728 762707 804122 845976)) (n (quad 890279 935031 980235 1027842) (quad 1075908 1124436 1175318 1226666))) (n (n (quad 1278483 1332603 1387194 1442261) (quad 1499578 1557372 1615646 1676119)) (n (quad 1737071 1798510 1862092 1926159) (quad 1990714 2057361 2124492 2192118))))) (n (n (n (n (quad 2261777 2331926 2402568 2475192) (quad 2548302 2621912 2697443 2773466)) (n (quad 2849986 2928376 3007254 3086636) (quad 3167827 3249512 3331698 3415642))) (n (n (quad 3500076 3585018 3671657 3758792) (quad 3846432 3935718 4025496 4115786)) (n (quad 4207661 4300034 4392916 4487332) (quad 4582242 4677668 4774567 4871966)))) (n (n (n (quad 4969878 5069212 5169042 5269392) (quad 5371103 5473316 5576046 5680086)) (n (quad 5784624 5889686 5995997 6102812) (quad 6210148 6318682 6427716 6537278))) (n (n (quad 6647977 6759182 6870912 6983728) (quad 7097046 7210896 7325771 7441154)) (n (quad 7557066 7673952 7791342 7909268) (quad 8028107 8147456 8267338 8388082)))))) (n (n (n (n (n (quad 8509332 8631122 8753713 8876816) (quad 9000456 9124846 9249744 9375186)) (n (quad 9501317 9627962 9755148 9882972) (quad 10011306 10140188 10269647 10399622))) (n (n (quad 10530142 10661188 10792747 10924800) (quad 11057377 11190416 11323947 11457952)) (n (quad 11592417 11727324 11862704 11998494) (quad 12134725 12271380 12408444 12545900)))) (n (n (n (quad 12683780 12822020 12960652 13099660) (quad 13239028 13378741 13518784 13659142)) (n (quad 13799801 13940747 14081966 14223445) (quad 14365171 14507131 14649313 14791705))) (n (n (quad 14934295 15077072 15220025 15363143) (quad 15506416 15649834 15793387 15937066)) (n (quad 16080862 16224766 16368770 16512866) (quad 16657046 16801303 16945630 17090020))))) (n (n (n (n (quad 17234467 17378965 17523508 17668091) (quad 17812709 17957357 18102031 18246727)) (n (quad 18391441 18536170 18680911 18825661) (quad 18970418 19115180 19259945 19404712))) (quadraticTree 4 19549480 144768 0)) (quadraticTree 5 21865768 144768 0)))) (quadraticTree 8 26498344 144768 0)) (quadraticTree 9 63558952 144768 0))
def tailRank_104_47 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97460 105261 113518) (quad 122249 131469 141196 151445)) (n (quad 162235 173580 185500 198009) (quad 211127 224868 239253 254295))))) (n (n (n (n (quad 270016 286429 303556 321410) (quad 340014 359380 379531 400480)) (n (quad 422249 444851 468309 492635) (quad 517852 543973 571020 599006))) (n (n (quad 627954 657876 688795 720724) (quad 753685 787691 822765 858919)) (n (quad 896176 934549 974060 1014722) (quad 1056558 1099580 1143811 1189264)))) (n (n (n (quad 1235961 1283915 1333149 1383675) (quad 1435516 1488685 1543204 1599086)) (n (quad 1656354 1715020 1775107 1836628) (quad 1899605 1964051 2029989 2097431))) (n (n (quad 2166400 2236909 2308980 2382626) (quad 2457870 2534724 2613211 2693344)) (n (quad 2775145 2858627 2943813 3030715) (quad 3119356 3209749 3301916 3395870)))))) (n (n (n (n (n (quad 3491634 3589220 3688651 3789940) (quad 3893109 3998171 4105149 4214055)) (n (quad 4324912 4437733 4552540 4669346) (quad 4788174 4909036 5031955 5156944))) (n (n (quad 5284025 5413211 5544524 5677977) (quad 5813591 5951380 6091364 6233557)) (n (quad 6377979 6524644 6673571 6824775) (quad 6978274 7134083 7292220 7452700)))) (n (n (n (quad 7615540 7780756 7948364 8118380) (quad 8290820 8465699 8643032 8822834)) (n (quad 9005119 9189901 9377194 9567011) (quad 9759365 9954269 10151735 10351775))) (n (n (quad 10554401 10759624 10967455 11177905) (quad 11390984 11606702 11825069 12046094)) (n (quad 12269786 12496154 12725206 12956950) (quad 13191394 13428545 13668410 13910996))))) (n (n (n (n (quad 14156309 14404355 14655140 14908669) (quad 15164947 15423979 15685769 15950321)) (n (quad 16217639 16487726 16760585 17036219) (quad 17314630 17595820 17879791 18166544))) (quadraticTree 4 18456080 292320 2784)) (quadraticTree 5 23467280 336864 2784)))) (quadraticTree 8 35627792 425952 2784)) (quadraticTree 9 235541264 1138656 2784))
theorem rank_eq_104_47 : buildWUTables 104 47 = (baseRank_104_47, tailRank_104_47) := by
  decide +kernel
private theorem baseStats_104_47 : tailBase 104 47 = (144768, 10562264, 8657424, 834424424) := by decide +kernel
private theorem plateStats_104_47 : tailPlate 104 47 = (2784, 191768) := by decide +kernel
theorem groupStats_279_104_47 : statsWU 279 104 47 = (634752, 104394200, 42408592, 20068011368) :=
  statsWU_of_cached (by decide) baseStats_104_47 plateStats_104_47 (by decide +kernel)

def baseRank_105_50 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2855 5759 8716) (quad 14520 20423 26426 35268)) (n (quad 44254 53386 65345 77491) (quad 89826 104973 120347 135950))) (n (n (quad 154347 173008 191935 213635) (quad 235633 257931 282978 308354)) (n (quad 334061 362490 391276 420421) (quad 452258 484477 517080 552342)))) (n (n (n (quad 588008 624080 662775 701893) (quad 741436 783563 826129 869136)) (n (quad 914685 960686 1007141 1056093) (quad 1105507 1155385 1207712 1260508))) (n (n (quad 1313775 1369440 1425578 1482191) (quad 1541149 1600582 1660494 1722696)) (n (quad 1785376 1848536 1913933 1979807) (quad 2046165 2114702 2183719 2253219))))) (n (n (n (n (quad 2324845 2396949 2469540 2544199) (quad 2619339 2694965 2772606 2850726)) (n (quad 2929336 3009903 3090952 3172490) (quad 3255932 3339854 3424269 3510530))) (n (n (quad 3597274 3684510 3773539 3863049) (quad 3953055 4044796 4137021 4229741)) (n (quad 4324143 4419027 4514410 4611417) (quad 4708909 4806899 4906460 5006504)))) (n (n (n (quad 5107050 5209109 5311654 5414700) (quad 5519206 5624196 5729691 5836588)) (n (quad 5943972 6051860 6161097 6270819) (quad 6381049 6492570 6604579 6717095))) (n (n (quad 6830849 6945089 7059840 7175771) (quad 7292191 7409121 7527178 7645722)) (n (quad 7764780 7884907 8005524 8126654) (quad 8248800 8371434 8494585 8618694)))))) (n (n (n (n (n (quad 8743294 8868410 8994431 9120941) (quad 9247971 9375848 9504217 9633105)) (n (quad 9762787 9892959 10023654 10155085) (quad 10287009 10419455 10552584 10686204))) (n (n (quad 10820350 10955121 11090386 11226176) (quad 11362538 11499392 11636775 11774672)) (n (quad 11913064 12051984 12191365 12331240) (quad 12471591 12612402 12753655 12895384)))) (n (n (n (quad 13037521 13180100 13323104 13466516) (quad 13610320 13754500 13899040 14043925)) (n (quad 14189140 14334670 14480501 14626619) (quad 14773010 14919661 15066559 15213691))) (n (n (quad 15361045 15508609 15656371 15804320) (quad 15952445 16100735 16249180 16397770)) (n (quad 16546495 16695346 16844314 16993390) (quad 17142566 17291834 17441186 17590615))))) (n (n (n (n (quad 17740114 17889676 18039295 18188965) (quad 18338680 18488435 18638225 18788045)) (n (quad 18937891 19087759 19237645 19387546) (quad 19537459 19687381 19837310 19987244))) (n (n (quad 20137181 20287120 20437060 20587000) (quad 20736940 20886880 21036820 21186760)) (n (quad 21336700 21486640 21636580 21786520) (quad 21936460 22086400 22236340 22386280)))) (quadraticTree 5 22536220 149940 0)))) (quadraticTree 8 27334300 149940 0)) (quadraticTree 9 65718940 149940 0))
def tailRank_105_50 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122264 131496 141238 151509)) (n (quad 162325 173705 185665 198225) (quad 211400 225211 239673 254806))))) (n (n (n (n (quad 270626 287153 304402 322394) (quad 341144 360672 380994 402130)) (n (quad 424095 446910 470590 495155) (quad 520621 547008 574331 602611))) (n (n (quad 631863 662107 693359 725639) (quad 758962 793349 828815 865380)) (n (quad 903060 941875 981840 1022976) (quad 1065298 1108826 1153576 1199568)))) (n (n (n (quad 1246817 1295344 1345164 1396297) (quad 1448759 1502570 1557745 1614305)) (n (quad 1672265 1731645 1792461 1854733) (quad 1918476 1983711 2050453 2118722))) (n (n (quad 2188534 2259909 2332862 2407414) (quad 2483580 2561380 2640830 2721950)) (n (quad 2804755 2889266 2975498 3063471) (quad 3153201 3244708 3338007 3433119)))))) (n (n (n (n (n (quad 3530059 3628847 3729499 3832035) (quad 3936470 4042825 4151115 4261360)) (n (quad 4373576 4487783 4603996 4722236) (quad 4842518 4964862 5089284 5215804))) (n (n (quad 5344437 5475204 5608120 5743205) (quad 5880475 6019950 6161645 6305581)) (n (quad 6451773 6600241 6751001 6904072) (quad 7059470 7217214 7377320 7539806)))) (n (n (n (quad 7704689 7871986 8041714 8213890) (quad 8388530 8565650 8745266 8927393)) (n (quad 9112046 9299240 9488989 9681307) (quad 9876208 10073705 10273811 10476539))) (n (n (quad 10681901 10889909 11100575 11313910) (quad 11529925 11748631 11970038 12194156)) (n (quad 12420995 12650564 12882872 13117928) (quad 13355740 13596316 13839664 14085791))))) (n (n (n (n (quad 14334704 14586410 14840915 15098225) (quad 15358346 15621283 15887041 16155625)) (n (quad 16427039 16701287 16978373 17258300) (quad 17541071 17826689 18115156 18406474))) (n (n (quad 18700645 18997670 19297550 19600286) (quad 19905878 20214326 20525630 20839790)) (n (quad 21156806 21476678 21799406 22124990) (quad 22453430 22784726 23118878 23455886)))) (quadraticTree 5 23795750 342720 2856)))) (quadraticTree 8 36179366 434112 2856)) (quadraticTree 9 240531878 1165248 2856))
theorem rank_eq_105_50 : buildWUTables 105 50 = (baseRank_105_50, tailRank_105_50) := by
  decide +kernel
private theorem baseStats_105_50 : tailBase 105 50 = (149940, 11050340, 9095170, 881542480) := by decide +kernel
private theorem plateStats_105_50 : tailPlate 105 50 = (2856, 199240) := by decide +kernel
theorem groupStats_276_105_50 : statsWU 276 105 50 = (641172, 104630036, 43364450, 19919484256) :=
  statsWU_of_cached (by decide) baseStats_105_50 plateStats_105_50 (by decide +kernel)
theorem groupStats_277_105_50 : statsWU 277 105 50 = (644028, 105421148, 43563690, 20138622280) :=
  statsWU_of_cached (by decide) baseStats_105_50 plateStats_105_50 (by decide +kernel)
theorem groupStats_336_105_50 : statsWU 336 105 50 = (812532, 157151876, 55318850, 36068821936) :=
  statsWU_of_cached (by decide) baseStats_105_50 plateStats_105_50 (by decide +kernel)

def baseRank_106_53 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2915 5882 8900) (quad 14829 20859 26988 36021)) (n (quad 45201 54525 66743 79151) (quad 91745 107220 122925 138855))) (n (n (quad 157650 176712 196035 218204) (quad 240674 263438 289026 314946)) (n (quad 341190 370233 399636 429390) (quad 461915 494825 528110 564135)))) (n (n (n (quad 600567 637395 676929 716889) (quad 757263 800306 843791 887705)) (n (quad 934248 981246 1028685 1078710) (quad 1129200 1180140 1233620 1287572))) (n (n (quad 1341980 1398879 1456254 1514088) (quad 1574361 1635111 1696320 1759914)) (n (quad 1823985 1888515 1955376 2022714) (quad 2090511 2160585 2231136 2302146))))) (n (n (n (n (quad 2375379 2449089 2523258 2599596) (quad 2676411 2753685 2833074 2912940)) (n (quad 2993265 3075651 3158514 3241836) (quad 3327165 3412971 3499236 3587454))) (n (n (quad 3676149 3765303 3856356 3947886) (quad 4039875 4133709 4228020 4322790)) (n (quad 4419351 4516389 4613886 4713120) (quad 4812831 4913001 5014854 5117184)))) (n (n (n (quad 5219973 5324391 5429286 5534640) (quad 5641569 5748975 5856840 5966226)) (n (quad 6076089 6186411 6298200 6410466) (quad 6523191 6637329 6751944 6867018))) (n (n (quad 6983451 7100361 7217730 7336404) (quad 7455555 7575165 7696026 7817364)) (n (quad 7939161 8062155 8185626 8309556) (quad 8434629 8560179 8686188 8813286)))))) (n (n (n (n (n (quad 8940861 9068895 9197964 9327510) (quad 9457515 9588501 9719964 9851886)) (n (quad 9984735 10118061 10251846 10386504) (quad 10521639 10657233 10793646 10930536))) (n (n (quad 11067885 11205999 11344590 11483640) (quad 11623401 11763639 11904336 12045690)) (n (quad 12187521 12329811 12472704 12616074) (quad 12759903 12904281 13049136 13194450)))) (n (n (n (quad 13340259 13486545 13633290 13780477) (quad 13928089 14076109 14224521 14373309)) (n (quad 14522457 14671950 14821773 14971911) (quad 15122350 15273076 15424075 15575334))) (n (n (quad 15726840 15878580 16030542 16182714) (quad 16335084 16487641 16640374 16793272)) (n (quad 16946325 17099523 17252856 17406315) (quad 17559891 17713575 17867359 18021235))))) (n (n (n (n (quad 18175195 18329232 18483339 18637509) (quad 18791736 18946014 19100337 19254700)) (n (quad 19409098 19563526 19717980 19872456) (quad 20026950 20181459 20335980 20490510))) (n (n (quad 20645047 20799589 20954134 21108681) (quad 21263229 21417777 21572325 21726873)) (n (quad 21881421 22035969 22190517 22345065) (quad 22499613 22654161 22808709 22963257)))) (quadraticTree 5 23117805 154548 0)))) (quadraticTree 8 28063341 154548 0)) (quadraticTree 9 67627629 154548 0))
def tailRank_106_53 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151524)) (n (quad 162351 173745 185724 198306) (quad 211509 225351 239850 255024))))) (n (n (n (n (quad 270891 287469 304776 322830) (quad 341649 361251 381654 402876)) (n (quad 424935 447849 471636 496314) (quad 521901 548415 575874 604296))) (n (n (quad 633699 664101 695520 727974) (quad 761481 796059 831726 868500)) (n (quad 906399 945441 985644 1027026) (quad 1069605 1113399 1158426 1204704)))) (n (n (n (quad 1252251 1301085 1351224 1402686) (quad 1455489 1509651 1565190 1622124)) (n (quad 1680471 1740249 1801476 1864170) (quad 1928349 1994031 2061234 2129976))) (n (n (quad 2200275 2272149 2345616 2420694) (quad 2497401 2575755 2655774 2737476)) (n (quad 2820879 2906001 2992860 3081474) (quad 3171861 3264039 3358026 3453840)))))) (n (n (n (n (n (quad 3551499 3651021 3752424 3855726) (quad 3960945 4068099 4177206 4288284)) (n (quad 4401351 4516425 4633524 4752666) (quad 4873869 4997151 5122530 5250024))) (n (n (quad 5379651 5511429 5645376 5781510) (quad 5919849 6060411 6203214 6348276)) (n (quad 6495615 6645249 6797196 6951474) (quad 7108101 7267095 7428474 7592256)))) (n (n (n (quad 7758459 7927101 8098200 8271773) (quad 8447837 8626409 8807505 8991141)) (n (quad 9177333 9366096 9557445 9751395) (quad 9947960 10147154 10348991 10553484))) (n (n (quad 10760646 10970490 11183028 11398272) (quad 11616234 11836925 12060356 12286538)) (n (quad 12515481 12747195 12981690 13218975) (quad 13459059 13701951 13947659 14196191))))) (n (n (n (n (quad 14447555 14701758 14958807 15218709) (quad 15481470 15747096 16015593 16286966)) (n (quad 16561220 16838360 17118390 17401314) (quad 17687136 17975859 18267486 18562020))) (n (n (quad 18859463 19159817 19463084 19769265) (quad 20078361 20390373 20705301 21023145)) (n (quad 21343905 21667581 21994173 22323681) (quad 22656105 22991445 23329701 23670873)))) (quadraticTree 5 24014961 347004 2916)))) (quadraticTree 8 36565425 440316 2916)) (quadraticTree 9 244464561 1186812 2916))
theorem rank_eq_106_53 : buildWUTables 106 53 = (baseRank_106_53, tailRank_106_53) := by
  decide +kernel
private theorem baseStats_106_53 : tailBase 106 53 = (154548, 11500947, 9479421, 926322075) := by decide +kernel
private theorem plateStats_106_53 : tailPlate 106 53 = (2916, 205587) := by decide +kernel
theorem groupStats_291_106_53 : statsWU 291 106 53 = (696924, 119162583, 47718603, 23860781631) :=
  statsWU_of_cached (by decide) baseStats_106_53 plateStats_106_53 (by decide +kernel)
theorem groupStats_292_106_53 : statsWU 292 106 53 = (699840, 120014055, 47924190, 24109411455) :=
  statsWU_of_cached (by decide) baseStats_106_53 plateStats_106_53 (by decide +kernel)

def baseRank_144_69 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 5319 10706 16166) (quad 26936 37844 48891 65240)) (n (quad 81791 98547 120592 142902) (quad 165479 193330 221506 250008))) (n (n (quad 283766 317906 352428 392185) (quad 432378 473006 518845 565171)) (n (quad 611982 663977 716507 769569) (quad 827785 886581 945953 1010446)))) (n (n (n (quad 1075561 1141293 1212110 1283588) (quad 1355721 1432900 1510776 1589342)) (n (quad 1672912 1757212 1842234 1932215) (quad 2022956 2114448 2210851 2308041))) (n (n (quad 2406008 2508835 2612473 2716911) (quad 2826155 2936231 3047127 3162772)) (n (quad 3279267 3396599 3518620 3641506) (quad 3765243 3893606 4022846 4152948))))) (n (n (n (n (quad 4287610 4423158 4559576 4700485) (quad 4842286 4984962 5132057 5280048)) (n (quad 5428917 5582133 5736247 5891243) (quad 6050511 6210681 6371733 6536985))) (n (n (quad 6703138 6870177 7041338 7213404) (quad 7386354 7563354 7741257 7920048)) (n (quad 8102811 8286481 8471037 8659493) (quad 8848854 9039105 9233178 9428160)))) (n (n (n (quad 9624030 9823650 10024177 10225596) (quad 10430687 10636689 10843581 11054073)) (n (quad 11265474 11477769 11693586 11910316) (quad 12127938 12349010 12570993 12793872))) (n (n (quad 13020123 13247289 13475349 13706709) (quad 13938982 14172153 14408546 14645856)) (n (quad 14884062 15125418 15367689 15610860) (quad 15857103 16104265 16352325 16603385)))))) (n (n (n (n (n (quad 16855362 17108241 17364042 17620764) (quad 17878386 18138858 18400249 18662544)) (n (quad 18927611 19193601 19460493 19730085) (quad 20000598 20272017 20546058 20821024))) (n (n (quad 21096894 21375314 21654657 21934908) (quad 22217631 22501281 22785837 23072793)) (n (quad 23360674 23649465 23940578 24232620) (quad 24525570 24820770 25116897 25413936)))) (n (n (n (quad 25713147 26013289 26314341 26617493) (quad 26921574 27226569 27533586 27841536)) (n (quad 28150398 28461210 28772953 29085612) (quad 29400143 29715609 30031989 30350169))) (n (n (quad 30669282 30989313 31311066 31633756) (quad 31957362 32282618 32608809 32935920)) (n (quad 33264603 33594225 33924765 34256805) (quad 34589782 34923681 35259002 35595264))))) (n (n (n (n (quad 35932446 36270978 36610449 36950844) (quad 37292511 37635121 37978653 38323385)) (n (quad 38669058 39015657 39363378 39712044) (quad 40061634 40412274 40763857 41116368))) (n (n (quad 41469851 41824281 42179637 42535893) (quad 42893095 43251151 43610106 43969936)) (n (quad 44330619 44692130 45054516 45417684) (quad 45781680 46146481 46512064 46878406)))) (n (n (n (quad 47245485 47613279 47981766 48350925) (quad 48720735 49091175 49462225 49833865)) (n (quad 50206075 50578836 50952129 51325935) (quad 51700236 52075014 52450251 52825930))) (n (n (quad 53202034 53578546 53955450 54332730) (quad 54710370 55088355 55466670 55845300)) (n (quad 56224231 56603449 56982940 57362691) (quad 57742689 58122921 58503375 58884039))))))) (n (n (n (n (n (n (quad 59264901 59645950 60027175 60408565) (quad 60790110 61171800 61553625 61935576)) (n (quad 62317644 62699820 63082096 63464464) (quad 63846916 64229445 64612044 64994706))) (n (n (quad 65377425 65760195 66143010 66525865) (quad 66908755 67291675 67674621 68057589)) (n (quad 68440575 68823576 69206589 69589611) (quad 69972640 70355674 70738711 71121750)))) (quadraticTree 5 71504790 383040 0)) (quadraticTree 6 83762070 383040 0)) (quadraticTree 7 108276630 383040 0))) (quadraticTree 9 157305750 383040 0))
def tailRank_144_69 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287914 305371 323610) (quad 342654 362526 383250 404849)) (n (quad 427347 450767 475134 500470) (quad 526801 554149 582540 611996))) (n (n (quad 642544 674205 707007 740971) (quad 776124 812488 850090 888951)) (n (quad 929099 970555 1013346 1057494) (quad 1103026 1149963 1198333 1248157)))) (n (n (n (quad 1299462 1352270 1406608 1462497) (quad 1519965 1579033 1639728 1702072)) (n (quad 1766092 1831809 1899251 1968439) (quad 2039400 2112156 2186734 2263155))) (n (n (quad 2341447 2421631 2503734 2587778) (quad 2673790 2761791 2851809 2943865)) (n (quad 3037986 3134194 3232516 3332973) (quad 3435593 3540397 3647412 3756660)))))) (n (n (n (n (n (quad 3868168 3981957 4098055 4216483) (quad 4337268 4460432 4586002 4713999)) (n (quad 4844451 4977379 5112810 5250766) (quad 5391274 5534355 5680037 5828341))) (n (n (quad 5979294 6132918 6289240 6448281) (quad 6610069 6774625 6941976 7112144)) (n (quad 7285156 7461033 7639803 7821487) (quad 8006112 8193700 8384278 8577867)))) (n (n (n (quad 8774495 8974183 9176958 9382842) (quad 9591862 9804039 10019401 10237969)) (n (quad 10459770 10684826 10913164 11144805) (quad 11379777 11618101 11859804 12104908))) (n (n (quad 12353440 12605421 12860879 13119835) (quad 13382316 13648344 13917946 14191143)) (n (quad 14467963 14748427 15032562 15320390) (quad 15611938 15907227 16206285 16509133))))) (n (n (n (n (quad 16815798 17126302 17440672 17758929) (quad 18081101 18407209 18737280 19071336)) (n (quad 19409404 19751505 20097667 20447911) (quad 20802264 21160748 21523390 21890211))) (n (n (quad 22261239 22636495 23016006 23399794) (quad 23787885 24180301 24577068 24978208)) (n (quad 25383746 25793705 26208109 26626981) (quad 27050345 27478224 27910641 28347619)))) (n (n (n (quad 28789180 29235346 29686139 30141580) (quad 30601690 31066490 31536000 32010240)) (n (quad 32489230 32972989 33461536 33954890) (quad 34453069 34956091 35463974 35976735))) (n (n (quad 36494391 37016959 37544455 38076895) (quad 38614295 39156670 39704035 40256405)) (n (quad 40813794 41376216 41943685 42516214) (quad 43093816 43676504 44264290 44857186))))))) (n (n (n (n (n (n (quad 45455204 46058355 46666650 47280100) (quad 47898715 48522505 49151480 49785649)) (n (quad 50425021 51069605 51719409 52374441) (quad 53034709 53700220 54370981 55046999))) (n (n (quad 55728280 56414830 57106655 57803760) (quad 58506150 59213830 59926804 60645076)) (n (quad 61368650 62097529 62831716 63571214) (quad 64316025 65066151 65821594 66582355)))) (quadraticTree 5 67348435 771400 5320)) (quadraticTree 6 94671955 941640 5320)) (quadraticTree 7 165662035 1282120 5320))) (quadraticTree 9 373014355 1963080 5320))
theorem rank_eq_144_69 : buildWUTables 144 69 = (baseRank_144_69, tailRank_144_69) := by
  decide +kernel
private theorem baseStats_144_69 : tailBase 144 69 = (383040, 38810730, 31946460, 4253599350) := by decide +kernel
private theorem plateStats_144_69 : tailPlate 144 69 = (5320, 509425) := by decide +kernel
theorem groupStats_456_144_69 : statsWU 456 144 69 = (2048200, 538358730, 191396485, 167712365590) :=
  statsWU_of_cached (by decide) baseStats_144_69 plateStats_144_69 (by decide +kernel)

end Koala7000.Anchor25QCert
