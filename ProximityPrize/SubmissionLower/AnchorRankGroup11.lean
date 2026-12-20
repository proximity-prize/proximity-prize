import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_59_27 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 923 1872 2851) (quad 4745 6692 8693 11601)) (n (quad 14584 17644 21599 25649) (quad 29796 34823 39962 45215))) (n (n (quad 51330 57571 63940 71150) (quad 78497 85983 94286 102734)) (n (quad 111329 120714 130249 139936) (quad 150383 160983 171738 183223)))) (n (n (n (quad 194862 206660 219155 231807) (quad 244618 258096 271729 285525)) (n (quad 299953 314539 329287 344637) (quad 360143 375815 392054 408452))) (n (n (quad 425015 442115 459372 476798) (quad 494726 512814 531070 549798)) (n (quad 568684 587742 607237 626893) (quad 646720 666954 687347 707915))))) (n (n (n (n (quad 728855 749957 771233 792851) (quad 814629 836585 858848 881274)) (n (quad 903877 926757 949798 973020) (quad 996484 1020112 1043920 1067940))) (n (n (quad 1092122 1116488 1141031 1165739) (quad 1190630 1215668 1240870 1266226)) (n (quad 1291728 1317365 1343156 1369064) (quad 1395107 1421276 1447562 1473956)))) (n (n (n (quad 1500450 1527036 1553706 1580453) (quad 1607270 1634150 1661087 1688075)) (n (quad 1715108 1742181 1769289 1796427) (quad 1823591 1850777 1877981 1905200))) (n (n (quad 1932431 1959671 1986918 2014170) (quad 2041425 2068682 2095940 2123198)) (n (quad 2150456 2177714 2204972 2232230) (quad 2259488 2286746 2314004 2341262)))))) (quadraticTree 7 2368520 27258 0)) (quadraticTree 8 5857544 27258 0)) (quadraticTree 9 12835592 27258 0))
def tailRank_59_27 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13584 15397 17383)))) (n (n (n (quad 19553 21915 24481 27259) (quad 30261 33495 36974 40705)) (n (quad 44701 48970 53524 58371) (quad 63524 68990 74782 80908))) (n (n (quad 87380 94206 101399 108966) (quad 116920 125269 134025 143196)) (n (quad 152795 162829 173311 184249) (quad 195655 207537 219908 232775))))) (n (n (n (n (quad 246151 260044 274466 289425) (quad 304934 321000 337636 354850)) (n (quad 372654 391056 410069 429700) (quad 449962 470863 492415 514626))) (n (n (quad 537509 561071 585325 610279) (quad 635945 662331 689449 717307)) (n (quad 745916 775285 805424 836342) (quad 868049 900554 933866 967994)))) (n (n (n (quad 1002946 1038730 1075354 1112825) (quad 1151150 1190336 1230389 1271315)) (n (quad 1313120 1355809 1399387 1443859) (quad 1489229 1535501 1582679 1630766))) (n (n (quad 1679765 1729679 1780510 1832260) (quad 1884931 1938524 1993040 2048480)) (n (quad 2104844 2162132 2220344 2279480) (quad 2339540 2400524 2462432 2525264)))))) (quadraticTree 7 2589020 64680 924)) (quadraticTree 8 18378332 182952 924)) (quadraticTree 9 95373404 419496 924))
theorem rank_eq_59_27 : buildWUTables 59 27 = (baseRank_59_27, tailRank_59_27) := by
  decide +kernel
private theorem baseStats_59_27 : tailBase 59 27 = (27258, 1120504, 920234, 49970074) := by decide +kernel
private theorem plateStats_59_27 : tailPlate 59 27 = (924, 36078) := by decide +kernel
theorem groupStats_141_59_27 : statsWU 141 59 27 = (103950, 8789704, 3914708, 860911282) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_142_59_27 : statsWU 142 59 27 = (104874, 8920912, 3950786, 879542818) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_143_59_27 : statsWU 143 59 27 = (105798, 9053044, 3986864, 898437694) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_144_59_27 : statsWU 144 59 27 = (106722, 9186100, 4022942, 917597758) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_145_59_27 : statsWU 145 59 27 = (107646, 9320080, 4059020, 937024858) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_164_59_27 : statsWU 164 59 27 = (125202, 12041260, 4744502, 1359334438) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_165_59_27 : statsWU 165 59 27 = (126126, 12193720, 4780580, 1384490338) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_170_59_27 : statsWU 170 59 27 = (130746, 12969880, 4960970, 1514894458) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_176_59_27 : statsWU 176 59 27 = (136290, 13931764, 5177438, 1681797502) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_179_59_27 : statsWU 179 59 27 = (139062, 14425180, 5285672, 1769627398) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_180_59_27 : statsWU 180 59 27 = (139986, 14591500, 5321750, 1799564998) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_189_59_27 : statsWU 189 59 27 = (148302, 16129960, 5646452, 2084235538) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_190_59_27 : statsWU 190 59 27 = (149226, 16305520, 5682530, 2117591938) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_191_59_27 : statsWU 191 59 27 = (150150, 16482004, 5718608, 2151300382) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_192_59_27 : statsWU 192 59 27 = (151074, 16659412, 5754686, 2185362718) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_193_59_27 : statsWU 193 59 27 = (151998, 16837744, 5790764, 2219780794) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_194_59_27 : statsWU 194 59 27 = (152922, 17017000, 5826842, 2254556458) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_198_59_27 : statsWU 198 59 27 = (156618, 17743264, 5971154, 2397271954) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_199_59_27 : statsWU 199 59 27 = (157542, 17927140, 6007232, 2433863278) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_200_59_27 : statsWU 200 59 27 = (158466, 18111940, 6043310, 2470823278) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_201_59_27 : statsWU 201 59 27 = (159390, 18297664, 6079388, 2508153802) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_202_59_27 : statsWU 202 59 27 = (160314, 18484312, 6115466, 2545856698) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_219_59_27 : statsWU 219 59 27 = (176022, 21798700, 6728792, 3245569558) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_220_59_27 : statsWU 220 59 27 = (176946, 22001980, 6764870, 3290291158) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_221_59_27 : statsWU 221 59 27 = (177870, 22206184, 6800948, 3335420242) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_222_59_27 : statsWU 222 59 27 = (178794, 22411312, 6837026, 3380958658) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)
theorem groupStats_223_59_27 : statsWU 223 59 27 = (179718, 22617364, 6873104, 3426908254) :=
  statsWU_of_cached (by decide) baseStats_59_27 plateStats_59_27 (by decide +kernel)

def baseRank_60_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 960 1949 2966) (quad 4939 6967 9048 12078)) (n (quad 15186 18369 22491 26711) (quad 31025 36265 41620 47085))) (n (n (quad 53460 59964 66591 74109) (quad 81767 89558 98218 107026)) (n (quad 115974 125766 135711 145800) (quad 156705 167765 178970 190960)))) (n (n (n (quad 203105 215395 228439 241638) (quad 254982 269049 283271 297638)) (n (quad 312697 327911 343270 359290) (quad 375465 391785 408735 425840))) (n (n (quad 443090 460939 478943 497092) (quad 515809 534681 553698 573252)) (n (quad 592961 612815 633175 653690) (quad 674350 695485 716775 738210))))) (n (n (n (n (quad 760089 782123 804302 826894) (quad 849641 872533 895807 919236)) (n (quad 942810 966735 990815 1015040) (quad 1039585 1064285 1089130 1114264))) (n (n (quad 1139553 1164987 1190679 1216526) (quad 1242518 1268737 1295111 1321630)) (n (quad 1348345 1375215 1402230 1429410) (quad 1456745 1484225 1511840 1539581)))) (n (n (n (quad 1567439 1595405 1623471 1651629) (quad 1679871 1708190 1736579 1765031)) (n (quad 1793540 1822100 1850705 1879350) (quad 1908030 1936740 1965476 1994234))) (n (n (quad 2023010 2051801 2080604 2109416) (quad 2138235 2167059 2195886 2224715)) (n (quad 2253545 2282375 2311205 2340035) (quad 2368865 2397695 2426525 2455355)))))) (quadraticTree 7 2484185 28830 0)) (quadraticTree 8 6174425 28830 0)) (quadraticTree 9 13554905 28830 0))
def tailRank_60_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19568 21941 24521 27318) (quad 30342 33604 37114 40882)) (n (quad 44919 49235 53840 58745) (quad 63960 69495 75361 81568))) (n (n (quad 88126 95046 102338 110012) (quad 118079 126549 135432 144739)) (n (quad 154480 164665 175305 186410) (quad 197990 210056 222618 235686))))) (n (n (n (n (quad 249271 263383 278032 293229) (quad 308984 325307 342209 359700)) (n (quad 377790 396490 415810 435760) (quad 456351 477593 499496 522071))) (n (n (quad 545328 569277 593929 619294) (quad 645382 672204 699770 728090)) (n (quad 757175 787035 817680 849121) (quad 881368 914431 948320 983044)))) (n (n (n (quad 1018612 1055033 1092315 1130466) (quad 1169494 1209406 1250209 1291910)) (n (quad 1334515 1378030 1422461 1467813) (quad 1514091 1561300 1609444 1658527))) (n (n (quad 1708553 1759525 1811446 1864319) (quad 1918146 1972929 2028670 2085370)) (n (quad 2143030 2201651 2261233 2321776) (quad 2383280 2445745 2509171 2573558)))))) (quadraticTree 7 2638906 66309 961)) (quadraticTree 8 18937466 189317 961)) (quadraticTree 9 98769658 435333 961))
theorem rank_eq_60_30 : buildWUTables 60 30 = (baseRank_60_30, tailRank_60_30) := by
  decide +kernel
private theorem baseStats_60_30 : tailBase 60 30 = (28830, 1206055, 994790, 54714535) := by decide +kernel
private theorem plateStats_60_30 : tailPlate 60 30 = (961, 38285) := by decide +kernel
theorem groupStats_141_60_30 : statsWU 141 60 30 = (107632, 9125656, 4134160, 894783256) :=
  statsWU_of_cached (by decide) baseStats_60_30 plateStats_60_30 (by decide +kernel)
theorem groupStats_142_60_30 : statsWU 142 60 30 = (108593, 9262118, 4172445, 914160860) :=
  statsWU_of_cached (by decide) baseStats_60_30 plateStats_60_30 (by decide +kernel)
theorem groupStats_143_60_30 : statsWU 143 60 30 = (109554, 9399541, 4210730, 933812349) :=
  statsWU_of_cached (by decide) baseStats_60_30 plateStats_60_30 (by decide +kernel)
theorem groupStats_144_60_30 : statsWU 144 60 30 = (110515, 9537925, 4249015, 953739645) :=
  statsWU_of_cached (by decide) baseStats_60_30 plateStats_60_30 (by decide +kernel)
theorem groupStats_145_60_30 : statsWU 145 60 30 = (111476, 9677270, 4287300, 973944670) :=
  statsWU_of_cached (by decide) baseStats_60_30 plateStats_60_30 (by decide +kernel)
theorem groupStats_167_60_30 : statsWU 167 60 30 = (132618, 12985993, 5129570, 1492610785) :=
  statsWU_of_cached (by decide) baseStats_60_30 plateStats_60_30 (by decide +kernel)
theorem groupStats_168_60_30 : statsWU 168 60 30 = (133579, 13147441, 5167855, 1519734049) :=
  statsWU_of_cached (by decide) baseStats_60_30 plateStats_60_30 (by decide +kernel)
theorem groupStats_259_60_30 : statsWU 259 60 30 = (221030, 31861955, 8651790, 5584981235) :=
  statsWU_of_cached (by decide) baseStats_60_30 plateStats_60_30 (by decide +kernel)

def baseRank_61_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 991 2011 3060) (quad 5096 7187 9333 12459)) (n (quad 15663 18945 23197 27547) (quad 31995 37400 42920 48555))) (n (n (quad 55131 61836 68670 76426) (quad 84322 92358 101294 110378)) (n (quad 119610 129717 139977 150390) (quad 161650 173065 184635 197021)))) (n (n (n (quad 209562 222258 235739 249374) (quad 263165 277709 292407 307261)) (n (quad 322837 338566 354452 371028) (quad 387757 404643 422188 439885))) (n (n (quad 457740 476222 494856 513648) (quad 533036 552575 572273 592535)) (n (quad 612948 633520 654625 675880) (quad 697295 719211 741277 763503))))) (n (n (n (n (quad 786199 809044 832050 855494) (quad 879087 902841 927002 951311)) (n (quad 975782 1000628 1025622 1050778) (quad 1076278 1101925 1127735 1153857))) (n (n (quad 1180126 1206558 1233271 1260130) (quad 1287153 1314425 1341843 1369425)) (n (quad 1397225 1425170 1453280 1481576) (quad 1510017 1538623 1567384 1596290)))) (n (n (n (quad 1625331 1654498 1683782 1713174) (quad 1742666 1772250 1801918 1831663)) (n (quad 1861478 1891356 1921291 1951277) (quad 1981308 2011379 2041485 2071621))) (n (n (quad 2101783 2131967 2162169 2192386) (quad 2222615 2252853 2283098 2313348)) (n (quad 2343601 2373856 2404112 2434368) (quad 2464624 2494880 2525136 2555392)))))) (quadraticTree 7 2585648 30256 0)) (quadraticTree 8 6458416 30256 0)) (quadraticTree 9 14203952 30256 0))
def tailRank_61_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19568 21942 24523 27322) (quad 30349 33615 37130 40905)) (n (quad 44950 49276 53893 58812) (quad 64043 69597 75484 81715))) (n (n (quad 88300 95250 102575 110286) (quad 118393 126907 135838 145197)) (n (quad 154994 165240 175945 187120) (quad 198775 210921 223568 236727))))) (n (n (n (n (quad 250408 264622 279379 294690) (quad 310565 327015 344050 361681)) (n (quad 379918 398772 418253 438372) (quad 459139 480565 502660 525435))) (n (n (quad 548900 573066 597943 623542) (quad 649873 676947 704774 733365)) (n (quad 762730 792880 823825 855576) (quad 888143 921537 955768 990846)))) (n (n (n (quad 1026781 1063582 1101258 1139818) (quad 1179270 1219622 1260882 1303057)) (n (quad 1346154 1390180 1435141 1481043) (quad 1527892 1575693 1624451 1674171))) (n (n (quad 1724857 1776513 1829143 1882750) (quad 1937337 1992907 2049462 2107004)) (n (quad 2165535 2225056 2285568 2347072) (quad 2409568 2473056 2537536 2603008)))))) (quadraticTree 7 2669472 67456 992)) (quadraticTree 8 19366816 194432 992)) (quadraticTree 9 101520288 448384 992))
theorem rank_eq_61_33 : buildWUTables 61 33 = (baseRank_61_33, tailRank_61_33) := by
  decide +kernel
private theorem baseStats_61_33 : tailBase 61 33 = (30256, 1287120, 1061440, 59376160) := by decide +kernel
private theorem plateStats_61_33 : tailPlate 61 33 = (992, 40176) := by decide +kernel
theorem groupStats_253_61_33 : statsWU 253 61 33 = (221712, 31345712, 8815408, 5372854528) :=
  statsWU_of_cached (by decide) baseStats_61_33 plateStats_61_33 (by decide +kernel)
theorem groupStats_254_61_33 : statsWU 254 61 33 = (222704, 31597680, 8855584, 5436854400) :=
  statsWU_of_cached (by decide) baseStats_61_33 plateStats_61_33 (by decide +kernel)
theorem groupStats_255_61_33 : statsWU 255 61 33 = (223696, 31850640, 8895760, 5501359200) :=
  statsWU_of_cached (by decide) baseStats_61_33 plateStats_61_33 (by decide +kernel)
theorem groupStats_256_61_33 : statsWU 256 61 33 = (224688, 32104592, 8935936, 5566370912) :=
  statsWU_of_cached (by decide) baseStats_61_33 plateStats_61_33 (by decide +kernel)

def baseRank_78_35 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1583 3200 4858) (quad 8088 11390 14765 19704)) (n (quad 24745 29893 36590 43420) (quad 50385 58884 67542 76362))) (n (n (quad 86697 97215 107919 120116) (quad 132517 145125 159201 173499)) (n (quad 188022 203985 220185 236625) (quad 254474 272572 290922 310647)))) (n (n (n (quad 330630 350874 372456 394302) (quad 416415 439827 463507 487460)) (n (quad 512671 538155 563915 590894) (quad 618147 645682 674392 703381))) (n (n (quad 732652 763059 793743 824715) (quad 856776 889119 921748 955427)) (n (quad 989385 1023635 1058888 1094425) (quad 1130252 1167043 1204115 1241483))))) (n (n (n (n (quad 1279768 1318339 1357204 1396947) (quad 1436973 1477299 1518456 1559901)) (n (quad 1601644 1644179 1686999 1730123) (quad 1773992 1818151 1862612 1907779))) (n (n (quad 1953233 1998995 2045416 2092129) (quad 2139148 2186787 2234715 2282955)) (n (quad 2331768 2380875 2430292 2480243) (quad 2530485 2581043 2632088 2683429)))) (n (n (n (quad 2735084 2787187 2839583 2892299) (quad 2945416 2998831 3052564 3106659)) (n (quad 3161049 3215763 3270792 3326121) (quad 3381772 3437699 3493924 3550433))) (n (n (quad 3607216 3664259 3721585 3779147) (quad 3836968 3895035 3953337 4011861)) (n (quad 4070631 4129599 4188789 4248189) (quad 4307787 4367572 4427533 4487659)))))) (n (n (n (n (n (quad 4547940 4608366 4668927 4729614) (quad 4790418 4851330 4912342 4973446)) (n (quad 5034634 5095899 5157234 5218632) (quad 5280087 5341593 5403144 5464735))) (n (n (quad 5526361 5588017 5649699 5711403) (quad 5773125 5834862 5896611 5958369)) (n (quad 6020134 6081904 6143677 6205452) (quad 6267228 6329004 6390780 6452556)))) (quadraticTree 5 6514332 61776 0)) (quadraticTree 6 8491164 61776 0))) (quadraticTree 8 12444828 61776 0)) (quadraticTree 9 28259484 61776 0))
def tailRank_78_35 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33669 37216 41033)) (n (quad 45134 49530 54235 59260) (quad 64620 70325 76391 82828))) (n (n (quad 89652 96873 104508 112566) (quad 121065 130014 139430 149323)) (n (quad 159710 170600 182011 193952) (quad 206440 219485 233104 247306))))) (n (n (n (n (quad 262109 277522 293562 310239) (quad 327570 345564 364239 383604)) (n (quad 403676 424465 445988 468254) (quad 491281 515078 539662 565043))) (n (n (quad 591238 618256 646115 674824) (quad 704400 734853 766200 798450)) (n (quad 831621 865722 900770 936775) (quad 973754 1011716 1050679 1090652)))) (n (n (n (quad 1131652 1173689 1216780 1260934) (quad 1306169 1352494 1399926 1448475)) (n (quad 1498158 1548984 1600971 1654128) (quad 1708472 1764013 1820767 1878744))) (n (n (quad 1937960 1998425 2060154 2123158) (quad 2187451 2253044 2319951 2388183)) (n (quad 2457753 2528673 2600955 2674611) (quad 2749653 2826092 2903939 2983205)))))) (n (n (n (n (n (quad 3063900 3146034 3229617 3314658) (quad 3401166 3489150 3578618 3669578)) (n (quad 3762038 3856005 3951486 4048488) (quad 4147017 4247079 4348680 4451825))) (n (n (quad 4556519 4662767 4770573 4879941) (quad 4990875 5103378 5217453 5333103)) (n (quad 5450330 5569136 5689523 5811492) (quad 5935044 6060180 6186900 6315204)))) (quadraticTree 5 6445092 131472 1584)) (quadraticTree 6 11437860 182160 1584))) (quadraticTree 8 26289444 283536 1584)) (quadraticTree 9 150576420 689040 1584))
theorem rank_eq_78_35 : buildWUTables 78 35 = (baseRank_78_35, tailRank_78_35) := by
  decide +kernel
private theorem baseStats_78_35 : tailBase 78 35 = (61776, 3369828, 2760954, 199224564) := by decide +kernel
private theorem plateStats_78_35 : tailPlate 78 35 = (1584, 81726) := by decide +kernel
theorem groupStats_248_78_35 : statsWU 248 78 35 = (332640, 47520660, 16736100, 8055815460) :=
  statsWU_of_cached (by decide) baseStats_78_35 plateStats_78_35 (by decide +kernel)
theorem groupStats_250_78_35 : statsWU 250 78 35 = (335808, 48311076, 16899552, 8253025044) :=
  statsWU_of_cached (by decide) baseStats_78_35 plateStats_78_35 (by decide +kernel)
theorem groupStats_251_78_35 : statsWU 251 78 35 = (337392, 48708660, 16981278, 8352818628) :=
  statsWU_of_cached (by decide) baseStats_78_35 plateStats_78_35 (by decide +kernel)
theorem groupStats_252_78_35 : statsWU 252 78 35 = (338976, 49107828, 17063004, 8453408964) :=
  statsWU_of_cached (by decide) baseStats_78_35 plateStats_78_35 (by decide +kernel)
theorem groupStats_253_78_35 : statsWU 253 78 35 = (340560, 49508580, 17144730, 8554799220) :=
  statsWU_of_cached (by decide) baseStats_78_35 plateStats_78_35 (by decide +kernel)
theorem groupStats_254_78_35 : statsWU 254 78 35 = (342144, 49910916, 17226456, 8656992564) :=
  statsWU_of_cached (by decide) baseStats_78_35 plateStats_78_35 (by decide +kernel)
theorem groupStats_255_78_35 : statsWU 255 78 35 = (343728, 50314836, 17308182, 8759992164) :=
  statsWU_of_cached (by decide) baseStats_78_35 plateStats_78_35 (by decide +kernel)
theorem groupStats_256_78_35 : statsWU 256 78 35 = (345312, 50720340, 17389908, 8863801188) :=
  statsWU_of_cached (by decide) baseStats_78_35 plateStats_78_35 (by decide +kernel)

def baseRank_79_38 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1637 3311 5024) (quad 8368 11785 15276 20390)) (n (quad 25610 30936 37874 44948) (quad 52157 60964 69934 79065))) (n (n (quad 89777 100676 111759 124403) (quad 137255 150311 164905 179725)) (n (quad 194766 211319 228113 245142) (quad 263654 282419 301430 321892)))) (n (n (n (quad 342616 363594 385988 408650) (quad 431571 455870 480440 505271)) (n (quad 531440 557881 584585 612585) (quad 640859 669395 699187 729252))) (n (n (quad 759581 791123 822940 855020) (quad 888273 921800 955592 990514)) (n (quad 1025712 1061174 1097726 1134553) (quad 1171646 1209786 1248203 1286885))))) (n (n (n (n (quad 1326574 1366539 1406771 1447967) (quad 1489441 1531181 1573845 1616786)) (n (quad 1659995 1704085 1748454 1793090) (quad 1838567 1884322 1930346 1977168))) (n (n (quad 2024270 2071640 2119768 2168175) (quad 2216852 2266244 2315917 2365859)) (n (quad 2416476 2467373 2518541 2570341) (quad 2622423 2674775 2727719 2780944)))) (n (n (n (quad 2834441 2888487 2942816 2997416) (quad 3052525 3107916 3163580 3219710)) (n (quad 3276124 3332810 3389922 3447317) (quad 3504986 3563038 3621375 3679985))) (n (n (quad 3738938 3798175 3857687 3917499) (quad 3977597 4037969 4098601 4159519)) (n (quad 4220671 4282083 4343742 4405635) (quad 4467750 4530075 4592598 4655308)))))) (n (n (n (n (n (quad 4718194 4781245 4844451 4907802) (quad 4971288 5034900 5098629 5162466)) (n (quad 5226403 5290432 5354545 5418735) (quad 5482995 5547318 5611698 5676129))) (n (n (quad 5740605 5805121 5869672 5934253) (quad 5998860 6063489 6128136 6192798)) (n (quad 6257472 6322155 6386845 6451540) (quad 6516238 6580938 6645639 6710340)))) (quadraticTree 5 6775041 64701 0)) (quadraticTree 6 8845473 64701 0))) (quadraticTree 8 12986337 64701 0)) (quadraticTree 9 29549793 64701 0))
def tailRank_79_38 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45149 49557 54277 59324) (quad 64710 70450 76556 83043))) (n (n (quad 89923 97211 104919 113062) (quad 121652 130704 140230 150245)) (n (quad 160761 171793 183353 195456) (quad 208114 221342 235152 249559))))) (n (n (n (n (quad 264575 280215 296491 313418) (quad 331008 349276 368234 387897)) (n (quad 408277 429389 451245 473860) (quad 497246 521418 546388 572171))) (n (n (quad 598779 626227 654527 683694) (quad 713740 744680 776526 809293)) (n (quad 842993 877641 913249 949832) (quad 987402 1025974 1065560 1106175)))) (n (n (n (quad 1147831 1190543 1234323 1279186) (quad 1325144 1372212 1420402 1469729)) (n (quad 1520205 1571845 1624661 1678668) (quad 1733878 1790306 1847964 1906867))) (n (n (quad 1967027 2028459 2091175 2155190) (quad 2220516 2287168 2355158 2424500)) (n (quad 2495207 2567292 2640768 2715648) (quad 2791944 2869668 2948832 3029447)))))) (n (n (n (n (n (quad 3111524 3195074 3280107 3366633) (quad 3454662 3544203 3635265 3727857)) (n (quad 3821987 3917663 4014893 4113684) (quad 4214043 4315977 4419492 4524594))) (n (n (quad 4631289 4739582 4849478 4960982) (quad 5074098 5188830 5305182 5423157)) (n (quad 5542758 5663988 5786849 5911343) (quad 6037472 6165237 6294639 6425679)))) (quadraticTree 5 6558357 134316 1638)) (quadraticTree 6 11668917 186732 1638))) (quadraticTree 8 26921973 291564 1638)) (quadraticTree 9 155026677 710892 1638))
theorem rank_eq_79_38 : buildWUTables 79 38 = (baseRank_79_38, tailRank_79_38) := by
  decide +kernel
private theorem baseStats_79_38 : tailBase 79 38 = (64701, 3577119, 2946619, 214249581) := by decide +kernel
private theorem plateStats_79_38 : tailPlate 79 38 = (1638, 85943) := by decide +kernel
theorem groupStats_255_79_38 : statsWU 255 79 38 = (354627, 51994761, 18158530, 9056895939) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_256_79_38 : statsWU 256 79 38 = (356265, 52414089, 18244473, 9164243907) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_272_79_38 : statsWU 272 79 38 = (382473, 59346105, 19619561, 10998319059) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_273_79_38 : statsWU 273 79 38 = (384111, 59793279, 19705504, 11120397561) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_274_79_38 : statsWU 274 79 38 = (385749, 60242091, 19791447, 11243372049) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_275_79_38 : statsWU 275 79 38 = (387387, 60692541, 19877390, 11367245799) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_276_79_38 : statsWU 276 79 38 = (389025, 61144629, 19963333, 11492022087) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_277_79_38 : statsWU 277 79 38 = (390663, 61598355, 20049276, 11617704189) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_278_79_38 : statsWU 278 79 38 = (392301, 62053719, 20135219, 11744295381) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_279_79_38 : statsWU 279 79 38 = (393939, 62510721, 20221162, 11871798939) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_280_79_38 : statsWU 280 79 38 = (395577, 62969361, 20307105, 12000218139) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_286_79_38 : statsWU 286 79 38 = (405405, 65755599, 20822763, 12790145277) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_287_79_38 : statsWU 287 79 38 = (407043, 66225705, 20908706, 12925065699) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)

def baseRank_80_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1680 3399 5156) (quad 8589 12097 15678 20928)) (n (quad 26286 31749 38871 46131) (quad 53525 62565 71770 81135))) (n (n (quad 92130 103314 114681 127659) (quad 140847 154238 169218 184426)) (n (quad 199854 216846 234081 251550) (quad 270555 289815 309320 330330)))) (n (n (n (quad 351604 373131 396129 419397) (quad 442923 467883 493116 518609)) (n (quad 545496 572656 600076 628849) (quad 657895 687201 717819 748710))) (n (n (quad 779861 812283 844978 877933) (quad 912118 946576 981294 1017201)) (n (quad 1053381 1089821 1127409 1165270) (quad 1203391 1242619 1282120 1321881))))) (n (n (n (n (quad 1362708 1403808 1445168 1487553) (quad 1530211 1573129 1617031 1661206)) (n (quad 1705641 1751019 1796670 1842581) (quad 1889394 1936480 1983826 2032033))) (n (n (quad 2080513 2129253 2178813 2228646) (quad 2278739 2329611 2380756 2432161)) (n (quad 2484304 2536720 2589396 2642769) (quad 2696415 2750321 2804883 2859718)))) (n (n (n (quad 2914813 2970523 3026506 3082749) (quad 3139566 3196656 3254006 3311889)) (n (quad 3370045 3428461 3487369 3546550) (quad 3605991 3665883 3726048 3786473))) (n (n (quad 3847308 3908416 3969784 4031521) (quad 4093531 4155801 4218399 4281270)) (n (quad 4344401 4407819 4471510 4535461) (quad 4599659 4664091 4728745 4793609)))))) (n (n (n (n (n (quad 4858671 4923920 4989345 5054935) (quad 5120680 5186570 5252595 5318746)) (n (quad 5385014 5451390 5517866 5584434) (quad 5651086 5717815 5784614 5851476))) (n (n (quad 5918395 5985365 6052380 6119435) (quad 6186525 6253645 6320791 6387959)) (n (quad 6455145 6522346 6589559 6656781) (quad 6724010 6791244 6858481 6925720)))) (quadraticTree 5 6992960 67240 0)) (quadraticTree 6 9144640 67240 0))) (quadraticTree 8 13448000 67240 0)) (quadraticTree 9 30661440 67240 0))
def tailRank_80_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54284 59336) (quad 64730 70479 76597 83098))) (n (n (quad 89995 97302 105033 113201) (quad 121820 130904 140466 150520)) (n (quad 161080 172159 183771 195930) (quad 208649 221942 235823 250305))))) (n (n (n (n (quad 265402 281128 297496 314520) (quad 332214 350591 369665 389450)) (n (quad 409959 431206 453205 475969) (quad 499512 523848 548990 574952))) (n (n (quad 601748 629391 657895 687274) (quad 717541 748710 780795 813809)) (n (quad 847766 882680 918564 955432) (quad 993298 1032175 1072077 1113018)))) (n (n (n (quad 1155011 1198070 1242209 1287441) (quad 1333780 1381240 1429834 1479576)) (n (quad 1530480 1582559 1635827 1690298) (quad 1745985 1802902 1861063 1920481))) (n (n (quad 1981170 2043144 2106416 2171000) (quad 2236910 2304159 2372761 2442730)) (n (quad 2514079 2586822 2660973 2736545) (quad 2813551 2892004 2971916 3053299)))))) (n (n (n (n (n (quad 3136165 3220525 3306390 3393771) (quad 3482678 3573121 3665110 3758654)) (n (quad 3853762 3950443 4048705 4148556) (quad 4250004 4353056 4457719 4564000))) (n (n (quad 4671905 4781440 4892611 5005423) (quad 5119881 5235990 5353754 5473177)) (n (quad 5594263 5717015 5841436 5967529) (quad 6095296 6224739 6355860 6488660)))) (quadraticTree 5 6623140 136161 1681)) (quadraticTree 6 11814068 189953 1681))) (quadraticTree 8 27359956 297537 1681)) (quadraticTree 9 158397268 727873 1681))
theorem rank_eq_80_41 : buildWUTables 80 41 = (baseRank_80_41, tailRank_80_41) := by
  decide +kernel
private theorem baseStats_80_41 : tailBase 80 41 = (67240, 3765440, 3104520, 228414280) := by decide +kernel
private theorem plateStats_80_41 : tailPlate 80 41 = (1681, 89380) := by decide +kernel
theorem groupStats_230_80_41 : statsWU 230 80 41 = (321071, 43109245, 16600900, 6808982955) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_243_80_41 : statsWU 243 80 41 = (342924, 48288406, 17762840, 8036750054) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_244_80_41 : statsWU 244 80 41 = (344605, 48698570, 17852220, 8136830070) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_245_80_41 : statsWU 245 80 41 = (346286, 49110415, 17941600, 8237732095) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_246_80_41 : statsWU 246 80 41 = (347967, 49523941, 18030980, 8339459491) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_247_80_41 : statsWU 247 80 41 = (349648, 49939148, 18120360, 8442015620) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_248_80_41 : statsWU 248 80 41 = (351329, 50356036, 18209740, 8545403844) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_249_80_41 : statsWU 249 80 41 = (353010, 50774605, 18299120, 8649627525) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_251_80_41 : statsWU 251 80 41 = (356372, 51616786, 18477880, 8860594706) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_252_80_41 : statsWU 252 80 41 = (358053, 52040398, 18567260, 8967344930) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_253_80_41 : statsWU 253 80 41 = (359734, 52465691, 18656640, 9074944059) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_255_80_41 : statsWU 255 80 41 = (363096, 53321320, 18835400, 9292702480) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_256_80_41 : statsWU 256 80 41 = (364777, 53751656, 18924780, 9402868496) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_257_80_41 : statsWU 257 80 41 = (366458, 54183673, 19014160, 9513896865) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_258_80_41 : statsWU 258 80 41 = (368139, 54617371, 19103540, 9625790949) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_259_80_41 : statsWU 259 80 41 = (369820, 55052750, 19192920, 9738554110) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_260_80_41 : statsWU 260 80 41 = (371501, 55489810, 19282300, 9852189710) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_261_80_41 : statsWU 261 80 41 = (373182, 55928551, 19371680, 9966701111) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_262_80_41 : statsWU 262 80 41 = (374863, 56368973, 19461060, 10082091675) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_263_80_41 : statsWU 263 80 41 = (376544, 56811076, 19550440, 10198364764) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_264_80_41 : statsWU 264 80 41 = (378225, 57254860, 19639820, 10315523740) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_265_80_41 : statsWU 265 80 41 = (379906, 57700325, 19729200, 10433571965) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_266_80_41 : statsWU 266 80 41 = (381587, 58147471, 19818580, 10552512801) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_267_80_41 : statsWU 267 80 41 = (383268, 58596298, 19907960, 10672349610) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_268_80_41 : statsWU 268 80 41 = (384949, 59046806, 19997340, 10793085754) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_269_80_41 : statsWU 269 80 41 = (386630, 59498995, 20086720, 10914724595) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_270_80_41 : statsWU 270 80 41 = (388311, 59952865, 20176100, 11037269495) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_271_80_41 : statsWU 271 80 41 = (389992, 60408416, 20265480, 11160723816) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_272_80_41 : statsWU 272 80 41 = (391673, 60865648, 20354860, 11285090920) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_273_80_41 : statsWU 273 80 41 = (393354, 61324561, 20444240, 11410374169) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_274_80_41 : statsWU 274 80 41 = (395035, 61785155, 20533620, 11536576925) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_275_80_41 : statsWU 275 80 41 = (396716, 62247430, 20623000, 11663702550) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_276_80_41 : statsWU 276 80 41 = (398397, 62711386, 20712380, 11791754406) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_277_80_41 : statsWU 277 80 41 = (400078, 63177023, 20801760, 11920735855) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_278_80_41 : statsWU 278 80 41 = (401759, 63644341, 20891140, 12050650259) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_279_80_41 : statsWU 279 80 41 = (403440, 64113340, 20980520, 12181500980) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_280_80_41 : statsWU 280 80 41 = (405121, 64584020, 21069900, 12313291380) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_281_80_41 : statsWU 281 80 41 = (406802, 65056381, 21159280, 12446024821) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)

def baseRank_117_54 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3519 7091 10724) (quad 17864 25115 32478 43340)) (n (quad 54362 65550 80221 95103) (quad 110198 128761 147580 166659))) (n (n (quad 189186 212013 235143 261699) (quad 288596 315836 346477 377497)) (n (quad 408897 443670 478857 514458) (quad 553401 592790 632624 675766)))) (n (n (n (quad 719383 763473 810834 858696) (quad 907056 958647 1010762 1063397)) (n (quad 1119220 1175587 1232493 1292541) (quad 1353150 1414314 1478571 1543403))) (n (n (quad 1608803 1677244 1746271 1815876) (quad 1888467 1961652 2035422 2112120)) (n (quad 2189418 2267306 2348064 2429426) (quad 2511384 2596151 2681528 2767503))))) (n (n (n (n (quad 2856229 2945566 3035507 3128135) (quad 3221380 3315228 3411705 3508797)) (n (quad 3606498 3706761 3807645 3909135) (quad 4013129 4117741 4222965 4330626))) (n (n (quad 4438911 4547805 4659078 4770972) (quad 4883481 4998302 5113750 5229810)) (n (quad 5348124 5467062 5586618 5708361) (quad 5830734 5953722 6078839 6204583)))) (n (n (n (quad 6330948 6459375 6588435 6718113) (quad 6849795 6982107 7115043 7249916)) (n (quad 7385425 7521555 7659564 7798206) (quad 7937475 8078556 8220276 8362620))) (n (n (quad 8506718 8651452 8796816 8943867) (quad 9091560 9239880 9389829 9540417)) (n (quad 9691638 9844421 9997849 10151907) (quad 10307469 10463673 10620513 10778790)))))) (n (n (n (n (n (quad 10937715 11097273 11258210 11419792) (quad 11582013 11745546 11909730 12074550)) (n (quad 12240624 12407346 12574710 12743261) (quad 12912466 13082310 13253283 13424907))) (n (n (quad 13597176 13770507 13944495 14119125) (quad 14294759 14471047 14647983 14825856)) (n (quad 15004389 15183567 15363624 15544338) (quad 15725703 15907880 16090720 16274208)))) (n (n (n (quad 16458450 16643352 16828908 17015151) (quad 17202060 17389620 17577809 17766662)) (n (quad 17956108 18146181 18336861 18528132) (quad 18719973 18912420 19105401 19298951))) (n (n (quad 19493051 19687684 19882830 20078526) (quad 20274699 20471385 20668566 20866224)) (n (quad 21064341 21262900 21461884 21661276) (quad 21861060 22061220 22261740 22462605))))) (n (n (n (n (quad 22663800 22865310 23067121 23269219) (quad 23471590 23674221 23877099 24080211)) (n (quad 24283545 24487089 24690831 24894760) (quad 25098865 25303135 25507560 25712130))) (n (n (quad 25916835 26121666 26326614 26531670) (quad 26736826 26942074 27147406 27352815)) (n (quad 27558294 27763836 27969435 28175085) (quad 28380780 28586515 28792285 28998085)))) (n (n (n (quad 29203911 29409759 29615625 29821506) (quad 30027399 30233301 30439210 30645124)) (n (quad 30851041 31056960 31262880 31468800) (quad 31674720 31880640 32086560 32292480))) (quadraticTree 4 32498400 205920 0))))) (quadraticTree 8 35793120 205920 0)) (quadraticTree 9 88508640 205920 0))
def tailRank_117_54 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162354 173752 185737 198329) (quad 211545 225406 239929 255135))))) (n (n (n (n (quad 271041 287669 305035 323162) (quad 342066 361770 382290 403650)) (n (quad 425865 448960 472950 497859) (quad 523703 550506 578283 607059))) (n (n (quad 636849 667677 699559 732519) (quad 766572 801743 838047 875508)) (n (quad 914142 953973 995016 1037296) (quad 1080828 1125636 1171736 1219152)))) (n (n (n (quad 1267899 1318002 1369476 1422345) (quad 1476625 1532340 1589505 1648145)) (n (quad 1708275 1769919 1833093 1897821) (quad 1964118 2032009 2101509 2172642))) (n (n (quad 2245424 2319879 2396022 2473878) (quad 2553462 2634798 2717902 2802798)) (n (quad 2889501 2978036 3068418 3160671) (quad 3254811 3350862 3448839 3548767)))))) (n (n (n (n (n (quad 3650661 3754545 3860435 3968355) (quad 4078320 4190355 4304475 4420704)) (n (quad 4539058 4659561 4782228 4907084) (quad 5034144 5163432 5294964 5428764))) (n (n (quad 5564847 5703238 5843952 5987013) (quad 6132437 6280248 6430461 6583101)) (n (quad 6738183 6895731 7055761 7218297) (quad 7383354 7550957 7721121 7893870)))) (n (n (n (quad 8069220 8247195 8427810 8611090) (quad 8797050 8985714 9177098 9371225)) (n (quad 9568111 9767779 9970245 10175531) (quad 10383654 10594635 10808491 11025243))) (n (n (quad 11244908 11467506 11693055 11921574) (quad 12153081 12387595 12625134 12865716)) (n (quad 13109359 13356080 13605896 13858824) (quad 14114880 14374080 14636440 14901975))))) (n (n (n (n (quad 15170700 15442630 15717779 15996161) (quad 16277790 16562679 16850841 17142289)) (n (quad 17437035 17735091 18036469 18341180) (quad 18649235 18960645 19275420 19593570))) (n (n (quad 19915105 20240034 20568366 20900110) (quad 21235274 21573866 21915894 22261365)) (n (quad 22610286 22962664 23318505 23677815) (quad 24040600 24406865 24776615 25149855)))) (n (n (n (quad 25526589 25906821 26290555 26677794) (quad 27068541 27462799 27860570 28261856)) (n (quad 28666659 29074980 29486820 29902180) (quad 30321060 30743460 31169380 31598820))) (quadraticTree 4 32031780 436480 3520))))) (quadraticTree 8 39437860 492800 3520)) (quadraticTree 9 280487460 1393920 3520))
theorem rank_eq_117_54 : buildWUTables 117 54 = (baseRank_117_54, tailRank_117_54) := by
  decide +kernel
private theorem baseStats_117_54 : tailBase 117 54 = (205920, 16922400, 13896300, 1505169600) := by decide +kernel
private theorem plateStats_117_54 : tailPlate 117 54 = (3520, 273240) := by decide +kernel
theorem groupStats_338_117_54 : statsWU 338 117 54 = (987360, 194700000, 74555580, 45158882560) :=
  statsWU_of_cached (by decide) baseStats_117_54 plateStats_117_54 (by decide +kernel)
theorem groupStats_340_117_54 : statsWU 340 117 54 = (994400, 197090080, 75102060, 45970316480) :=
  statsWU_of_cached (by decide) baseStats_117_54 plateStats_117_54 (by decide +kernel)
theorem groupStats_373_117_54 : statsWU 373 117 54 = (1110560, 238559200, 84118980, 60785324160) :=
  statsWU_of_cached (by decide) baseStats_117_54 plateStats_117_54 (by decide +kernel)
theorem groupStats_374_117_54 : statsWU 374 117 54 = (1114080, 239875680, 84392220, 61277687680) :=
  statsWU_of_cached (by decide) baseStats_117_54 plateStats_117_54 (by decide +kernel)

def baseRank_118_57 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3595 7246 10956) (quad 18254 25664 33187 44290)) (n (quad 55557 66989 81990 97204) (quad 112632 131615 150857 170359))) (n (n (quad 193399 216741 240386 267549) (quad 295054 322902 354245 385967)) (n (quad 418069 453640 489624 526022) (quad 565860 606142 646869 691004)))) (n (n (n (quad 735611 780691 829144 878094) (quad 927542 980325 1033627 1087449)) (n (quad 1144565 1202219 1260412 1321855) (quad 1383852 1446404 1512159 1578481))) (n (n (quad 1645371 1715414 1786034 1857232) (quad 1931530 2006412 2081879 2160390)) (n (quad 2239489 2319177 2401850 2485113) (quad 2568967 2655747 2743117 2831081))))) (n (n (n (n (quad 2921909 3013329 3105342 3200160) (quad 3295568 3391572 3490318 3589656)) (n (quad 3689589 3792205 3895411 3999215) (quad 4105639 4212655 4320268 4430442))) (n (n (quad 4541206 4652570 4766432 4880886) (quad 4995939 5113431 5231513 5350197)) (n (quad 5471257 5592909 5715162 5839732) (quad 5964892 6090656 6218674 6347284)))) (n (n (n (quad 6476497 6607905 6739903 6872507) (quad 7007243 7142571 7278504 7416510)) (n (quad 7555106 7694310 7835524 7977330) (quad 8119743 8264107 8409061 8554625))) (n (n (quad 8702077 8850121 8998774 9149256) (quad 9300328 9452012 9605462 9759504)) (n (quad 9914157 10070517 10227467 10385031) (quad 10544239 10704039 10864452 11026450)))))) (n (n (n (n (n (quad 11189038 11352242 11516968 11682286) (quad 11848219 12015615 12183601 12352205)) (n (quad 12522209 12692805 12864018 13036572) (quad 13209716 13383480 13558522 13734156))) (n (n (quad 13910409 14087881 14265943 14444627) (quad 14624467 14804899 14985952 15168102)) (n (quad 15350842 15534206 15718604 15903594) (quad 16089207 16275795 16462973 16650777)))) (n (n (n (quad 16839493 17028801 17218734 17409520) (quad 17600896 17792900 17985694 18179080)) (n (quad 18373093 18567837 18763171 18959135) (quad 19155767 19352991 19550844 19749306))) (n (n (quad 19948359 20147982 20348214 20548978) (quad 20750312 20952197 21154614 21357544)) (n (quad 21560969 21764871 21969232 22174035) (quad 22379263 22584899 22790927 22997331))))) (n (n (n (n (quad 23204095 23411204 23618643 23826397) (quad 24034452 24242794 24451409 24660284)) (n (quad 24869406 25078762 25288340 25498128) (quad 25708114 25918287 26128636 26339150))) (n (n (quad 26549819 26760633 26971582 27182657) (quad 27393849 27605149 27816549 28028041)) (n (quad 28239617 28451270 28662993 28874779) (quad 29086622 29298516 29510455 29722434)))) (n (n (n (quad 29934448 30146492 30358562 30570654) (quad 30782764 30994889 31207026 31419172)) (n (quad 31631325 31843483 32055644 32267807) (quad 32479971 32692135 32904299 33116463))) (quadraticTree 4 33328627 212164 0))))) (quadraticTree 8 36723251 212164 0)) (quadraticTree 9 91037235 212164 0))
def tailRank_118_57 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198344) (quad 211572 225448 239993 255225))))) (n (n (n (n (quad 271166 287834 305251 323435) (quad 342408 362188 382797 404253)) (n (quad 426578 449790 473911 498959) (quad 524956 551920 579873 608833))) (n (n (quad 638822 669858 701963 735155) (quad 769456 804884 841461 879205)) (n (quad 918138 958278 999647 1042263) (quad 1086148 1131320 1177801 1225609)))) (n (n (n (quad 1274766 1325290 1377203 1430523) (quad 1485272 1541468 1599133 1658285)) (n (quad 1718946 1781134 1844871 1910175) (quad 1977068 2045568 2115697 2187473))) (n (n (quad 2260918 2336050 2412891 2491459) (quad 2571776 2653860 2737733 2823413)) (n (quad 2910922 3000278 3091503 3184615) (quad 3279636 3376584 3475481 3576345)))))) (n (n (n (n (n (quad 3679198 3784058 3890947 3999883) (quad 4110888 4223980 4339181 4456509)) (n (quad 4575986 4697630 4821463 4947503) (quad 5075772 5206288 5339073 5474145))) (n (n (quad 5611526 5751234 5893291 6037715) (quad 6184528 6333748 6485397 6639493)) (n (quad 6796058 6955110 7116671 7280759) (quad 7447396 7616600 7788393 7962793)))) (n (n (n (quad 8139822 8319498 8501843 8686875) (quad 8874616 9065084 9258301 9454285)) (n (quad 9653058 9854638 10059047 10266303) (quad 10476428 10689440 10905361 11124209))) (n (n (quad 11346005 11570768 11798518 12029274) (quad 12263056 12499883 12739774 12982748)) (n (quad 13228823 13478017 13730348 13985833) (quad 14244489 14506333 14771381 15039649))))) (n (n (n (n (quad 15311153 15585908 15863929 16145231) (quad 16429828 16717734 17008963 17303528)) (n (quad 17601442 17902718 18207368 18515404) (quad 18826838 19141681 19459944 19781638))) (n (n (quad 20106773 20435359 20767406 21102923) (quad 21441919 21784403 22130383 22479867)) (n (quad 22832863 23189378 23549419 23912993) (quad 24280106 24650764 25024973 25402738)))) (n (n (n (quad 25784064 26168956 26557418 26949454) (quad 27345068 27744263 28147042 28553408)) (n (quad 28963363 29376909 29794048 30214781) (quad 30639109 31067033 31498553 31933669))) (quadraticTree 4 32372381 442308 3596))))) (quadraticTree 8 39880829 499844 3596)) (quadraticTree 9 285214333 1420420 3596))
theorem rank_eq_118_57 : buildWUTables 118 57 = (baseRank_118_57, tailRank_118_57) := by
  decide +kernel
private theorem baseStats_118_57 : tailBase 118 57 = (212164, 17590733, 14486921, 1578200793) := by decide +kernel
private theorem plateStats_118_57 : tailPlate 118 57 = (3596, 282141) := by decide +kernel
theorem groupStats_275_118_57 : statsWU 275 118 57 = (780332, 129235745, 59065199, 24698377133) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_303_118_57 : statsWU 303 118 57 = (881020, 158384921, 66965147, 33143633477) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_324_118_57 : statsWU 324 118 57 = (956536, 182096945, 72890108, 40591977933) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_334_118_57 : statsWU 334 118 57 = (992496, 193945765, 75711518, 44496460793) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_360_118_57 : statsWU 360 118 57 = (1085992, 226435625, 83047184, 55791946293) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_363_118_57 : statsWU 363 118 57 = (1096780, 230340881, 83893607, 57205656157) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_377_118_57 : statsWU 377 118 57 = (1147124, 248993333, 87843581, 64117207713) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)

def baseRank_138_68 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4898 9863 14896) (quad 24822 34880 45071 60147)) (n (quad 75417 90882 111221 131813) (quad 152659 178365 204380 230705))) (n (n (quad 261873 293403 325296 362012) (quad 399140 436681 479022 521822)) (n (quad 565082 613116 661653 710694) (quad 764480 818810 873685 933273)))) (n (n (n (quad 993443 1054196 1119627 1185675) (quad 1252341 1323647 1395602 1468207)) (n (quad 1545411 1623293 1701854 1784970) (quad 1868790 1953315 2042348 2132108))) (n (n (quad 2222596 2317542 2413235 2509676) (quad 2610522 2712132 2814507 2921231)) (n (quad 3028733 3137014 3249585 3362945) (quad 3477095 3595473 3714648 3834621))))) (n (n (n (n (quad 3958757 4083695 4209436 4339272) (quad 4469912 4601357 4736827 4873101)) (n (quad 5010182 5151216 5293055 5435701) (quad 5582230 5729563 5877705 6029658))) (n (n (quad 6182416 6335983 6493291 6651403) (quad 6810326 6972918 7136315 7300523)) (n (quad 7468330 7636941 7806365 7979316) (quad 8153072 8327641 8505667 8684497)))) (n (n (n (quad 8864142 9047172 9231007 9415657) (quad 9603622 9792391 9981977 10174806)) (n (quad 10368440 10562891 10760515 10958943) (quad 11158190 11360538 11563691 11767663))) (n (n (quad 11974666 12182473 12391101 12602688) (quad 12815080 13028293 13244395 13461301)) (n (quad 13679030 13899576 14120927 14343101) (quad 14568022 14793747 15020297 15249522)))))) (n (n (n (n (n (quad 15479552 15710407 15943867 16178131) (quad 16413222 16650846 16889275 17128531)) (n (quad 17370250 17612773 17856125 18101868) (quad 18348416 18595793 18845491 19095993))) (n (n (quad 19347326 19600908 19855295 20110513) (quad 20367910 20626111 20885145 21146286)) (n (quad 21408232 21671011 21935827 22201447) (quad 22467902 22736322 23005547 23275607)))) (n (n (n (quad 23547562 23820321 24093917 24369336) (quad 24645560 24922621 25201435 25481053)) (n (quad 25761510 26043648 26326591 26610373) (quad 26895766 27181963 27469001 27757578))) (n (n (quad 28046960 28337183 28628875 28921371) (quad 29214710 29509446 29804987 30101371)) (n (quad 30399082 30697597 30996957 31297572) (quad 31598992 31901257 32204707 32508961))))) (n (n (n (n (quad 32814062 33120276 33427295 33735161) (quad 34044070 34353783 34664345 34975878)) (n (quad 35288216 35601403 35915491 36230383) (quad 36546126 36862698 37180075 37498303))) (n (n (quad 37817290 38137082 38457656 38778989) (quad 39101059 39423844 39747322 40071472)) (n (quad 40396273 40721704 41047745 41374376) (quad 41701577 42029329 42357613 42686410)))) (n (n (n (quad 43015702 43345471 43675699 44006369) (quad 44337464 44668967 45000862 45333133)) (n (quad 45665764 45998740 46332046 46665667) (quad 46999589 47333798 47668280 48003022))) (n (n (quad 48338011 48673234 49008679 49344334) (quad 49680187 50016227 50352443 50688824)) (n (quad 51025360 51362041 51698857 52035799) (quad 52372858 52710025 53047292 53384651))))))) (n (n (n (n (n (n (quad 53722094 54059614 54397204 54734857) (quad 55072567 55410328 55748134 56085980)) (n (quad 56423861 56761772 57099709 57437668) (quad 57775645 58113637 58451641 58789654))) (n (n (quad 59127674 59465699 59803727 60141757) (quad 60479788 60817819 61155850 61493881)) (n (quad 61831912 62169943 62507974 62846005) (quad 63184036 63522067 63860098 64198129)))) (quadraticTree 5 64536160 338031 0)) (quadraticTree 6 75353152 338031 0)) (quadraticTree 7 96987136 338031 0))) (quadraticTree 9 140255104 338031 0))
def tailRank_138_68 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287914 305371 323610) (quad 342654 362526 383249 404847)) (n (quad 427342 450759 475120 500449) (quad 526769 554104 582476 611910))) (n (n (quad 642428 674054 706811 740723) (quad 775812 812103 849618 888381)) (n (quad 928415 969744 1012390 1056378) (quad 1101730 1148470 1196621 1246207)))) (n (n (n (quad 1297250 1349775 1403804 1459361) (quad 1516469 1575152 1635432 1697334)) (n (quad 1760880 1826094 1892999 1961619) (quad 2031976 2104095 2177998 2253709))) (n (n (quad 2331251 2410648 2491922 2575098) (quad 2660198 2747246 2836265 2927279)) (n (quad 3020310 3115383 3212520 3311745) (quad 3413081 3516552 3622180 3729990)))))) (n (n (n (n (n (quad 3840004 3952246 4066739 4183507) (quad 4302572 4423959 4547690 4673789)) (n (quad 4802279 4933184 5066526 5202330) (quad 5340618 5481414 5624741 5770623))) (n (n (quad 5919082 6070143 6223828 6380161) (quad 6539165 6700864 6865280 7032438)) (n (quad 7202360 7375070 7550591 7728947) (quad 7910160 8094255 8281254 8471181)))) (n (n (n (quad 8664059 8859912 9058762 9260634) (quad 9465550 9673534 9884609 10098799)) (n (quad 10316126 10536615 10760288 10987169) (quad 11217281 11450648 11687292 11927238))) (n (n (quad 12170508 12417126 12667115 12920499) (quad 13177300 13437543 13701250 13968445)) (n (quad 14239151 14513392 14791190 15072570) (quad 15357554 15646166 15938429 16234367))))) (n (n (n (n (quad 16534002 16837359 17144460 17455329) (quad 17769989 18088464 18410776 18736950)) (n (quad 19067008 19400974 19738871 20080723) (quad 20426552 20776383 21130238 21488141))) (n (n (quad 21850115 22216183 22586368 22960693) (quad 23339180 23721851 24108728 24499832)) (n (quad 24895184 25294805 25698715 26106934) (quad 26519482 26936378 27357641 27783290)))) (n (n (n (quad 28213343 28647818 29086733 29530105) (quad 29977951 30430288 30887132 31348499)) (n (quad 31814405 32284865 32759894 33239507) (quad 33723718 34212541 34705990 35204078))) (n (n (quad 35706818 36214223 36726305 37243076) (quad 37764548 38290732 38821639 39357280)) (n (quad 39897665 40442804 40992707 41547383) (quad 42106841 42671090 43240138 43813993))))))) (n (n (n (n (n (n (quad 44392663 44976155 45564476 46157633) (quad 46755632 47358479 47966180 48578740)) (n (quad 49196164 49818457 50445623 51077666) (quad 51714590 52356398 53003093 53654678))) (n (n (quad 54311155 54972526 55638793 56309957) (quad 56986019 57666980 58352840 59043599)) (n (quad 59739257 60439814 61145270 61855625) (quad 62570879 63291032 64016084 64746035)))) (quadraticTree 5 65480885 739749 4899)) (quadraticTree 6 91582757 896517 4899)) (quadraticTree 7 158836229 1210053 4899))) (quadraticTree 9 353542085 1837125 4899))
theorem rank_eq_138_68 : buildWUTables 138 68 = (baseRank_138_68, tailRank_138_68) := by
  decide +kernel
private theorem baseStats_138_68 : tailBase 138 68 = (338031, 32816768, 27039283, 3446198284) := by decide +kernel
private theorem plateStats_138_68 : tailPlate 138 68 = (4899, 449857) := by decide +kernel
theorem groupStats_425_138_68 : statsWU 425 138 68 = (1748943, 429988496, 156598099, 125002145884) :=
  statsWU_of_cached (by decide) baseStats_138_68 plateStats_138_68 (by decide +kernel)
theorem groupStats_457_138_68 : statsWU 457 138 68 = (1905711, 499201568, 170993523, 155573081644) :=
  statsWU_of_cached (by decide) baseStats_138_68 plateStats_138_68 (by decide +kernel)

end Koala7000.Anchor25QCert
