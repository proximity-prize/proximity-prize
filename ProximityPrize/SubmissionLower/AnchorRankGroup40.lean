import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_58_25 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 883 1790 2728) (quad 4538 6400 8315 11094)) (n (quad 13945 16873 20650 24520) (quad 28485 33284 38192 43212))) (n (n (quad 49047 55005 61089 67966) (quad 74977 82125 90041 98099)) (n (quad 106302 115245 124335 133576) (quad 143527 153630 163888 174827)))) (n (n (n (quad 185920 197174 209076 221137) (quad 233360 246202 259202 272370)) (n (quad 286121 300035 314115 328749) (quad 343543 358509 373992 389640))) (n (n (quad 405458 421764 438232 454876) (quad 471971 489233 506669 524527)) (n (quad 542549 560751 579338 598094) (quad 617028 636318 655774 675414))))) (n (n (n (n (quad 695373 715503 735815 756417) (quad 777187 798145 819356 840740)) (n (quad 862310 884104 906068 928224) (quad 950567 973085 995793 1018659))) (n (n (quad 1041698 1064899 1088256 1111758) (quad 1135421 1159212 1183147 1207216)) (n (quad 1231412 1255725 1280172 1304719) (quad 1329383 1354155 1379027 1403991)))) (n (n (n (quad 1429039 1454164 1479359 1504617) (quad 1529932 1555298 1580709 1606160)) (n (quad 1631646 1657162 1682704 1708268) (quad 1733850 1759447 1785056 1810674))) (n (n (quad 1836299 1861929 1887562 1913197) (quad 1938833 1964469 1990105 2015741)) (n (quad 2041377 2067013 2092649 2118285) (quad 2143921 2169557 2195193 2220829)))))) (quadraticTree 7 2246465 25636 0)) (quadraticTree 8 5527873 25636 0)) (quadraticTree 9 12090689 25636 0))
def tailRank_58_25 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10439) (quad 11932 13577 15384 17361)))) (n (n (n (quad 19519 21865 24411 27164) (quad 30136 33334 36771 40453)) (n (quad 44394 48600 53085 57855) (quad 62924 68298 73991 80009))) (n (n (quad 86366 93068 100129 107555) (quad 115360 123550 132139 141133)) (n (quad 150546 160384 170661 181383) (quad 192564 204210 216335 228945))))) (n (n (n (n (quad 242054 255668 269801 284459) (quad 299656 315398 331699 348565)) (n (quad 366010 384040 402669 421903) (quad 441756 462234 483351 505113))) (n (n (quad 527533 550618 574380 598826) (quad 623968 649813 676372 703653)) (n (quad 731666 760419 789922 820183) (quad 851211 883015 915603 948983)))) (n (n (n (quad 983163 1018150 1053951 1090573) (quad 1128022 1166304 1205425 1245390)) (n (quad 1286204 1327872 1370398 1413786) (quad 1458040 1503163 1549158 1596028))) (n (n (quad 1643775 1692401 1741908 1792297) (quad 1843569 1895725 1948765 2002689)) (n (quad 2057497 2113189 2169765 2227225) (quad 2285569 2344797 2404909 2465905)))))) (quadraticTree 7 2527785 62764 884)) (quadraticTree 8 17746729 175916 884)) (quadraticTree 9 91634985 402220 884))
theorem rank_eq_58_25 : buildWUTables 58 25 = (baseRank_58_25, tailRank_58_25) := by
  decide +kernel
private theorem baseStats_58_25 : tailBase 58 25 = (25636, 1034943, 844259, 45353399) := by decide +kernel
private theorem plateStats_58_25 : tailPlate 58 25 = (884, 33761) := by decide +kernel
theorem groupStats_160_58_25 : statsWU 160 58 25 = (116688, 10959611, 4321642, 1207632179) :=
  statsWU_of_cached (by decide) baseStats_58_25 plateStats_58_25 (by decide +kernel)
theorem groupStats_161_58_25 : statsWU 161 58 25 = (117572, 11101935, 4355403, 1230546343) :=
  statsWU_of_cached (by decide) baseStats_58_25 plateStats_58_25 (by decide +kernel)
theorem groupStats_162_58_25 : statsWU 162 58 25 = (118456, 11245143, 4389164, 1253746039) :=
  statsWU_of_cached (by decide) baseStats_58_25 plateStats_58_25 (by decide +kernel)
theorem groupStats_170_58_25 : statsWU 170 58 25 = (125528, 12422631, 4659252, 1449834919) :=
  statsWU_of_cached (by decide) baseStats_58_25 plateStats_58_25 (by decide +kernel)
theorem groupStats_175_58_25 : statsWU 175 58 25 = (129948, 13187291, 4828057, 1582129939) :=
  statsWU_of_cached (by decide) baseStats_58_25 plateStats_58_25 (by decide +kernel)
theorem groupStats_176_58_25 : statsWU 176 58 25 = (130832, 13342875, 4861818, 1609512723) :=
  statsWU_of_cached (by decide) baseStats_58_25 plateStats_58_25 (by decide +kernel)
theorem groupStats_177_58_25 : statsWU 177 58 25 = (131716, 13499343, 4895579, 1637207559) :=
  statsWU_of_cached (by decide) baseStats_58_25 plateStats_58_25 (by decide +kernel)
theorem groupStats_178_58_25 : statsWU 178 58 25 = (132600, 13656695, 4929340, 1665216215) :=
  statsWU_of_cached (by decide) baseStats_58_25 plateStats_58_25 (by decide +kernel)
theorem groupStats_179_58_25 : statsWU 179 58 25 = (133484, 13814931, 4963101, 1693540459) :=
  statsWU_of_cached (by decide) baseStats_58_25 plateStats_58_25 (by decide +kernel)
theorem groupStats_180_58_25 : statsWU 180 58 25 = (134368, 13974051, 4996862, 1722182059) :=
  statsWU_of_cached (by decide) baseStats_58_25 plateStats_58_25 (by decide +kernel)
theorem groupStats_181_58_25 : statsWU 181 58 25 = (135252, 14134055, 5030623, 1751142783) :=
  statsWU_of_cached (by decide) baseStats_58_25 plateStats_58_25 (by decide +kernel)
theorem groupStats_182_58_25 : statsWU 182 58 25 = (136136, 14294943, 5064384, 1780424399) :=
  statsWU_of_cached (by decide) baseStats_58_25 plateStats_58_25 (by decide +kernel)
theorem groupStats_183_58_25 : statsWU 183 58 25 = (137020, 14456715, 5098145, 1810028675) :=
  statsWU_of_cached (by decide) baseStats_58_25 plateStats_58_25 (by decide +kernel)
theorem groupStats_184_58_25 : statsWU 184 58 25 = (137904, 14619371, 5131906, 1839957379) :=
  statsWU_of_cached (by decide) baseStats_58_25 plateStats_58_25 (by decide +kernel)

def baseRank_59_28 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 927 1881 2864) (quad 4768 6725 8736 11660)) (n (quad 14660 17736 21714 25788) (quad 29957 35014 40184 45465))) (n (n (quad 51617 57896 64299 71553) (quad 78945 86471 94825 103325)) (n (quad 111966 121409 131003 140742) (quad 151254 161919 172731 184285)))) (n (n (n (quad 195994 207850 220418 233140) (quad 246011 259561 273267 287121)) (n (quad 301624 316282 331090 346514) (quad 362095 377825 394141 410613))) (n (n (quad 427236 444412 461746 479230) (quad 497237 515401 533717 552523)) (n (quad 571488 590604 610180 629914) (quad 649801 670115 690589 711215))))) (n (n (n (n (quad 732238 753420 774756 796456) (quad 818317 840331 862679 885187)) (n (quad 907850 930814 953940 977220) (quad 1000771 1024483 1048351 1072457))) (n (n (quad 1096726 1121150 1145782 1170576) (quad 1195527 1220653 1245943 1271389)) (n (quad 1296980 1322735 1348616 1374642) (quad 1400803 1427090 1453494 1480006)))) (n (n (n (quad 1506618 1533322 1560110 1586975) (quad 1613910 1640908 1667963 1695069)) (n (quad 1722220 1749411 1776637 1803893) (quad 1831175 1858479 1885801 1913138))) (n (n (quad 1940487 1967845 1995210 2022580) (quad 2049953 2077328 2104704 2132080)) (n (quad 2159456 2186832 2214208 2241584) (quad 2268960 2296336 2323712 2351088)))))) (quadraticTree 7 2378464 27376 0)) (quadraticTree 8 5882592 27376 0)) (quadraticTree 9 12890848 27376 0))
def tailRank_59_28 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15399 17388)))) (n (n (n (quad 19561 21929 24501 27289) (quad 30301 33549 37042 40791)) (n (quad 44805 49096 53672 58545) (quad 63724 69220 75042 81202))) (n (n (quad 87708 94572 101803 109412) (quad 117408 125803 134605 143826)) (n (quad 153475 163563 174099 185095) (quad 196559 208503 220936 233869))))) (n (n (n (n (quad 247311 261274 275766 290799) (quad 306382 322526 339240 356536)) (n (quad 374422 392910 412009 431730) (quad 452082 473077 494723 517032))) (n (n (quad 540013 563677 588033 613093) (quad 638865 665361 692590 720563)) (n (quad 749289 778779 809042 840088) (quad 871927 904568 938020 972292)))) (n (n (n (quad 1007392 1043328 1080108 1117739) (quad 1156228 1195582 1235807 1276909)) (n (quad 1318894 1361767 1405533 1450197) (quad 1495763 1542235 1589617 1637912))) (n (n (quad 1687123 1737253 1788304 1840278) (quad 1893177 1947002 2001754 2057434)) (n (quad 2114042 2171578 2230042 2289434) (quad 2349754 2411002 2473178 2536282)))))) (quadraticTree 7 2600314 64960 928)) (quadraticTree 8 18457978 183744 928)) (quadraticTree 9 95786362 421312 928))
theorem rank_eq_59_28 : buildWUTables 59 28 = (baseRank_59_28, tailRank_59_28) := by
  decide +kernel
private theorem baseStats_59_28 : tailBase 59 28 = (27376, 1125664, 927014, 50204336) := by decide +kernel
private theorem plateStats_59_28 : tailPlate 59 28 = (928, 36308) := by decide +kernel
theorem groupStats_141_59_28 : statsWU 141 59 28 = (104400, 8828064, 3940578, 864656112) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_142_59_28 : statsWU 142 59 28 = (105328, 8959840, 3976886, 883368304) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_143_59_28 : statsWU 143 59 28 = (106256, 9092544, 4013194, 902344976) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_144_59_28 : statsWU 144 59 28 = (107184, 9226176, 4049502, 921587984) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_164_59_28 : statsWU 164 59 28 = (125744, 12093696, 4775662, 1365236944) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_165_59_28 : statsWU 165 59 28 = (126672, 12246816, 4811970, 1390501744) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_175_59_28 : statsWU 175 59 28 = (135952, 13829056, 5175050, 1660350224) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_180_59_28 : statsWU 180 59 28 = (140592, 14654976, 5356590, 1807373264) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_189_59_28 : statsWU 189 59 28 = (148944, 16200096, 5683362, 2093276144) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_190_59_28 : statsWU 190 59 28 = (149872, 16376416, 5719670, 2126776944) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_191_59_28 : statsWU 191 59 28 = (150800, 16553664, 5755978, 2160631312) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_192_59_28 : statsWU 192 59 28 = (151728, 16731840, 5792286, 2194841104) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_193_59_28 : statsWU 193 59 28 = (152656, 16910944, 5828594, 2229408176) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_198_59_28 : statsWU 198 59 28 = (157296, 17820384, 6010134, 2407667696) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_199_59_28 : statsWU 199 59 28 = (158224, 18005056, 6046442, 2444417424) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_200_59_28 : statsWU 200 59 28 = (159152, 18190656, 6082750, 2481537424) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_201_59_28 : statsWU 201 59 28 = (160080, 18377184, 6119058, 2519029552) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_204_59_28 : statsWU 204 59 28 = (162864, 18942336, 6227982, 2633757264) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_207_59_28 : statsWU 207 59 28 = (165648, 19515840, 6336906, 2751900944) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_219_59_28 : statsWU 219 59 28 = (176784, 21893376, 6772602, 3259637584) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_220_59_28 : statsWU 220 59 28 = (177712, 22097536, 6808910, 3304552784) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_221_59_28 : statsWU 221 59 28 = (178640, 22302624, 6845218, 3349877232) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_222_59_28 : statsWU 222 59 28 = (179568, 22508640, 6881526, 3395612784) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)
theorem groupStats_223_59_28 : statsWU 223 59 28 = (180496, 22715584, 6917834, 3441761296) :=
  statsWU_of_cached (by decide) baseStats_59_28 plateStats_59_28 (by decide +kernel)

def baseRank_60_31 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 960 1949 2966) (quad 4939 6967 9048 12078)) (n (quad 15186 18369 22491 26711) (quad 31025 36265 41620 47085))) (n (n (quad 53460 59964 66591 74109) (quad 81767 89558 98218 107026)) (n (quad 115974 125766 135711 145800) (quad 156705 167765 178970 190960)))) (n (n (n (quad 203105 215395 228439 241638) (quad 254982 269049 283271 297638)) (n (quad 312697 327911 343270 359290) (quad 375465 391785 408735 425840))) (n (n (quad 443090 460939 478943 497092) (quad 515809 534681 553698 573252)) (n (quad 592961 612815 633175 653690) (quad 674350 695485 716775 738210))))) (n (n (n (n (quad 760089 782123 804302 826894) (quad 849641 872533 895807 919236)) (n (quad 942810 966735 990815 1015040) (quad 1039585 1064285 1089130 1114264))) (n (n (quad 1139553 1164987 1190679 1216526) (quad 1242518 1268737 1295111 1321630)) (n (quad 1348345 1375215 1402230 1429410) (quad 1456745 1484225 1511840 1539581)))) (n (n (n (quad 1567439 1595405 1623471 1651629) (quad 1679871 1708190 1736579 1765031)) (n (quad 1793540 1822100 1850705 1879350) (quad 1908030 1936740 1965476 1994234))) (n (n (quad 2023010 2051801 2080604 2109416) (quad 2138235 2167059 2195886 2224715)) (n (quad 2253545 2282375 2311205 2340035) (quad 2368865 2397695 2426525 2455355)))))) (quadraticTree 7 2484185 28830 0)) (quadraticTree 8 6174425 28830 0)) (quadraticTree 9 13554905 28830 0))
def tailRank_60_31 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19568 21941 24521 27318) (quad 30342 33604 37114 40882)) (n (quad 44919 49235 53840 58745) (quad 63960 69495 75361 81568))) (n (n (quad 88126 95046 102338 110012) (quad 118079 126549 135432 144739)) (n (quad 154480 164665 175305 186410) (quad 197990 210056 222618 235686))))) (n (n (n (n (quad 249271 263383 278032 293229) (quad 308984 325307 342209 359700)) (n (quad 377790 396490 415810 435760) (quad 456351 477593 499496 522071))) (n (n (quad 545328 569277 593929 619294) (quad 645382 672204 699770 728090)) (n (quad 757175 787035 817680 849121) (quad 881368 914431 948320 983044)))) (n (n (n (quad 1018612 1055033 1092315 1130466) (quad 1169494 1209406 1250209 1291910)) (n (quad 1334515 1378030 1422461 1467813) (quad 1514091 1561300 1609444 1658527))) (n (n (quad 1708553 1759525 1811446 1864319) (quad 1918146 1972929 2028670 2085370)) (n (quad 2143030 2201651 2261233 2321776) (quad 2383280 2445745 2509171 2573558)))))) (quadraticTree 7 2638906 66309 961)) (quadraticTree 8 18937466 189317 961)) (quadraticTree 9 98769658 435333 961))
theorem rank_eq_60_31 : buildWUTables 60 31 = (baseRank_60_31, tailRank_60_31) := by
  decide +kernel
private theorem baseStats_60_31 : tailBase 60 31 = (28830, 1206055, 994790, 54714535) := by decide +kernel
private theorem plateStats_60_31 : tailPlate 60 31 = (961, 38285) := by decide +kernel
theorem groupStats_141_60_31 : statsWU 141 60 31 = (107632, 9125656, 4134160, 894783256) :=
  statsWU_of_cached (by decide) baseStats_60_31 plateStats_60_31 (by decide +kernel)
theorem groupStats_142_60_31 : statsWU 142 60 31 = (108593, 9262118, 4172445, 914160860) :=
  statsWU_of_cached (by decide) baseStats_60_31 plateStats_60_31 (by decide +kernel)
theorem groupStats_143_60_31 : statsWU 143 60 31 = (109554, 9399541, 4210730, 933812349) :=
  statsWU_of_cached (by decide) baseStats_60_31 plateStats_60_31 (by decide +kernel)
theorem groupStats_144_60_31 : statsWU 144 60 31 = (110515, 9537925, 4249015, 953739645) :=
  statsWU_of_cached (by decide) baseStats_60_31 plateStats_60_31 (by decide +kernel)
theorem groupStats_145_60_31 : statsWU 145 60 31 = (111476, 9677270, 4287300, 973944670) :=
  statsWU_of_cached (by decide) baseStats_60_31 plateStats_60_31 (by decide +kernel)
theorem groupStats_167_60_31 : statsWU 167 60 31 = (132618, 12985993, 5129570, 1492610785) :=
  statsWU_of_cached (by decide) baseStats_60_31 plateStats_60_31 (by decide +kernel)
theorem groupStats_168_60_31 : statsWU 168 60 31 = (133579, 13147441, 5167855, 1519734049) :=
  statsWU_of_cached (by decide) baseStats_60_31 plateStats_60_31 (by decide +kernel)

def baseRank_61_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 991 2011 3060) (quad 5096 7187 9333 12459)) (n (quad 15663 18945 23197 27547) (quad 31995 37400 42920 48555))) (n (n (quad 55131 61836 68670 76426) (quad 84322 92358 101294 110378)) (n (quad 119610 129717 139977 150390) (quad 161650 173065 184635 197021)))) (n (n (n (quad 209562 222258 235739 249374) (quad 263165 277709 292407 307261)) (n (quad 322837 338566 354452 371028) (quad 387757 404643 422188 439885))) (n (n (quad 457740 476222 494856 513648) (quad 533036 552575 572273 592535)) (n (quad 612948 633520 654625 675880) (quad 697295 719211 741277 763503))))) (n (n (n (n (quad 786199 809044 832050 855494) (quad 879087 902841 927002 951311)) (n (quad 975782 1000628 1025622 1050778) (quad 1076278 1101925 1127735 1153857))) (n (n (quad 1180126 1206558 1233271 1260130) (quad 1287153 1314425 1341843 1369425)) (n (quad 1397225 1425170 1453280 1481576) (quad 1510017 1538623 1567384 1596290)))) (n (n (n (quad 1625331 1654498 1683782 1713174) (quad 1742666 1772250 1801918 1831663)) (n (quad 1861478 1891356 1921291 1951277) (quad 1981308 2011379 2041485 2071621))) (n (n (quad 2101783 2131967 2162169 2192386) (quad 2222615 2252853 2283098 2313348)) (n (quad 2343601 2373856 2404112 2434368) (quad 2464624 2494880 2525136 2555392)))))) (quadraticTree 7 2585648 30256 0)) (quadraticTree 8 6458416 30256 0)) (quadraticTree 9 14203952 30256 0))
def tailRank_61_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19568 21942 24523 27322) (quad 30349 33615 37130 40905)) (n (quad 44950 49276 53893 58812) (quad 64043 69597 75484 81715))) (n (n (quad 88300 95250 102575 110286) (quad 118393 126907 135838 145197)) (n (quad 154994 165240 175945 187120) (quad 198775 210921 223568 236727))))) (n (n (n (n (quad 250408 264622 279379 294690) (quad 310565 327015 344050 361681)) (n (quad 379918 398772 418253 438372) (quad 459139 480565 502660 525435))) (n (n (quad 548900 573066 597943 623542) (quad 649873 676947 704774 733365)) (n (quad 762730 792880 823825 855576) (quad 888143 921537 955768 990846)))) (n (n (n (quad 1026781 1063582 1101258 1139818) (quad 1179270 1219622 1260882 1303057)) (n (quad 1346154 1390180 1435141 1481043) (quad 1527892 1575693 1624451 1674171))) (n (n (quad 1724857 1776513 1829143 1882750) (quad 1937337 1992907 2049462 2107004)) (n (quad 2165535 2225056 2285568 2347072) (quad 2409568 2473056 2537536 2603008)))))) (quadraticTree 7 2669472 67456 992)) (quadraticTree 8 19366816 194432 992)) (quadraticTree 9 101520288 448384 992))
theorem rank_eq_61_34 : buildWUTables 61 34 = (baseRank_61_34, tailRank_61_34) := by
  decide +kernel
private theorem baseStats_61_34 : tailBase 61 34 = (30256, 1287120, 1061440, 59376160) := by decide +kernel
private theorem plateStats_61_34 : tailPlate 61 34 = (992, 40176) := by decide +kernel
theorem groupStats_253_61_34 : statsWU 253 61 34 = (221712, 31345712, 8815408, 5372854528) :=
  statsWU_of_cached (by decide) baseStats_61_34 plateStats_61_34 (by decide +kernel)
theorem groupStats_254_61_34 : statsWU 254 61 34 = (222704, 31597680, 8855584, 5436854400) :=
  statsWU_of_cached (by decide) baseStats_61_34 plateStats_61_34 (by decide +kernel)
theorem groupStats_255_61_34 : statsWU 255 61 34 = (223696, 31850640, 8895760, 5501359200) :=
  statsWU_of_cached (by decide) baseStats_61_34 plateStats_61_34 (by decide +kernel)
theorem groupStats_256_61_34 : statsWU 256 61 34 = (224688, 32104592, 8935936, 5566370912) :=
  statsWU_of_cached (by decide) baseStats_61_34 plateStats_61_34 (by decide +kernel)

def baseRank_78_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1590 3215 4880) (quad 8126 11444 14835 19799)) (n (quad 24866 30039 36772 43638) (quad 50639 59185 67891 76758))) (n (n (quad 87152 97730 108492 120760) (quad 133233 145910 160069 174451)) (n (quad 189054 205112 221408 237939) (quad 255895 274101 292553 312397)))) (n (n (n (quad 332500 352857 374570 396548) (quad 418785 442339 466162 490247)) (n (quad 515610 541244 567144 594280) (quad 621691 649368 678242 707390))) (n (n (quad 736808 767378 798226 829342) (quad 861571 894076 926853 960698)) (n (quad 994823 1029218 1064642 1100344) (quad 1136320 1173280 1210522 1248036))))) (n (n (n (n (quad 1286495 1325234 1364249 1404164) (quad 1444363 1484836 1526170 1567786)) (n (quad 1609680 1652390 1695386 1738658) (quad 1782707 1827040 1871653 1916998))) (n (n (quad 1962631 2008542 2055146 2102036) (quad 2149208 2197028 2245138 2293528)) (n (quad 2342527 2391814 2441385 2491520) (quad 2541947 2592656 2643890 2695414)))) (n (n (n (quad 2747224 2799514 2852098 2904966) (quad 2958275 3011876 3065765 3120050)) (n (quad 3174631 3229498 3284722 3340240) (quad 3396048 3452168 3508586 3565292))) (n (n (quad 3622271 3679547 3737072 3794869) (quad 3852925 3911229 3969767 4028564)) (n (quad 4087571 4146812 4206275 4265948) (quad 4325819 4385877 4446111 4506510)))))) (n (n (n (n (n (quad 4567064 4627763 4688597 4749557) (quad 4810634 4871819 4933104 4994481)) (n (quad 5055942 5117480 5179088 5240759) (quad 5302487 5364266 5426090 5487954))) (n (n (quad 5549853 5611782 5673737 5735714) (quad 5797709 5859719 5921741 5983772)) (n (quad 6045810 6107853 6169899 6231947) (quad 6293996 6356045 6418094 6480143)))) (quadraticTree 5 6542192 62049 0)) (quadraticTree 6 8527760 62049 0))) (quadraticTree 8 12498896 62049 0)) (quadraticTree 9 28383440 62049 0))
def tailRank_78_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37218 41038)) (n (quad 45142 49544 54255 59290) (quad 64660 70380 76461 82919))) (n (n (quad 89764 97013 104676 112769) (quad 121303 130294 139752 149694)) (n (quad 160130 171076 182543 194547) (quad 207098 220213 233902 248181))))) (n (n (n (n (quad 263061 278558 294682 311450) (quad 328872 346964 365737 385207)) (n (quad 405384 426285 447920 470305) (quad 493451 517374 542084 567598))) (n (n (quad 593926 621084 649083 677939) (quad 707662 738269 769770 802181)) (n (quad 835513 869782 904998 941178) (quad 978332 1016476 1055621 1095783)))) (n (n (n (quad 1136972 1179205 1222492 1266849) (quad 1312287 1358822 1406464 1455230)) (n (quad 1505130 1556180 1608391 1661779) (quad 1716354 1772133 1829126 1887349))) (n (n (quad 1946813 2007533 2069520 2132789) (quad 2197351 2263220 2330408 2398928)) (n (quad 2468792 2540013 2612603 2686574) (quad 2761938 2838706 2916889 2996498)))))) (n (n (n (n (n (quad 3077543 3160034 3243981 3329393) (quad 3416279 3504648 3594508 3685867)) (n (quad 3778733 3873113 3969014 4066443) (quad 4165406 4265909 4367958 4471558))) (n (n (quad 4576714 4683431 4791713 4901564) (quad 5012988 5125988 5240567 5356728)) (n (quad 5474473 5593804 5714723 5837231) (quad 5961329 6087018 6214298 6343169)))) (quadraticTree 5 6473631 132053 1591)) (quadraticTree 6 11488463 182965 1591))) (quadraticTree 8 26405679 284789 1591)) (quadraticTree 9 151241903 692085 1591))
theorem rank_eq_78_36 : buildWUTables 78 36 = (baseRank_78_36, tailRank_78_36) := by
  decide +kernel
private theorem baseStats_78_36 : tailBase 78 36 = (62049, 3385648, 2781401, 200176438) := by decide +kernel
private theorem plateStats_78_36 : tailPlate 78 36 = (1591, 82251) := by decide +kernel
theorem groupStats_203_78_36 : statsWU 203 78 36 = (262515, 31551121, 13145027, 4422625207) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_204_78_36 : statsWU 204 78 36 = (264106, 31875685, 13227278, 4488836263) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_205_78_36 : statsWU 205 78 36 = (265697, 32201840, 13309529, 4555698038) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_206_78_36 : statsWU 206 78 36 = (267288, 32529586, 13391780, 4623213714) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_207_78_36 : statsWU 207 78 36 = (268879, 32858923, 13474031, 4691386473) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_208_78_36 : statsWU 208 78 36 = (270470, 33189851, 13556282, 4760219497) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_209_78_36 : statsWU 209 78 36 = (272061, 33522370, 13638533, 4829715968) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_210_78_36 : statsWU 210 78 36 = (273652, 33856480, 13720784, 4899879068) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_211_78_36 : statsWU 211 78 36 = (275243, 34192181, 13803035, 4970711979) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_247_78_36 : statsWU 247 78 36 = (332519, 47337023, 16764071, 7993634253) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_251_78_36 : statsWU 251 78 36 = (338883, 48924841, 17093075, 8389802799) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_252_78_36 : statsWU 252 78 36 = (340474, 49325773, 17175326, 8490837663) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_253_78_36 : statsWU 253 78 36 = (342065, 49728296, 17257577, 8592675982) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_254_78_36 : statsWU 254 78 36 = (343656, 50132410, 17339828, 8695320938) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_255_78_36 : statsWU 255 78 36 = (345247, 50538115, 17422079, 8798775713) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_256_78_36 : statsWU 256 78 36 = (346838, 50945411, 17504330, 8903043489) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_260_78_36 : statsWU 260 78 36 = (353202, 52590505, 17833334, 9328308243) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_278_78_36 : statsWU 278 78 36 = (381840, 60308446, 19313852, 11409064182) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_279_78_36 : statsWU 279 78 36 = (383431, 60752335, 19396103, 11532909213) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_280_78_36 : statsWU 280 78 36 = (385022, 61197815, 19478354, 11657643613) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_281_78_36 : statsWU 281 78 36 = (386613, 61644886, 19560605, 11783270564) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_282_78_36 : statsWU 282 78 36 = (388204, 62093548, 19642856, 11909793248) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_283_78_36 : statsWU 283 78 36 = (389795, 62543801, 19725107, 12037214847) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_284_78_36 : statsWU 284 78 36 = (391386, 62995645, 19807358, 12165538543) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_285_78_36 : statsWU 285 78 36 = (392977, 63449080, 19889609, 12294767518) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_286_78_36 : statsWU 286 78 36 = (394568, 63904106, 19971860, 12424904954) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_287_78_36 : statsWU 287 78 36 = (396159, 64360723, 20054111, 12555954033) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_288_78_36 : statsWU 288 78 36 = (397750, 64818931, 20136362, 12687917937) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_289_78_36 : statsWU 289 78 36 = (399341, 65278730, 20218613, 12820799848) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)

def baseRank_79_39 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1639 3316 5031) (quad 8381 11804 15300 20424)) (n (quad 25653 30987 37939 45025) (quad 52245 61070 70055 79200))) (n (n (quad 89934 100851 111951 124621) (quad 137494 150570 165194 180038)) (n (quad 195102 211689 228510 245565) (quad 264115 282910 301950 322454)))) (n (n (n (quad 343211 364221 386661 409359) (quad 432315 456664 481273 506142)) (n (quad 532364 558846 585588 613643) (quad 641957 670532 700379 730485))) (n (n (quad 760852 792451 824308 856427) (quad 889737 923305 957135 992116)) (n (quad 1027354 1062855 1099466 1136334) (quad 1173465 1211666 1250123 1288844))))) (n (n (n (n (quad 1328594 1368600 1408870 1450129) (quad 1491643 1533422 1576149 1619131)) (n (quad 1662378 1706533 1750942 1795617) (quad 1841159 1886955 1933017 1979906))) (n (n (quad 2027048 2074457 2122652 2171100) (quad 2219815 2269276 2318989 2368970)) (n (quad 2419656 2470594 2521800 2573671) (quad 2625793 2678184 2731199 2784465)))) (n (n (n (quad 2838000 2892119 2946488 3001127) (quad 3056309 3111741 3167443 3223648)) (n (quad 3280102 3336827 3394014 3451450) (quad 3509157 3567286 3625663 3684312))) (n (n (quad 3743342 3802620 3862170 3922061) (quad 3982199 4042610 4103321 4164279)) (n (quad 4225510 4287001 4348739 4410711) (quad 4472905 4535309 4597911 4660700)))))) (n (n (n (n (n (quad 4723665 4786795 4850080 4913510) (quad 4977075 5040766 5104574 5168490)) (n (quad 5232506 5296614 5360806 5425075) (quad 5489414 5553816 5618275 5682785))) (n (n (quad 5747340 5811935 5876565 5941225) (quad 6005911 6070619 6135345 6200086)) (n (quad 6264839 6329601 6394370 6459144) (quad 6523921 6588700 6653480 6718260)))) (quadraticTree 5 6783040 64780 0)) (quadraticTree 6 8856000 64780 0))) (quadraticTree 8 13001920 64780 0)) (quadraticTree 9 29585600 64780 0))
def tailRank_79_39 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49559 54282 59332) (quad 64723 70468 76581 83075))) (n (n (quad 89964 97261 104980 113134) (quad 121737 130802 140343 150373)) (n (quad 160906 171955 183534 195656) (quad 208335 221584 235417 249847))))) (n (n (n (n (quad 264888 280553 296856 313810) (quad 331429 349726 368715 388409)) (n (quad 408822 429967 451858 474508) (quad 497931 522140 547149 572971))) (n (n (quad 599620 627109 655452 684662) (quad 714753 745738 777631 810445)) (n (quad 844194 878891 914550 951184) (quad 988807 1027432 1067073 1107743)))) (n (n (n (quad 1149456 1192225 1236064 1280986) (quad 1327005 1374134 1422387 1471777)) (n (quad 1522318 1574023 1626906 1680980) (quad 1736259 1792756 1850485 1909459))) (n (n (quad 1969692 2031197 2093988 2158078) (quad 2223481 2290210 2358279 2427701)) (n (quad 2498490 2570659 2644221 2719189) (quad 2795575 2873391 2952649 3033360)))))) (n (n (n (n (n (quad 3115535 3199185 3284320 3370950) (quad 3459085 3548734 3639906 3732610)) (n (quad 3826854 3922646 4019994 4118905) (quad 4219386 4321444 4425085 4530315))) (n (n (quad 4637140 4745565 4855595 4967235) (quad 5080489 5195361 5311855 5429974)) (n (quad 5549721 5671099 5794110 5918756) (quad 6045039 6172960 6302520 6433720)))) (quadraticTree 5 6566560 134480 1640)) (quadraticTree 6 11683360 186960 1640))) (quadraticTree 8 26955040 291920 1640)) (quadraticTree 9 155216160 711760 1640))
theorem rank_eq_79_39 : buildWUTables 79 39 = (baseRank_79_39, tailRank_79_39) := by
  decide +kernel
private theorem baseStats_79_39 : tailBase 79 39 = (64780, 3581760, 2952820, 214532500) := by decide +kernel
private theorem plateStats_79_39 : tailPlate 79 39 = (1640, 86100) := by decide +kernel
theorem groupStats_242_79_39 : statsWU 242 79 39 = (333740, 46749840, 17073220, 7745815940) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_243_79_39 : statsWU 243 79 39 = (335380, 47148360, 17159320, 7842656300) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_244_79_39 : statsWU 244 79 39 = (337020, 47548520, 17245420, 7940295340) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_245_79_39 : statsWU 245 79 39 = (338660, 47950320, 17331520, 8038736340) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_246_79_39 : statsWU 246 79 39 = (340300, 48353760, 17417620, 8137982580) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_247_79_39 : statsWU 247 79 39 = (341940, 48758840, 17503720, 8238037340) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_248_79_39 : statsWU 248 79 39 = (343580, 49165560, 17589820, 8338903900) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_249_79_39 : statsWU 249 79 39 = (345220, 49573920, 17675920, 8440585540) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_250_79_39 : statsWU 250 79 39 = (346860, 49983920, 17762020, 8543085540) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_251_79_39 : statsWU 251 79 39 = (348500, 50395560, 17848120, 8646407180) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_252_79_39 : statsWU 252 79 39 = (350140, 50808840, 17934220, 8750553740) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_253_79_39 : statsWU 253 79 39 = (351780, 51223760, 18020320, 8855528500) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_254_79_39 : statsWU 254 79 39 = (353420, 51640320, 18106420, 8961334740) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_255_79_39 : statsWU 255 79 39 = (355060, 52058520, 18192520, 9067975740) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_256_79_39 : statsWU 256 79 39 = (356700, 52478360, 18278620, 9175454780) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_257_79_39 : statsWU 257 79 39 = (358340, 52899840, 18364720, 9283775140) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_258_79_39 : statsWU 258 79 39 = (359980, 53322960, 18450820, 9392940100) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_259_79_39 : statsWU 259 79 39 = (361620, 53747720, 18536920, 9502952940) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_260_79_39 : statsWU 260 79 39 = (363260, 54174120, 18623020, 9613816940) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_261_79_39 : statsWU 261 79 39 = (364900, 54602160, 18709120, 9725535380) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_262_79_39 : statsWU 262 79 39 = (366540, 55031840, 18795220, 9838111540) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_263_79_39 : statsWU 263 79 39 = (368180, 55463160, 18881320, 9951548700) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_264_79_39 : statsWU 264 79 39 = (369820, 55896120, 18967420, 10065850140) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_265_79_39 : statsWU 265 79 39 = (371460, 56330720, 19053520, 10181019140) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_266_79_39 : statsWU 266 79 39 = (373100, 56766960, 19139620, 10297058980) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_267_79_39 : statsWU 267 79 39 = (374740, 57204840, 19225720, 10413972940) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_268_79_39 : statsWU 268 79 39 = (376380, 57644360, 19311820, 10531764300) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_269_79_39 : statsWU 269 79 39 = (378020, 58085520, 19397920, 10650436340) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_270_79_39 : statsWU 270 79 39 = (379660, 58528320, 19484020, 10769992340) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_271_79_39 : statsWU 271 79 39 = (381300, 58972760, 19570120, 10890435580) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_272_79_39 : statsWU 272 79 39 = (382940, 59418840, 19656220, 11011769340) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_273_79_39 : statsWU 273 79 39 = (384580, 59866560, 19742320, 11133996900) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_274_79_39 : statsWU 274 79 39 = (386220, 60315920, 19828420, 11257121540) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_275_79_39 : statsWU 275 79 39 = (387860, 60766920, 19914520, 11381146540) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_276_79_39 : statsWU 276 79 39 = (389500, 61219560, 20000620, 11506075180) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_277_79_39 : statsWU 277 79 39 = (391140, 61673840, 20086720, 11631910740) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_278_79_39 : statsWU 278 79 39 = (392780, 62129760, 20172820, 11758656500) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_279_79_39 : statsWU 279 79 39 = (394420, 62587320, 20258920, 11886315740) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_280_79_39 : statsWU 280 79 39 = (396060, 63046520, 20345020, 12014891740) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_286_79_39 : statsWU 286 79 39 = (405900, 65836160, 20861620, 12805783380) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)

def baseRank_80_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1680 3399 5156) (quad 8589 12097 15678 20928)) (n (quad 26286 31749 38871 46131) (quad 53525 62565 71770 81135))) (n (n (quad 92130 103314 114681 127659) (quad 140847 154238 169218 184426)) (n (quad 199854 216846 234081 251550) (quad 270555 289815 309320 330330)))) (n (n (n (quad 351604 373131 396129 419397) (quad 442923 467883 493116 518609)) (n (quad 545496 572656 600076 628849) (quad 657895 687201 717819 748710))) (n (n (quad 779861 812283 844978 877933) (quad 912118 946576 981294 1017201)) (n (quad 1053381 1089821 1127409 1165270) (quad 1203391 1242619 1282120 1321881))))) (n (n (n (n (quad 1362708 1403808 1445168 1487553) (quad 1530211 1573129 1617031 1661206)) (n (quad 1705641 1751019 1796670 1842581) (quad 1889394 1936480 1983826 2032033))) (n (n (quad 2080513 2129253 2178813 2228646) (quad 2278739 2329611 2380756 2432161)) (n (quad 2484304 2536720 2589396 2642769) (quad 2696415 2750321 2804883 2859718)))) (n (n (n (quad 2914813 2970523 3026506 3082749) (quad 3139566 3196656 3254006 3311889)) (n (quad 3370045 3428461 3487369 3546550) (quad 3605991 3665883 3726048 3786473))) (n (n (quad 3847308 3908416 3969784 4031521) (quad 4093531 4155801 4218399 4281270)) (n (quad 4344401 4407819 4471510 4535461) (quad 4599659 4664091 4728745 4793609)))))) (n (n (n (n (n (quad 4858671 4923920 4989345 5054935) (quad 5120680 5186570 5252595 5318746)) (n (quad 5385014 5451390 5517866 5584434) (quad 5651086 5717815 5784614 5851476))) (n (n (quad 5918395 5985365 6052380 6119435) (quad 6186525 6253645 6320791 6387959)) (n (quad 6455145 6522346 6589559 6656781) (quad 6724010 6791244 6858481 6925720)))) (quadraticTree 5 6992960 67240 0)) (quadraticTree 6 9144640 67240 0))) (quadraticTree 8 13448000 67240 0)) (quadraticTree 9 30661440 67240 0))
def tailRank_80_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54284 59336) (quad 64730 70479 76597 83098))) (n (n (quad 89995 97302 105033 113201) (quad 121820 130904 140466 150520)) (n (quad 161080 172159 183771 195930) (quad 208649 221942 235823 250305))))) (n (n (n (n (quad 265402 281128 297496 314520) (quad 332214 350591 369665 389450)) (n (quad 409959 431206 453205 475969) (quad 499512 523848 548990 574952))) (n (n (quad 601748 629391 657895 687274) (quad 717541 748710 780795 813809)) (n (quad 847766 882680 918564 955432) (quad 993298 1032175 1072077 1113018)))) (n (n (n (quad 1155011 1198070 1242209 1287441) (quad 1333780 1381240 1429834 1479576)) (n (quad 1530480 1582559 1635827 1690298) (quad 1745985 1802902 1861063 1920481))) (n (n (quad 1981170 2043144 2106416 2171000) (quad 2236910 2304159 2372761 2442730)) (n (quad 2514079 2586822 2660973 2736545) (quad 2813551 2892004 2971916 3053299)))))) (n (n (n (n (n (quad 3136165 3220525 3306390 3393771) (quad 3482678 3573121 3665110 3758654)) (n (quad 3853762 3950443 4048705 4148556) (quad 4250004 4353056 4457719 4564000))) (n (n (quad 4671905 4781440 4892611 5005423) (quad 5119881 5235990 5353754 5473177)) (n (quad 5594263 5717015 5841436 5967529) (quad 6095296 6224739 6355860 6488660)))) (quadraticTree 5 6623140 136161 1681)) (quadraticTree 6 11814068 189953 1681))) (quadraticTree 8 27359956 297537 1681)) (quadraticTree 9 158397268 727873 1681))
theorem rank_eq_80_42 : buildWUTables 80 42 = (baseRank_80_42, tailRank_80_42) := by
  decide +kernel
private theorem baseStats_80_42 : tailBase 80 42 = (67240, 3765440, 3104520, 228414280) := by decide +kernel
private theorem plateStats_80_42 : tailPlate 80 42 = (1681, 89380) := by decide +kernel
theorem groupStats_230_80_42 : statsWU 230 80 42 = (321071, 43109245, 16600900, 6808982955) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_243_80_42 : statsWU 243 80 42 = (342924, 48288406, 17762840, 8036750054) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_244_80_42 : statsWU 244 80 42 = (344605, 48698570, 17852220, 8136830070) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_246_80_42 : statsWU 246 80 42 = (347967, 49523941, 18030980, 8339459491) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_247_80_42 : statsWU 247 80 42 = (349648, 49939148, 18120360, 8442015620) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_248_80_42 : statsWU 248 80 42 = (351329, 50356036, 18209740, 8545403844) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_249_80_42 : statsWU 249 80 42 = (353010, 50774605, 18299120, 8649627525) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_251_80_42 : statsWU 251 80 42 = (356372, 51616786, 18477880, 8860594706) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_252_80_42 : statsWU 252 80 42 = (358053, 52040398, 18567260, 8967344930) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_253_80_42 : statsWU 253 80 42 = (359734, 52465691, 18656640, 9074944059) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_255_80_42 : statsWU 255 80 42 = (363096, 53321320, 18835400, 9292702480) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_256_80_42 : statsWU 256 80 42 = (364777, 53751656, 18924780, 9402868496) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_257_80_42 : statsWU 257 80 42 = (366458, 54183673, 19014160, 9513896865) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_258_80_42 : statsWU 258 80 42 = (368139, 54617371, 19103540, 9625790949) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_259_80_42 : statsWU 259 80 42 = (369820, 55052750, 19192920, 9738554110) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_260_80_42 : statsWU 260 80 42 = (371501, 55489810, 19282300, 9852189710) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_261_80_42 : statsWU 261 80 42 = (373182, 55928551, 19371680, 9966701111) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_262_80_42 : statsWU 262 80 42 = (374863, 56368973, 19461060, 10082091675) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_263_80_42 : statsWU 263 80 42 = (376544, 56811076, 19550440, 10198364764) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_264_80_42 : statsWU 264 80 42 = (378225, 57254860, 19639820, 10315523740) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_265_80_42 : statsWU 265 80 42 = (379906, 57700325, 19729200, 10433571965) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_266_80_42 : statsWU 266 80 42 = (381587, 58147471, 19818580, 10552512801) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_267_80_42 : statsWU 267 80 42 = (383268, 58596298, 19907960, 10672349610) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_268_80_42 : statsWU 268 80 42 = (384949, 59046806, 19997340, 10793085754) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_269_80_42 : statsWU 269 80 42 = (386630, 59498995, 20086720, 10914724595) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_270_80_42 : statsWU 270 80 42 = (388311, 59952865, 20176100, 11037269495) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_271_80_42 : statsWU 271 80 42 = (389992, 60408416, 20265480, 11160723816) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_272_80_42 : statsWU 272 80 42 = (391673, 60865648, 20354860, 11285090920) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_273_80_42 : statsWU 273 80 42 = (393354, 61324561, 20444240, 11410374169) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_274_80_42 : statsWU 274 80 42 = (395035, 61785155, 20533620, 11536576925) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_275_80_42 : statsWU 275 80 42 = (396716, 62247430, 20623000, 11663702550) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_276_80_42 : statsWU 276 80 42 = (398397, 62711386, 20712380, 11791754406) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_277_80_42 : statsWU 277 80 42 = (400078, 63177023, 20801760, 11920735855) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_278_80_42 : statsWU 278 80 42 = (401759, 63644341, 20891140, 12050650259) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_279_80_42 : statsWU 279 80 42 = (403440, 64113340, 20980520, 12181500980) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_280_80_42 : statsWU 280 80 42 = (405121, 64584020, 21069900, 12313291380) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_281_80_42 : statsWU 281 80 42 = (406802, 65056381, 21159280, 12446024821) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)

def baseRank_97_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2429 4901 7424) (quad 12364 17395 22518 30050)) (n (quad 37712 45510 55701 66063) (quad 76598 89511 102630 115959))) (n (n (quad 131646 147573 163743 182249) (quad 201026 220076 241437 263097)) (n (quad 285057 309300 333867 358758) (quad 385901 413390 441224 471276)))) (n (n (n (quad 501693 532473 565434 598776) (quad 632496 668357 704612 741257)) (n (quad 780000 819147 858693 900291) (quad 942300 984714 1029132 1073966))) (n (n (quad 1119211 1166410 1214031 1262066) (quad 1312007 1362372 1413157 1465795)) (n (quad 1518863 1572351 1627644 1683366) (quad 1739514 1797411 1855743 1914498))))) (n (n (n (n (quad 1974954 2035842 2097159 2160120) (quad 2223519 2287344 2352765 2418621)) (n (quad 2484909 2552736 2621004 2689701) (quad 2759889 2830515 2901576 2974071))) (n (n (quad 3047010 3120381 3195138 3270336) (quad 3345972 3422937 3500349 3578196)) (n (quad 3657324 3736896 3816909 3898146) (quad 3979833 4061958 4145259 4229007)))) (n (n (n (quad 4313199 4398510 4484274 4570479) (quad 4657755 4745481 4833654 4922841)) (n (quad 5012484 5102571 5193624 5285130) (quad 5377086 5469951 5563275 5657046))) (n (n (quad 5751678 5846766 5942307 6038652) (quad 6135459 6232716 6330729 6429201)) (n (quad 6528129 6627756 6727848 6828393) (quad 6929589 7031247 7133364 7236075)))))) (n (n (n (n (n (quad 7339254 7442889 7547070 7651716) (quad 7756824 7862421 7968489 8075016)) (n (quad 8181984 8289421 8397269 8505556) (quad 8614265 8723383 8832893 8942824))) (n (n (quad 9053117 9163801 9274860 9386280) (quad 9498045 9610185 9722640 9835440)) (n (quad 9948570 10062015 10175761 10289794) (quad 10404100 10518666 10633479 10748526)))) (n (n (n (quad 10863795 10979274 11094951 11210815) (quad 11326855 11443060 11559420 11675925)) (n (quad 11792565 11909331 12026214 12143205) (quad 12260296 12377479 12494746 12612090))) (n (n (quad 12729504 12846981 12964515 13082100) (quad 13199730 13317400 13435105 13552840)) (n (quad 13670601 13788384 13906185 14024001) (quad 14141829 14259666 14377510 14495359))))) (n (n (n (n (quad 14613211 14731065 14848920 14966775) (quad 15084630 15202485 15320340 15438195)) (n (quad 15556050 15673905 15791760 15909615) (quad 16027470 16145325 16263180 16381035))) (quadraticTree 4 16498890 117855 0)) (quadraticTree 5 18384570 117855 0)))) (quadraticTree 8 22155930 117855 0)) (quadraticTree 9 52326810 117855 0))
def tailRank_97_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76635 83161))) (n (n (quad 90092 97445 105234 113476) (quad 122185 131379 141071 151280)) (n (quad 162019 173307 185157 197589) (quad 210615 224256 238524 253440))))) (n (n (n (n (quad 269016 285273 302223 319887) (quad 338277 357414 377310 397986)) (n (quad 419454 441735 464841 488793) (quad 513603 539292 565872 593364))) (n (n (quad 621780 651141 681459 712755) (quad 745041 778338 812658 848022)) (n (quad 884442 921939 960525 1000221) (quad 1041039 1083000 1126116 1170408)))) (n (n (n (quad 1215888 1262577 1310487 1359639) (quad 1410045 1461726 1514694 1568970)) (n (quad 1624566 1681503 1739793 1799457) (quad 1860507 1922964 1986840 2052156))) (n (n (quad 2118924 2187165 2256891 2328123) (quad 2400873 2475162 2551002 2628414)) (n (quad 2707410 2788011 2870229 2954085) (quad 3039591 3126768 3215628 3306192)))))) (n (n (n (n (n (quad 3398472 3492489 3588255 3685791) (quad 3785109 3886230 3989166 4093938)) (n (quad 4200558 4309046 4419415 4531684) (quad 4645866 4761980 4880039 5000061))) (n (n (quad 5122060 5246053 5372054 5500080) (quad 5630145 5762265 5896455 6032730)) (n (quad 6171105 6311595 6454214 6598976) (quad 6745895 6894984 7046256 7199724)))) (n (n (n (quad 7355400 7513296 7673424 7835795) (quad 8000420 8167310 8336475 8507925)) (n (quad 8681670 8857719 9036081 9216765) (quad 9399779 9585131 9772829 9962880))) (n (n (quad 10155291 10350069 10547220 10746750) (quad 10948665 11152970 11359670 11568770)) (n (quad 11780274 11994186 12210510 12429249) (quad 12650406 12873984 13099985 13328411))))) (n (n (n (n (quad 13559264 13792545 14028255 14266395) (quad 14506965 14749965 14995395 15243255)) (n (quad 15493545 15746265 16001415 16258995) (quad 16519005 16781445 17046315 17313615))) (quadraticTree 4 17583345 272160 2430)) (quadraticTree 5 22229505 311040 2430)))) (quadraticTree 8 33388065 388800 2430)) (quadraticTree 9 212236065 1010880 2430))
theorem rank_eq_97_44 : buildWUTables 97 44 = (baseRank_97_44, tailRank_97_44) := by
  decide +kernel
private theorem baseStats_97_44 : tailBase 97 44 = (117855, 8014950, 6572400, 590295600) := by decide +kernel
private theorem plateStats_97_44 : tailPlate 97 44 = (2430, 156135) := by decide +kernel
theorem groupStats_316_97_44 : statsWU 316 97 44 = (652455, 118409850, 40922100, 25543017900) :=
  statsWU_of_cached (by decide) baseStats_97_44 plateStats_97_44 (by decide +kernel)
theorem groupStats_317_97_44 : statsWU 317 97 44 = (654885, 119180160, 41078235, 25787206170) :=
  statsWU_of_cached (by decide) baseStats_97_44 plateStats_97_44 (by decide +kernel)
theorem groupStats_336_97_44 : statsWU 336 97 44 = (701055, 134277750, 44044800, 30725503200) :=
  statsWU_of_cached (by decide) baseStats_97_44 plateStats_97_44 (by decide +kernel)

def baseRank_98_47 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2495 5036 7626) (quad 12704 17874 23137 30880)) (n (quad 38757 46769 57250 67904) (quad 78732 92015 105507 119209))) (n (n (quad 135349 151731 168356 187399) (quad 206714 226302 248285 270567)) (n (quad 293149 318100 343374 368972) (quad 396910 425192 453819 484754)))) (n (n (n (quad 516051 547711 581644 615954) (quad 650642 687565 724877 762579)) (n (quad 802475 842769 883462 926305) (quad 969552 1013204 1058959 1105121))) (n (n (quad 1151691 1200315 1249347 1298790) (quad 1350236 1402092 1454359 1508580)) (n (quad 1563209 1618252 1675196 1732550) (quad 1790317 1849936 1909963 1970406))))) (n (n (n (n (quad 2032648 2095300 2158367 2223184) (quad 2288409 2354052 2421392 2489142)) (n (quad 2557309 2627124 2697347 2767990) (quad 2840228 2912876 2985943 3060556))) (n (n (quad 3135577 3211020 3287956 3365302) (quad 3443069 3522280 3601899 3681942)) (n (quad 3763376 3845220 3927487 4011096) (quad 4095113 4179556 4265288 4351430)))) (n (n (n (quad 4437997 4525804 4614019 4702662) (quad 4792492 4882732 4973399 5065204)) (n (quad 5157417 5250060 5343788 5437926) (quad 5532493 5628096 5724107 5820550))) (n (n (quad 5917976 6015812 6114079 6213280) (quad 6312889 6412932 6513856 6615190)) (n (quad 6716957 6819556 6922563 7026006) (quad 7130228 7234860 7339927 7445724)))))) (n (n (n (n (n (quad 7551929 7658572 7765892 7873622) (quad 7981789 8090584 8199787 8309430)) (n (quad 8419648 8530276 8641343 8752936) (quad 8864937 8977380 9090296 9203622))) (n (n (quad 9317389 9431580 9546180 9661172) (quad 9776588 9892364 10008532 10125076)) (n (quad 10241980 10359229 10476808 10594702) (quad 10712897 10831379 10950134 11069149)))) (n (n (n (quad 11188411 11307907 11427625 11547553) (quad 11667679 11787992 11908481 12029135)) (n (quad 12149944 12270898 12391987 12513202) (quad 12634534 12755974 12877514 12999146))) (n (n (quad 13120862 13242655 13364518 13486444) (quad 13608427 13730461 13852540 13974659)) (n (quad 14096813 14218997 14341207 14463439) (quad 14585689 14707954 14830231 14952517))))) (n (n (n (n (quad 15074810 15197108 15319409 15441712) (quad 15564016 15686320 15808624 15930928)) (n (quad 16053232 16175536 16297840 16420144) (quad 16542448 16664752 16787056 16909360))) (quadraticTree 4 17031664 122304 0)) (quadraticTree 5 18988528 122304 0)))) (quadraticTree 8 22902256 122304 0)) (quadraticTree 9 54212080 122304 0))
def tailRank_98_47 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97460 105261 113518) (quad 122249 131469 141196 151445)) (n (quad 162235 173580 185499 198007) (quad 211122 224859 239237 254270))))) (n (n (n (n (quad 269977 286373 303476 321301) (quad 339867 359188 379283 400167)) (n (quad 421858 444371 467725 491934) (quad 517017 542989 569868 597669))) (n (n (quad 626411 656108 686779 718439) (quad 751106 784795 819525 855310)) (n (quad 892169 930117 969172 1009349) (quad 1050667 1093140 1136787 1181623)))) (n (n (n (quad 1227666 1274931 1323437 1373198) (quad 1424233 1476557 1530188 1585141)) (n (quad 1641435 1699084 1758107 1818519) (quad 1880338 1943579 2008261 2074398))) (n (n (quad 2142009 2211109 2281716 2353845) (quad 2427515 2502740 2579539 2657927)) (n (quad 2737922 2819539 2902797 2987710) (quad 3074297 3162573 3252556 3344261)))))) (n (n (n (n (n (quad 3437707 3532908 3629883 3728647) (quad 3829218 3931611 4035845 4141934)) (n (quad 4249897 4359749 4471508 4585189) (quad 4700811 4818388 4937939 5059479))) (n (n (quad 5183026 5308595 5436204 5565868) (quad 5697604 5831428 5967356 6105404)) (n (quad 6245588 6387923 6532424 6679106) (quad 6827983 6979069 7132378 7287923)))) (n (n (n (quad 7445717 7605773 7768103 7932719) (quad 8099633 8268856 8440399 8614273)) (n (quad 8790488 8969054 9149981 9333278) (quad 9518954 9707018 9897478 10090342))) (n (n (quad 10285618 10483313 10683434 10885988) (quad 11090981 11298419 11508308 11720653)) (n (quad 11935459 12152731 12372473 12594689) (quad 12819383 13046558 13276217 13508363))))) (n (n (n (n (quad 13742998 13980124 14219743 14461856) (quad 14706464 14953568 15203168 15455264)) (n (quad 15709856 15966944 16226528 16488608) (quad 16753184 17020256 17289824 17561888))) (quadraticTree 4 17836448 277056 2496)) (quadraticTree 5 22568864 316992 2496)))) (quadraticTree 8 33950624 396864 2496)) (quadraticTree 9 217017248 1035840 2496))
theorem rank_eq_98_47 : buildWUTables 98 47 = (baseRank_98_47, tailRank_98_47) := by
  decide +kernel
private theorem baseStats_98_47 : tailBase 98 47 = (122304, 8407568, 6923016, 625718288) := by decide +kernel
private theorem plateStats_98_47 : tailPlate 98 47 = (2496, 162536) := by decide +kernel
theorem groupStats_246_98_47 : statsWU 246 98 47 = (494208, 72375056, 31140880, 12316148624) :=
  statsWU_of_cached (by decide) baseStats_98_47 plateStats_98_47 (by decide +kernel)

def baseRank_138_69 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4899 9866 14900) (quad 24829 34891 45084 60165)) (n (quad 75441 90909 111255 131855) (quad 152705 178420 204445 230775))) (n (n (quad 261954 293496 325395 362124) (quad 399266 436814 479170 521986)) (n (quad 565254 613305 661860 710910) (quad 764715 819065 873950 933559)))) (n (n (n (quad 993751 1054515 1119969 1186041) (quad 1252719 1324050 1396031 1468649)) (n (quad 1545880 1623790 1702365 1785510) (quad 1869360 1953900 2042964 2132756))) (n (n (quad 2223260 2318239 2413966 2510424) (quad 2611305 2712951 2815344 2922105)) (n (quad 3029645 3137945 3250555 3363955) (quad 3478125 3596544 3715761 3835755))))) (n (n (n (n (quad 3959934 4084916 4210679 4340560) (quad 4471246 4602714 4738230 4874551)) (n (quad 5011654 5152735 5294621 5437289) (quad 5583865 5731246 5879409 6031410))) (n (n (quad 6184216 6337804 6495160 6653321) (quad 6812264 6974905 7138351 7302579)) (n (quad 7470435 7639096 7808539 7981540) (quad 8155346 8329934 8508010 8686891)))) (n (n (n (quad 8866554 9049635 9233521 9418189) (quad 9606205 9795026 9984629 10177510)) (n (quad 10371196 10565664 10763340 10961821) (quad 11161084 11363485 11566691 11770679))) (n (n (quad 11977735 12185596 12394239 12605880) (quad 12818326 13031554 13247710 13464671)) (n (quad 13682414 13903015 14124421 14346609) (quad 14571585 14797366 15023929 15253210)))))) (n (n (n (n (n (quad 15483296 15714164 15947680 16182001) (quad 16417104 16654785 16893271 17132539)) (n (quad 17374315 17616896 17860259 18106060) (quad 18352666 18600054 18849810 19100371))) (n (n (quad 19351714 19605355 19859801 20115029) (quad 20372485 20630746 20889789 21150990)) (n (quad 21412996 21675784 21940660 22206341) (quad 22472804 22741285 23010571 23280639)))) (n (n (n (quad 23552655 23825476 24099079 24374560) (quad 24650846 24927914 25206790 25486471)) (n (quad 25766934 26049135 26332141 26615929) (quad 26901385 27187646 27474689 27763330))) (n (n (quad 28052776 28343004 28634760 28927321) (quad 29220664 29515465 29811071 30107459)) (n (quad 30405235 30703816 31003179 31303860) (quad 31605346 31907614 32211130 32515451))))) (n (n (n (n (quad 32820554 33126835 33433921 33741789) (quad 34050765 34360546 34671109 34982710)) (n (quad 35295116 35608304 35922460 36237421) (quad 36553164 36869805 37187251 37505479))) (n (n (quad 37824535 38144396 38465039 38786441) (quad 39108580 39431434 39754981 40079200)) (n (quad 40404070 40729570 41055680 41382380) (quad 41709650 42037471 42365824 42694690)))) (n (n (n (quad 43024051 43353889 43684186 44014925) (quad 44346089 44677661 45009625 45341965)) (n (quad 45674665 46007710 46341085 46674775) (quad 47008766 47343044 47677595 48012406))) (n (n (quad 48347464 48682756 49018270 49353994) (quad 49689916 50026025 50362310 50698760)) (n (quad 51035365 51372115 51709000 52046011) (quad 52383139 52720375 53057711 53395139))))))) (n (n (n (n (n (n (quad 53732651 54070240 54407899 54745621) (quad 55083400 55421230 55759105 56097020)) (n (quad 56434970 56772950 57110956 57448984) (quad 57787030 58125091 58463164 58801246))) (n (n (quad 59139335 59477429 59815526 60153625) (quad 60491725 60829825 61167925 61506025)) (n (quad 61844125 62182225 62520325 62858425) (quad 63196525 63534625 63872725 64210825)))) (quadraticTree 5 64548925 338100 0)) (quadraticTree 6 75368125 338100 0)) (quadraticTree 7 97006525 338100 0))) (quadraticTree 9 140283325 338100 0))
def tailRank_138_69 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287914 305371 323610) (quad 342654 362526 383250 404849)) (n (quad 427346 450765 475129 500461) (quad 526785 554124 582501 611940))) (n (n (quad 642464 674096 706860 740779) (quad 775876 812175 849699 888471)) (n (quad 928515 969854 1012511 1056510) (quad 1101874 1148626 1196790 1246389)))) (n (n (n (quad 1297446 1349985 1404029 1459601) (quad 1516725 1575424 1635721 1697640)) (n (quad 1761204 1826436 1893360 1961999) (quad 2032376 2104515 2178439 2254171))) (n (n (quad 2331735 2411154 2492451 2575650) (quad 2660774 2747846 2836890 2927929)) (n (quad 3020986 3116085 3213249 3312501) (quad 3413865 3517364 3623021 3730860)))))) (n (n (n (n (n (quad 3840904 3953176 4067700 4184499) (quad 4303596 4425015 4548779 4674911)) (n (quad 4803435 4934374 5067751 5203590) (quad 5341914 5482746 5626110 5772029))) (n (n (quad 5920526 6071625 6225349 6381721) (quad 6540765 6702504 6866961 7034160)) (n (quad 7204124 7376876 7552440 7730839) (quad 7912096 8096235 8283279 8473251)))) (n (n (n (quad 8666175 8862074 9060971 9262890) (quad 9467854 9675886 9887010 10101249)) (n (quad 10318626 10539165 10762889 10989821) (quad 11219985 11453404 11690101 11930100))) (n (n (quad 12173424 12420096 12670140 12923579) (quad 13180436 13440735 13704499 13971751)) (n (quad 14242515 14516814 14794671 15076110) (quad 15361154 15649826 15942150 16238149))))) (n (n (n (n (quad 16537846 16841265 17148429 17459361) (quad 17774085 18092624 18415001 18741240)) (n (quad 19071364 19405396 19743360 20085279) (quad 20431176 20781075 21134999 21492971))) (n (n (quad 21855015 22221154 22591411 22965809) (quad 23344370 23727116 24114069 24505250)) (n (quad 24900680 25300380 25704370 26112670) (quad 26525300 26942279 27363626 27789360)))) (n (n (n (quad 28219499 28654061 29093064 29536525) (quad 29984461 30436889 30893825 31355285)) (n (quad 31821285 32291840 32766965 33246675) (quad 33730984 34219906 34713455 35211644))) (n (n (quad 35714486 36221994 36734180 37251056) (quad 37772634 38298925 38829940 39365690)) (n (quad 39906185 40451435 41001450 41556239) (quad 42115811 42680175 43249339 43823311))))))) (n (n (n (n (n (n (quad 44402099 44985710 45574151 46167429) (quad 46765550 47368520 47976345 48589030)) (n (quad 49206580 49829000 50456294 51088466) (quad 51725520 52367459 53014286 53666004))) (n (n (quad 54322615 54984121 55650524 56321825) (quad 56998025 57679125 58365125 59056025)) (n (quad 59751825 60452525 61158125 61868625) (quad 62584025 63304325 64029525 64759625)))) (quadraticTree 5 65494625 739900 4900)) (quadraticTree 6 91601825 896700 4900)) (quadraticTree 7 158869025 1210300 4900))) (quadraticTree 9 353614625 1837500 4900))
theorem rank_eq_138_69 : buildWUTables 138 69 = (baseRank_138_69, tailRank_138_69) := by
  decide +kernel
private theorem baseStats_138_69 : tailBase 138 69 = (338100, 32823875, 27048805, 3446957675) := by decide +kernel
private theorem plateStats_138_69 : tailPlate 138 69 = (4900, 449995) := by decide +kernel
theorem groupStats_425_138_69 : statsWU 425 138 69 = (1749300, 430076675, 156647365, 125027717675) :=
  statsWU_of_cached (by decide) baseStats_138_69 plateStats_138_69 (by decide +kernel)
theorem groupStats_426_138_69 : statsWU 426 138 69 = (1754200, 432164075, 157097360, 125916950075) :=
  statsWU_of_cached (by decide) baseStats_138_69 plateStats_138_69 (by decide +kernel)
theorem groupStats_457_138_69 : statsWU 457 138 69 = (1906100, 499303875, 171047205, 155604893675) :=
  statsWU_of_cached (by decide) baseStats_138_69 plateStats_138_69 (by decide +kernel)

end Koala7000.Anchor25QCert
