import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_58_26 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 890 1805 2750) (quad 4576 6454 8385 11189)) (n (quad 14066 17019 20832 24738) (quad 28739 33585 38541 43608))) (n (n (quad 49502 55520 61662 68610) (quad 75693 82910 90909 99051)) (n (quad 107334 116372 125558 134889) (quad 144946 155154 165511 176563)))) (n (n (n (quad 187770 199127 211150 223328) (quad 235660 248624 261747 275022)) (n (quad 288900 302935 317126 331885) (quad 346805 361879 377492 393264))) (n (n (quad 409194 425628 442225 458978) (quad 476206 493595 511144 529133)) (n (quad 547287 565599 584322 603208) (quad 622256 641680 661271 681022))))) (n (n (n (n (quad 701120 721383 741810 762549) (quad 783457 804527 825880 847400)) (n (quad 869086 891020 913125 935394) (quad 957882 980539 1003364 1026373))) (n (n (quad 1049555 1072903 1096406 1120081) (quad 1143893 1167859 1191969 1216215)) (n (quad 1240587 1265103 1289727 1314477) (quad 1339344 1364319 1389394 1414561)))) (n (n (n (quad 1439812 1465140 1490538 1515999) (quad 1541517 1567086 1592700 1618354)) (n (quad 1644043 1669762 1695507 1721274) (quad 1747059 1772859 1798671 1824492))) (n (n (quad 1850320 1876153 1901989 1927827) (quad 1953666 1979505 2005344 2031183)) (n (quad 2057022 2082861 2108700 2134539) (quad 2160378 2186217 2212056 2237895)))))) (quadraticTree 7 2263734 25839 0)) (quadraticTree 8 5571126 25839 0)) (quadraticTree 9 12185910 25839 0))
def tailRank_58_26 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11934 13582 15392 17375)))) (n (n (n (quad 19539 21895 24451 27219) (quad 30206 33425 36883 40593)) (n (quad 44562 48803 53323 58135) (quad 63246 68669 74411 80485))) (n (n (quad 86898 93663 100787 108283) (quad 116158 124425 133091 142169)) (n (quad 151666 161595 171963 182783) (quad 194062 205813 218043 230765))))) (n (n (n (n (quad 243986 257719 271971 286755) (quad 302078 317953 334387 351393)) (n (quad 368978 387155 405931 425319) (quad 445326 465965 487243 509173))) (n (n (quad 531762 555023 578963 603594) (quad 628924 654964 681722 709209)) (n (quad 737433 766404 796131 826623) (quad 857889 889938 922778 956417)))) (n (n (n (quad 990863 1026123 1062204 1099113) (quad 1136856 1175439 1214868 1255148)) (n (quad 1296284 1338281 1381143 1424874) (quad 1469478 1514958 1561317 1608558))) (n (n (quad 1656683 1705694 1755593 1806381) (quad 1858059 1910628 1964088 2018439)) (n (quad 2073681 2129814 2186838 2244753) (quad 2303559 2363256 2423844 2485323)))))) (quadraticTree 7 2547693 63261 891)) (quadraticTree 8 17887149 177309 891)) (quadraticTree 9 92360493 405405 891))
theorem rank_eq_58_26 : buildWUTables 58 26 = (baseRank_58_26, tailRank_58_26) := by
  decide +kernel
private theorem baseStats_58_26 : tailBase 58 26 = (25839, 1043658, 855396, 45742158) := by decide +kernel
private theorem plateStats_58_26 : tailPlate 58 26 = (891, 34146) := by decide +kernel
theorem groupStats_152_58_26 : statsWU 152 58 26 = (110484, 9931383, 4099266, 1042606323) :=
  statsWU_of_cached (by decide) baseStats_58_26 plateStats_58_26 (by decide +kernel)
theorem groupStats_153_58_26 : statsWU 153 58 26 = (111375, 10067706, 4133412, 1063463742) :=
  statsWU_of_cached (by decide) baseStats_58_26 plateStats_58_26 (by decide +kernel)
theorem groupStats_154_58_26 : statsWU 154 58 26 = (112266, 10204920, 4167558, 1084594698) :=
  statsWU_of_cached (by decide) baseStats_58_26 plateStats_58_26 (by decide +kernel)
theorem groupStats_155_58_26 : statsWU 155 58 26 = (113157, 10343025, 4201704, 1106000973) :=
  statsWU_of_cached (by decide) baseStats_58_26 plateStats_58_26 (by decide +kernel)
theorem groupStats_160_58_26 : statsWU 160 58 26 = (117612, 11046915, 4372434, 1217224503) :=
  statsWU_of_cached (by decide) baseStats_58_26 plateStats_58_26 (by decide +kernel)
theorem groupStats_161_58_26 : statsWU 161 58 26 = (118503, 11190366, 4406580, 1240320114) :=
  statsWU_of_cached (by decide) baseStats_58_26 plateStats_58_26 (by decide +kernel)
theorem groupStats_170_58_26 : statsWU 170 58 26 = (126522, 12521520, 4713894, 1461345138) :=
  statsWU_of_cached (by decide) baseStats_58_26 plateStats_58_26 (by decide +kernel)
theorem groupStats_176_58_26 : statsWU 176 58 26 = (131868, 13449051, 4918770, 1622287359) :=
  statsWU_of_cached (by decide) baseStats_58_26 plateStats_58_26 (by decide +kernel)
theorem groupStats_177_58_26 : statsWU 177 58 26 = (132759, 13606758, 4952916, 1650201498) :=
  statsWU_of_cached (by decide) baseStats_58_26 plateStats_58_26 (by decide +kernel)
theorem groupStats_178_58_26 : statsWU 178 58 26 = (133650, 13765356, 4987062, 1678431942) :=
  statsWU_of_cached (by decide) baseStats_58_26 plateStats_58_26 (by decide +kernel)
theorem groupStats_179_58_26 : statsWU 179 58 26 = (134541, 13924845, 5021208, 1706980473) :=
  statsWU_of_cached (by decide) baseStats_58_26 plateStats_58_26 (by decide +kernel)
theorem groupStats_211_58_26 : statsWU 211 58 26 = (163053, 19498941, 6113880, 2799146889) :=
  statsWU_of_cached (by decide) baseStats_58_26 plateStats_58_26 (by decide +kernel)
theorem groupStats_212_58_26 : statsWU 212 58 26 = (163944, 19687833, 6148026, 2839191993) :=
  statsWU_of_cached (by decide) baseStats_58_26 plateStats_58_26 (by decide +kernel)
theorem groupStats_213_58_26 : statsWU 213 58 26 = (164835, 19877616, 6182172, 2879615772) :=
  statsWU_of_cached (by decide) baseStats_58_26 plateStats_58_26 (by decide +kernel)
theorem groupStats_222_58_26 : statsWU 222 58 26 = (172854, 21625758, 6489486, 3260764188) :=
  statsWU_of_cached (by decide) baseStats_58_26 plateStats_58_26 (by decide +kernel)
theorem groupStats_223_58_26 : statsWU 223 58 26 = (173745, 21824451, 6523632, 3305072727) :=
  statsWU_of_cached (by decide) baseStats_58_26 plateStats_58_26 (by decide +kernel)
theorem groupStats_224_58_26 : statsWU 224 58 26 = (174636, 22024035, 6557778, 3349779543) :=
  statsWU_of_cached (by decide) baseStats_58_26 plateStats_58_26 (by decide +kernel)
theorem groupStats_225_58_26 : statsWU 225 58 26 = (175527, 22224510, 6591924, 3394886418) :=
  statsWU_of_cached (by decide) baseStats_58_26 plateStats_58_26 (by decide +kernel)

def baseRank_59_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 929 1886 2871) (quad 4781 6744 8760 11694)) (n (quad 14703 17787 21779 25865) (quad 30045 35120 40305 45600))) (n (n (quad 51774 58071 64491 71771) (quad 79184 86730 95114 103638)) (n (quad 112302 121779 131400 141165) (quad 151715 162410 173250 184845)))) (n (n (n (quad 196584 208469 221078 233831) (quad 246730 260323 274059 287942)) (n (quad 302488 317177 332013 347482) (quad 363093 378852 395213 411716))) (n (n (quad 428367 445590 462954 480467) (quad 498521 516716 535060 553915)) (n (quad 572910 592055 611680 631445) (quad 651360 671725 692229 712884))))) (n (n (n (n (quad 733958 755171 776535 798288) (quad 820179 842222 864623 887162)) (n (quad 909853 932872 956028 979337) (quad 1002943 1026686 1050582 1074745))) (n (n (quad 1099044 1123497 1148186 1173011) (quad 1197990 1223175 1248495 1273970)) (n (quad 1299620 1325405 1351345 1377430) (quad 1403650 1429996 1456459 1483030)))) (n (n (n (quad 1509701 1536464 1563311 1590235) (quad 1617229 1644286 1671400 1698565)) (n (quad 1725775 1753025 1780310 1807625) (quad 1834966 1862329 1889710 1917106))) (n (n (quad 1944514 1971931 1999355 2026784) (quad 2054216 2081650 2109085 2136520)) (n (quad 2163955 2191390 2218825 2246260) (quad 2273695 2301130 2328565 2356000)))))) (quadraticTree 7 2383435 27435 0)) (quadraticTree 8 5895115 27435 0)) (quadraticTree 9 12918475 27435 0))
def tailRank_59_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17390)))) (n (n (n (quad 19566 21937 24514 27307) (quad 30326 33581 37083 40841)) (n (quad 44866 49168 53757 58643) (quad 63837 69348 75187 81364))) (n (n (quad 87889 94772 102024 109654) (quad 117673 126091 134918 144164)) (n (quad 153840 163955 174520 185545) (quad 197040 209015 221481 234447))))) (n (n (n (n (quad 247924 261922 276451 291521) (quad 307143 323326 340081 357418)) (n (quad 375347 393878 413022 432788) (quad 453187 474229 495924 518282))) (n (n (quad 541314 565029 589438 614551) (quad 640378 666929 694215 722245)) (n (quad 751030 780580 810905 842015) (quad 873920 906629 940151 974495)))) (n (n (n (quad 1009669 1045681 1082539 1120250) (quad 1158821 1198259 1238570 1279760)) (n (quad 1321835 1364800 1408660 1453420) (quad 1499084 1545656 1593140 1641539))) (n (n (quad 1690856 1741094 1792255 1844341) (quad 1897354 1951295 2006165 2061965)) (n (quad 2118695 2176355 2234945 2294465) (quad 2354915 2416295 2478605 2541845)))))) (quadraticTree 7 2606015 65100 930)) (quadraticTree 8 18497855 184140 930)) (quadraticTree 9 95992895 422220 930))
theorem rank_eq_59_29 : buildWUTables 59 29 = (baseRank_59_29, tailRank_59_29) := by
  decide +kernel
private theorem baseStats_59_29 : tailBase 59 29 = (27435, 1128245, 930465, 50321525) := by decide +kernel
private theorem plateStats_59_29 : tailPlate 59 29 = (930, 36425) := by decide +kernel
theorem groupStats_141_59_29 : statsWU 141 59 29 = (104625, 8847245, 3953740, 866528585) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_142_59_29 : statsWU 142 59 29 = (105555, 8979305, 3990165, 885281105) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_143_59_29 : statsWU 143 59 29 = (106485, 9112295, 4026590, 904298675) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_144_59_29 : statsWU 144 59 29 = (107415, 9246215, 4063015, 923583155) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_164_59_29 : statsWU 164 59 29 = (126015, 12119915, 4791515, 1368188255) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_165_59_29 : statsWU 165 59 29 = (126945, 12273365, 4827940, 1393507505) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_175_59_29 : statsWU 175 59 29 = (136245, 13859015, 5192190, 1663937555) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_180_59_29 : statsWU 180 59 29 = (140895, 14686715, 5374315, 1811277455) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_189_59_29 : statsWU 189 59 29 = (149265, 16235165, 5702140, 2097796505) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_190_59_29 : statsWU 190 59 29 = (150195, 16411865, 5738565, 2131369505) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_191_59_29 : statsWU 191 59 29 = (151125, 16589495, 5774990, 2165296835) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_192_59_29 : statsWU 192 59 29 = (152055, 16768055, 5811415, 2199580355) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_193_59_29 : statsWU 193 59 29 = (152985, 16947545, 5847840, 2234221925) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_198_59_29 : statsWU 198 59 29 = (157635, 17858945, 6029965, 2412865625) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_199_59_29 : statsWU 199 59 29 = (158565, 18044015, 6066390, 2449694555) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_200_59_29 : statsWU 200 59 29 = (159495, 18230015, 6102815, 2486894555) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_201_59_29 : statsWU 201 59 29 = (160425, 18416945, 6139240, 2524467485) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_204_59_29 : statsWU 204 59 29 = (163215, 18983315, 6248515, 2639442455) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_219_59_29 : statsWU 219 59 29 = (177165, 21940715, 6794890, 3266671655) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_220_59_29 : statsWU 220 59 29 = (178095, 22145315, 6831315, 3311683655) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_221_59_29 : statsWU 221 59 29 = (179025, 22350845, 6867740, 3357105785) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_222_59_29 : statsWU 222 59 29 = (179955, 22557305, 6904165, 3402939905) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_223_59_29 : statsWU 223 59 29 = (180885, 22764695, 6940590, 3449187875) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_239_59_29 : statsWU 239 59 29 = (195765, 26209415, 7523390, 4246956755) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_240_59_29 : statsWU 240 59 29 = (196695, 26432615, 7559815, 4300524755) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_241_59_29 : statsWU 241 59 29 = (197625, 26656745, 7596240, 4354540085) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)
theorem groupStats_247_59_29 : statsWU 247 59 29 = (203205, 28021055, 7814790, 4688130155) :=
  statsWU_of_cached (by decide) baseStats_59_29 plateStats_59_29 (by decide +kernel)

def baseRank_60_32 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 960 1949 2966) (quad 4939 6967 9048 12078)) (n (quad 15186 18369 22491 26711) (quad 31025 36265 41620 47085))) (n (n (quad 53460 59964 66591 74109) (quad 81767 89558 98218 107026)) (n (quad 115974 125766 135711 145800) (quad 156705 167765 178970 190960)))) (n (n (n (quad 203105 215395 228439 241638) (quad 254982 269049 283271 297638)) (n (quad 312697 327911 343270 359290) (quad 375465 391785 408735 425840))) (n (n (quad 443090 460939 478943 497092) (quad 515809 534681 553698 573252)) (n (quad 592961 612815 633175 653690) (quad 674350 695485 716775 738210))))) (n (n (n (n (quad 760089 782123 804302 826894) (quad 849641 872533 895807 919236)) (n (quad 942810 966735 990815 1015040) (quad 1039585 1064285 1089130 1114264))) (n (n (quad 1139553 1164987 1190679 1216526) (quad 1242518 1268737 1295111 1321630)) (n (quad 1348345 1375215 1402230 1429410) (quad 1456745 1484225 1511840 1539581)))) (n (n (n (quad 1567439 1595405 1623471 1651629) (quad 1679871 1708190 1736579 1765031)) (n (quad 1793540 1822100 1850705 1879350) (quad 1908030 1936740 1965476 1994234))) (n (n (quad 2023010 2051801 2080604 2109416) (quad 2138235 2167059 2195886 2224715)) (n (quad 2253545 2282375 2311205 2340035) (quad 2368865 2397695 2426525 2455355)))))) (quadraticTree 7 2484185 28830 0)) (quadraticTree 8 6174425 28830 0)) (quadraticTree 9 13554905 28830 0))
def tailRank_60_32 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19568 21941 24521 27318) (quad 30342 33604 37114 40882)) (n (quad 44919 49235 53840 58745) (quad 63960 69495 75361 81568))) (n (n (quad 88126 95046 102338 110012) (quad 118079 126549 135432 144739)) (n (quad 154480 164665 175305 186410) (quad 197990 210056 222618 235686))))) (n (n (n (n (quad 249271 263383 278032 293229) (quad 308984 325307 342209 359700)) (n (quad 377790 396490 415810 435760) (quad 456351 477593 499496 522071))) (n (n (quad 545328 569277 593929 619294) (quad 645382 672204 699770 728090)) (n (quad 757175 787035 817680 849121) (quad 881368 914431 948320 983044)))) (n (n (n (quad 1018612 1055033 1092315 1130466) (quad 1169494 1209406 1250209 1291910)) (n (quad 1334515 1378030 1422461 1467813) (quad 1514091 1561300 1609444 1658527))) (n (n (quad 1708553 1759525 1811446 1864319) (quad 1918146 1972929 2028670 2085370)) (n (quad 2143030 2201651 2261233 2321776) (quad 2383280 2445745 2509171 2573558)))))) (quadraticTree 7 2638906 66309 961)) (quadraticTree 8 18937466 189317 961)) (quadraticTree 9 98769658 435333 961))
theorem rank_eq_60_32 : buildWUTables 60 32 = (baseRank_60_32, tailRank_60_32) := by
  decide +kernel
private theorem baseStats_60_32 : tailBase 60 32 = (28830, 1206055, 994790, 54714535) := by decide +kernel
private theorem plateStats_60_32 : tailPlate 60 32 = (961, 38285) := by decide +kernel
theorem groupStats_167_60_32 : statsWU 167 60 32 = (132618, 12985993, 5129570, 1492610785) :=
  statsWU_of_cached (by decide) baseStats_60_32 plateStats_60_32 (by decide +kernel)
theorem groupStats_168_60_32 : statsWU 168 60 32 = (133579, 13147441, 5167855, 1519734049) :=
  statsWU_of_cached (by decide) baseStats_60_32 plateStats_60_32 (by decide +kernel)

def baseRank_61_35 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 991 2011 3060) (quad 5096 7187 9333 12459)) (n (quad 15663 18945 23197 27547) (quad 31995 37400 42920 48555))) (n (n (quad 55131 61836 68670 76426) (quad 84322 92358 101294 110378)) (n (quad 119610 129717 139977 150390) (quad 161650 173065 184635 197021)))) (n (n (n (quad 209562 222258 235739 249374) (quad 263165 277709 292407 307261)) (n (quad 322837 338566 354452 371028) (quad 387757 404643 422188 439885))) (n (n (quad 457740 476222 494856 513648) (quad 533036 552575 572273 592535)) (n (quad 612948 633520 654625 675880) (quad 697295 719211 741277 763503))))) (n (n (n (n (quad 786199 809044 832050 855494) (quad 879087 902841 927002 951311)) (n (quad 975782 1000628 1025622 1050778) (quad 1076278 1101925 1127735 1153857))) (n (n (quad 1180126 1206558 1233271 1260130) (quad 1287153 1314425 1341843 1369425)) (n (quad 1397225 1425170 1453280 1481576) (quad 1510017 1538623 1567384 1596290)))) (n (n (n (quad 1625331 1654498 1683782 1713174) (quad 1742666 1772250 1801918 1831663)) (n (quad 1861478 1891356 1921291 1951277) (quad 1981308 2011379 2041485 2071621))) (n (n (quad 2101783 2131967 2162169 2192386) (quad 2222615 2252853 2283098 2313348)) (n (quad 2343601 2373856 2404112 2434368) (quad 2464624 2494880 2525136 2555392)))))) (quadraticTree 7 2585648 30256 0)) (quadraticTree 8 6458416 30256 0)) (quadraticTree 9 14203952 30256 0))
def tailRank_61_35 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19568 21942 24523 27322) (quad 30349 33615 37130 40905)) (n (quad 44950 49276 53893 58812) (quad 64043 69597 75484 81715))) (n (n (quad 88300 95250 102575 110286) (quad 118393 126907 135838 145197)) (n (quad 154994 165240 175945 187120) (quad 198775 210921 223568 236727))))) (n (n (n (n (quad 250408 264622 279379 294690) (quad 310565 327015 344050 361681)) (n (quad 379918 398772 418253 438372) (quad 459139 480565 502660 525435))) (n (n (quad 548900 573066 597943 623542) (quad 649873 676947 704774 733365)) (n (quad 762730 792880 823825 855576) (quad 888143 921537 955768 990846)))) (n (n (n (quad 1026781 1063582 1101258 1139818) (quad 1179270 1219622 1260882 1303057)) (n (quad 1346154 1390180 1435141 1481043) (quad 1527892 1575693 1624451 1674171))) (n (n (quad 1724857 1776513 1829143 1882750) (quad 1937337 1992907 2049462 2107004)) (n (quad 2165535 2225056 2285568 2347072) (quad 2409568 2473056 2537536 2603008)))))) (quadraticTree 7 2669472 67456 992)) (quadraticTree 8 19366816 194432 992)) (quadraticTree 9 101520288 448384 992))
theorem rank_eq_61_35 : buildWUTables 61 35 = (baseRank_61_35, tailRank_61_35) := by
  decide +kernel
private theorem baseStats_61_35 : tailBase 61 35 = (30256, 1287120, 1061440, 59376160) := by decide +kernel
private theorem plateStats_61_35 : tailPlate 61 35 = (992, 40176) := by decide +kernel
theorem groupStats_253_61_35 : statsWU 253 61 35 = (221712, 31345712, 8815408, 5372854528) :=
  statsWU_of_cached (by decide) baseStats_61_35 plateStats_61_35 (by decide +kernel)
theorem groupStats_254_61_35 : statsWU 254 61 35 = (222704, 31597680, 8855584, 5436854400) :=
  statsWU_of_cached (by decide) baseStats_61_35 plateStats_61_35 (by decide +kernel)
theorem groupStats_255_61_35 : statsWU 255 61 35 = (223696, 31850640, 8895760, 5501359200) :=
  statsWU_of_cached (by decide) baseStats_61_35 plateStats_61_35 (by decide +kernel)
theorem groupStats_256_61_35 : statsWU 256 61 35 = (224688, 32104592, 8935936, 5566370912) :=
  statsWU_of_cached (by decide) baseStats_61_35 plateStats_61_35 (by decide +kernel)

def baseRank_78_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1595 3226 4896) (quad 8154 11484 14887 19870)) (n (quad 24957 30149 36910 43804) (quad 50832 59415 68157 77059))) (n (n (quad 87499 98121 108926 121249) (quad 133774 146502 160725 175167)) (n (quad 189829 205960 222324 238922) (quad 256960 275242 293769 313704)))) (n (n (n (quad 333891 354331 376144 398214) (quad 420542 444205 468127 492310)) (n (quad 517788 543527 569528 596785) (quad 624302 652084 681079 710336))) (n (n (quad 739857 770552 801507 832729) (quad 865082 897697 930578 964551)) (n (quad 998784 1033286 1068837 1104650) (quad 1140731 1177822 1215173 1252795))))) (n (n (n (n (quad 1291384 1330235 1369356 1409405) (quad 1449714 1490296 1531763 1573492)) (n (quad 1615493 1658340 1701447 1744829) (quad 1789014 1833461 1878182 1923667))) (n (n (quad 1969412 2015434 2062177 2109182) (quad 2156463 2204426 2252649 2301151)) (n (quad 2350292 2399695 2449376 2499657) (quad 2550198 2601020 2652399 2704040)))) (n (n (n (quad 2755961 2808400 2861099 2914081) (quad 2967538 3021257 3075258 3129695)) (n (quad 3184392 3239374 3294749 3350386) (quad 3406307 3462582 3519117 3575939))) (n (n (quad 3633072 3690467 3748148 3806101) (quad 3864315 3922776 3981509 4040464)) (n (quad 4099666 4159102 4218760 4278628) (quad 4338694 4398947 4459376 4519970)))))) (n (n (n (n (n (quad 4580719 4641613 4702642 4763797) (quad 4825069 4886449 4947929 5009501)) (n (quad 5071157 5132890 5194693 5256559) (quad 5318482 5380456 5442475 5504534))) (n (n (quad 5566628 5628752 5690902 5753074) (quad 5815264 5877469 5939686 6001912)) (n (quad 6064145 6126383 6188624 6250867) (quad 6313111 6375355 6437599 6499843)))) (quadraticTree 5 6562087 62244 0)) (quadraticTree 6 8553895 62244 0))) (quadraticTree 8 12537511 62244 0)) (quadraticTree 9 28471975 62244 0))
def tailRank_78_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41040)) (n (quad 45147 49552 54269 59310) (quad 64690 70420 76516 82989))) (n (n (quad 89854 97123 104811 112929) (quad 121493 130514 140007 149984)) (n (quad 160460 171446 182958 195007) (quad 207608 220773 234517 248851))))) (n (n (n (n (quad 263791 279348 295537 312370) (quad 329862 348024 366872 386417)) (n (quad 406674 427655 449375 471845) (quad 495081 519094 543899 569508))) (n (n (quad 595936 623194 651298 680259) (quad 710092 740809 772425 804951)) (n (quad 838403 872792 908133 944438) (quad 981722 1019996 1059276 1099573)))) (n (n (n (quad 1140902 1183275 1226707 1271209) (quad 1316797 1363482 1411279 1460200)) (n (quad 1510260 1561470 1613846 1667399) (quad 1722144 1778093 1835261 1893659))) (n (n (quad 1953303 2014204 2076377 2139834) (quad 2204589 2270654 2338043 2406768)) (n (quad 2476842 2548278 2621088 2695284) (quad 2770878 2847881 2926304 3006158)))))) (n (n (n (n (n (quad 3087453 3170199 3254406 3340083) (quad 3427239 3515883 3606023 3697667)) (n (quad 3790823 3885498 3981699 4079433) (quad 4178706 4279524 4381893 4485818))) (n (n (quad 4591304 4698356 4806978 4917174) (quad 5028948 5142303 5257242 5373768)) (n (quad 5491883 5611589 5732888 5855781) (quad 5980269 6106353 6234033 6363309)))) (quadraticTree 5 6494181 132468 1596)) (quadraticTree 6 11524773 183540 1596))) (quadraticTree 8 26488869 285684 1596)) (quadraticTree 9 151717413 694260 1596))
theorem rank_eq_78_37 : buildWUTables 78 37 = (baseRank_78_37, tailRank_78_37) := by
  decide +kernel
private theorem baseStats_78_37 : tailBase 78 37 = (62244, 3396953, 2796211, 200856733) := by decide +kernel
private theorem plateStats_78_37 : tailPlate 78 37 = (1596, 82631) := by decide +kernel
theorem groupStats_203_78_37 : statsWU 203 78 37 = (263340, 31650941, 13207717, 4436575297) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_204_78_37 : statsWU 204 78 37 = (264936, 31976525, 13290348, 4502994433) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_205_78_37 : statsWU 205 78 37 = (266532, 32303705, 13372979, 4570066333) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_206_78_37 : statsWU 206 78 37 = (268128, 32632481, 13455610, 4637794189) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_207_78_37 : statsWU 207 78 37 = (269724, 32962853, 13538241, 4706181193) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_209_78_37 : statsWU 209 78 37 = (272916, 33628385, 13703503, 4844945413) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_211_78_37 : statsWU 211 78 37 = (276108, 34300301, 13868765, 4986384529) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_213_78_37 : statsWU 213 78 37 = (279300, 34978601, 14034027, 5130524077) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_249_78_37 : statsWU 249 78 37 = (336756, 48279665, 17008743, 8215920853) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_251_78_37 : statsWU 251 78 37 = (339948, 49079261, 17174005, 8416220449) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_252_78_37 : statsWU 252 78 37 = (341544, 49481453, 17256636, 8517572833) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_260_78_37 : statsWU 260 78 37 = (354312, 52756445, 17917684, 9357675313) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_277_78_37 : statsWU 277 78 37 = (381444, 60054953, 19322411, 11321625133) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_278_78_37 : statsWU 278 78 37 = (383040, 60498641, 19405042, 11444970397) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_279_78_37 : statsWU 279 78 37 = (384636, 60943925, 19487673, 11569204633) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_280_78_37 : statsWU 280 78 37 = (386232, 61390805, 19570304, 11694331033) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_281_78_37 : statsWU 281 78 37 = (387828, 61839281, 19652935, 11820352789) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_282_78_37 : statsWU 282 78 37 = (389424, 62289353, 19735566, 11947273093) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_283_78_37 : statsWU 283 78 37 = (391020, 62741021, 19818197, 12075095137) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_284_78_37 : statsWU 284 78 37 = (392616, 63194285, 19900828, 12203822113) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_285_78_37 : statsWU 285 78 37 = (394212, 63649145, 19983459, 12333457213) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_286_78_37 : statsWU 286 78 37 = (395808, 64105601, 20066090, 12464003629) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_287_78_37 : statsWU 287 78 37 = (397404, 64563653, 20148721, 12595464553) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_288_78_37 : statsWU 288 78 37 = (399000, 65023301, 20231352, 12727843177) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)

def baseRank_79_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1639 3316 5031) (quad 8381 11804 15300 20424)) (n (quad 25653 30987 37939 45025) (quad 52245 61070 70055 79200))) (n (n (quad 89934 100851 111951 124621) (quad 137494 150570 165194 180038)) (n (quad 195102 211689 228510 245565) (quad 264115 282910 301950 322454)))) (n (n (n (quad 343211 364221 386661 409359) (quad 432315 456664 481273 506142)) (n (quad 532364 558846 585588 613643) (quad 641957 670532 700379 730485))) (n (n (quad 760852 792451 824308 856427) (quad 889737 923305 957135 992116)) (n (quad 1027354 1062855 1099466 1136334) (quad 1173465 1211666 1250123 1288844))))) (n (n (n (n (quad 1328594 1368600 1408870 1450129) (quad 1491643 1533422 1576149 1619131)) (n (quad 1662378 1706533 1750942 1795617) (quad 1841159 1886955 1933017 1979906))) (n (n (quad 2027048 2074457 2122652 2171100) (quad 2219815 2269276 2318989 2368970)) (n (quad 2419656 2470594 2521800 2573671) (quad 2625793 2678184 2731199 2784465)))) (n (n (n (quad 2838000 2892119 2946488 3001127) (quad 3056309 3111741 3167443 3223648)) (n (quad 3280102 3336827 3394014 3451450) (quad 3509157 3567286 3625663 3684312))) (n (n (quad 3743342 3802620 3862170 3922061) (quad 3982199 4042610 4103321 4164279)) (n (quad 4225510 4287001 4348739 4410711) (quad 4472905 4535309 4597911 4660700)))))) (n (n (n (n (n (quad 4723665 4786795 4850080 4913510) (quad 4977075 5040766 5104574 5168490)) (n (quad 5232506 5296614 5360806 5425075) (quad 5489414 5553816 5618275 5682785))) (n (n (quad 5747340 5811935 5876565 5941225) (quad 6005911 6070619 6135345 6200086)) (n (quad 6264839 6329601 6394370 6459144) (quad 6523921 6588700 6653480 6718260)))) (quadraticTree 5 6783040 64780 0)) (quadraticTree 6 8856000 64780 0))) (quadraticTree 8 13001920 64780 0)) (quadraticTree 9 29585600 64780 0))
def tailRank_79_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49559 54282 59332) (quad 64723 70468 76581 83075))) (n (n (quad 89964 97261 104980 113134) (quad 121737 130802 140343 150373)) (n (quad 160906 171955 183534 195656) (quad 208335 221584 235417 249847))))) (n (n (n (n (quad 264888 280553 296856 313810) (quad 331429 349726 368715 388409)) (n (quad 408822 429967 451858 474508) (quad 497931 522140 547149 572971))) (n (n (quad 599620 627109 655452 684662) (quad 714753 745738 777631 810445)) (n (quad 844194 878891 914550 951184) (quad 988807 1027432 1067073 1107743)))) (n (n (n (quad 1149456 1192225 1236064 1280986) (quad 1327005 1374134 1422387 1471777)) (n (quad 1522318 1574023 1626906 1680980) (quad 1736259 1792756 1850485 1909459))) (n (n (quad 1969692 2031197 2093988 2158078) (quad 2223481 2290210 2358279 2427701)) (n (quad 2498490 2570659 2644221 2719189) (quad 2795575 2873391 2952649 3033360)))))) (n (n (n (n (n (quad 3115535 3199185 3284320 3370950) (quad 3459085 3548734 3639906 3732610)) (n (quad 3826854 3922646 4019994 4118905) (quad 4219386 4321444 4425085 4530315))) (n (n (quad 4637140 4745565 4855595 4967235) (quad 5080489 5195361 5311855 5429974)) (n (quad 5549721 5671099 5794110 5918756) (quad 6045039 6172960 6302520 6433720)))) (quadraticTree 5 6566560 134480 1640)) (quadraticTree 6 11683360 186960 1640))) (quadraticTree 8 26955040 291920 1640)) (quadraticTree 9 155216160 711760 1640))
theorem rank_eq_79_40 : buildWUTables 79 40 = (baseRank_79_40, tailRank_79_40) := by
  decide +kernel
private theorem baseStats_79_40 : tailBase 79 40 = (64780, 3581760, 2952820, 214532500) := by decide +kernel
private theorem plateStats_79_40 : tailPlate 79 40 = (1640, 86100) := by decide +kernel
theorem groupStats_241_79_40 : statsWU 241 79 40 = (332100, 46352960, 16987120, 7649770980) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_242_79_40 : statsWU 242 79 40 = (333740, 46749840, 17073220, 7745815940) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_243_79_40 : statsWU 243 79 40 = (335380, 47148360, 17159320, 7842656300) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_244_79_40 : statsWU 244 79 40 = (337020, 47548520, 17245420, 7940295340) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_245_79_40 : statsWU 245 79 40 = (338660, 47950320, 17331520, 8038736340) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_246_79_40 : statsWU 246 79 40 = (340300, 48353760, 17417620, 8137982580) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_247_79_40 : statsWU 247 79 40 = (341940, 48758840, 17503720, 8238037340) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_248_79_40 : statsWU 248 79 40 = (343580, 49165560, 17589820, 8338903900) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_249_79_40 : statsWU 249 79 40 = (345220, 49573920, 17675920, 8440585540) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_250_79_40 : statsWU 250 79 40 = (346860, 49983920, 17762020, 8543085540) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_251_79_40 : statsWU 251 79 40 = (348500, 50395560, 17848120, 8646407180) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_252_79_40 : statsWU 252 79 40 = (350140, 50808840, 17934220, 8750553740) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_253_79_40 : statsWU 253 79 40 = (351780, 51223760, 18020320, 8855528500) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_254_79_40 : statsWU 254 79 40 = (353420, 51640320, 18106420, 8961334740) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_255_79_40 : statsWU 255 79 40 = (355060, 52058520, 18192520, 9067975740) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_256_79_40 : statsWU 256 79 40 = (356700, 52478360, 18278620, 9175454780) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_257_79_40 : statsWU 257 79 40 = (358340, 52899840, 18364720, 9283775140) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_258_79_40 : statsWU 258 79 40 = (359980, 53322960, 18450820, 9392940100) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_259_79_40 : statsWU 259 79 40 = (361620, 53747720, 18536920, 9502952940) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_260_79_40 : statsWU 260 79 40 = (363260, 54174120, 18623020, 9613816940) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_261_79_40 : statsWU 261 79 40 = (364900, 54602160, 18709120, 9725535380) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_262_79_40 : statsWU 262 79 40 = (366540, 55031840, 18795220, 9838111540) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_263_79_40 : statsWU 263 79 40 = (368180, 55463160, 18881320, 9951548700) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_264_79_40 : statsWU 264 79 40 = (369820, 55896120, 18967420, 10065850140) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_265_79_40 : statsWU 265 79 40 = (371460, 56330720, 19053520, 10181019140) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_266_79_40 : statsWU 266 79 40 = (373100, 56766960, 19139620, 10297058980) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_267_79_40 : statsWU 267 79 40 = (374740, 57204840, 19225720, 10413972940) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_268_79_40 : statsWU 268 79 40 = (376380, 57644360, 19311820, 10531764300) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_269_79_40 : statsWU 269 79 40 = (378020, 58085520, 19397920, 10650436340) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_270_79_40 : statsWU 270 79 40 = (379660, 58528320, 19484020, 10769992340) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_271_79_40 : statsWU 271 79 40 = (381300, 58972760, 19570120, 10890435580) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_272_79_40 : statsWU 272 79 40 = (382940, 59418840, 19656220, 11011769340) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_273_79_40 : statsWU 273 79 40 = (384580, 59866560, 19742320, 11133996900) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_274_79_40 : statsWU 274 79 40 = (386220, 60315920, 19828420, 11257121540) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_275_79_40 : statsWU 275 79 40 = (387860, 60766920, 19914520, 11381146540) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_276_79_40 : statsWU 276 79 40 = (389500, 61219560, 20000620, 11506075180) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_277_79_40 : statsWU 277 79 40 = (391140, 61673840, 20086720, 11631910740) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_278_79_40 : statsWU 278 79 40 = (392780, 62129760, 20172820, 11758656500) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_279_79_40 : statsWU 279 79 40 = (394420, 62587320, 20258920, 11886315740) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_280_79_40 : statsWU 280 79 40 = (396060, 63046520, 20345020, 12014891740) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)

def baseRank_80_43 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1680 3399 5156) (quad 8589 12097 15678 20928)) (n (quad 26286 31749 38871 46131) (quad 53525 62565 71770 81135))) (n (n (quad 92130 103314 114681 127659) (quad 140847 154238 169218 184426)) (n (quad 199854 216846 234081 251550) (quad 270555 289815 309320 330330)))) (n (n (n (quad 351604 373131 396129 419397) (quad 442923 467883 493116 518609)) (n (quad 545496 572656 600076 628849) (quad 657895 687201 717819 748710))) (n (n (quad 779861 812283 844978 877933) (quad 912118 946576 981294 1017201)) (n (quad 1053381 1089821 1127409 1165270) (quad 1203391 1242619 1282120 1321881))))) (n (n (n (n (quad 1362708 1403808 1445168 1487553) (quad 1530211 1573129 1617031 1661206)) (n (quad 1705641 1751019 1796670 1842581) (quad 1889394 1936480 1983826 2032033))) (n (n (quad 2080513 2129253 2178813 2228646) (quad 2278739 2329611 2380756 2432161)) (n (quad 2484304 2536720 2589396 2642769) (quad 2696415 2750321 2804883 2859718)))) (n (n (n (quad 2914813 2970523 3026506 3082749) (quad 3139566 3196656 3254006 3311889)) (n (quad 3370045 3428461 3487369 3546550) (quad 3605991 3665883 3726048 3786473))) (n (n (quad 3847308 3908416 3969784 4031521) (quad 4093531 4155801 4218399 4281270)) (n (quad 4344401 4407819 4471510 4535461) (quad 4599659 4664091 4728745 4793609)))))) (n (n (n (n (n (quad 4858671 4923920 4989345 5054935) (quad 5120680 5186570 5252595 5318746)) (n (quad 5385014 5451390 5517866 5584434) (quad 5651086 5717815 5784614 5851476))) (n (n (quad 5918395 5985365 6052380 6119435) (quad 6186525 6253645 6320791 6387959)) (n (quad 6455145 6522346 6589559 6656781) (quad 6724010 6791244 6858481 6925720)))) (quadraticTree 5 6992960 67240 0)) (quadraticTree 6 9144640 67240 0))) (quadraticTree 8 13448000 67240 0)) (quadraticTree 9 30661440 67240 0))
def tailRank_80_43 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54284 59336) (quad 64730 70479 76597 83098))) (n (n (quad 89995 97302 105033 113201) (quad 121820 130904 140466 150520)) (n (quad 161080 172159 183771 195930) (quad 208649 221942 235823 250305))))) (n (n (n (n (quad 265402 281128 297496 314520) (quad 332214 350591 369665 389450)) (n (quad 409959 431206 453205 475969) (quad 499512 523848 548990 574952))) (n (n (quad 601748 629391 657895 687274) (quad 717541 748710 780795 813809)) (n (quad 847766 882680 918564 955432) (quad 993298 1032175 1072077 1113018)))) (n (n (n (quad 1155011 1198070 1242209 1287441) (quad 1333780 1381240 1429834 1479576)) (n (quad 1530480 1582559 1635827 1690298) (quad 1745985 1802902 1861063 1920481))) (n (n (quad 1981170 2043144 2106416 2171000) (quad 2236910 2304159 2372761 2442730)) (n (quad 2514079 2586822 2660973 2736545) (quad 2813551 2892004 2971916 3053299)))))) (n (n (n (n (n (quad 3136165 3220525 3306390 3393771) (quad 3482678 3573121 3665110 3758654)) (n (quad 3853762 3950443 4048705 4148556) (quad 4250004 4353056 4457719 4564000))) (n (n (quad 4671905 4781440 4892611 5005423) (quad 5119881 5235990 5353754 5473177)) (n (quad 5594263 5717015 5841436 5967529) (quad 6095296 6224739 6355860 6488660)))) (quadraticTree 5 6623140 136161 1681)) (quadraticTree 6 11814068 189953 1681))) (quadraticTree 8 27359956 297537 1681)) (quadraticTree 9 158397268 727873 1681))
theorem rank_eq_80_43 : buildWUTables 80 43 = (baseRank_80_43, tailRank_80_43) := by
  decide +kernel
private theorem baseStats_80_43 : tailBase 80 43 = (67240, 3765440, 3104520, 228414280) := by decide +kernel
private theorem plateStats_80_43 : tailPlate 80 43 = (1681, 89380) := by decide +kernel
theorem groupStats_230_80_43 : statsWU 230 80 43 = (321071, 43109245, 16600900, 6808982955) :=
  statsWU_of_cached (by decide) baseStats_80_43 plateStats_80_43 (by decide +kernel)

def baseRank_97_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2437 4918 7449) (quad 12407 17456 22597 30157)) (n (quad 37848 45674 55905 66307) (quad 76882 89847 103019 116400))) (n (n (quad 132153 148146 164381 182967) (quad 201823 220951 242406 264158)) (n (quad 286209 310560 335232 360227) (quad 387492 415099 443050 473238)))) (n (n (n (quad 503786 534696 567807 601293) (quad 635156 671181 707593 744394)) (n (quad 783315 822632 862347 904137) (quad 946329 988925 1033548 1078577))) (n (n (quad 1124014 1171430 1219254 1267491) (quad 1317656 1368233 1419224 1472095)) (n (quad 1525377 1579078 1634605 1690547) (quad 1746906 1805043 1863592 1922563))))) (n (n (n (n (quad 1983257 2044367 2105897 2169102) (quad 2232720 2296763 2362426 2428506)) (n (quad 2495009 2563084 2631573 2700490) (quad 2770924 2841776 2913054 2985801))) (n (n (quad 3058963 3132556 3207563 3282989) (quad 3358844 3436065 3513702 3591773)) (n (quad 3671155 3750957 3831191 3912688) (quad 3994602 4076953 4160512 4244492)))) (n (n (n (quad 4328907 4414482 4500475 4586908) (quad 4674446 4762406 4850804 4940259)) (n (quad 5030133 5120450 5211769 5303511) (quad 5395694 5488831 5582388 5676391))) (n (n (quad 5771293 5866619 5962389 6059010) (quad 6156052 6253543 6351830 6450542)) (n (quad 6549701 6649608 6749937 6850718) (quad 6952192 7054092 7156442 7259437)))))) (n (n (n (n (n (quad 7362855 7466728 7571191 7676081) (quad 7781424 7887309 7993618 8100385)) (n (quad 8207639 8315321 8423459 8532036) (quad 8641039 8750450 8860299 8970526))) (n (n (quad 9081160 9192185 9303587 9415349) (quad 9527502 9639985 9752828 9866016)) (n (quad 9979534 10093367 10207501 10321922) (quad 10436616 10551570 10666771 10782206)))) (n (n (n (quad 10897863 11013730 11129795 11246047) (quad 11362475 11479068 11595816 11712709)) (n (quad 11829737 11946891 12064162 12181541) (quad 12299020 12416591 12534246 12651978))) (n (n (quad 12769780 12887645 13005567 13123540) (quad 13241558 13359616 13477709 13595832)) (n (quad 13713981 13832152 13950341 14068545) (quad 14186761 14304986 14423218 14541455))))) (n (n (n (n (quad 14659695 14777937 14896180 15014423) (quad 15132666 15250909 15369152 15487395)) (n (quad 15605638 15723881 15842124 15960367) (quad 16078610 16196853 16315096 16433339))) (quadraticTree 4 16551582 118243 0)) (quadraticTree 5 18443470 118243 0)))) (quadraticTree 8 22227246 118243 0)) (quadraticTree 9 52497454 118243 0))
def tailRank_97_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83163))) (n (n (quad 90097 97453 105248 113496) (quad 122215 131419 141126 151350)) (n (quad 162110 173419 185297 197757) (quad 210819 224496 238808 253768))))) (n (n (n (n (quad 269396 285705 302715 320439) (quad 338897 358102 378074 398826)) (n (quad 420378 442743 465941 489985) (quad 514895 540684 567372 594972))) (n (n (quad 623504 652981 683423 714843) (quad 747261 780690 815150 850654)) (n (quad 887222 924867 963609 1003461) (quad 1044443 1086568 1129856 1174320)))) (n (n (n (quad 1219980 1266849 1314947 1364287) (quad 1414889 1466766 1519938 1574418)) (n (quad 1630226 1687375 1745885 1805769) (quad 1867047 1929732 1993844 2059396))) (n (n (quad 2126408 2194893 2264871 2336355) (quad 2409365 2483914 2560022 2637702)) (n (quad 2716974 2797851 2880353 2964493) (quad 3050291 3137760 3226920 3317784)))))) (n (n (n (n (n (quad 3410372 3504697 3600779 3698631) (quad 3798273 3899718 4002986 4108090)) (n (quad 4215050 4323879 4434597 4547217) (quad 4661758 4778234 4896663 5017059))) (n (n (quad 5139440 5263820 5390216 5518643) (quad 5649117 5781653 5916267 6052974)) (n (quad 6191789 6332727 6475802 6621028) (quad 6768419 6917988 7069748 7223712)))) (n (n (n (quad 7379892 7538300 7698948 7861847) (quad 8027008 8194442 8364159 8536169)) (n (quad 8710482 8887107 9066053 9247329) (quad 9430943 9616903 9805217 9995892))) (n (n (quad 10188935 10384353 10582152 10782338) (quad 10984917 11189894 11397274 11607062)) (n (quad 11819262 12033878 12250914 12470373) (quad 12692258 12916572 13143317 13372495))))) (n (n (n (n (quad 13604108 13838157 14074643 14313567) (quad 14554929 14798729 15044967 15293643)) (n (quad 15544757 15798309 16054299 16312727) (quad 16573593 16836897 17102639 17370819))) (quadraticTree 4 17641437 273056 2438)) (quadraticTree 5 22302893 312064 2438)))) (quadraticTree 8 33498189 390080 2438)) (quadraticTree 9 212934989 1014208 2438))
theorem rank_eq_97_45 : buildWUTables 97 45 = (baseRank_97_45, tailRank_97_45) := by
  decide +kernel
private theorem baseStats_97_45 : tailBase 97 45 = (118243, 8042962, 6608636, 592394992) := by decide +kernel
private theorem plateStats_97_45 : tailPlate 97 45 = (2438, 156883) := by decide +kernel
theorem groupStats_315_97_45 : statsWU 315 97 45 = (652165, 118030894, 40966013, 25383817244) :=
  statsWU_of_cached (by decide) baseStats_97_45 plateStats_97_45 (by decide +kernel)
theorem groupStats_316_97_45 : statsWU 316 97 45 = (654603, 118801302, 41122896, 25627266172) :=
  statsWU_of_cached (by decide) baseStats_97_45 plateStats_97_45 (by decide +kernel)
theorem groupStats_341_97_45 : statsWU 341 97 45 = (715553, 138853852, 45044971, 32227724522) :=
  statsWU_of_cached (by decide) baseStats_97_45 plateStats_97_45 (by decide +kernel)

def baseRank_116_53 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3455 6962 10530) (quad 17540 24660 31891 42556)) (n (quad 53379 64367 78772 93386) (quad 108211 126438 144918 163656))) (n (n (quad 185775 208191 230907 256982) (quad 283394 310146 340232 370692)) (n (quad 401529 435672 470223 505185) (quad 543422 582098 621216 663575)))) (n (n (n (quad 706401 749697 796197 843189) (quad 890676 941327 992492 1044174)) (n (quad 1098977 1154313 1210185 1269132) (quad 1328628 1388676 1451750 1515386))) (n (n (quad 1579587 1646762 1714509 1782831) (quad 1854072 1925892 1998294 2073558)) (n (quad 2149406 2225843 2305083 2384913) (quad 2465336 2548505 2632266 2716627))))) (n (n (n (n (quad 2803672 2891315 2979559 3070430) (quad 3161898 3253974 3348612 3443853)) (n (quad 3539700 3638052 3737003 3836567) (quad 3938569 4041176 4144393 4249991))) (n (n (quad 4356190 4463006 4572136 4681873) (quad 4792224 4904832 5018043 5131875)) (n (quad 5247897 5364528 5481777 5601159) (quad 5721146 5841758 5964436 6087725)))) (n (n (n (quad 6211636 6337556 6464083 6591239) (quad 6720337 6850048 6980385 7112607)) (n (quad 7245438 7378902 7514184 7650081) (quad 7786608 7924896 8063795 8203331))) (n (n (quad 8344561 8486408 8628889 8773007) (quad 8917738 9063110 9210052 9357613)) (n (quad 9505812 9655524 9805851 9956823) (quad 10109241 10262280 10415961 10571031)))))) (n (n (n (n (n (quad 10726718 10883054 11040712 11198993) (quad 11357920 11518112 11678923 11840387)) (n (quad 12003049 12166336 12330273 12495351) (quad 12661050 12827406 12994836 13162893))) (n (n (quad 13331604 13501332 13671683 13842695) (quad 14014657 14187248 14360497 14534639)) (n (quad 14709406 14884838 15061096 15237985) (quad 15415536 15593856 15772803 15952419)))) (n (n (n (quad 16132737 16313688 16495305 16677567) (quad 16860459 17043960 17228104 17412821)) (n (quad 17598145 17784056 17970538 18157571) (quad 18345190 18533324 18722008 18911223))) (n (n (quad 19100952 19291176 19481931 19673145) (quad 19864854 20057040 20249685 20442772)) (n (quad 20636284 20830204 21024516 21219204) (quad 21414252 21609645 21805368 22001406))))) (n (n (n (n (quad 22197745 22394371 22591270 22788429) (quad 22985835 23183475 23381337 23579409)) (n (quad 23777679 23976136 24174769 24373567) (quad 24572520 24771618 24970851 25170210))) (n (n (quad 25369686 25569270 25768954 25968730) (quad 26168590 26368527 26568534 26768604)) (n (quad 26968731 27168909 27369132 27569395) (quad 27769693 27970021 28170375 28370751)))) (n (n (n (quad 28571145 28771554 28971975 29172405) (quad 29372842 29573284 29773729 29974176)) (n (quad 30174624 30375072 30575520 30775968) (quad 30976416 31176864 31377312 31577760))) (quadraticTree 4 31778208 200448 0))))) (quadraticTree 8 34985376 200448 0)) (quadraticTree 9 86300064 200448 0))
def tailRank_116_53 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151524)) (n (quad 162352 173747 185729 198315) (quad 211525 225376 239889 255080))))) (n (n (n (n (quad 270971 287578 304923 323022) (quad 341898 361566 382050 403365)) (n (quad 425535 448575 472510 497354) (quad 523132 549859 577559 606247))) (n (n (quad 635948 666676 698456 731303) (quad 765241 800285 836460 873780)) (n (quad 912270 951945 992829 1034937) (quad 1078294 1122914 1168822 1216033)))) (n (n (n (quad 1264571 1314451 1365698 1418326) (quad 1472360 1527815 1584715 1643075)) (n (quad 1702920 1764264 1827132 1891539) (quad 1957509 2025057 2094208 2164976))) (n (n (quad 2237386 2311453 2387201 2464645) (quad 2543810 2624710 2707370 2791805)) (n (quad 2878039 2966087 3055974 3147714) (quad 3241332 3336843 3434271 3533631)))))) (n (n (n (n (n (quad 3634948 3738236 3843520 3950815) (quad 4060145 4171525 4284980 4400524)) (n (quad 4518182 4637969 4759909 4884017) (quad 5010318 5138826 5269566 5402553))) (n (n (quad 5537811 5675355 5815210 5957390) (quad 6101920 6248815 6398099 6549787)) (n (quad 6703904 6860464 7019492 7181003) (quad 7345021 7511561 7680648 7852296)))) (n (n (n (quad 8026530 8203365 8382825 8564925) (quad 8749689 8937132 9127277 9320140)) (n (quad 9515743 9714102 9915239 10119170) (quad 10325916 10535494 10747924 10963223))) (n (n (quad 11181411 11402505 11626524 11853486) (quad 12083409 12316311 12552210 12791123)) (n (quad 13033067 13278059 13526115 13777251) (quad 14031483 14288826 14549295 14812905))))) (n (n (n (n (quad 15079670 15349604 15622721 15899034) (quad 16178556 16461300 16747278 17036502)) (n (quad 17328984 17624735 17923766 18226088) (quad 18531711 18840645 19152900 19468485))) (n (n (quad 19787409 20109681 20435309 20764301) (quad 21096665 21432408 21771537 22114059)) (n (quad 22459980 22809306 23162043 23518196) (quad 23877770 24240770 24607200 24977064)))) (n (n (n (quad 25350366 25727109 26107296 26490930) (quad 26878013 27268547 27662534 28059975)) (n (quad 28460871 28865223 29273031 29684295) (quad 30099015 30517191 30938823 31363911))) (quadraticTree 4 31792455 432000 3456))))) (quadraticTree 8 39119175 487296 3456)) (quadraticTree 9 276670791 1372032 3456))
theorem rank_eq_116_53 : buildWUTables 116 53 = (baseRank_116_53, tailRank_116_53) := by
  decide +kernel
private theorem baseStats_116_53 : tailBase 116 53 = (200448, 16329312, 13397346, 1439892000) := by decide +kernel
private theorem plateStats_116_53 : tailPlate 116 53 = (3456, 265797) := by decide +kernel
theorem groupStats_336_116_53 : statsWU 336 116 53 = (964224, 188942688, 72138483, 43559083296) :=
  statsWU_of_cached (by decide) baseStats_116_53 plateStats_116_53 (by decide +kernel)
theorem groupStats_368_116_53 : statsWU 368 116 53 = (1074816, 227926368, 80643987, 57310258464) :=
  statsWU_of_cached (by decide) baseStats_116_53 plateStats_116_53 (by decide +kernel)

def baseRank_118_59 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3599 7256 10970) (quad 18279 25701 33234 44355)) (n (quad 55641 67089 82115 97355) (quad 112805 131820 151095 170625))) (n (n (quad 193704 217086 240765 267974) (quad 295526 323414 354810 386586)) (n (quad 418734 454365 490410 526860) (quad 566765 607115 647900 692109)))) (n (n (n (quad 736791 781935 830469 879501) (quad 929019 981890 1035281 1089179)) (n (quad 1146390 1204140 1262415 1323960) (quad 1386060 1448700 1514564 1580996))) (n (n (quad 1647980 1718139 1788876 1860174) (quad 1934595 2009601 2085174 2163815)) (n (quad 2243045 2322845 2405655 2489055) (quad 2573025 2659945 2747455 2835535))))) (n (n (n (n (quad 2926505 3018065 3110195 3205155) (quad 3300705 3396825 3495715 3595195)) (n (quad 3695245 3798005 3901355 4005275) (quad 4111845 4219005 4326735 4437055))) (n (n (quad 4547965 4659445 4773455 4888055) (quad 5003225 5120865 5239095 5357895)) (n (quad 5479105 5600905 5723275 5847995) (quad 5973305 6099185 6227355 6356115)))) (n (n (n (quad 6485445 6617005 6749155 6881875) (quad 7016765 7152245 7288295 7426455)) (n (quad 7565205 7704525 7845895 7987855) (quad 8130385 8274905 8420015 8565695))) (n (n (quad 8713305 8861505 9010275 9160915) (quad 9312145 9463945 9617555 9771755)) (n (quad 9926525 10083045 10240155 10397835) (quad 10557205 10717165 10877695 11039855)))))) (n (n (n (n (n (quad 11202605 11365925 11530815 11696295) (quad 11862345 12029905 12198055 12366775)) (n (quad 12536945 12707705 12879035 13051755) (quad 13225065 13398945 13574155 13749955))) (n (n (quad 13926325 14103965 14282195 14460995) (quad 14641005 14821605 15002775 15185095)) (n (quad 15368005 15551485 15736055 15921215) (quad 16106945 16293705 16481055 16668975)))) (n (n (n (quad 16857865 17047345 17237395 17428355) (quad 17619905 17812025 18004995 18198555)) (n (quad 18392685 18587605 18783115 18979195) (quad 19176005 19373405 19571375 19770015))) (n (n (quad 19969245 20169045 20369455 20570455) (quad 20772025 20974146 21176799 21379965)) (n (quad 21583626 21787764 21992361 22197400) (quad 22402864 22608736 22815000 23021640))))) (n (n (n (n (quad 23228640 23435985 23643660 23851650) (quad 24059941 24268519 24477370 24686481)) (n (quad 24895839 25105431 25315245 25525269) (quad 25735491 25945900 26156485 26367235))) (n (n (quad 26578140 26789190 27000375 27211686) (quad 27423114 27634650 27846286 28058014)) (n (quad 28269826 28481715 28693674 28905696) (quad 29117775 29329905 29542080 29754295)))) (n (n (n (quad 29966545 30178825 30391131 30603459) (quad 30815805 31028166 31240539 31452921)) (n (quad 31665310 31877704 32090101 32302500) (quad 32514900 32727300 32939700 33152100))) (quadraticTree 4 33364500 212400 0))))) (quadraticTree 8 36762900 212400 0)) (quadraticTree 9 91137300 212400 0))
def tailRank_118_59 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225455 240005 255245))))) (n (n (n (n (quad 271195 287875 305305 323505) (quad 342495 362295 382925 404405)) (n (quad 426755 449995 474145 499225) (quad 525255 552255 580245 609245))) (n (n (quad 639275 670355 702505 735745) (quad 770095 805575 842205 880005)) (n (quad 918995 959195 1000625 1043305) (quad 1087255 1132495 1179045 1226925)))) (n (n (n (quad 1276155 1326755 1378745 1432145) (quad 1486975 1543255 1601005 1660245)) (n (quad 1720995 1783275 1847105 1912505) (quad 1979495 2048095 2118325 2190205))) (n (n (quad 2263755 2338995 2415945 2494625) (quad 2575055 2657255 2741245 2827045)) (n (quad 2914675 3004155 3095505 3188745) (quad 3283895 3380975 3480005 3581005)))))) (n (n (n (n (n (quad 3683995 3788995 3896025 4005105) (quad 4116255 4229495 4344845 4462325)) (n (quad 4581955 4703755 4827745 4953945) (quad 5082375 5213055 5346005 5481245))) (n (n (quad 5618795 5758675 5900905 6045505) (quad 6192495 6341895 6493725 6648005)) (n (quad 6804755 6963995 7125745 7290025) (quad 7456855 7626255 7798245 7972845)))) (n (n (n (quad 8150075 8329955 8512505 8697745) (quad 8885695 9076375 9269805 9466005)) (n (quad 9664995 9866795 10071425 10278905) (quad 10489255 10702495 10918645 11137725))) (n (n (quad 11359755 11584755 11812745 12043745) (quad 12277775 12514854 12755001 12998235)) (n (quad 13244574 13494036 13746639 14002400) (quad 14261336 14523464 14788800 15057360))))) (n (n (n (n (quad 15329160 15604215 15882540 16164150) (quad 16449059 16737281 17028830 17323719)) (n (quad 17621961 17923569 18228555 18536931) (quad 18848709 19163900 19482515 19804565))) (n (n (quad 20130060 20459010 20791425 21127314) (quad 21466686 21809550 22155914 22505786)) (n (quad 22859174 23216085 23576526 23940504) (quad 24308025 24679095 25053720 25431905)))) (n (n (n (quad 25813655 26198975 26587869 26980341) (quad 27376395 27776034 28179261 28586079)) (n (quad 28996490 29410496 29828099 30249300) (quad 30674100 31102500 31534500 31970100))) (quadraticTree 4 32409300 442800 3600))))) (quadraticTree 8 39926100 500400 3600)) (quadraticTree 9 285532500 1422000 3600))
theorem rank_eq_118_59 : buildWUTables 118 59 = (baseRank_118_59, tailRank_118_59) := by
  decide +kernel
private theorem baseStats_118_59 : tailBase 118 59 = (212400, 17611500, 14514590, 1580096700) := by decide +kernel
private theorem plateStats_118_59 : tailPlate 118 59 = (3600, 282610) := by decide +kernel
theorem groupStats_419_118_59 : statsWU 419 118 59 = (1299600, 309524700, 99862810, 88221782700) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)

end Koala7000.Anchor25QCert
