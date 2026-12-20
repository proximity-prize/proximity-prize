import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_57_24 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 849 1721 2624) (quad 4364 6155 7998 10670)) (n (quad 13412 16230 19861 23583) (quad 27398 32011 36730 41559))) (n (n (quad 47166 52893 58743 65349) (quad 72086 78956 86557 94297)) (n (quad 102177 110760 119488 128361) (quad 137909 147606 157454 167946)))) (n (n (n (quad 178593 189393 200809 212381) (quad 224112 236425 248900 261533)) (n (quad 274720 288067 301578 315606) (quad 329800 344155 358999 374006))) (n (n (quad 389180 404806 420601 436560) (quad 452943 469492 486211 503317)) (n (quad 520595 538040 555844 573817) (quad 591963 610431 629074 647887))))) (n (n (n (n (quad 666994 686273 705728 725440) (quad 745330 765393 785685 806152)) (n (quad 826798 847636 868655 889850) (quad 911209 932747 954433 976281))) (n (n (quad 998281 1020427 1042708 1065140) (quad 1087691 1110376 1133186 1156114)) (n (quad 1179150 1202311 1225564 1248925) (quad 1272386 1295939 1319576 1343290)))) (n (n (n (quad 1367074 1390921 1414825 1438780) (quad 1462780 1486820 1510895 1535000)) (n (quad 1559131 1583284 1607455 1631641) (quad 1655839 1680046 1704260 1728479))) (n (n (quad 1752701 1776925 1801150 1825375) (quad 1849600 1873825 1898050 1922275)) (n (quad 1946500 1970725 1994950 2019175) (quad 2043400 2067625 2091850 2116075)))))) (quadraticTree 7 2140300 24225 0)) (quadraticTree 8 5241100 24225 0)) (quadraticTree 9 11442700 24225 0))
def tailRank_57_24 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9089 10437) (quad 11927 13569 15370 17341)))) (n (n (n (quad 19489 21825 24356 27094) (quad 30045 33222 36631 40285)) (n (quad 44190 48360 52800 57525) (quad 62540 67859 73488 79441))) (n (n (quad 85723 92349 99324 106662) (quad 114369 122459 130937 139818)) (n (quad 149107 158818 168957 179538) (quad 190566 202056 214013 226451))))) (n (n (n (n (quad 239376 252802 266734 281187) (quad 296166 311685 327750 344375)) (n (quad 361565 379335 397690 416644) (quad 436203 456380 477181 498619))) (n (n (quad 520700 543436 566834 590905) (quad 615656 641098 667238 694086)) (n (quad 721650 749939 778961 808725) (quad 839239 870511 902549 935360)))) (n (n (n (quad 968951 1003329 1038500 1074470) (quad 1111245 1148830 1187230 1226450)) (n (quad 1266494 1307366 1349070 1391609) (quad 1434986 1479204 1524265 1570171))) (n (n (quad 1616924 1664525 1712975 1762275) (quad 1812425 1863425 1915275 1967975)) (n (quad 2021525 2075925 2131175 2187275) (quad 2244225 2302025 2360675 2420175)))))) (quadraticTree 7 2480525 61200 850)) (quadraticTree 8 17222925 170000 850)) (quadraticTree 9 88486925 387600 850))
theorem rank_eq_57_24 : buildWUTables 57 24 = (baseRank_57_24, tailRank_57_24) := by
  decide +kernel
private theorem baseStats_57_24 : tailBase 57 24 = (24225, 960500, 781000, 41352500) := by decide +kernel
private theorem plateStats_57_24 : tailPlate 57 24 = (850, 31825) := by decide +kernel
theorem groupStats_163_57_24 : statsWU 163 57 24 = (115175, 10965000, 4186275, 1228613800) :=
  statsWU_of_cached (by decide) baseStats_57_24 plateStats_57_24 (by decide +kernel)
theorem groupStats_175_57_24 : statsWU 175 57 24 = (125375, 12693900, 4568175, 1521783900) :=
  statsWU_of_cached (by decide) baseStats_57_24 plateStats_57_24 (by decide +kernel)

def baseRank_58_27 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 895 1816 2766) (quad 4604 6494 8437 11260)) (n (quad 14157 17129 20970 24904) (quad 28932 33815 38807 43909))) (n (n (quad 49849 55911 62096 69099) (quad 76234 83502 91565 99767)) (n (quad 108109 117220 126474 135872) (quad 146010 156293 166722 177862)))) (n (n (n (quad 189147 200581 212694 224954) (quad 237362 250420 263623 276977)) (n (quad 290948 305066 319334 334190) (quad 349191 364345 380054 395910))) (n (n (quad 411918 428452 445131 461965) (quad 479292 496766 514394 532486)) (n (quad 550723 569117 587942 606914) (quad 626042 645572 665247 685081))))) (n (n (n (n (quad 705284 725634 746142 766990) (quad 787983 809137 830598 852206)) (n (quad 873974 896020 918211 940565) (quad 963164 985910 1008818 1031942))) (n (n (quad 1055211 1078645 1102262 1126026) (quad 1149954 1174036 1198264 1222627)) (n (quad 1247144 1271778 1296547 1321442) (quad 1346454 1371574 1396794 1422106)))) (n (n (n (quad 1447502 1472975 1498518 1524124) (quad 1549787 1575501 1601260 1627059)) (n (quad 1652893 1678757 1704647 1730559) (quad 1756489 1782434 1808391 1834357))) (n (n (quad 1860330 1886308 1912289 1938272) (quad 1964256 1990240 2016224 2042208)) (n (quad 2068192 2094176 2120160 2146144) (quad 2172128 2198112 2224096 2250080)))))) (quadraticTree 7 2276064 25984 0)) (quadraticTree 8 5602016 25984 0)) (quadraticTree 9 12253920 25984 0))
def tailRank_58_27 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13584 15397 17383)))) (n (n (n (quad 19553 21915 24481 27259) (quad 30261 33495 36973 40703)) (n (quad 44697 48963 53513 58355) (quad 63501 68959 74741 80855))) (n (n (quad 87313 94123 101297 108843) (quad 116773 125095 133821 142959)) (n (quad 152521 162515 172953 183843) (quad 195197 207023 219333 232135))))) (n (n (n (n (quad 245441 259259 273601 288475) (quad 303893 319863 336397 353503)) (n (quad 371193 389475 408361 427859) (quad 447981 468735 490133 512183))) (n (n (quad 534897 558283 582353 607115) (quad 632581 658759 685660 713293)) (n (quad 741668 770794 800681 831338) (quad 862774 894998 928018 961842)))) (n (n (n (quad 996478 1031933 1068214 1105328) (quad 1143281 1182079 1221728 1262233)) (n (quad 1303599 1345831 1388933 1432909) (quad 1477763 1523498 1570117 1617623))) (n (n (quad 1666018 1715304 1765483 1816556) (quad 1868524 1921388 1975148 2029804)) (n (quad 2085356 2141804 2199148 2257388) (quad 2316524 2376556 2437484 2499308)))))) (quadraticTree 7 2562028 63616 896)) (quadraticTree 8 17987564 178304 896)) (quadraticTree 9 92878828 407680 896))
theorem rank_eq_58_27 : buildWUTables 58 27 = (baseRank_58_27, tailRank_58_27) := by
  decide +kernel
private theorem baseStats_58_27 : tailBase 58 27 = (25984, 1049888, 863506, 46020128) := by decide +kernel
private theorem plateStats_58_27 : tailPlate 58 27 = (896, 34426) := by decide +kernel
theorem groupStats_151_58_27 : statsWU 151 58 27 = (110208, 9851296, 4099550, 1027777184) :=
  statsWU_of_cached (by decide) baseStats_58_27 plateStats_58_27 (by decide +kernel)
theorem groupStats_152_58_27 : statsWU 152 58 27 = (111104, 9987488, 4133976, 1048478368) :=
  statsWU_of_cached (by decide) baseStats_58_27 plateStats_58_27 (by decide +kernel)
theorem groupStats_153_58_27 : statsWU 153 58 27 = (112000, 10124576, 4168402, 1069452832) :=
  statsWU_of_cached (by decide) baseStats_58_27 plateStats_58_27 (by decide +kernel)
theorem groupStats_154_58_27 : statsWU 154 58 27 = (112896, 10262560, 4202828, 1090702368) :=
  statsWU_of_cached (by decide) baseStats_58_27 plateStats_58_27 (by decide +kernel)
theorem groupStats_155_58_27 : statsWU 155 58 27 = (113792, 10401440, 4237254, 1112228768) :=
  statsWU_of_cached (by decide) baseStats_58_27 plateStats_58_27 (by decide +kernel)
theorem groupStats_156_58_27 : statsWU 156 58 27 = (114688, 10541216, 4271680, 1134033824) :=
  statsWU_of_cached (by decide) baseStats_58_27 plateStats_58_27 (by decide +kernel)
theorem groupStats_160_58_27 : statsWU 160 58 27 = (118272, 11109280, 4409384, 1224076448) :=
  statsWU_of_cached (by decide) baseStats_58_27 plateStats_58_27 (by decide +kernel)
theorem groupStats_161_58_27 : statsWU 161 58 27 = (119168, 11253536, 4443810, 1247301664) :=
  statsWU_of_cached (by decide) baseStats_58_27 plateStats_58_27 (by decide +kernel)
theorem groupStats_169_58_27 : statsWU 169 58 27 = (126336, 12439840, 4719218, 1443672608) :=
  statsWU_of_cached (by decide) baseStats_58_27 plateStats_58_27 (by decide +kernel)
theorem groupStats_170_58_27 : statsWU 170 58 27 = (127232, 12592160, 4753644, 1469567008) :=
  statsWU_of_cached (by decide) baseStats_58_27 plateStats_58_27 (by decide +kernel)
theorem groupStats_176_58_27 : statsWU 176 58 27 = (132608, 13524896, 4960200, 1631412384) :=
  statsWU_of_cached (by decide) baseStats_58_27 plateStats_58_27 (by decide +kernel)
theorem groupStats_177_58_27 : statsWU 177 58 27 = (133504, 13683488, 4994626, 1659483168) :=
  statsWU_of_cached (by decide) baseStats_58_27 plateStats_58_27 (by decide +kernel)
theorem groupStats_178_58_27 : statsWU 178 58 27 = (134400, 13842976, 5029052, 1687872032) :=
  statsWU_of_cached (by decide) baseStats_58_27 plateStats_58_27 (by decide +kernel)
theorem groupStats_179_58_27 : statsWU 179 58 27 = (135296, 14003360, 5063478, 1716580768) :=
  statsWU_of_cached (by decide) baseStats_58_27 plateStats_58_27 (by decide +kernel)
theorem groupStats_209_58_27 : statsWU 209 58 27 = (162176, 19231520, 6096258, 2735471648) :=
  statsWU_of_cached (by decide) baseStats_58_27 plateStats_58_27 (by decide +kernel)
theorem groupStats_210_58_27 : statsWU 210 58 27 = (163072, 19419680, 6130684, 2774985248) :=
  statsWU_of_cached (by decide) baseStats_58_27 plateStats_58_27 (by decide +kernel)
theorem groupStats_212_58_27 : statsWU 212 58 27 = (164864, 19798688, 6199536, 2855145888) :=
  statsWU_of_cached (by decide) baseStats_58_27 plateStats_58_27 (by decide +kernel)
theorem groupStats_214_58_27 : statsWU 214 58 27 = (166656, 20181280, 6268388, 2936829728) :=
  statsWU_of_cached (by decide) baseStats_58_27 plateStats_58_27 (by decide +kernel)

def baseRank_59_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 929 1886 2871) (quad 4781 6744 8760 11694)) (n (quad 14703 17787 21779 25865) (quad 30045 35120 40305 45600))) (n (n (quad 51774 58071 64491 71771) (quad 79184 86730 95114 103638)) (n (quad 112302 121779 131400 141165) (quad 151715 162410 173250 184845)))) (n (n (n (quad 196584 208469 221078 233831) (quad 246730 260323 274059 287942)) (n (quad 302488 317177 332013 347482) (quad 363093 378852 395213 411716))) (n (n (quad 428367 445590 462954 480467) (quad 498521 516716 535060 553915)) (n (quad 572910 592055 611680 631445) (quad 651360 671725 692229 712884))))) (n (n (n (n (quad 733958 755171 776535 798288) (quad 820179 842222 864623 887162)) (n (quad 909853 932872 956028 979337) (quad 1002943 1026686 1050582 1074745))) (n (n (quad 1099044 1123497 1148186 1173011) (quad 1197990 1223175 1248495 1273970)) (n (quad 1299620 1325405 1351345 1377430) (quad 1403650 1429996 1456459 1483030)))) (n (n (n (quad 1509701 1536464 1563311 1590235) (quad 1617229 1644286 1671400 1698565)) (n (quad 1725775 1753025 1780310 1807625) (quad 1834966 1862329 1889710 1917106))) (n (n (quad 1944514 1971931 1999355 2026784) (quad 2054216 2081650 2109085 2136520)) (n (quad 2163955 2191390 2218825 2246260) (quad 2273695 2301130 2328565 2356000)))))) (quadraticTree 7 2383435 27435 0)) (quadraticTree 8 5895115 27435 0)) (quadraticTree 9 12918475 27435 0))
def tailRank_59_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17390)))) (n (n (n (quad 19566 21937 24514 27307) (quad 30326 33581 37083 40841)) (n (quad 44866 49168 53757 58643) (quad 63837 69348 75187 81364))) (n (n (quad 87889 94772 102024 109654) (quad 117673 126091 134918 144164)) (n (quad 153840 163955 174520 185545) (quad 197040 209015 221481 234447))))) (n (n (n (n (quad 247924 261922 276451 291521) (quad 307143 323326 340081 357418)) (n (quad 375347 393878 413022 432788) (quad 453187 474229 495924 518282))) (n (n (quad 541314 565029 589438 614551) (quad 640378 666929 694215 722245)) (n (quad 751030 780580 810905 842015) (quad 873920 906629 940151 974495)))) (n (n (n (quad 1009669 1045681 1082539 1120250) (quad 1158821 1198259 1238570 1279760)) (n (quad 1321835 1364800 1408660 1453420) (quad 1499084 1545656 1593140 1641539))) (n (n (quad 1690856 1741094 1792255 1844341) (quad 1897354 1951295 2006165 2061965)) (n (quad 2118695 2176355 2234945 2294465) (quad 2354915 2416295 2478605 2541845)))))) (quadraticTree 7 2606015 65100 930)) (quadraticTree 8 18497855 184140 930)) (quadraticTree 9 95992895 422220 930))
theorem rank_eq_59_30 : buildWUTables 59 30 = (baseRank_59_30, tailRank_59_30) := by
  decide +kernel
private theorem baseStats_59_30 : tailBase 59 30 = (27435, 1128245, 930465, 50321525) := by decide +kernel
private theorem plateStats_59_30 : tailPlate 59 30 = (930, 36425) := by decide +kernel
theorem groupStats_141_59_30 : statsWU 141 59 30 = (104625, 8847245, 3953740, 866528585) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_142_59_30 : statsWU 142 59 30 = (105555, 8979305, 3990165, 885281105) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_143_59_30 : statsWU 143 59 30 = (106485, 9112295, 4026590, 904298675) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_144_59_30 : statsWU 144 59 30 = (107415, 9246215, 4063015, 923583155) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_164_59_30 : statsWU 164 59 30 = (126015, 12119915, 4791515, 1368188255) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_165_59_30 : statsWU 165 59 30 = (126945, 12273365, 4827940, 1393507505) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_189_59_30 : statsWU 189 59 30 = (149265, 16235165, 5702140, 2097796505) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_190_59_30 : statsWU 190 59 30 = (150195, 16411865, 5738565, 2131369505) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_191_59_30 : statsWU 191 59 30 = (151125, 16589495, 5774990, 2165296835) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_192_59_30 : statsWU 192 59 30 = (152055, 16768055, 5811415, 2199580355) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_193_59_30 : statsWU 193 59 30 = (152985, 16947545, 5847840, 2234221925) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_197_59_30 : statsWU 197 59 30 = (156705, 17674805, 5993540, 2376405905) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_198_59_30 : statsWU 198 59 30 = (157635, 17858945, 6029965, 2412865625) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_199_59_30 : statsWU 199 59 30 = (158565, 18044015, 6066390, 2449694555) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_200_59_30 : statsWU 200 59 30 = (159495, 18230015, 6102815, 2486894555) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_201_59_30 : statsWU 201 59 30 = (160425, 18416945, 6139240, 2524467485) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_204_59_30 : statsWU 204 59 30 = (163215, 18983315, 6248515, 2639442455) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_219_59_30 : statsWU 219 59 30 = (177165, 21940715, 6794890, 3266671655) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_220_59_30 : statsWU 220 59 30 = (178095, 22145315, 6831315, 3311683655) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_221_59_30 : statsWU 221 59 30 = (179025, 22350845, 6867740, 3357105785) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_222_59_30 : statsWU 222 59 30 = (179955, 22557305, 6904165, 3402939905) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_223_59_30 : statsWU 223 59 30 = (180885, 22764695, 6940590, 3449187875) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_239_59_30 : statsWU 239 59 30 = (195765, 26209415, 7523390, 4246956755) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_240_59_30 : statsWU 240 59 30 = (196695, 26432615, 7559815, 4300524755) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_241_59_30 : statsWU 241 59 30 = (197625, 26656745, 7596240, 4354540085) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_242_59_30 : statsWU 242 59 30 = (198555, 26881805, 7632665, 4409004605) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_243_59_30 : statsWU 243 59 30 = (199485, 27107795, 7669090, 4463920175) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)
theorem groupStats_247_59_30 : statsWU 247 59 30 = (203205, 28021055, 7814790, 4688130155) :=
  statsWU_of_cached (by decide) baseStats_59_30 plateStats_59_30 (by decide +kernel)

def baseRank_60_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 960 1949 2966) (quad 4939 6967 9048 12078)) (n (quad 15186 18369 22491 26711) (quad 31025 36265 41620 47085))) (n (n (quad 53460 59964 66591 74109) (quad 81767 89558 98218 107026)) (n (quad 115974 125766 135711 145800) (quad 156705 167765 178970 190960)))) (n (n (n (quad 203105 215395 228439 241638) (quad 254982 269049 283271 297638)) (n (quad 312697 327911 343270 359290) (quad 375465 391785 408735 425840))) (n (n (quad 443090 460939 478943 497092) (quad 515809 534681 553698 573252)) (n (quad 592961 612815 633175 653690) (quad 674350 695485 716775 738210))))) (n (n (n (n (quad 760089 782123 804302 826894) (quad 849641 872533 895807 919236)) (n (quad 942810 966735 990815 1015040) (quad 1039585 1064285 1089130 1114264))) (n (n (quad 1139553 1164987 1190679 1216526) (quad 1242518 1268737 1295111 1321630)) (n (quad 1348345 1375215 1402230 1429410) (quad 1456745 1484225 1511840 1539581)))) (n (n (n (quad 1567439 1595405 1623471 1651629) (quad 1679871 1708190 1736579 1765031)) (n (quad 1793540 1822100 1850705 1879350) (quad 1908030 1936740 1965476 1994234))) (n (n (quad 2023010 2051801 2080604 2109416) (quad 2138235 2167059 2195886 2224715)) (n (quad 2253545 2282375 2311205 2340035) (quad 2368865 2397695 2426525 2455355)))))) (quadraticTree 7 2484185 28830 0)) (quadraticTree 8 6174425 28830 0)) (quadraticTree 9 13554905 28830 0))
def tailRank_60_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19568 21941 24521 27318) (quad 30342 33604 37114 40882)) (n (quad 44919 49235 53840 58745) (quad 63960 69495 75361 81568))) (n (n (quad 88126 95046 102338 110012) (quad 118079 126549 135432 144739)) (n (quad 154480 164665 175305 186410) (quad 197990 210056 222618 235686))))) (n (n (n (n (quad 249271 263383 278032 293229) (quad 308984 325307 342209 359700)) (n (quad 377790 396490 415810 435760) (quad 456351 477593 499496 522071))) (n (n (quad 545328 569277 593929 619294) (quad 645382 672204 699770 728090)) (n (quad 757175 787035 817680 849121) (quad 881368 914431 948320 983044)))) (n (n (n (quad 1018612 1055033 1092315 1130466) (quad 1169494 1209406 1250209 1291910)) (n (quad 1334515 1378030 1422461 1467813) (quad 1514091 1561300 1609444 1658527))) (n (n (quad 1708553 1759525 1811446 1864319) (quad 1918146 1972929 2028670 2085370)) (n (quad 2143030 2201651 2261233 2321776) (quad 2383280 2445745 2509171 2573558)))))) (quadraticTree 7 2638906 66309 961)) (quadraticTree 8 18937466 189317 961)) (quadraticTree 9 98769658 435333 961))
theorem rank_eq_60_33 : buildWUTables 60 33 = (baseRank_60_33, tailRank_60_33) := by
  decide +kernel
private theorem baseStats_60_33 : tailBase 60 33 = (28830, 1206055, 994790, 54714535) := by decide +kernel
private theorem plateStats_60_33 : tailPlate 60 33 = (961, 38285) := by decide +kernel
theorem groupStats_167_60_33 : statsWU 167 60 33 = (132618, 12985993, 5129570, 1492610785) :=
  statsWU_of_cached (by decide) baseStats_60_33 plateStats_60_33 (by decide +kernel)
theorem groupStats_168_60_33 : statsWU 168 60 33 = (133579, 13147441, 5167855, 1519734049) :=
  statsWU_of_cached (by decide) baseStats_60_33 plateStats_60_33 (by decide +kernel)

def baseRank_77_35 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1547 3128 4749) (quad 7907 11136 14437 19267)) (n (quad 24198 29234 35785 42467) (quad 49282 57597 66069 74700))) (n (n (quad 84813 95106 105581 117517) (quad 129653 141991 155766 169758)) (n (quad 183969 199590 215442 231527) (quad 248992 266699 284650 303948)))) (n (n (n (quad 323496 343296 364407 385773) (quad 407396 430292 453446 476862)) (n (quad 501511 526422 551597 577967) (quad 604599 631500 659553 687872))) (n (n (quad 716459 746160 776124 806361) (quad 837667 869240 901084 933959)) (n (quad 967098 1000513 1034914 1069583) (quad 1104526 1140417 1176573 1213008))))) (n (n (n (n (quad 1250346 1287953 1325837 1364586) (quad 1403601 1442898 1483015 1523402)) (n (quad 1564069 1605518 1647234 1689235) (quad 1731973 1774982 1818274 1862265))) (n (n (quad 1906524 1951071 1996272 2041745) (quad 2087504 2133879 2180523 2227458)) (n (quad 2274964 2322743 2370811 2419412) (quad 2468283 2517448 2567101 2617028)))) (n (n (n (quad 2667247 2717916 2768856 2820093) (quad 2871735 2923652 2975864 3028443)) (n (quad 3081294 3134445 3187918 3241667) (quad 3295714 3350045 3404650 3459515))) (n (n (quad 3514663 3570047 3625690 3681579) (quad 3737703 3794049 3850641 3907431)) (n (quad 3964443 4021665 4079085 4136692) (quad 4194475 4252423 4310526 4368774)))))) (n (n (n (n (n (quad 4427157 4485666 4544292 4603026) (quad 4661860 4720786 4779796 4838883)) (n (quad 4898040 4957260 5016537 5075865) (quad 5135238 5194651 5254099 5313577))) (n (n (quad 5373081 5432607 5492151 5551710) (quad 5611281 5670861 5730448 5790040)) (n (quad 5849635 5909232 5968830 6028428) (quad 6088026 6147624 6207222 6266820)))) (quadraticTree 5 6326418 59598 0)) (quadraticTree 6 8233554 59598 0))) (quadraticTree 8 12047826 59598 0)) (quadraticTree 9 27304914 59598 0))
def tailRank_77_35 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33669 37216 41033)) (n (quad 45134 49530 54235 59260) (quad 64620 70325 76391 82828))) (n (n (quad 89652 96873 104508 112566) (quad 121064 130012 139426 149316)) (n (quad 159699 170584 181988 193921) (quad 206399 219432 233037 247223))))) (n (n (n (n (quad 262007 277399 293415 310065) (quad 327366 345327 363965 383290)) (n (quad 403318 424059 445530 467740) (quad 490706 514438 538952 564258))) (n (n (quad 590373 617306 645074 673687) (quad 703161 733506 764739 796869)) (n (quad 829913 863881 898789 934647) (quad 971472 1009273 1048067 1087864)))) (n (n (n (quad 1128680 1170525 1213416 1257362) (quad 1302380 1348480 1395678 1443984)) (n (quad 1493415 1543980 1595696 1648573) (quad 1702627 1757868 1814312 1871969))) (n (n (quad 1930854 1990978 2052355 2114996) (quad 2178915 2244123 2310633 2378457)) (n (quad 2447607 2518095 2589933 2663132) (quad 2737703 2813657 2891004 2969754)))))) (n (n (n (n (n (quad 3049917 3131502 3214518 3298974) (quad 3384878 3472238 3561062 3651357)) (n (quad 3743130 3836388 3931137 4027383) (quad 4125132 4224389 4325159 4427447))) (n (n (quad 4531257 4636593 4743459 4851858) (quad 4961793 5073267 5186282 5300840)) (n (quad 5416943 5534592 5653788 5774532) (quad 5896824 6020664 6146052 6272988)))) (quadraticTree 5 6401472 130032 1548)) (quadraticTree 6 11330304 179568 1548))) (quadraticTree 8 25943424 278640 1548)) (quadraticTree 9 147801984 674928 1548))
theorem rank_eq_77_35 : buildWUTables 77 35 = (baseRank_77_35, tailRank_77_35) := by
  decide +kernel
private theorem baseStats_77_35 : tailBase 77 35 = (59598, 3209262, 2632896, 187285812) := by decide +kernel
private theorem plateStats_77_35 : tailPlate 77 35 = (1548, 78918) := by decide +kernel
theorem groupStats_200_77_35 : statsWU 200 77 35 = (251550, 29794614, 12418728, 4115295564) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_201_77_35 : statsWU 201 77 35 = (253098, 30105762, 12497646, 4177836312) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_203_77_35 : statsWU 203 77 35 = (256194, 30732702, 12655482, 4304792436) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_204_77_35 : statsWU 204 77 35 = (257742, 31048494, 12734400, 4369214004) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_205_77_35 : statsWU 205 77 35 = (259290, 31365834, 12813318, 4434268704) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_207_77_35 : statsWU 207 77 35 = (262386, 32005158, 12971154, 4566289884) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_208_77_35 : statsWU 208 77 35 = (263934, 32327142, 13050072, 4633262556) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_210_77_35 : statsWU 210 77 35 = (267030, 32975754, 13207908, 4769147544) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_212_77_35 : statsWU 212 77 35 = (270126, 33630558, 13365744, 4907639364) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_224_77_35 : statsWU 224 77 35 = (288702, 37689414, 14312760, 5794720764) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_225_77_35 : statsWU 225 77 35 = (290250, 38037714, 14391678, 5873088264) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_226_77_35 : statsWU 226 77 35 = (291798, 38387562, 14470596, 5952153912) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_227_77_35 : statsWU 227 77 35 = (293346, 38738958, 14549514, 6031920804) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_228_77_35 : statsWU 228 77 35 = (294894, 39091902, 14628432, 6112392036) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_229_77_35 : statsWU 229 77 35 = (296442, 39446394, 14707350, 6193570704) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_230_77_35 : statsWU 230 77 35 = (297990, 39802434, 14786268, 6275459904) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_231_77_35 : statsWU 231 77 35 = (299538, 40160022, 14865186, 6358062732) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_232_77_35 : statsWU 232 77 35 = (301086, 40519158, 14944104, 6441382284) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_233_77_35 : statsWU 233 77 35 = (302634, 40879842, 15023022, 6525421656) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_234_77_35 : statsWU 234 77 35 = (304182, 41242074, 15101940, 6610183944) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_235_77_35 : statsWU 235 77 35 = (305730, 41605854, 15180858, 6695672244) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_236_77_35 : statsWU 236 77 35 = (307278, 41971182, 15259776, 6781889652) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_237_77_35 : statsWU 237 77 35 = (308826, 42338058, 15338694, 6868839264) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_239_77_35 : statsWU 239 77 35 = (311922, 43076454, 15496530, 7044947484) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_241_77_35 : statsWU 241 77 35 = (315018, 43821042, 15654366, 7224021672) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_242_77_35 : statsWU 242 77 35 = (316566, 44195658, 15733284, 7314678744) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_243_77_35 : statsWU 243 77 35 = (318114, 44571822, 15812202, 7406086596) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_244_77_35 : statsWU 244 77 35 = (319662, 44949534, 15891120, 7498248324) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_245_77_35 : statsWU 245 77 35 = (321210, 45328794, 15970038, 7591167024) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_247_77_35 : statsWU 247 77 35 = (324306, 46091958, 16127874, 7779287724) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_249_77_35 : statsWU 249 77 35 = (327402, 46861314, 16285710, 7970473464) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_252_77_35 : statsWU 252 77 35 = (332046, 48026958, 16522464, 8263053204) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_253_77_35 : statsWU 253 77 35 = (333594, 48418602, 16601382, 8362139136) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)

def baseRank_78_38 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1598 3233 4906) (quad 8172 11510 14921 19917)) (n (quad 25017 30222 37001 43913) (quad 50959 59565 68330 77255))) (n (n (quad 87723 98373 109206 121562) (quad 134120 146881 161142 175622)) (n (quad 190322 206496 222903 239544) (quad 257630 275960 294535 314523)))) (n (n (n (quad 334763 355256 377127 399255) (quad 421641 445367 469352 493597)) (n (quad 519142 544946 571012 598336) (quad 625920 653766 682830 712153))) (n (n (quad 741740 772503 803526 834813) (quad 867236 899918 932866 966908)) (n (quad 1001210 1035778 1071400 1107281) (quad 1143430 1180591 1218012 1255701))))) (n (n (n (n (quad 1294362 1333282 1372472 1412592) (quad 1452972 1493622 1535162 1576961)) (n (quad 1619032 1661951 1705130 1748581) (quad 1792840 1837358 1882150 1927708))) (n (n (quad 1973526 2019618 2066436 2113513) (quad 2160866 2208903 2257200 2305773)) (n (quad 2354990 2404466 2454220 2504576) (quad 2555192 2606086 2657542 2709257)))) (n (n (n (quad 2761252 2813767 2866542 2919597) (quad 2973132 3026926 3081002 3135516)) (n (quad 3190290 3245346 3300800 3356513) (quad 3412510 3468863 3525476 3582373))) (n (n (quad 3639586 3697058 3754816 3812848) (quad 3871140 3929718 3988530 4047602)) (n (quad 4106921 4166474 4226249 4286234) (quad 4346417 4406787 4467333 4528044)))))) (n (n (n (n (n (quad 4588910 4649921 4711067 4772339) (quad 4833728 4895225 4956822 5018511)) (n (quad 5080284 5142134 5204054 5266037) (quad 5328077 5390168 5452304 5514480))) (n (n (quad 5576691 5638932 5701199 5763488) (quad 5825795 5888117 5950451 6012794)) (n (quad 6075144 6137499 6199857 6262217) (quad 6324578 6386939 6449300 6511661)))) (quadraticTree 5 6574022 62361 0)) (quadraticTree 6 8569574 62361 0))) (quadraticTree 8 12560678 62361 0)) (quadraticTree 9 28525094 62361 0))
def tailRank_78_38 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45149 49557 54277 59324) (quad 64710 70449 76554 83039))) (n (n (quad 89916 97200 104903 113039) (quad 121621 130663 140177 150178)) (n (quad 160678 171691 183230 195309) (quad 207940 221138 234915 249285))))) (n (n (n (n (quad 264261 279857 296085 312960) (quad 330494 348701 367594 387187)) (n (quad 407492 428524 450295 472819) (quad 496109 520179 545041 570710))) (n (n (quad 597198 624519 652686 681713) (quad 711612 742398 774083 806681)) (n (quad 840205 874669 910085 946468) (quad 983830 1022185 1061546 1101927)))) (n (n (n (quad 1143340 1185800 1229319 1273911) (quad 1319589 1366367 1414257 1463274)) (n (quad 1513430 1564739 1617214 1670869) (quad 1725716 1781770 1839043 1897549))) (n (n (quad 1957301 2018313 2080597 2144168) (quad 2209038 2275221 2342730 2411578)) (n (quad 2481778 2553343 2626285 2700616) (quad 2776348 2853492 2932059 3012060)))))) (n (n (n (n (n (quad 3093505 3176404 3260767 3346603) (quad 3433921 3522730 3613038 3704853)) (n (quad 3798183 3893035 3989416 4087333) (quad 4186792 4287799 4390360 4494480))) (n (n (quad 4600164 4707417 4816243 4926646) (quad 5038630 5152198 5267353 5384098)) (n (quad 5502435 5622366 5743893 5867017) (quad 5991739 6118060 6245980 6375499)))) (quadraticTree 5 6506617 132717 1599)) (quadraticTree 6 11546665 183885 1599))) (quadraticTree 8 26538889 286221 1599)) (quadraticTree 9 152002825 695565 1599))
theorem rank_eq_78_38 : buildWUTables 78 38 = (baseRank_78_38, tailRank_78_38) := by
  decide +kernel
private theorem baseStats_78_38 : tailBase 78 38 = (62361, 3403738, 2805218, 201265064) := by decide +kernel
private theorem plateStats_78_38 : tailPlate 78 38 = (1599, 82862) := by decide +kernel
theorem groupStats_204_78_38 : statsWU 204 78 38 = (265434, 32037031, 13328692, 4511489489) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_244_78_38 : statsWU 244 78 38 = (329394, 46396051, 16643172, 7743612149) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_245_78_38 : statsWU 245 78 38 = (330993, 46787806, 16726034, 7839592124) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_246_78_38 : statsWU 246 78 38 = (332592, 47181160, 16808896, 7936357208) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_247_78_38 : statsWU 247 78 38 = (334191, 47576113, 16891758, 8033910599) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_248_78_38 : statsWU 248 78 38 = (335790, 47972665, 16974620, 8132255495) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_249_78_38 : statsWU 249 78 38 = (337389, 48370816, 17057482, 8231395094) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_250_78_38 : statsWU 250 78 38 = (338988, 48770566, 17140344, 8331332594) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_251_78_38 : statsWU 251 78 38 = (340587, 49171915, 17223206, 8432071193) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_252_78_38 : statsWU 252 78 38 = (342186, 49574863, 17306068, 8533614089) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_253_78_38 : statsWU 253 78 38 = (343785, 49979410, 17388930, 8635964480) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_254_78_38 : statsWU 254 78 38 = (345384, 50385556, 17471792, 8739125564) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_255_78_38 : statsWU 255 78 38 = (346983, 50793301, 17554654, 8843100539) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_256_78_38 : statsWU 256 78 38 = (348582, 51202645, 17637516, 8947892603) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_257_78_38 : statsWU 257 78 38 = (350181, 51613588, 17720378, 9053504954) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_258_78_38 : statsWU 258 78 38 = (351780, 52026130, 17803240, 9159940790) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_259_78_38 : statsWU 259 78 38 = (353379, 52440271, 17886102, 9267203309) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_260_78_38 : statsWU 260 78 38 = (354978, 52856011, 17968964, 9375295709) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_261_78_38 : statsWU 261 78 38 = (356577, 53273350, 18051826, 9484221188) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_262_78_38 : statsWU 262 78 38 = (358176, 53692288, 18134688, 9593982944) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_263_78_38 : statsWU 263 78 38 = (359775, 54112825, 18217550, 9704584175) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_265_78_38 : statsWU 265 78 38 = (362973, 54958696, 18383274, 9928317854) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_266_78_38 : statsWU 266 78 38 = (364572, 55384030, 18466136, 10041456698) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_267_78_38 : statsWU 267 78 38 = (366171, 55810963, 18548998, 10155447809) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_268_78_38 : statsWU 268 78 38 = (367770, 56239495, 18631860, 10270294385) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_269_78_38 : statsWU 269 78 38 = (369369, 56669626, 18714722, 10385999624) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_270_78_38 : statsWU 270 78 38 = (370968, 57101356, 18797584, 10502566724) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_271_78_38 : statsWU 271 78 38 = (372567, 57534685, 18880446, 10619998883) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_272_78_38 : statsWU 272 78 38 = (374166, 57969613, 18963308, 10738299299) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_273_78_38 : statsWU 273 78 38 = (375765, 58406140, 19046170, 10857471170) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_274_78_38 : statsWU 274 78 38 = (377364, 58844266, 19129032, 10977517694) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_275_78_38 : statsWU 275 78 38 = (378963, 59283991, 19211894, 11098442069) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_276_78_38 : statsWU 276 78 38 = (380562, 59725315, 19294756, 11220247493) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_277_78_38 : statsWU 277 78 38 = (382161, 60168238, 19377618, 11342937164) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_278_78_38 : statsWU 278 78 38 = (383760, 60612760, 19460480, 11466514280) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_279_78_38 : statsWU 279 78 38 = (385359, 61058881, 19543342, 11590982039) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_280_78_38 : statsWU 280 78 38 = (386958, 61506601, 19626204, 11716343639) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_281_78_38 : statsWU 281 78 38 = (388557, 61955920, 19709066, 11842602278) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_282_78_38 : statsWU 282 78 38 = (390156, 62406838, 19791928, 11969761154) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_283_78_38 : statsWU 283 78 38 = (391755, 62859355, 19874790, 12097823465) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_284_78_38 : statsWU 284 78 38 = (393354, 63313471, 19957652, 12226792409) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_285_78_38 : statsWU 285 78 38 = (394953, 63769186, 20040514, 12356671184) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_286_78_38 : statsWU 286 78 38 = (396552, 64226500, 20123376, 12487462988) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_287_78_38 : statsWU 287 78 38 = (398151, 64685413, 20206238, 12619171019) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_288_78_38 : statsWU 288 78 38 = (399750, 65145925, 20289100, 12751798475) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)

def baseRank_79_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1639 3316 5031) (quad 8381 11804 15300 20424)) (n (quad 25653 30987 37939 45025) (quad 52245 61070 70055 79200))) (n (n (quad 89934 100851 111951 124621) (quad 137494 150570 165194 180038)) (n (quad 195102 211689 228510 245565) (quad 264115 282910 301950 322454)))) (n (n (n (quad 343211 364221 386661 409359) (quad 432315 456664 481273 506142)) (n (quad 532364 558846 585588 613643) (quad 641957 670532 700379 730485))) (n (n (quad 760852 792451 824308 856427) (quad 889737 923305 957135 992116)) (n (quad 1027354 1062855 1099466 1136334) (quad 1173465 1211666 1250123 1288844))))) (n (n (n (n (quad 1328594 1368600 1408870 1450129) (quad 1491643 1533422 1576149 1619131)) (n (quad 1662378 1706533 1750942 1795617) (quad 1841159 1886955 1933017 1979906))) (n (n (quad 2027048 2074457 2122652 2171100) (quad 2219815 2269276 2318989 2368970)) (n (quad 2419656 2470594 2521800 2573671) (quad 2625793 2678184 2731199 2784465)))) (n (n (n (quad 2838000 2892119 2946488 3001127) (quad 3056309 3111741 3167443 3223648)) (n (quad 3280102 3336827 3394014 3451450) (quad 3509157 3567286 3625663 3684312))) (n (n (quad 3743342 3802620 3862170 3922061) (quad 3982199 4042610 4103321 4164279)) (n (quad 4225510 4287001 4348739 4410711) (quad 4472905 4535309 4597911 4660700)))))) (n (n (n (n (n (quad 4723665 4786795 4850080 4913510) (quad 4977075 5040766 5104574 5168490)) (n (quad 5232506 5296614 5360806 5425075) (quad 5489414 5553816 5618275 5682785))) (n (n (quad 5747340 5811935 5876565 5941225) (quad 6005911 6070619 6135345 6200086)) (n (quad 6264839 6329601 6394370 6459144) (quad 6523921 6588700 6653480 6718260)))) (quadraticTree 5 6783040 64780 0)) (quadraticTree 6 8856000 64780 0))) (quadraticTree 8 13001920 64780 0)) (quadraticTree 9 29585600 64780 0))
def tailRank_79_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49559 54282 59332) (quad 64723 70468 76581 83075))) (n (n (quad 89964 97261 104980 113134) (quad 121737 130802 140343 150373)) (n (quad 160906 171955 183534 195656) (quad 208335 221584 235417 249847))))) (n (n (n (n (quad 264888 280553 296856 313810) (quad 331429 349726 368715 388409)) (n (quad 408822 429967 451858 474508) (quad 497931 522140 547149 572971))) (n (n (quad 599620 627109 655452 684662) (quad 714753 745738 777631 810445)) (n (quad 844194 878891 914550 951184) (quad 988807 1027432 1067073 1107743)))) (n (n (n (quad 1149456 1192225 1236064 1280986) (quad 1327005 1374134 1422387 1471777)) (n (quad 1522318 1574023 1626906 1680980) (quad 1736259 1792756 1850485 1909459))) (n (n (quad 1969692 2031197 2093988 2158078) (quad 2223481 2290210 2358279 2427701)) (n (quad 2498490 2570659 2644221 2719189) (quad 2795575 2873391 2952649 3033360)))))) (n (n (n (n (n (quad 3115535 3199185 3284320 3370950) (quad 3459085 3548734 3639906 3732610)) (n (quad 3826854 3922646 4019994 4118905) (quad 4219386 4321444 4425085 4530315))) (n (n (quad 4637140 4745565 4855595 4967235) (quad 5080489 5195361 5311855 5429974)) (n (quad 5549721 5671099 5794110 5918756) (quad 6045039 6172960 6302520 6433720)))) (quadraticTree 5 6566560 134480 1640)) (quadraticTree 6 11683360 186960 1640))) (quadraticTree 8 26955040 291920 1640)) (quadraticTree 9 155216160 711760 1640))
theorem rank_eq_79_41 : buildWUTables 79 41 = (baseRank_79_41, tailRank_79_41) := by
  decide +kernel
private theorem baseStats_79_41 : tailBase 79 41 = (64780, 3581760, 2952820, 214532500) := by decide +kernel
private theorem plateStats_79_41 : tailPlate 79 41 = (1640, 86100) := by decide +kernel
theorem groupStats_241_79_41 : statsWU 241 79 41 = (332100, 46352960, 16987120, 7649770980) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_242_79_41 : statsWU 242 79 41 = (333740, 46749840, 17073220, 7745815940) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_243_79_41 : statsWU 243 79 41 = (335380, 47148360, 17159320, 7842656300) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_244_79_41 : statsWU 244 79 41 = (337020, 47548520, 17245420, 7940295340) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_245_79_41 : statsWU 245 79 41 = (338660, 47950320, 17331520, 8038736340) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_246_79_41 : statsWU 246 79 41 = (340300, 48353760, 17417620, 8137982580) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_247_79_41 : statsWU 247 79 41 = (341940, 48758840, 17503720, 8238037340) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_248_79_41 : statsWU 248 79 41 = (343580, 49165560, 17589820, 8338903900) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_249_79_41 : statsWU 249 79 41 = (345220, 49573920, 17675920, 8440585540) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_250_79_41 : statsWU 250 79 41 = (346860, 49983920, 17762020, 8543085540) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_251_79_41 : statsWU 251 79 41 = (348500, 50395560, 17848120, 8646407180) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_252_79_41 : statsWU 252 79 41 = (350140, 50808840, 17934220, 8750553740) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_253_79_41 : statsWU 253 79 41 = (351780, 51223760, 18020320, 8855528500) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_254_79_41 : statsWU 254 79 41 = (353420, 51640320, 18106420, 8961334740) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_255_79_41 : statsWU 255 79 41 = (355060, 52058520, 18192520, 9067975740) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_256_79_41 : statsWU 256 79 41 = (356700, 52478360, 18278620, 9175454780) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_257_79_41 : statsWU 257 79 41 = (358340, 52899840, 18364720, 9283775140) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_258_79_41 : statsWU 258 79 41 = (359980, 53322960, 18450820, 9392940100) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_259_79_41 : statsWU 259 79 41 = (361620, 53747720, 18536920, 9502952940) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_260_79_41 : statsWU 260 79 41 = (363260, 54174120, 18623020, 9613816940) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_261_79_41 : statsWU 261 79 41 = (364900, 54602160, 18709120, 9725535380) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_262_79_41 : statsWU 262 79 41 = (366540, 55031840, 18795220, 9838111540) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_263_79_41 : statsWU 263 79 41 = (368180, 55463160, 18881320, 9951548700) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_264_79_41 : statsWU 264 79 41 = (369820, 55896120, 18967420, 10065850140) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_265_79_41 : statsWU 265 79 41 = (371460, 56330720, 19053520, 10181019140) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_266_79_41 : statsWU 266 79 41 = (373100, 56766960, 19139620, 10297058980) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_267_79_41 : statsWU 267 79 41 = (374740, 57204840, 19225720, 10413972940) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_268_79_41 : statsWU 268 79 41 = (376380, 57644360, 19311820, 10531764300) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_269_79_41 : statsWU 269 79 41 = (378020, 58085520, 19397920, 10650436340) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_270_79_41 : statsWU 270 79 41 = (379660, 58528320, 19484020, 10769992340) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_271_79_41 : statsWU 271 79 41 = (381300, 58972760, 19570120, 10890435580) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_272_79_41 : statsWU 272 79 41 = (382940, 59418840, 19656220, 11011769340) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_273_79_41 : statsWU 273 79 41 = (384580, 59866560, 19742320, 11133996900) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_274_79_41 : statsWU 274 79 41 = (386220, 60315920, 19828420, 11257121540) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_275_79_41 : statsWU 275 79 41 = (387860, 60766920, 19914520, 11381146540) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_276_79_41 : statsWU 276 79 41 = (389500, 61219560, 20000620, 11506075180) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_277_79_41 : statsWU 277 79 41 = (391140, 61673840, 20086720, 11631910740) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_278_79_41 : statsWU 278 79 41 = (392780, 62129760, 20172820, 11758656500) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_279_79_41 : statsWU 279 79 41 = (394420, 62587320, 20258920, 11886315740) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_280_79_41 : statsWU 280 79 41 = (396060, 63046520, 20345020, 12014891740) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)

def baseRank_97_46 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2443 4931 7468) (quad 12440 17503 22658 30240)) (n (quad 37954 45802 56065 66499) (quad 77106 90113 103327 116750))) (n (n (quad 132555 148600 164887 183535) (quad 202453 221643 243170 264994)) (n (quad 287117 311550 336304 361381) (quad 388738 416437 444480 474770)))) (n (n (n (quad 505420 536432 569655 603253) (quad 637228 673375 709909 746832)) (n (quad 785885 825334 865181 907113) (quad 949447 992185 1036960 1082140))) (n (n (quad 1127728 1175303 1223286 1271679) (quad 1322010 1372749 1423902 1476940)) (n (quad 1530389 1584251 1639949 1696056) (quad 1752580 1810886 1869604 1928738))))) (n (n (n (n (quad 1989605 2050882 2112579 2175955) (quad 2239744 2303952 2369790 2436039)) (n (quad 2502711 2570959 2639621 2708705) (quad 2779316 2850339 2921788 2994710))) (n (n (quad 3068047 3141809 3216995 3292594) (quad 3368622 3446020 3523834 3602076)) (n (quad 3681639 3761616 3842025 3923701) (quad 4005794 4088318 4172060 4256217)))) (n (n (n (quad 4340809 4426565 4512739 4599347) (quad 4687070 4775209 4863786 4953424)) (n (quad 5043481 5133975 5225481 5317404) (quad 5409768 5503090 5596832 5691014))) (n (n (quad 5786105 5881614 5977567 6074375) (quad 6171604 6269276 6367754 6466651)) (n (quad 6565995 6666091 6766609 6867573) (quad 6969240 7071327 7173864 7277050)))))) (n (n (n (n (n (quad 7380659 7484717 7589375 7694454) (quad 7799986 7906064 8012566 8119520)) (n (quad 8226971 8334844 8443173 8551945) (quad 8661142 8770794 8880840 8991310))) (n (n (quad 9102187 9213457 9325103 9437156) (quad 9549554 9662328 9775462 9888941)) (n (quad 10002750 10116874 10231299 10346011) (quad 10460996 10576241 10691733 10807459)))) (n (n (n (quad 10923407 11039565 11155921 11272464) (quad 11389183 11506067 11623106 11740290)) (n (quad 11857609 11975054 12092616 12210286) (quad 12328056 12445918 12563864 12681887))) (n (n (quad 12799980 12918136 13036349 13154613) (quad 13272922 13391271 13509655 13628069)) (n (quad 13746509 13864971 13983451 14101946) (quad 14220453 14338969 14457492 14576020))))) (n (n (n (n (quad 14694551 14813084 14931618 15050152) (quad 15168686 15287220 15405754 15524288)) (n (quad 15642822 15761356 15879890 15998424) (quad 16116958 16235492 16354026 16472560))) (quadraticTree 4 16591094 118534 0)) (quadraticTree 5 18487638 118534 0)))) (quadraticTree 8 22280726 118534 0)) (quadraticTree 9 52625430 118534 0))
def tailRank_97_46 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90099 97458 105256 113510) (quad 122235 131449 141166 151405)) (n (quad 162180 173510 185409 197896) (quad 210985 224695 239040 254039))))) (n (n (n (n (quad 269706 286060 303115 320890) (quad 339399 358661 378690 399505)) (n (quad 421120 443554 466821 490940) (quad 515925 541795 568564 596251))) (n (n (quad 624870 654440 684975 716494) (quad 749011 782545 817110 852725)) (n (quad 889404 927166 966025 1006000) (quad 1047105 1089359 1132776 1177375)))) (n (n (n (quad 1223170 1270180 1318419 1367906) (quad 1418655 1470685 1524010 1578649)) (n (quad 1634616 1691930 1750605 1810660) (quad 1872109 1934971 1999260 2064995))) (n (n (quad 2132190 2200864 2271031 2342710) (quad 2415915 2490665 2566974 2644861)) (n (quad 2724340 2805430 2888145 2972504) (quad 3058521 3146215 3235600 3326695)))))) (n (n (n (n (n (quad 3419514 3514076 3610395 3708490) (quad 3808375 3910069 4013586 4118945)) (n (quad 4226160 4335250 4446229 4559116) (quad 4673925 4790675 4909380 5030058))) (n (n (quad 5152724 5277395 5404086 5532814) (quad 5663594 5796442 5931374 6068405)) (n (quad 6207550 6348824 6492241 6637815) (quad 6785560 6935489 7087615 7241951)))) (n (n (n (quad 7398509 7557301 7718339 7881634) (quad 8047197 8215039 8385170 8557600)) (n (quad 8732339 8909396 9088780 9270500) (quad 9454564 9640980 9829756 10020899))) (n (n (quad 10214416 10410314 10608599 10809277) (quad 11012354 11217835 11425725 11636029)) (n (quad 11848751 12063895 12281465 12501464) (quad 12723895 12948761 13176064 13405806))))) (n (n (n (n (quad 13637989 13872614 14109682 14349194) (quad 14591150 14835550 15082394 15331682)) (n (quad 15583414 15837590 16094210 16353274) (quad 16614782 16878734 17145130 17413970))) (quadraticTree 4 17685254 273728 2444)) (quadraticTree 5 22358182 312832 2444)))) (quadraticTree 8 33581030 391040 2444)) (quadraticTree 9 213459430 1016704 2444))
theorem rank_eq_97_46 : buildWUTables 97 46 = (baseRank_97_46, tailRank_97_46) := by
  decide +kernel
private theorem baseStats_97_46 : tailBase 97 46 = (118534, 8063978, 6636118, 593970208) := by decide +kernel
private theorem plateStats_97_46 : tailPlate 97 46 = (2444, 157450) := by decide +kernel
theorem groupStats_243_97_46 : statsWU 243 97 46 = (477802, 69139538, 29781268, 11623737320) :=
  statsWU_of_cached (by decide) baseStats_97_46 plateStats_97_46 (by decide +kernel)
theorem groupStats_246_97_46 : statsWU 246 97 46 = (485134, 70935878, 30253618, 12063845508) :=
  statsWU_of_cached (by decide) baseStats_97_46 plateStats_97_46 (by decide +kernel)
theorem groupStats_247_97_46 : statsWU 247 97 46 = (487578, 71539546, 30411068, 12212951504) :=
  statsWU_of_cached (by decide) baseStats_97_46 plateStats_97_46 (by decide +kernel)
theorem groupStats_315_97_46 : statsWU 315 97 46 = (653770, 118322594, 41117668, 25446404984) :=
  statsWU_of_cached (by decide) baseStats_97_46 plateStats_97_46 (by decide +kernel)
theorem groupStats_340_97_46 : statsWU 340 97 46 = (714870, 138363394, 45053918, 32022964584) :=
  statsWU_of_cached (by decide) baseStats_97_46 plateStats_97_46 (by decide +kernel)
theorem groupStats_341_97_46 : statsWU 341 97 46 = (717314, 139196798, 45211368, 32307155348) :=
  statsWU_of_cached (by decide) baseStats_97_46 plateStats_97_46 (by decide +kernel)

def baseRank_116_54 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3464 6981 10558) (quad 17588 24728 31979 42675)) (n (quad 53530 64549 78998 93656) (quad 108525 126809 145347 164142))) (n (n (quad 186333 208821 231609 257771) (quad 284270 311109 341297 371859)) (n (quad 402798 437058 471726 506805) (quad 545174 583982 623232 665738)))) (n (n (n (quad 708711 752154 798816 845970) (quad 893619 944447 995789 1047648)) (n (quad 1102643 1158171 1214235 1273389) (quad 1333092 1393347 1456643 1520501))) (n (n (quad 1584924 1652336 1720320 1788879) (quad 1860372 1932444 2005098 2080628)) (n (quad 2156742 2233443 2312962 2393068) (quad 2473767 2557223 2641271 2725914))))) (n (n (n (n (quad 2813256 2901190 2989725 3080895) (quad 3172662 3265029 3359973 3455511)) (n (quad 3551655 3650310 3749564 3849422) (quad 3951733 4054640 4158157 4264061))) (n (n (quad 4370566 4477679 4587121 4697161) (quad 4807815 4920732 5034252 5148384)) (n (quad 5264721 5381658 5499213 5618907) (quad 5739206 5860121 5983117 6106715)))) (n (n (n (quad 6230935 6357170 6484012 6611474) (quad 6740893 6870916 7001565 7134105)) (n (quad 7267254 7401027 7536633 7672845) (quad 7809687 7948296 8087516 8227364))) (n (n (quad 8368921 8511086 8653885 8798327) (quad 8943382 9089069 9236341 9384223)) (n (quad 9532743 9682782 9833436 9984726) (quad 10137477 10290840 10444845 10600245)))))) (n (n (n (n (n (quad 10756262 10912919 11070913 11229521) (quad 11388775 11549300 11710444 11872232)) (n (quad 12035233 12198850 12363117 12528531) (quad 12694566 12861249 13029021 13197411))) (n (n (quad 13366455 13536522 13707212 13878554) (quad 14050861 14223788 14397373 14571857)) (n (quad 14746966 14922731 15099337 15276565) (quad 15454455 15633120 15812412 15992364)))) (n (n (n (quad 16173033 16354326 16536285 16718895) (quad 16902134 17086037 17270533 17455656)) (n (quad 17641386 17827707 18014598 18202095) (quad 18390126 18578726 18767876 18957559))) (n (n (quad 19147755 19338501 19529724 19721460) (quad 19913691 20106399 20299566 20493175)) (n (quad 20687209 20881651 21076485 21271695) (quad 21467265 21663180 21859425 22055985))))) (n (n (n (n (quad 22252846 22449994 22647415 22845096) (quad 23043024 23241186 23439570 23638164)) (n (quad 23836956 24035935 24235090 24434410) (quad 24633885 24833505 25033260 25233141))) (n (n (quad 25433139 25633245 25833451 26033749) (quad 26234131 26434590 26635119 26835711)) (n (quad 27036360 27237060 27437805 27638590) (quad 27839410 28040260 28241136 28442034)))) (n (n (n (quad 28642950 28843881 29044824 29245776) (quad 29446735 29647699 29848666 30049635)) (n (quad 30250605 30451575 30652545 30853515) (quad 31054485 31255455 31456425 31657395))) (quadraticTree 4 31858365 200970 0))))) (quadraticTree 8 35073885 200970 0)) (quadraticTree 9 86522205 200970 0))
def tailRank_116_54 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162354 173752 185737 198329) (quad 211545 225406 239929 255135))))) (n (n (n (n (quad 271041 287669 305035 323162) (quad 342066 361770 382290 403650)) (n (quad 425865 448959 472948 497855) (quad 523696 550495 578267 607036))) (n (n (quad 636818 667636 699506 732452) (quad 766489 801641 837924 875361)) (n (quad 913968 953769 994779 1037022) (quad 1080514 1125278 1171330 1218694)))) (n (n (n (quad 1267385 1317427 1368836 1421635) (quad 1475840 1531475 1588555 1647104)) (n (quad 1707138 1768680 1831746 1896360) (quad 1962537 2030301 2099668 2170661))) (n (n (quad 2243296 2317597 2393579 2471266) (quad 2550674 2631826 2714738 2799434)) (n (quad 2885929 2974247 3064404 3156423) (quad 3250320 3346119 3443835 3543492)))))) (n (n (n (n (n (quad 3645106 3748700 3854290 3961900) (quad 4071545 4183249 4297028 4412905)) (n (quad 4530896 4651025 4773307 4897766) (quad 5024418 5153286 5284386 5417742))) (n (n (quad 5553369 5691291 5831524 5974091) (quad 6119008 6266299 6415979 6568072)) (n (quad 6722594 6879568 7039010 7200944) (quad 7365385 7532357 7701876 7873965)))) (n (n (n (quad 8048640 8225925 8405835 8588394) (quad 8773618 8961530 9152146 9345489)) (n (quad 9541575 9740426 9942059 10146495) (quad 10353751 10563848 10776803 10992636))) (n (n (quad 11211365 11433009 11657586 11885115) (quad 12115614 12349101 12585594 12825110)) (n (quad 13067666 13313279 13561965 13813740) (quad 14068620 14326620 14587755 14852040))))) (n (n (n (n (quad 15119489 15390116 15663935 15940959) (quad 16221201 16504674 16791390 17081361)) (n (quad 17374599 17671115 17970920 18274025) (quad 18580440 18890175 19203240 19519644))) (n (n (quad 19839396 20162505 20488979 20818826) (quad 21152054 21488670 21828681 22172094)) (n (quad 22518915 22869150 23222805 23579885) (quad 23940395 24304340 24671724 25042551)))) (n (n (n (quad 25416825 25794549 26175726 26560359) (quad 26948450 27340001 27735014 28133490)) (n (quad 28535430 28940835 29349705 29762040) (quad 30177840 30597105 31019835 31446030))) (quadraticTree 4 31875690 433125 3465))))) (quadraticTree 8 39221490 488565 3465)) (quadraticTree 9 277391730 1375605 3465))
theorem rank_eq_116_54 : buildWUTables 116 54 = (baseRank_116_54, tailRank_116_54) := by
  decide +kernel
private theorem baseStats_116_54 : tailBase 116 54 = (200970, 16374435, 13455750, 1443940575) := by decide +kernel
private theorem plateStats_116_54 : tailPlate 116 54 = (3465, 266805) := by decide +kernel
theorem groupStats_336_116_54 : statsWU 336 116 54 = (966735, 189437325, 72419655, 43672817265) :=
  statsWU_of_cached (by decide) baseStats_116_54 plateStats_116_54 (by decide +kernel)
theorem groupStats_373_116_54 : statsWU 373 116 54 = (1094940, 234950100, 82291440, 59844467760) :=
  statsWU_of_cached (by decide) baseStats_116_54 plateStats_116_54 (by decide +kernel)
theorem groupStats_383_116_54 : statsWU 383 116 54 = (1129590, 248065125, 84959490, 64808790585) :=
  statsWU_of_cached (by decide) baseStats_116_54 plateStats_116_54 (by decide +kernel)

def baseRank_117_57 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3537 7130 10781) (quad 17963 25256 32661 43589)) (n (quad 54680 65934 80700 95678) (quad 110867 129554 148499 167700))) (n (n (quad 190382 213365 236646 263388) (quad 290471 317891 348749 379985)) (n (quad 411594 446615 482048 517887) (quad 557109 596774 636875 680327)))) (n (n (n (quad 724250 768636 816338 864536) (quad 913221 965184 1017665 1070654)) (n (quad 1126880 1183643 1240932 1301414) (quad 1362449 1424025 1488747 1554035))) (n (n (quad 1619876 1688813 1758326 1828401) (quad 1901519 1975220 2049489 2126745)) (n (quad 2204588 2283002 2364344 2446275) (quad 2528778 2614150 2700111 2786646))))) (n (n (n (n (quad 2875988 2965921 3056427 3149681) (quad 3243525 3337944 3435049 3532746)) (n (quad 3631017 3731915 3833404 3935469) (quad 4040099 4145322 4251120 4359424))) (n (n (quad 4468320 4577793 4689710 4802221) (quad 4915308 5030780 5146845 5263488)) (n (quad 5382454 5502015 5622153 5744555) (quad 5867551 5991126 6116903 6243276)))) (n (n (n (quad 6370227 6499321 6629010 6759279) (quad 6891629 7024576 7158102 7293650)) (n (quad 7429794 7566519 7705204 7844487) (quad 7984350 8126114 8268475 8411418))) (n (n (quad 8556200 8701581 8847543 8995285) (quad 9143625 9292548 9443189 9594430)) (n (quad 9746253 9899735 10053816 10208481) (quad 10364743 10521606 10679052 10838036)))))) (n (n (n (n (n (quad 10997620 11157789 11319434 11481681) (quad 11644512 11808760 11973609 12139044)) (n (quad 12305834 12473227 12641205 12810479) (quad 12980355 13150818 13322515 13494816))) (n (n (quad 13667703 13841765 14016430 14191683) (quad 14368049 14545020 14722578 14901190)) (n (quad 15080406 15260211 15441008 15622411) (quad 15804402 15987326 16170855 16354974)))) (n (n (n (quad 16539964 16725561 16911747 17098745) (quad 17286349 17474544 17663489 17853042)) (n (quad 18043185 18234019 18425460 18617493) (quad 18810155 19003426 19197288 19391720))) (n (n (quad 19586761 19782334 19978477 20175171) (quad 20372397 20570136 20768370 20967081)) (n (quad 21166251 21365863 21565900 21766345) (quad 21967182 22168395 22369968 22571886))))) (n (n (n (n (quad 22774134 22976697 23179561 23382712) (quad 23586136 23789820 23993751 24197916)) (n (quad 24402303 24606900 24811695 25016677) (quad 25221835 25427158 25632636 25838259))) (n (n (quad 26044017 26249901 26455902 26662011) (quad 26868220 27074521 27280906 27487368)) (n (quad 27693900 27900495 28107147 28313850) (quad 28520598 28727386 28934209 29141062)))) (n (n (n (quad 29347941 29554842 29761761 29968695) (quad 30175641 30382596 30589558 30796525)) (n (quad 31003495 31210467 31417440 31624413) (quad 31831386 32038359 32245332 32452305))) (quadraticTree 4 32659278 206973 0))))) (quadraticTree 8 35970846 206973 0)) (quadraticTree 9 88955934 206973 0))
def tailRank_117_57 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198344) (quad 211572 225448 239993 255225))))) (n (n (n (n (quad 271166 287834 305250 323433) (quad 342404 362181 382786 404237)) (n (quad 426555 449759 473870 498906) (quad 524889 551837 579771 608710))) (n (n (quad 638675 669684 701759 734918) (quad 769182 804570 841103 878799)) (n (quad 917680 957764 999072 1041623) (quad 1085438 1130535 1176936 1224659)))) (n (n (n (quad 1273725 1324153 1375964 1429176) (quad 1483811 1539887 1597425 1656444)) (n (quad 1716965 1779006 1842589 1907732) (quad 1974456 2042780 2112725 2184309))) (n (n (quad 2257554 2332478 2409102 2487445) (quad 2567528 2649369 2732990 2818409)) (n (quad 2905647 2994723 3085658 3178470) (quad 3273181 3369809 3468375 3568898)))))) (n (n (n (n (n (quad 3671399 3775896 3882411 3990962) (quad 4101570 4214254 4329035 4445931)) (n (quad 4564964 4686152 4809516 4935075) (quad 5062850 5192859 5325124 5459663))) (n (n (quad 5596497 5735645 5877128 6020964) (quad 6167175 6315779 6466797 6620248)) (n (quad 6776153 6934530 7095401 7258784) (quad 7424700 7593168 7764209 7937841)))) (n (n (n (quad 8114086 8292962 8474490 8658689) (quad 8845580 9035181 9227514 9422597)) (n (quad 9620451 9821095 10024550 10230834) (quad 10439969 10651973 10866867 11084670))) (n (n (quad 11305402 11529082 11755730 11985365) (quad 12218006 12453672 12692381 12934151)) (n (quad 13179000 13426945 13678003 13932191) (quad 14189525 14450021 14713695 14980562))))) (n (n (n (n (quad 15250637 15523935 15800470 16080256) (quad 16363307 16649636 16939256 17232180)) (n (quad 17528420 17827988 18130896 18437155) (quad 18746776 19059770 19376147 19695917))) (n (n (quad 20019090 20345675 20675681 21009117) (quad 21345991 21686311 22030085 22377320)) (n (quad 22728023 23082201 23439860 23801006) (quad 24165645 24533782 24905422 25280570)))) (n (n (n (quad 25659230 26041406 26427102 26816321) (quad 27209066 27605340 28005145 28408483)) (n (quad 28815356 29225765 29639711 30057195) (quad 30478217 30902777 31330875 31762511))) (quadraticTree 4 32197685 438712 3538))))) (quadraticTree 8 39641637 495320 3538)) (quadraticTree 9 281923877 1401048 3538))
theorem rank_eq_117_57 : buildWUTables 117 57 = (baseRank_117_57, tailRank_117_57) := by
  decide +kernel
private theorem baseStats_117_57 : tailBase 117 57 = (206973, 17014242, 14016570, 1513482102) := by decide +kernel
private theorem plateStats_117_57 : tailPlate 117 57 = (3538, 275297) := by decide +kernel
theorem groupStats_344_117_57 : statsWU 344 117 57 = (1013637, 202950294, 76784286, 47866143314) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)

def baseRank_135_62 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4661 9383 14176) (quad 23616 33185 42884 57222)) (n (quad 71746 86464 105803 125389) (quad 145224 169665 194406 219453))) (n (n (quad 249084 279069 309411 344315) (quad 379622 415336 455586 496286)) (n (quad 537440 583101 629256 675909) (quad 727037 778700 830902 887544)))) (n (n (n (quad 944759 1002551 1064745 1127547) (quad 1190961 1258736 1327151 1396210)) (n (quad 1469586 1543631 1618349 1697337) (quad 1777020 1857402 1942004 2027324))) (n (n (quad 2113366 2203575 2294522 2386211) (quad 2482011 2578566 2675880 2777246)) (n (quad 2879381 2982289 3089187 3196865) (quad 3305327 3417714 3530889 3644856))))) (n (n (n (n (quad 3762681 3881300 4000719 4123927) (quad 4247936 4372750 4501286 4630626)) (n (quad 4760779 4894582 5029196 5164625) (quad 5303637 5443460 5584106 5728260))) (n (n (quad 5873232 6019026 6168261 6318311) (quad 6469191 6623434 6778499 6934391)) (n (quad 7093579 7253585 7414426 7578485) (quad 7743369 7909085 8077952 8247640)))) (n (n (n (quad 8418168 8591769 8766198 8941464) (quad 9119736 9298832 9478773 9661642)) (n (quad 9845342 10029884 10217287 10405517) (quad 10594597 10786460 10979157 11172701))) (n (n (quad 11368961 11566051 11763996 11964579) (quad 12165999 12368271 12573114 12778790)) (n (quad 12985326 13194355 13404224 13614950) (quad 13828102 14042090 14256943 14474144)))))) (n (n (n (n (n (quad 14692188 14911094 15132281 15354307) (quad 15577203 15802302 16028247 16255059)) (n (quad 16484007 16713797 16944462 17177185) (quad 17410757 17645201 17881636 18118916))) (n (n (quad 18357076 18597149 18838074 19079876) (quad 19323524 19568020 19813401 20060550)) (n (quad 20308554 20557440 20808027 21059465) (quad 21311793 21565744 21820553 22076249)))) (n (n (n (quad 22333501 22591607 22850608 23111087) (quad 23372427 23634659 23898302 24162802)) (n (quad 24428202 24694935 24962532 25231026) (quad 25500786 25771406 26042931 26315644))) (n (n (quad 26589224 26863706 27139309 27415775) (quad 27693151 27971570 28250859 28531055)) (n (quad 28812227 29094265 29377218 29661069) (quad 29945793 30231429 30517896 30805233))))) (n (n (n (n (quad 31093416 31382427 31672242 31962901) (quad 32254322 32546545 32839547 33133309)) (n (quad 33427808 33723085 34019057 34315765) (quad 34613187 34911303 35210091 35509593))) (n (n (quad 35809725 36110529 36411984 36714069) (quad 37016764 37320049 37623904 37928310)) (n (quad 38233248 38538699 38844645 39151068) (quad 39457950 39765274 40073023 40381180)))) (n (n (n (quad 40689729 40998654 41307939 41617569) (quad 41927529 42237804 42548380 42859243)) (n (quad 43170379 43481775 43793418 44105295) (quad 44417394 44729703 45042210 45354904))) (n (n (quad 45667774 45980809 46293999 46607334) (quad 46920804 47234400 47548113 47861934)) (n (quad 48175855 48489868 48803965 49118139) (quad 49432383 49746690 50061054 50375469))))))) (n (n (n (n (n (n (quad 50689929 51004429 51318964 51633529) (quad 51948120 52262733 52577364 52892010)) (n (quad 53206668 53521335 53836009 54150688) (quad 54465370 54780054 55094739 55409424))) (quadraticTree 4 55724109 314685 0)) (quadraticTree 5 60759069 314685 0)) (quadraticTree 6 70828989 314685 0)) (quadraticTree 7 90968829 314685 0))) (quadraticTree 9 131248509 314685 0))
def tailRank_135_62 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271215 287911 305363 323594) (quad 342624 362476 383170 404730)) (n (quad 427175 450530 474814 500052) (quad 526263 553473 581700 610971))) (n (n (quad 641304 672726 705255 738919) (quad 773735 809732 846927 885348)) (n (quad 925013 965950 1008176 1051720) (quad 1096599 1142841 1190464 1239496)))) (n (n (n (quad 1289954 1341867 1395252 1450137) (quad 1506540 1564489 1624001 1685105)) (n (quad 1747818 1812168 1878173 1945861) (quad 2015249 2086366 2159229 2233866))) (n (n (quad 2310295 2388544 2468630 2550582) (quad 2634417 2720163 2807838 2897470)) (n (quad 2989076 3082685 3178314 3275991) (quad 3375734 3477571 3581519 3687607)))))) (n (n (n (n (n (quad 3795852 3906282 4018915 4133779) (quad 4250891 4370280 4491963 4615968)) (n (quad 4742313 4871026 5002124 5135636) (quad 5271579 5409981 5550860 5694244))) (n (n (quad 5840150 5988607 6139632 6293253) (quad 6449488 6608365 6769901 6934125)) (n (quad 7101054 7270716 7443129 7618321) (quad 7796309 7977122 8160777 8347302)))) (n (n (n (quad 8536715 8729044 8924306 9122530) (quad 9323733 9527943 9735178 9945466)) (n (quad 10158824 10375281 10594854 10817571) (quad 11043450 11272519 11504795 11740307))) (n (n (quad 11979072 12221118 12466463 12715135) (quad 12967151 13222540 13481319 13743516)) (n (quad 14009149 14278246 14550824 14826912) (quad 15106527 15389697 15676440 15966783))))) (n (n (n (n (quad 16260744 16558350 16859619 17164577) (quad 17473243 17785642 18101793 18421721)) (n (quad 18745445 19072989 19404373 19739620) (quad 20078750 20421786 20768748 21119658))) (n (n (quad 21474537 21833406 22196286 22563198) (quad 22934162 23309198 23688326 24071565)) (n (quad 24458934 24850452 25246137 25646007) (quad 26050080 26458373 26870903 27287687)))) (n (n (n (quad 27708741 28134081 28563723 28997682) (quad 29435973 29878611 30325610 30776984)) (n (quad 31232747 31692912 32157492 32626500) (quad 33099948 33577848 34060212 34547051))) (n (n (quad 35038376 35534198 36034527 36539373) (quad 37048746 37562655 38081109 38604117)) (n (quad 39131687 39663827 40200545 40741848) (quad 41287743 41838237 42393336 42953046))))))) (n (n (n (n (n (n (quad 43517373 44086322 44659898 45238106) (quad 45820950 46408434 47000562 47597337)) (n (quad 48198762 48804840 49415573 50030963) (quad 50651012 51275721 51905091 52539123))) (quadraticTree 4 53177817 643356 4662)) (quadraticTree 5 64030953 717948 4662)) (quadraticTree 6 89317641 867132 4662)) (quadraticTree 7 154212681 1165500 4662))) (quadraticTree 9 341289417 1762236 4662))
theorem rank_eq_135_62 : buildWUTables 135 62 = (baseRank_135_62, tailRank_135_62) := by
  decide +kernel
private theorem baseStats_135_62 : tailBase 135 62 = (314685, 29870211, 24515547, 3067888929) := by decide +kernel
private theorem plateStats_135_62 : tailPlate 135 62 = (4662, 417543) := by decide +kernel
theorem groupStats_366_135_62 : statsWU 366 135 62 = (1396269, 300807003, 121385523, 75788729961) :=
  statsWU_of_cached (by decide) baseStats_135_62 plateStats_135_62 (by decide +kernel)

end Koala7000.Anchor25QCert
