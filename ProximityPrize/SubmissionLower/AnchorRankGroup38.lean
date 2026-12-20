import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_56_24 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 824 1671 2548) (quad 4238 5978 7769 10365)) (n (quad 13030 15769 19298 22916) (quad 26625 31109 35697 40392))) (n (n (quad 45843 51411 57099 63521) (quad 70070 76749 84137 91659)) (n (quad 99318 107658 116137 124758) (quad 134032 143448 153012 163198)))) (n (n (n (quad 173531 184014 195091 206315) (quad 217695 229635 241727 253974)) (n (quad 266753 279681 292770 306355) (quad 320094 333992 348358 362875))) (n (n (quad 377557 392671 407941 423374) (quad 439211 455201 471360 487887)) (n (quad 504572 521424 538616 555963) (quad 573483 591307 609291 627446))))) (n (n (n (n (quad 645877 664465 683230 702235) (quad 721402 740744 760298 780011)) (n (quad 799905 819975 840209 860622) (quad 881183 901906 922781 943802))) (n (n (quad 964958 986265 1007691 1029251) (quad 1050936 1072739 1094650 1116686)) (n (quad 1138814 1161050 1183386 1205814) (quad 1228326 1250915 1273574 1296296)))) (n (n (n (quad 1319075 1341905 1364780 1387695) (quad 1410645 1433625 1456631 1479659)) (n (quad 1502705 1525766 1548839 1571921) (quad 1595010 1618104 1641201 1664300))) (quadraticTree 4 1687400 23100 0)))) (quadraticTree 7 2057000 23100 0)) (quadraticTree 8 5013800 23100 0)) (quadraticTree 9 10927400 23100 0))
def tailRank_56_24 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9089 10437) (quad 11927 13569 15370 17341)))) (n (n (n (quad 19489 21825 24356 27094) (quad 30045 33222 36631 40285)) (n (quad 44190 48360 52800 57524) (quad 62538 67855 73481 79430))) (n (n (quad 85707 92326 99293 106621) (quad 114316 122392 130854 139716)) (n (quad 148984 158671 168783 179334) (quad 190329 201782 213699 226093))))) (n (n (n (n (quad 238970 252344 266220 280612) (quad 295526 310975 326965 343510)) (n (quad 360615 378294 396553 415405) (quad 434856 454919 475600 496911))) (n (n (quad 518859 541455 564706 588623) (quad 613213 638486 664450 691114)) (n (quad 718486 746575 775389 804936) (quad 835224 866260 898051 930604)))) (n (n (n (quad 963925 998020 1032895 1068555) (quad 1105005 1142250 1180294 1219141)) (n (quad 1258795 1299259 1340536 1382629) (quad 1425540 1469271 1513824 1559200))) (quadraticTree 4 1605400 47025 825)))) (quadraticTree 7 2456800 60225 825)) (quadraticTree 8 16871200 165825 825)) (quadraticTree 9 86250400 377025 825))
theorem rank_eq_56_24 : buildWUTables 56 24 = (baseRank_56_24, tailRank_56_24) := by
  decide +kernel
private theorem baseStats_56_24 : tailBase 56 24 = (23100, 899800, 733500, 38054500) := by decide +kernel
private theorem plateStats_56_24 : tailPlate 56 24 = (825, 30400) := by decide +kernel
theorem groupStats_180_56_24 : statsWU 180 56 24 = (126225, 13068550, 4533500, 1608235750) :=
  statsWU_of_cached (by decide) baseStats_56_24 plateStats_56_24 (by decide +kernel)

def baseRank_57_27 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 867 1760 2681) (quad 4463 6296 8181 10919)) (n (quad 13730 16614 20340 24158) (quad 28067 32804 37649 42600))) (n (n (quad 48362 54245 60246 67038) (quad 73961 81011 88829 96785)) (n (quad 104874 113705 122678 131787) (quad 141609 151575 161678 172465)))) (n (n (n (quad 183396 194466 206188 218056) (quad 230062 242691 255465 268379)) (n (quad 281884 295536 309327 323680) (quad 338179 352819 367989 383307))) (n (n (quad 398765 414724 430830 447078) (quad 463795 480661 497668 515115)) (n (quad 532710 550448 568594 586890) (quad 605328 624145 643111 662221))))) (n (n (n (n (quad 681678 701286 721037 741106) (quad 761325 781689 802339 823141)) (n (quad 844087 865290 886644 908144) (quad 929869 951747 973770 995989))) (n (n (quad 1018360 1040878 1063560 1086396) (quad 1109378 1132495 1155766 1179154)) (n (quad 1202677 1226326 1250092 1273966) (quad 1297940 1322006 1346156 1370383)))) (n (n (n (quad 1394680 1419040 1443457 1467925) (quad 1492438 1516991 1541579 1566197)) (n (quad 1590841 1615507 1640191 1664890) (quad 1689601 1714321 1739048 1763780))) (n (n (quad 1788515 1813252 1837990 1862728) (quad 1887466 1912204 1936942 1961680)) (n (quad 1986418 2011156 2035894 2060632) (quad 2085370 2110108 2134846 2159584)))))) (quadraticTree 7 2184322 24738 0)) (quadraticTree 8 5350786 24738 0)) (quadraticTree 9 11683714 24738 0))
def tailRank_57_27 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13584 15397 17383)))) (n (n (n (quad 19553 21915 24481 27259) (quad 30260 33493 36969 40696)) (n (quad 44686 48947 53490 58324) (quad 63460 68906 74674 80772))) (n (n (quad 87211 94000 101150 108669) (quad 116569 124858 133547 142645)) (n (quad 152163 162109 172495 183329) (quad 194622 206383 218623 231350))))) (n (n (n (n (quad 244576 258309 272560 287338) (quad 302654 318516 334936 351922)) (n (quad 369485 387634 406380 425731) (quad 445699 466292 487521 509395))) (n (n (quad 531925 555119 578989 603543) (quad 628792 654745 681412 708802)) (n (quad 736925 765790 795406 825782) (quad 856926 888846 921550 955045)))) (n (n (n (quad 989338 1024436 1060345 1097071) (quad 1134620 1172997 1212207 1252255)) (n (quad 1293145 1334881 1377467 1420906) (quad 1465201 1510355 1556370 1603248))) (n (n (quad 1650991 1699600 1749076 1799420) (quad 1850632 1902712 1955660 2009476)) (n (quad 2064160 2119712 2176132 2233420) (quad 2291576 2350600 2410492 2471252)))))) (quadraticTree 7 2532880 62496 868)) (quadraticTree 8 17587472 173600 868)) (quadraticTree 9 90360592 395808 868))
theorem rank_eq_57_27 : buildWUTables 57 27 = (baseRank_57_27, tailRank_57_27) := by
  decide +kernel
private theorem baseStats_57_27 : tailBase 57 27 = (24738, 982142, 808780, 42301112) := by decide +kernel
private theorem plateStats_57_27 : tailPlate 57 27 = (868, 32802) := by decide +kernel
theorem groupStats_160_57_27 : statsWU 160 57 27 = (115010, 10776654, 4220188, 1186363304) :=
  statsWU_of_cached (by decide) baseStats_57_27 plateStats_57_27 (by decide +kernel)
theorem groupStats_161_57_27 : statsWU 161 57 27 = (115878, 10916402, 4252990, 1208862732) :=
  statsWU_of_cached (by decide) baseStats_57_27 plateStats_57_27 (by decide +kernel)
theorem groupStats_174_57_27 : statsWU 174 57 27 = (127162, 12812114, 4679416, 1527500324) :=
  statsWU_of_cached (by decide) baseStats_57_27 plateStats_57_27 (by decide +kernel)

def baseRank_58_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 899 1826 2780) (quad 4629 6531 8484 11325)) (n (quad 14241 17229 21095 25055) (quad 29105 34020 39045 44175))) (n (n (quad 50154 56256 62475 69524) (quad 76706 84014 92130 100386)) (n (quad 108774 117945 127260 136710) (quad 146915 157265 167750 178960)))) (n (n (n (quad 190315 201805 213990 226320) (quad 238785 251915 265190 278600)) (n (quad 292645 306835 321160 336090) (quad 351165 366375 382160 398090))) (n (n (quad 414155 430765 447520 464410) (quad 481815 499365 517050 535220)) (n (quad 553535 571985 590890 609940) (quad 629125 648735 668490 688380))))) (n (n (n (n (quad 708665 729095 749660 770590) (quad 791665 812875 834420 856110)) (n (quad 877935 900065 922340 944750) (quad 967435 990265 1013230 1036440))) (n (n (quad 1059795 1083285 1106990 1130840) (quad 1154825 1178995 1203310 1227760)) (n (quad 1252365 1277115 1302000 1327011) (quad 1352139 1377375 1402711 1428139)))) (n (n (n (quad 1453651 1479240 1504899 1530621) (quad 1556400 1582230 1608105 1634020)) (n (quad 1659970 1685950 1711956 1737984) (quad 1764030 1790091 1816164 1842246))) (n (n (quad 1868335 1894429 1920526 1946625) (quad 1972725 1998825 2024925 2051025)) (n (quad 2077125 2103225 2129325 2155425) (quad 2181525 2207625 2233725 2259825)))))) (quadraticTree 7 2285925 26100 0)) (quadraticTree 8 5626725 26100 0)) (quadraticTree 9 12308325 26100 0))
def tailRank_58_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17390)))) (n (n (n (quad 19565 21935 24510 27300) (quad 30315 33565 37060 40810)) (n (quad 44825 49115 53690 58560) (quad 63735 69225 75040 81190))) (n (n (quad 87685 94535 101750 109340) (quad 117315 125685 134460 143650)) (n (quad 153265 163315 173810 184760) (quad 196175 208065 220440 233310))))) (n (n (n (n (quad 246685 260575 274990 289940) (quad 305435 321485 338100 355290)) (n (quad 373065 391435 410410 430000) (quad 450215 471065 492560 514710))) (n (n (quad 537525 561015 585190 610060) (quad 635635 661925 688940 716690)) (n (quad 745185 774435 804450 835239) (quad 866811 899175 932339 966311)))) (n (n (n (quad 1001099 1036710 1073151 1110429) (quad 1148550 1187520 1227345 1268030)) (n (quad 1309580 1352000 1395294 1439466) (quad 1484520 1530459 1577286 1625004))) (n (n (quad 1673615 1723121 1773524 1824825) (quad 1877025 1930125 1984125 2039025)) (n (quad 2094825 2151525 2209125 2267625) (quad 2327025 2387325 2448525 2510625)))))) (quadraticTree 7 2573625 63900 900)) (quadraticTree 8 18068025 179100 900)) (quadraticTree 9 93293625 409500 900))
theorem rank_eq_58_30 : buildWUTables 58 30 = (baseRank_58_30, tailRank_58_30) := by
  decide +kernel
private theorem baseStats_58_30 : tailBase 58 30 = (26100, 1054875, 870145, 46242675) := by decide +kernel
private theorem plateStats_58_30 : tailPlate 58 30 = (900, 34655) := by decide +kernel
theorem groupStats_151_58_30 : statsWU 151 58 30 = (110700, 9895575, 4127715, 1032382575) :=
  statsWU_of_cached (by decide) baseStats_58_30 plateStats_58_30 (by decide +kernel)
theorem groupStats_152_58_30 : statsWU 152 58 30 = (111600, 10032375, 4162370, 1053176175) :=
  statsWU_of_cached (by decide) baseStats_58_30 plateStats_58_30 (by decide +kernel)
theorem groupStats_153_58_30 : statsWU 153 58 30 = (112500, 10170075, 4197025, 1074244275) :=
  statsWU_of_cached (by decide) baseStats_58_30 plateStats_58_30 (by decide +kernel)
theorem groupStats_154_58_30 : statsWU 154 58 30 = (113400, 10308675, 4231680, 1095588675) :=
  statsWU_of_cached (by decide) baseStats_58_30 plateStats_58_30 (by decide +kernel)
theorem groupStats_155_58_30 : statsWU 155 58 30 = (114300, 10448175, 4266335, 1117211175) :=
  statsWU_of_cached (by decide) baseStats_58_30 plateStats_58_30 (by decide +kernel)
theorem groupStats_156_58_30 : statsWU 156 58 30 = (115200, 10588575, 4300990, 1139113575) :=
  statsWU_of_cached (by decide) baseStats_58_30 plateStats_58_30 (by decide +kernel)
theorem groupStats_157_58_30 : statsWU 157 58 30 = (116100, 10729875, 4335645, 1161297675) :=
  statsWU_of_cached (by decide) baseStats_58_30 plateStats_58_30 (by decide +kernel)
theorem groupStats_160_58_30 : statsWU 160 58 30 = (118800, 11159175, 4439610, 1229558175) :=
  statsWU_of_cached (by decide) baseStats_58_30 plateStats_58_30 (by decide +kernel)
theorem groupStats_161_58_30 : statsWU 161 58 30 = (119700, 11304075, 4474265, 1252887075) :=
  statsWU_of_cached (by decide) baseStats_58_30 plateStats_58_30 (by decide +kernel)
theorem groupStats_169_58_30 : statsWU 169 58 30 = (126900, 12495675, 4751505, 1450134675) :=
  statsWU_of_cached (by decide) baseStats_58_30 plateStats_58_30 (by decide +kernel)
theorem groupStats_170_58_30 : statsWU 170 58 30 = (127800, 12648675, 4786160, 1476144675) :=
  statsWU_of_cached (by decide) baseStats_58_30 plateStats_58_30 (by decide +kernel)
theorem groupStats_177_58_30 : statsWU 177 58 30 = (134100, 13744875, 5028745, 1666908675) :=
  statsWU_of_cached (by decide) baseStats_58_30 plateStats_58_30 (by decide +kernel)
theorem groupStats_247_58_30 : statsWU 247 58 30 = (197100, 27132375, 7454595, 4537472175) :=
  statsWU_of_cached (by decide) baseStats_58_30 plateStats_58_30 (by decide +kernel)
theorem groupStats_248_58_30 : statsWU 248 58 30 = (198000, 27355575, 7489250, 4592825775) :=
  statsWU_of_cached (by decide) baseStats_58_30 plateStats_58_30 (by decide +kernel)
theorem groupStats_249_58_30 : statsWU 249 58 30 = (198900, 27579675, 7523905, 4648626675) :=
  statsWU_of_cached (by decide) baseStats_58_30 plateStats_58_30 (by decide +kernel)

def baseRank_59_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 929 1886 2871) (quad 4781 6744 8760 11694)) (n (quad 14703 17787 21779 25865) (quad 30045 35120 40305 45600))) (n (n (quad 51774 58071 64491 71771) (quad 79184 86730 95114 103638)) (n (quad 112302 121779 131400 141165) (quad 151715 162410 173250 184845)))) (n (n (n (quad 196584 208469 221078 233831) (quad 246730 260323 274059 287942)) (n (quad 302488 317177 332013 347482) (quad 363093 378852 395213 411716))) (n (n (quad 428367 445590 462954 480467) (quad 498521 516716 535060 553915)) (n (quad 572910 592055 611680 631445) (quad 651360 671725 692229 712884))))) (n (n (n (n (quad 733958 755171 776535 798288) (quad 820179 842222 864623 887162)) (n (quad 909853 932872 956028 979337) (quad 1002943 1026686 1050582 1074745))) (n (n (quad 1099044 1123497 1148186 1173011) (quad 1197990 1223175 1248495 1273970)) (n (quad 1299620 1325405 1351345 1377430) (quad 1403650 1429996 1456459 1483030)))) (n (n (n (quad 1509701 1536464 1563311 1590235) (quad 1617229 1644286 1671400 1698565)) (n (quad 1725775 1753025 1780310 1807625) (quad 1834966 1862329 1889710 1917106))) (n (n (quad 1944514 1971931 1999355 2026784) (quad 2054216 2081650 2109085 2136520)) (n (quad 2163955 2191390 2218825 2246260) (quad 2273695 2301130 2328565 2356000)))))) (quadraticTree 7 2383435 27435 0)) (quadraticTree 8 5895115 27435 0)) (quadraticTree 9 12918475 27435 0))
def tailRank_59_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17390)))) (n (n (n (quad 19566 21937 24514 27307) (quad 30326 33581 37083 40841)) (n (quad 44866 49168 53757 58643) (quad 63837 69348 75187 81364))) (n (n (quad 87889 94772 102024 109654) (quad 117673 126091 134918 144164)) (n (quad 153840 163955 174520 185545) (quad 197040 209015 221481 234447))))) (n (n (n (n (quad 247924 261922 276451 291521) (quad 307143 323326 340081 357418)) (n (quad 375347 393878 413022 432788) (quad 453187 474229 495924 518282))) (n (n (quad 541314 565029 589438 614551) (quad 640378 666929 694215 722245)) (n (quad 751030 780580 810905 842015) (quad 873920 906629 940151 974495)))) (n (n (n (quad 1009669 1045681 1082539 1120250) (quad 1158821 1198259 1238570 1279760)) (n (quad 1321835 1364800 1408660 1453420) (quad 1499084 1545656 1593140 1641539))) (n (n (quad 1690856 1741094 1792255 1844341) (quad 1897354 1951295 2006165 2061965)) (n (quad 2118695 2176355 2234945 2294465) (quad 2354915 2416295 2478605 2541845)))))) (quadraticTree 7 2606015 65100 930)) (quadraticTree 8 18497855 184140 930)) (quadraticTree 9 95992895 422220 930))
theorem rank_eq_59_33 : buildWUTables 59 33 = (baseRank_59_33, tailRank_59_33) := by
  decide +kernel
private theorem baseStats_59_33 : tailBase 59 33 = (27435, 1128245, 930465, 50321525) := by decide +kernel
private theorem plateStats_59_33 : tailPlate 59 33 = (930, 36425) := by decide +kernel
theorem groupStats_189_59_33 : statsWU 189 59 33 = (149265, 16235165, 5702140, 2097796505) :=
  statsWU_of_cached (by decide) baseStats_59_33 plateStats_59_33 (by decide +kernel)
theorem groupStats_190_59_33 : statsWU 190 59 33 = (150195, 16411865, 5738565, 2131369505) :=
  statsWU_of_cached (by decide) baseStats_59_33 plateStats_59_33 (by decide +kernel)
theorem groupStats_191_59_33 : statsWU 191 59 33 = (151125, 16589495, 5774990, 2165296835) :=
  statsWU_of_cached (by decide) baseStats_59_33 plateStats_59_33 (by decide +kernel)
theorem groupStats_192_59_33 : statsWU 192 59 33 = (152055, 16768055, 5811415, 2199580355) :=
  statsWU_of_cached (by decide) baseStats_59_33 plateStats_59_33 (by decide +kernel)
theorem groupStats_193_59_33 : statsWU 193 59 33 = (152985, 16947545, 5847840, 2234221925) :=
  statsWU_of_cached (by decide) baseStats_59_33 plateStats_59_33 (by decide +kernel)
theorem groupStats_239_59_33 : statsWU 239 59 33 = (195765, 26209415, 7523390, 4246956755) :=
  statsWU_of_cached (by decide) baseStats_59_33 plateStats_59_33 (by decide +kernel)
theorem groupStats_240_59_33 : statsWU 240 59 33 = (196695, 26432615, 7559815, 4300524755) :=
  statsWU_of_cached (by decide) baseStats_59_33 plateStats_59_33 (by decide +kernel)
theorem groupStats_241_59_33 : statsWU 241 59 33 = (197625, 26656745, 7596240, 4354540085) :=
  statsWU_of_cached (by decide) baseStats_59_33 plateStats_59_33 (by decide +kernel)
theorem groupStats_242_59_33 : statsWU 242 59 33 = (198555, 26881805, 7632665, 4409004605) :=
  statsWU_of_cached (by decide) baseStats_59_33 plateStats_59_33 (by decide +kernel)
theorem groupStats_243_59_33 : statsWU 243 59 33 = (199485, 27107795, 7669090, 4463920175) :=
  statsWU_of_cached (by decide) baseStats_59_33 plateStats_59_33 (by decide +kernel)
theorem groupStats_244_59_33 : statsWU 244 59 33 = (200415, 27334715, 7705515, 4519288655) :=
  statsWU_of_cached (by decide) baseStats_59_33 plateStats_59_33 (by decide +kernel)
theorem groupStats_247_59_33 : statsWU 247 59 33 = (203205, 28021055, 7814790, 4688130155) :=
  statsWU_of_cached (by decide) baseStats_59_33 plateStats_59_33 (by decide +kernel)

def baseRank_76_35 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1511 3056 4640) (quad 7726 10882 14109 18830)) (n (quad 23651 28575 34980 41514) (quad 48179 56310 64596 73038))) (n (n (quad 82928 92996 103242 114915) (quad 126786 138854 152325 166011)) (n (quad 179910 195185 210689 226419) (quad 243495 260811 278363 297228)))) (n (n (n (quad 316341 335697 356330 377216) (quad 398349 420721 443349 466228)) (n (quad 490306 514644 539234 564985) (quad 590996 617263 644648 672297))) (n (n (quad 700200 729183 758428 787931) (quad 818470 849275 880336 912395)) (n (quad 944718 977301 1010838 1044643) (quad 1078706 1113685 1148930 1184437))))) (n (n (n (n (quad 1220816 1257465 1294374 1332117) (quad 1370128 1408403 1447468 1486805)) (n (quad 1526404 1566755 1607376 1648263) (quad 1689858 1731727 1773860 1816663))) (n (n (quad 1859738 1903081 1947050 1991295) (quad 2035806 2080905 2126278 2171921)) (n (quad 2218108 2264573 2311306 2358545) (quad 2406060 2453847 2502096 2550625)))) (n (n (n (quad 2599424 2648647 2698148 2747923) (quad 2798078 2848515 2899224 2950275)) (n (quad 3001606 3053213 3105118 3157307) (quad 3209770 3262493 3315499 3368741))) (n (n (quad 3422242 3475989 3529971 3584175) (quad 3638625 3693273 3748143 3803223)) (n (quad 3858501 3913966 3969607 4025413) (quad 4081374 4137480 4193721 4250088)))))) (n (n (n (n (n (quad 4306572 4363164 4419856 4476640) (quad 4533508 4590453 4647468 4704546)) (n (quad 4761681 4818867 4876098 4933369) (quad 4990675 5048011 5105373 5162757))) (n (n (quad 5220159 5277576 5335005 5392443) (quad 5449888 5507338 5564791 5622246)) (n (quad 5679702 5737158 5794614 5852070) (quad 5909526 5966982 6024438 6081894)))) (quadraticTree 5 6139350 57456 0)) (quadraticTree 6 7977942 57456 0))) (quadraticTree 8 11655126 57456 0)) (quadraticTree 9 26363862 57456 0))
def tailRank_76_35 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33669 37216 41033)) (n (quad 45134 49530 54235 59260) (quad 64620 70325 76391 82828))) (n (n (quad 89652 96873 104507 112564) (quad 121060 130005 139415 149300)) (n (quad 159676 170553 181947 193868) (quad 206332 219349 232935 247100))))) (n (n (n (n (quad 261860 277225 293211 309828) (quad 327092 345013 363607 382884)) (n (quad 402860 423545 444955 467100) (quad 489996 513653 538087 563308))) (n (n (quad 589332 616169 643835 672340) (quad 701700 731925 763031 795028)) (n (quad 827932 861753 896507 932204) (quad 968860 1006485 1045095 1084700)))) (n (n (n (quad 1125316 1166953 1209627 1253348) (quad 1298132 1343989 1390935 1438980)) (n (quad 1488140 1538425 1589851 1642428) (quad 1696172 1751093 1807206 1864522))) (n (n (quad 1923055 1982816 2043819 2106075) (quad 2169597 2234397 2300487 2367879)) (n (quad 2436585 2506616 2577983 2650697) (quad 2724768 2800206 2877021 2955222)))))) (n (n (n (n (n (quad 3034818 3115818 3198230 3282062) (quad 3367322 3454017 3542154 3631740)) (n (quad 3722781 3815283 3909252 4004693) (quad 4101611 4200011 4299897 4401273))) (n (n (quad 4504143 4608510 4714377 4821747) (quad 4930622 5041004 5152895 5266296)) (n (quad 5381208 5497632 5615568 5735016) (quad 5855976 5978448 6102432 6227928)))) (quadraticTree 5 6354936 128520 1512)) (quadraticTree 6 11217528 176904 1512))) (quadraticTree 8 25587576 273672 1512)) (quadraticTree 9 144999288 660744 1512))
theorem rank_eq_76_35 : buildWUTables 76 35 = (baseRank_76_35, tailRank_76_35) := by
  decide +kernel
private theorem baseStats_76_35 : tailBase 76 35 = (57456, 3053610, 2508240, 175873950) := by decide +kernel
private theorem plateStats_76_35 : tailPlate 76 35 = (1512, 76146) := by decide +kernel
theorem groupStats_202_76_35 : statsWU 202 76 35 = (249480, 29744946, 12178782, 4144049910) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_204_76_35 : statsWU 204 76 35 = (252504, 30360330, 12331074, 4269281310) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_206_76_35 : statsWU 206 76 35 = (255528, 30981762, 12483366, 4396986342) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_207_76_35 : statsWU 207 76 35 = (257040, 31294746, 12559512, 4461774030) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_208_76_35 : statsWU 208 76 35 = (258552, 31609242, 12635658, 4527189198) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_209_76_35 : statsWU 209 76 35 = (260064, 31925250, 12711804, 4593234870) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_211_76_35 : statsWU 211 76 35 = (263088, 32561802, 12864096, 4727229822) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_213_76_35 : statsWU 213 76 35 = (266112, 33204402, 13016388, 4863783078) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_224_76_35 : statsWU 224 76 35 = (282744, 36846810, 13853994, 5661636750) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_225_76_35 : statsWU 225 76 35 = (284256, 37187010, 13930140, 5738181750) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_226_76_35 : statsWU 226 76 35 = (285768, 37528722, 14006286, 5815408662) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_227_76_35 : statsWU 227 76 35 = (287280, 37871946, 14082432, 5893320510) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_232_76_35 : statsWU 232 76 35 = (294840, 39610746, 14463162, 6293259630) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_233_76_35 : statsWU 233 76 35 = (296352, 39963042, 14539308, 6375344598) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_234_76_35 : statsWU 234 76 35 = (297864, 40316850, 14615454, 6458135670) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_235_76_35 : statsWU 235 76 35 = (299376, 40672170, 14691600, 6541635870) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_243_76_35 : statsWU 243 76 35 = (311472, 43569162, 15300768, 7235528958) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_244_76_35 : statsWU 244 76 35 = (312984, 43938090, 15376914, 7325547390) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_245_76_35 : statsWU 245 76 35 = (314496, 44308530, 15453060, 7416305190) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_246_76_35 : statsWU 246 76 35 = (316008, 44680482, 15529206, 7507805382) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_247_76_35 : statsWU 247 76 35 = (317520, 45053946, 15605352, 7600050990) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_248_76_35 : statsWU 248 76 35 = (319032, 45428922, 15681498, 7693045038) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_249_76_35 : statsWU 249 76 35 = (320544, 45805410, 15757644, 7786790550) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_250_76_35 : statsWU 250 76 35 = (322056, 46183410, 15833790, 7881290550) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_251_76_35 : statsWU 251 76 35 = (323568, 46562922, 15909936, 7976548062) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_252_76_35 : statsWU 252 76 35 = (325080, 46943946, 15986082, 8072566110) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)

def baseRank_77_38 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1559 3155 4788) (quad 7976 11235 14565 19443)) (n (quad 24423 29505 36125 42875) (quad 49755 58160 66720 75435))) (n (n (quad 85659 96060 106638 118706) (quad 130970 143430 157358 171498)) (n (quad 185850 201645 217665 233910) (quad 251570 269465 287595 307109)))) (n (n (n (quad 326865 346863 368211 389805) (quad 411645 434798 458198 481845)) (n (quad 506766 531933 557348 583997) (quad 610892 638035 666373 694956))) (n (n (quad 723788 753775 784007 814488) (quad 846085 877926 910017 943184)) (n (quad 976595 1010256 1044954 1079895) (quad 1115087 1151276 1187708 1224391))))) (n (n (n (n (quad 1262032 1299915 1338050 1377103) (quad 1416398 1455945 1496371 1537038)) (n (quad 1577958 1619717 1661717 1703970) (quad 1747023 1790316 1833863 1878170))) (n (n (quad 1922717 1967518 2013040 2058801) (quad 2104817 2151514 2198450 2245641)) (n (quad 2293474 2341545 2389872 2438801) (quad 2487968 2537391 2587377 2637600)))) (n (n (n (quad 2688080 2739083 2790323 2841820) (quad 2893801 2946018 2998493 3051412)) (n (quad 3104567 3157980 3211798 3265851) (quad 3320163 3374840 3429752 3484923))) (n (n (quad 3540420 3596151 3652142 3708419) (quad 3764930 3821701 3878719 3935971)) (n (quad 3993445 4051129 4109011 4167080) (quad 4225325 4283735 4342300 4401010)))))) (n (n (n (n (n (quad 4459855 4518826 4577914 4637110) (quad 4696406 4755794 4815266 4874815)) (n (quad 4934434 4994116 5053855 5113645) (quad 5173480 5233355 5293265 5353205))) (n (n (quad 5413171 5473159 5533165 5593186) (quad 5653219 5713261 5773310 5833364)) (n (quad 5893421 5953480 6013540 6073600) (quad 6133660 6193720 6253780 6313840)))) (quadraticTree 5 6373900 60060 0)) (quadraticTree 6 8295820 60060 0))) (quadraticTree 8 12139660 60060 0)) (quadraticTree 9 27515020 60060 0))
def tailRank_77_38 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45149 49557 54277 59323) (quad 64708 70445 76547 83028))) (n (n (quad 89900 97177 104872 112998) (quad 121568 130596 140094 150076)) (n (quad 160555 171544 183056 195105) (quad 207703 220864 234601 248927))))) (n (n (n (n (quad 263855 279399 295571 312385) (quad 329854 347991 366809 386322)) (n (quad 406542 427483 449158 471580) (quad 494762 518718 543460 569002))) (n (n (quad 595357 622538 650558 679431) (quad 709169 739786 771295 803709)) (n (quad 837041 871305 906513 942679) (quad 979816 1017937 1057055 1097184)))) (n (n (n (quad 1138336 1180525 1223764 1268066) (quad 1313444 1359912 1407482 1456168)) (n (quad 1505983 1556940 1609052 1662333) (quad 1716795 1772452 1829317 1887403))) (n (n (quad 1946723 2007291 2069119 2132221) (quad 2196610 2262299 2329301 2397629)) (n (quad 2467295 2538311 2610689 2684440) (quad 2759575 2836105 2914040 2993390)))))) (n (n (n (n (n (quad 3074165 3156374 3240026 3325130) (quad 3411694 3499726 3589234 3680225)) (n (quad 3772706 3866684 3962165 4059155) (quad 4157660 4257685 4359235 4462315))) (n (n (quad 4566929 4673081 4780775 4890014) (quad 5000801 5113139 5227030 5342476)) (n (quad 5459479 5578040 5698160 5819840) (quad 5943080 6067880 6194240 6322160)))) (quadraticTree 5 6451640 131040 1560)) (quadraticTree 6 11418680 180960 1560))) (quadraticTree 8 26145080 280800 1560)) (quadraticTree 9 148948280 680160 1560))
theorem rank_eq_77_38 : buildWUTables 77 38 = (baseRank_77_38, tailRank_77_38) := by
  decide +kernel
private theorem baseStats_77_38 : tailBase 77 38 = (60060, 3235700, 2667600, 188856200) := by decide +kernel
private theorem plateStats_77_38 : tailPlate 77 38 = (1560, 79820) := by decide +kernel
theorem groupStats_247_77_38 : statsWU 247 77 38 = (326820, 46450820, 16316820, 7839710840) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_248_77_38 : statsWU 248 77 38 = (328380, 46837700, 16396640, 7935657080) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_249_77_38 : statsWU 249 77 38 = (329940, 47226140, 16476460, 8032378640) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_250_77_38 : statsWU 250 77 38 = (331500, 47616140, 16556280, 8129878640) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_251_77_38 : statsWU 251 77 38 = (333060, 48007700, 16636100, 8228160200) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_252_77_38 : statsWU 252 77 38 = (334620, 48400820, 16715920, 8327226440) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_253_77_38 : statsWU 253 77 38 = (336180, 48795500, 16795740, 8427080480) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_257_77_38 : statsWU 257 77 38 = (342420, 50389820, 17115020, 8834437040) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_258_77_38 : statsWU 258 77 38 = (343980, 50792300, 17194840, 8938276880) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_259_77_38 : statsWU 259 77 38 = (345540, 51196340, 17274660, 9042923240) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_260_77_38 : statsWU 260 77 38 = (347100, 51601940, 17354480, 9148379240) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_261_77_38 : statsWU 261 77 38 = (348660, 52009100, 17434300, 9254648000) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_262_77_38 : statsWU 262 77 38 = (350220, 52417820, 17514120, 9361732640) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_263_77_38 : statsWU 263 77 38 = (351780, 52828100, 17593940, 9469636280) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_264_77_38 : statsWU 264 77 38 = (353340, 53239940, 17673760, 9578362040) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_265_77_38 : statsWU 265 77 38 = (354900, 53653340, 17753580, 9687913040) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_266_77_38 : statsWU 266 77 38 = (356460, 54068300, 17833400, 9798292400) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_267_77_38 : statsWU 267 77 38 = (358020, 54484820, 17913220, 9909503240) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_268_77_38 : statsWU 268 77 38 = (359580, 54902900, 17993040, 10021548680) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_269_77_38 : statsWU 269 77 38 = (361140, 55322540, 18072860, 10134431840) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_270_77_38 : statsWU 270 77 38 = (362700, 55743740, 18152680, 10248155840) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_271_77_38 : statsWU 271 77 38 = (364260, 56166500, 18232500, 10362723800) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_272_77_38 : statsWU 272 77 38 = (365820, 56590820, 18312320, 10478138840) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_273_77_38 : statsWU 273 77 38 = (367380, 57016700, 18392140, 10594404080) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_274_77_38 : statsWU 274 77 38 = (368940, 57444140, 18471960, 10711522640) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_275_77_38 : statsWU 275 77 38 = (370500, 57873140, 18551780, 10829497640) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_276_77_38 : statsWU 276 77 38 = (372060, 58303700, 18631600, 10948332200) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_277_77_38 : statsWU 277 77 38 = (373620, 58735820, 18711420, 11068029440) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_278_77_38 : statsWU 278 77 38 = (375180, 59169500, 18791240, 11188592480) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_281_77_38 : statsWU 281 77 38 = (379860, 60479900, 19030700, 11555507600) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_282_77_38 : statsWU 282 77 38 = (381420, 60919820, 19110520, 11679565040) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_283_77_38 : statsWU 283 77 38 = (382980, 61361300, 19190340, 11804503880) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_284_77_38 : statsWU 284 77 38 = (384540, 61804340, 19270160, 11930327240) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_287_77_38 : statsWU 287 77 38 = (389220, 63142820, 19509620, 12313135640) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_288_77_38 : statsWU 288 77 38 = (390780, 63592100, 19589440, 12442528280) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_289_77_38 : statsWU 289 77 38 = (392340, 64042940, 19669260, 12572821040) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)

def baseRank_78_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1599 3236 4910) (quad 8179 11521 14934 19935)) (n (quad 25041 30249 37035 43955) (quad 51005 59620 68395 77325))) (n (n (quad 87804 98466 109305 121674) (quad 134246 147014 161290 175786)) (n (quad 190494 206685 223110 239760) (quad 257865 276215 294800 314809)))) (n (n (n (quad 335071 355575 377469 399621) (quad 422019 445770 469781 494039)) (n (quad 519610 545441 571519 598870) (quad 626481 654339 683430 712781))) (n (n (quad 742379 773170 804221 835519) (quad 867970 900681 933639 967710)) (n (quad 1002041 1036619 1072270 1108181) (quad 1144339 1181530 1218981 1256679))))) (n (n (n (n (quad 1295370 1334321 1373519 1413670) (quad 1454081 1494739 1536310 1578141)) (n (quad 1620219 1663170 1706381 1749839) (quad 1794130 1838681 1883479 1929070))) (n (n (quad 1974921 2021019 2067870 2114981) (quad 2162339 2210410 2258741 2307319)) (n (quad 2356570 2406081 2455839 2506230) (quad 2556881 2607779 2659270 2711021)))) (n (n (n (quad 2763019 2815570 2868381 2921439) (quad 2975010 3028841 3082919 3137470)) (n (quad 3192281 3247339 3302830 3358581) (quad 3414579 3470970 3527621 3584519))) (n (n (quad 3641770 3699281 3757039 3815110) (quad 3873441 3932019 3990870 4049981)) (n (quad 4109339 4168931 4228745 4288769) (quad 4348991 4409400 4469985 4530735)))))) (n (n (n (n (n (quad 4591640 4652690 4713875 4775186) (quad 4836614 4898150 4959786 5021514)) (n (quad 5083326 5145215 5207174 5269196) (quad 5331275 5393405 5455580 5517795))) (n (n (quad 5580045 5642325 5704631 5766959) (quad 5829305 5891666 5954039 6016421)) (n (quad 6078810 6141204 6203601 6266000) (quad 6328400 6390800 6453200 6515600)))) (quadraticTree 5 6578000 62400 0)) (quadraticTree 6 8574800 62400 0))) (quadraticTree 8 12568400 62400 0)) (quadraticTree 9 28542800 62400 0))
def tailRank_78_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49559 54281 59330) (quad 64719 70461 76570 83059))) (n (n (quad 89941 97230 104939 113081) (quad 121670 130719 140241 150250)) (n (quad 160759 171781 183330 195419) (quad 208061 221270 235059 249441))))) (n (n (n (n (quad 264430 280039 296281 313170) (quad 330719 348941 367850 387459)) (n (quad 407781 428830 450619 473161) (quad 496470 520559 545441 571130))) (n (n (quad 597639 624981 653170 682219) (quad 712141 742950 774659 807281)) (n (quad 840830 875319 910761 947170) (quad 984559 1022941 1062330 1102739)))) (n (n (n (quad 1144181 1186670 1230219 1274841) (quad 1320550 1367359 1415281 1464330)) (n (quad 1514519 1565861 1618370 1672059) (quad 1726941 1783030 1840339 1898881))) (n (n (quad 1958670 2019719 2082041 2145650) (quad 2210559 2276781 2344330 2413219)) (n (quad 2483461 2555069 2628055 2702431) (quad 2778209 2855400 2934015 3014065)))))) (n (n (n (n (n (quad 3095560 3178510 3262925 3348814) (quad 3436186 3525050 3615414 3707286)) (n (quad 3800674 3895585 3992026 4090004) (quad 4189525 4290595 4393220 4497405))) (n (n (quad 4603155 4710475 4819369 4929841) (quad 5041895 5155534 5270761 5387579)) (n (quad 5505990 5625996 5747599 5870800) (quad 5995600 6122000 6250000 6379600)))) (quadraticTree 5 6510800 132800 1600)) (quadraticTree 6 11554000 184000 1600))) (quadraticTree 8 26555600 286400 1600)) (quadraticTree 9 152098000 696000 1600))
theorem rank_eq_78_41 : buildWUTables 78 41 = (baseRank_78_41, tailRank_78_41) := by
  decide +kernel
private theorem baseStats_78_41 : tailBase 78 41 = (62400, 3406000, 2808260, 201401200) := by decide +kernel
private theorem plateStats_78_41 : tailPlate 78 41 = (1600, 82940) := by decide +kernel
theorem groupStats_243_78_41 : statsWU 243 78 41 = (328000, 46034800, 16576300, 7653207600) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_244_78_41 : statsWU 244 78 41 = (329600, 46425200, 16659240, 7748465200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_245_78_41 : statsWU 245 78 41 = (331200, 46817200, 16742180, 7844505200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_246_78_41 : statsWU 246 78 41 = (332800, 47210800, 16825120, 7941330800) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_247_78_41 : statsWU 247 78 41 = (334400, 47606000, 16908060, 8038945200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_248_78_41 : statsWU 248 78 41 = (336000, 48002800, 16991000, 8137351600) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_249_78_41 : statsWU 249 78 41 = (337600, 48401200, 17073940, 8236553200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_250_78_41 : statsWU 250 78 41 = (339200, 48801200, 17156880, 8336553200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_251_78_41 : statsWU 251 78 41 = (340800, 49202800, 17239820, 8437354800) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_252_78_41 : statsWU 252 78 41 = (342400, 49606000, 17322760, 8538961200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_253_78_41 : statsWU 253 78 41 = (344000, 50010800, 17405700, 8641375600) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_254_78_41 : statsWU 254 78 41 = (345600, 50417200, 17488640, 8744601200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_255_78_41 : statsWU 255 78 41 = (347200, 50825200, 17571580, 8848641200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_256_78_41 : statsWU 256 78 41 = (348800, 51234800, 17654520, 8953498800) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_257_78_41 : statsWU 257 78 41 = (350400, 51646000, 17737460, 9059177200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_258_78_41 : statsWU 258 78 41 = (352000, 52058800, 17820400, 9165679600) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_259_78_41 : statsWU 259 78 41 = (353600, 52473200, 17903340, 9273009200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_260_78_41 : statsWU 260 78 41 = (355200, 52889200, 17986280, 9381169200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_261_78_41 : statsWU 261 78 41 = (356800, 53306800, 18069220, 9490162800) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_262_78_41 : statsWU 262 78 41 = (358400, 53726000, 18152160, 9599993200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_263_78_41 : statsWU 263 78 41 = (360000, 54146800, 18235100, 9710663600) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_266_78_41 : statsWU 266 78 41 = (364800, 55418800, 18483920, 10047746800) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_267_78_41 : statsWU 267 78 41 = (366400, 55846000, 18566860, 10161809200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_268_78_41 : statsWU 268 78 41 = (368000, 56274800, 18649800, 10276727600) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_269_78_41 : statsWU 269 78 41 = (369600, 56705200, 18732740, 10392505200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_270_78_41 : statsWU 270 78 41 = (371200, 57137200, 18815680, 10509145200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_271_78_41 : statsWU 271 78 41 = (372800, 57570800, 18898620, 10626650800) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_272_78_41 : statsWU 272 78 41 = (374400, 58006000, 18981560, 10745025200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_273_78_41 : statsWU 273 78 41 = (376000, 58442800, 19064500, 10864271600) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_274_78_41 : statsWU 274 78 41 = (377600, 58881200, 19147440, 10984393200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_275_78_41 : statsWU 275 78 41 = (379200, 59321200, 19230380, 11105393200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_276_78_41 : statsWU 276 78 41 = (380800, 59762800, 19313320, 11227274800) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_277_78_41 : statsWU 277 78 41 = (382400, 60206000, 19396260, 11350041200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_278_78_41 : statsWU 278 78 41 = (384000, 60650800, 19479200, 11473695600) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_279_78_41 : statsWU 279 78 41 = (385600, 61097200, 19562140, 11598241200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_280_78_41 : statsWU 280 78 41 = (387200, 61545200, 19645080, 11723681200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_281_78_41 : statsWU 281 78 41 = (388800, 61994800, 19728020, 11850018800) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_282_78_41 : statsWU 282 78 41 = (390400, 62446000, 19810960, 11977257200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_283_78_41 : statsWU 283 78 41 = (392000, 62898800, 19893900, 12105399600) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_284_78_41 : statsWU 284 78 41 = (393600, 63353200, 19976840, 12234449200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_285_78_41 : statsWU 285 78 41 = (395200, 63809200, 20059780, 12364409200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_286_78_41 : statsWU 286 78 41 = (396800, 64266800, 20142720, 12495282800) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_287_78_41 : statsWU 287 78 41 = (398400, 64726000, 20225660, 12627073200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)

def baseRank_96_46 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2396 4837 7326) (quad 12204 17172 22231 29671)) (n (quad 37242 44945 55018 65260) (quad 75672 88440 101412 114589))) (n (n (quad 130105 145857 161846 180154) (quad 198727 217566 238701 260127)) (n (quad 281845 305833 330135 354752) (quad 381610 408802 436329 466065)))) (n (n (n (quad 496152 526591 559204 592182) (quad 625526 661006 696862 733095)) (n (quad 771423 810135 849232 890380) (quad 931917 973844 1017775 1062097))) (n (n (quad 1106812 1153482 1200545 1248002) (quad 1297366 1347122 1397275 1449283)) (n (quad 1501685 1554483 1609088 1664085) (quad 1719481 1776632 1834177 1892120))))) (n (n (n (n (quad 1951770 2011812 2072255 2134353) (quad 2196845 2259737 2324236 2389127)) (n (quad 2454421 2521270 2588513 2656158) (quad 2725310 2794854 2864803 2936207))) (n (n (quad 3008005 3080207 3153816 3227817) (quad 3302225 3377988 3454145 3530708)) (n (quad 3608578 3686840 3765511 3845437) (quad 3925757 4006485 4088420 4170747)))) (n (n (n (quad 4253485 4337378 4421665 4506362) (quad 4592166 4678362 4764971 4852635)) (n (quad 4940693 5029163 5118640 5208509) (quad 5298793 5390032 5481665 5573712))) (n (n (quad 5666666 5760012 5853775 5948393) (quad 6043405 6138833 6235068 6331695)) (n (quad 6428741 6526542 6624737 6723350) (quad 6822670 6922382 7022515 7123303)))))) (n (n (n (n (n (quad 7224485 7326087 7428296 7530897) (quad 7633921 7737500 7841473 7945868)) (n (quad 8050770 8156064 8261783 8367957) (quad 8474525 8581517 8688916 8796708))) (n (n (quad 8904876 9013451 9122371 9231667) (quad 9341323 9451324 9561655 9672301)) (n (quad 9783248 9894482 10005989 10117756) (quad 10229770 10342018 10454488 10567168)))) (n (n (n (quad 10680046 10793111 10906352 11019758) (quad 11133319 11247025 11360866 11474833)) (n (quad 11588917 11703109 11817401 11931785) (quad 12046253 12160798 12275413 12390091))) (n (n (quad 12504826 12619612 12734443 12849314) (quad 12964220 13079156 13194118 13309102)) (n (quad 13424104 13539121 13654150 13769188) (quad 13884233 13999283 14114336 14229391))))) (quadraticTree 6 14344447 115056 0))) (quadraticTree 8 21708031 115056 0)) (quadraticTree 9 51162367 115056 0))
def tailRank_96_46 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90099 97458 105256 113510) (quad 122235 131449 141166 151405)) (n (quad 162180 173509 185407 197892) (quad 210978 224684 239024 254016))))) (n (n (n (n (quad 269675 286019 303062 320823) (quad 339316 358559 378567 399358)) (n (quad 420946 443350 466584 490666) (quad 515611 541437 568158 595793))) (n (n (quad 624356 653865 684335 715784) (quad 748226 781680 816160 851684)) (n (quad 888267 925927 964678 1004539) (quad 1045524 1087651 1130935 1175394)))) (n (n (n (quad 1221042 1267898 1315976 1365294) (quad 1415867 1467713 1520846 1575285)) (n (quad 1631044 1688141 1746591 1806412) (quad 1867618 1930228 1994256 2059720))) (n (n (quad 2126635 2195019 2264886 2336255) (quad 2409140 2483559 2559527 2637062)) (n (quad 2716178 2796894 2879224 2963186) (quad 3048795 3136069 3225022 3315673)))))) (n (n (n (n (n (quad 3408036 3502129 3597967 3695568) (quad 3794946 3896120 3999104 4103916)) (n (quad 4210571 4319087 4429478 4541763) (quad 4655956 4772075 4890135 5010153))) (n (n (quad 5132144 5256125 5382111 5510118) (quad 5640162 5772258 5906421 6042666)) (n (quad 6181007 6321458 6464033 6608745) (quad 6755607 6904632 7055832 7209219)))) (n (n (n (quad 7364805 7522601 7682618 7844867) (quad 8009358 8176101 8345106 8516382)) (n (quad 8689938 8865783 9043925 9224372) (quad 9407132 9592212 9779619 9969360))) (n (n (quad 10161441 10355868 10552647 10751783) (quad 10953281 11157146 11363382 11571993)) (n (quad 11782983 11996355 12212112 12430257) (quad 12650792 12873719 13099040 13326756))))) (quadraticTree 6 13556868 232509 2397))) (quadraticTree 8 33269796 385917 2397)) (quadraticTree 9 210302628 999549 2397))
theorem rank_eq_96_46 : buildWUTables 96 46 = (baseRank_96_46, tailRank_96_46) := by
  decide +kernel
private theorem baseStats_96_46 : tailBase 96 46 = (115056, 7746305, 6378370, 564657295) := by decide +kernel
private theorem plateStats_96_46 : tailPlate 96 46 = (2397, 152891) := by decide +kernel
theorem groupStats_290_96_46 : statsWU 290 96 46 = (582471, 97957400, 36192115, 19456480960) :=
  statsWU_of_cached (by decide) baseStats_96_46 plateStats_96_46 (by decide +kernel)
theorem groupStats_293_96_46 : statsWU 293 96 46 = (589662, 100057172, 36650788, 20069619178) :=
  statsWU_of_cached (by decide) baseStats_96_46 plateStats_96_46 (by decide +kernel)
theorem groupStats_356_96_46 : statsWU 356 96 46 = (740673, 149135747, 46282921, 36070090357) :=
  statsWU_of_cached (by decide) baseStats_96_46 plateStats_96_46 (by decide +kernel)

def baseRank_97_49 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2449 4945 7488) (quad 12476 17555 22725 30333)) (n (quad 38073 45945 56245 66715) (quad 77355 90410 103670 117135))) (n (n (quad 132999 149100 165438 184156) (quad 203140 222390 243998 265898)) (n (quad 288090 312615 337455 362610) (quad 390070 417865 445995 476399)))) (n (n (n (quad 507155 538263 571611 605325) (quad 639405 675688 712348 749385)) (n (quad 788585 828170 868140 910230) (quad 952710 995580 1040524 1085860))) (n (n (quad 1131588 1179341 1227486 1276023) (quad 1326536 1377440 1428737 1481960)) (n (quad 1535574 1589581 1645465 1701739) (quad 1758407 1816902 1875787 1935066))))) (n (n (n (n (quad 1996123 2057569 2119410 2182979) (quad 2246937 2311290 2377322 2443742)) (n (quad 2510558 2579003 2647836 2717065) (quad 2787874 2859070 2930663 3003786))) (n (n (quad 3077296 3151203 3226591 3302365) (quad 3378537 3456140 3534129 3612516)) (n (quad 3692285 3772439 3852992 3934877) (quad 4017147 4099816 4183768 4268104)))) (n (n (n (quad 4352840 4438809 4525162 4611915) (quad 4699852 4788172 4876893 4966748)) (n (quad 5056986 5147625 5239349 5331455) (quad 5423963 5517506 5611431 5705758))) (n (n (quad 5801071 5896765 5992862 6089895) (quad 6187309 6285126 6383830 6482914)) (n (quad 6582402 6682727 6783432 6884541) (quad 6986438 7088714 7191395 7294814)))))) (n (n (n (n (n (quad 7398612 7502815 7607707 7712977) (quad 7818653 7924968 8031661 8138760)) (n (quad 8246449 8354515 8462988 8572001) (quad 8681391 8791188 8901476 9012140))) (n (n (quad 9123212 9234725 9346614 9458911) (quad 9571600 9684665 9798090 9911860)) (n (quad 10025960 10140375 10255091 10370094) (quad 10485370 10600906 10716689 10832706)))) (n (n (n (quad 10948945 11065394 11182041 11298875) (quad 11415885 11533060 11650390 11767865)) (n (quad 11885475 12003211 12121064 12239025) (quad 12357086 12475239 12593476 12711790))) (n (n (quad 12830174 12948621 13067125 13185680) (quad 13304280 13422920 13541595 13660300)) (n (quad 13779031 13897784 14016555 14135341) (quad 14254139 14372946 14491760 14610579))))) (n (n (n (n (quad 14729401 14848225 14967050 15085875) (quad 15204700 15323525 15442350 15561175)) (n (quad 15680000 15798825 15917650 16036475) (quad 16155300 16274125 16392950 16511775))) (quadraticTree 4 16630600 118825 0)) (quadraticTree 5 18531800 118825 0)))) (quadraticTree 8 22334200 118825 0)) (quadraticTree 9 52753400 118825 0))
def tailRank_97_49 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105263 113523) (quad 122257 131482 141214 151470)) (n (quad 162266 173619 185545 198061) (quad 211183 224928 239312 254352))))) (n (n (n (n (quad 270064 286465 303571 321399) (quad 339965 359286 379378 400258)) (n (quad 421942 444447 467789 491985) (quad 517051 543004 569860 597636))) (n (n (quad 626348 656013 686647 718267) (quad 750889 784530 819206 854934)) (n (quad 891730 929611 968593 1008693) (quad 1049927 1092312 1135864 1180600)))) (n (n (n (quad 1226536 1273689 1322075 1371711) (quad 1422613 1474798 1528282 1583082)) (n (quad 1639214 1696695 1755541 1815769) (quad 1877395 1940436 2004908 2070828))) (n (n (quad 2138212 2207077 2277439 2349315) (quad 2422721 2497674 2574190 2652286)) (n (quad 2731978 2813283 2896217 2980797) (quad 3067039 3154960 3244576 3335904)))))) (n (n (n (n (n (quad 3428960 3523761 3620323 3718663) (quad 3818797 3920742 4024514 4130130)) (n (quad 4237606 4346959 4458205 4571361) (quad 4686443 4803468 4922452 5043412))) (n (n (quad 5166364 5291325 5418311 5547339) (quad 5678425 5811585 5946835 6084190)) (n (quad 6223665 6365275 6509034 6654956) (quad 6803055 6953344 7105836 7260544)))) (n (n (n (quad 7417480 7576656 7738084 7901775) (quad 8067740 8235990 8406535 8579385)) (n (quad 8754550 8932039 9111861 9294025) (quad 9478539 9665411 9854649 10046260))) (n (n (quad 10240251 10436629 10635400 10836570) (quad 11040145 11246130 11454530 11665350)) (n (quad 11878594 12094266 12312370 12532909) (quad 12755886 12981304 13209165 13439471))))) (n (n (n (n (quad 13672224 13907425 14145075 14385175) (quad 14627725 14872725 15120175 15370075)) (n (quad 15622425 15877225 16134475 16394175) (quad 16656325 16920925 17187975 17457475))) (quadraticTree 4 17729425 274400 2450)) (quadraticTree 5 22413825 313600 2450)))) (quadraticTree 8 33664225 392000 2450)) (quadraticTree 9 213984225 1019200 2450))
theorem rank_eq_97_49 : buildWUTables 97 49 = (baseRank_97_49, tailRank_97_49) := by
  decide +kernel
private theorem baseStats_97_49 : tailBase 97 49 = (118825, 8085000, 6664000, 595546000) := by decide +kernel
private theorem plateStats_97_49 : tailPlate 97 49 = (2450, 158025) := by decide +kernel
theorem groupStats_315_97_49 : statsWU 315 97 49 = (655375, 118614300, 41271475, 25508993300) :=
  statsWU_of_cached (by decide) baseStats_97_49 plateStats_97_49 (by decide +kernel)

def baseRank_116_57 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3479 7014 10606) (quad 17672 24848 32135 42888)) (n (quad 53802 64878 79409 94149) (quad 109099 127490 146135 165035))) (n (n (quad 187359 209979 232896 259217) (quad 285873 312865 343238 373982)) (n (quad 405098 439569 474444 509724) (quad 548330 587370 626845 669614)))) (n (n (n (quad 712844 756536 803487 850923) (quad 898845 949988 1001637 1053793)) (n (quad 1109129 1164989 1221374 1280895) (quad 1340955 1401555 1465244 1529484))) (n (n (quad 1594276 1662107 1730498 1799450) (quad 1871388 1943892 2016963 2092964)) (n (quad 2169534 2246674 2326685 2407266) (quad 2488418 2572382 2656915 2742021))))) (n (n (n (n (quad 2829878 2918305 3007305 3098997) (quad 3191258 3284094 3379561 3475598)) (n (quad 3572210 3671394 3771147 3871477) (quad 3974318 4077729 4181717 4288157))) (n (n (quad 4395166 4502754 4612733 4723282) (quad 4834410 4947870 5061899 5176509)) (n (quad 5293390 5410841 5528873 5649117) (quad 5769930 5891326 6014873 6138990)))) (n (n (n (quad 6263690 6390482 6517843 6645789) (quad 6775766 6906313 7037445 7170549)) (n (quad 7304222 7438482 7574653 7711394) (quad 7848722 7987902 8127651 8267989))) (n (n (quad 8410118 8552817 8696105 8841125) (quad 8986714 9132894 9280745 9429166)) (n (quad 9578178 9728802 9879995 10031781) (quad 10185118 10339025 10493525 10649517)))))) (n (n (n (n (n (quad 10806078 10963234 11121821 11280978) (quad 11440730 11601854 11763547 11925837)) (n (quad 12089438 12253609 12418377 12584397) (quad 12750986 12918174 13086553 13255502))) (n (n (quad 13425050 13595730 13766979 13938829) (quad 14111750 14285241 14459333 14634437)) (n (quad 14810110 14986386 15163613 15341410) (quad 15519810 15699102 15878963 16059429)))) (n (n (n (quad 16240726 16422593 16605065 16788309) (quad 16972122 17156542 17341673 17527374)) (n (quad 17713682 17900642 18088171 18276309) (quad 18465038 18654337 18844245 19034685))) (n (n (quad 19225695 19417256 19609349 19801955) (quad 19995056 20188634 20382671 20577150)) (n (quad 20772054 20967366 21163070 21359150) (quad 21555590 21752375 21949490 22146920))))) (n (n (n (n (quad 22344651 22542669 22740960 22939511) (quad 23138309 23337341 23536595 23736059)) (n (quad 23935721 24135570 24335595 24535785) (quad 24736130 24936620 25137245 25337996))) (n (n (quad 25538864 25739840 25940916 26142084) (quad 26343336 26544665 26746064 26947526)) (n (quad 27149045 27350615 27552230 27753885) (quad 27955575 28157295 28359041 28560809)))) (n (n (n (quad 28762595 28964396 29166209 29368031) (quad 29569860 29771694 29973531 30175370)) (n (quad 30377210 30579050 30780890 30982730) (quad 31184570 31386410 31588250 31790090))) (quadraticTree 4 31991930 201840 0))))) (quadraticTree 8 35221370 201840 0)) (quadraticTree 9 86892410 201840 0))
def tailRank_116_57 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198344) (quad 211572 225448 239993 255225))))) (n (n (n (n (quad 271165 287832 305246 323426) (quad 342393 362165 382763 404206)) (n (quad 426514 449706 473803 498823) (quad 524787 551714 579624 608536))) (n (n (quad 638471 669447 701485 734604) (quad 768824 804164 840645 878285)) (n (quad 917105 957124 998362 1040838) (quad 1084573 1129585 1175895 1223522)))) (n (n (n (quad 1272486 1322806 1374503 1427595) (quad 1482103 1538046 1595444 1654316)) (n (quad 1714683 1776563 1839977 1904944) (quad 1971484 2039616 2109361 2180737))) (n (n (quad 2253765 2328464 2404854 2482954) (quad 2562785 2644365 2727715 2812854)) (n (quad 2899802 2988578 3079203 3171695) (quad 3266075 3362362 3460576 3560736)))))) (n (n (n (n (n (quad 3662863 3766975 3873093 3981236) (quad 4091424 4203676 4318013 4434453)) (n (quad 4553017 4673724 4796594 4921646) (quad 5048901 5178377 5310095 5444074))) (n (n (quad 5580334 5718894 5859775 6002995) (quad 6148575 6296534 6446892 6599668)) (n (quad 6754883 6912555 7072705 7235352) (quad 7400516 7568216 7738473 7911305)))) (n (n (n (quad 8086733 8264776 8445454 8628786) (quad 8814793 9003493 9194907 9389054)) (n (quad 9585954 9785626 9988091 10193367) (quad 10401475 10612434 10826264 11042984))) (n (n (quad 11262614 11485173 11710680 11939154) (quad 12170613 12405075 12642558 12883079)) (n (quad 13126655 13373303 13623039 13875879) (quad 14131839 14390934 14653179 14918589))))) (n (n (n (n (quad 15187178 15458960 15733949 16012158) (quad 16293600 16578288 16866234 17157450)) (n (quad 17451948 17749739 18050834 18355244) (quad 18662979 18974049 19288464 19606233))) (n (n (quad 19927365 20251869 20579753 20911025) (quad 21245693 21583764 21925245 22270143)) (n (quad 22618464 22970214 23325399 23684024) (quad 24046094 24411614 24780588 25153020)))) (n (n (n (quad 25528914 25908273 26291100 26677398) (quad 27067169 27460415 27857138 28257339)) (n (quad 28661019 29068179 29478819 29892939) (quad 30310539 30731619 31156179 31584219))) (quadraticTree 4 32015739 435000 3480))))) (quadraticTree 8 39393339 490680 3480)) (quadraticTree 9 278594619 1381560 3480))
theorem rank_eq_116_57 : buildWUTables 116 57 = (baseRank_116_57, tailRank_116_57) := by
  decide +kernel
private theorem baseStats_116_57 : tailBase 116 57 = (201840, 16449670, 13554658, 1450691650) := by decide +kernel
private theorem plateStats_116_57 : tailPlate 116 57 = (3480, 268511) := by decide +kernel
theorem groupStats_372_116_57 : statsWU 372 116 57 = (1096200, 234673510, 82561985, 59619866050) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_373_116_57 : statsWU 373 116 57 = (1099680, 235971550, 82830496, 60104034970) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)

end Koala7000.Anchor25QCert
