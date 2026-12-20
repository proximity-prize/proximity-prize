import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_57_25 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 857 1738 2649) (quad 4407 6216 8077 10777)) (n (quad 13548 16394 20065 23827) (quad 27682 32347 37119 42000))) (n (n (quad 47673 53466 59381 66067) (quad 72883 79831 87526 95358)) (n (quad 103329 112020 120852 129828) (quad 139495 149307 159266 169888)))) (n (n (n (quad 180656 191576 203127 214828) (quad 226681 239137 251741 264502)) (n (quad 277831 291312 304948 319124) (quad 333449 347934 362924 378067))) (n (n (quad 393368 409146 425074 441165) (quad 457698 474385 491233 508495)) (n (quad 525908 543487 561445 579558) (quad 597835 616463 635243 654192))))) (n (n (n (n (quad 673457 692878 712466 732342) (quad 752371 772572 793026 813637)) (n (quad 834418 855424 876584 897919) (quad 919444 941127 962983 985001))) (n (n (quad 1007175 1029494 1051974 1074582) (quad 1097334 1120220 1143233 1166363)) (n (quad 1189627 1212991 1236472 1260061) (quad 1283750 1307531 1331396 1355338)))) (n (n (n (quad 1379350 1403425 1427557 1451740) (quad 1475968 1500236 1524539 1548872)) (n (quad 1573231 1597612 1622011 1646425) (quad 1670851 1695286 1719728 1744175))) (n (n (quad 1768625 1793077 1817530 1841983) (quad 1866436 1890889 1915342 1939795)) (n (quad 1964248 1988701 2013154 2037607) (quad 2062060 2086513 2110966 2135419)))))) (quadraticTree 7 2159872 24453 0)) (quadraticTree 8 5289856 24453 0)) (quadraticTree 9 11549824 24453 0))
def tailRank_57_25 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10439) (quad 11932 13577 15384 17361)))) (n (n (n (quad 19519 21865 24411 27164) (quad 30136 33334 36771 40453)) (n (quad 44394 48600 53084 57853) (quad 62920 68291 73980 79993))) (n (n (quad 86343 93037 100088 107502) (quad 115293 123467 132037 141010)) (n (quad 150399 160210 170457 181146) (quad 192290 203896 215977 228539))))) (n (n (n (n (quad 241596 255154 269226 283819) (quad 298946 314613 330834 347615)) (n (quad 364969 382903 401430 420556) (quad 440295 460653 481643 503272))) (n (n (quad 525552 548490 572098 596383) (quad 621356 647025 673400 700489)) (n (quad 728302 756847 786133 816169) (quad 846963 878523 910857 943972)))) (n (n (n (quad 977875 1012573 1048072 1084378) (quad 1121497 1159434 1198194 1237782)) (n (quad 1278202 1319458 1361554 1404493) (quad 1448278 1492912 1538397 1584735))) (n (n (quad 1631928 1679977 1728883 1778647) (quad 1829269 1880749 1933087 1986283)) (n (quad 2040337 2095249 2151019 2207647) (quad 2265133 2323477 2382679 2442739)))))) (quadraticTree 7 2503657 61776 858)) (quadraticTree 8 17384809 171600 858)) (quadraticTree 9 89319529 391248 858))
theorem rank_eq_57_25 : buildWUTables 57 25 = (baseRank_57_25, tailRank_57_25) := by
  decide +kernel
private theorem baseStats_57_25 : tailBase 57 25 = (24453, 970112, 793156, 41773732) := by decide +kernel
private theorem plateStats_57_25 : tailPlate 57 25 = (858, 32253) := by decide +kernel
theorem groupStats_162_57_25 : statsWU 162 57 25 = (115401, 10928918, 4211974, 1217413054) :=
  statsWU_of_cached (by decide) baseStats_57_25 plateStats_57_25 (by decide +kernel)
theorem groupStats_175_57_25 : statsWU 175 57 25 = (126555, 12813944, 4631263, 1536138604) :=
  statsWU_of_cached (by decide) baseStats_57_25 plateStats_57_25 (by decide +kernel)

def baseRank_58_28 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 898 1823 2776) (quad 4622 6520 8471 11307)) (n (quad 14217 17202 21061 25013) (quad 29059 33965 38980 44105))) (n (n (quad 50073 56163 62376 69412) (quad 76580 83881 91982 100222)) (n (quad 108602 117756 127053 136494) (quad 146680 157010 167486 178676)))) (n (n (n (quad 190011 201492 213657 225966) (quad 238423 251532 264786 278188)) (n (quad 292212 306380 320698 335606) (quad 350659 365862 381625 397532))) (n (n (quad 413591 430178 446910 463794) (quad 481176 498702 516382 534528)) (n (quad 552819 571264 590145 609170) (quad 628351 647936 667666 687552))))) (n (n (n (n (quad 707812 728216 748778 769682) (quad 790731 811938 833457 855120)) (n (quad 876943 899046 921294 943702) (quad 966360 989162 1012126 1035308))) (n (n (quad 1058635 1082124 1105801 1129622) (quad 1153607 1177748 1202034 1226484)) (n (quad 1251060 1275781 1300637 1325619) (quad 1350718 1375925 1401232 1426631)))) (n (n (n (quad 1452114 1477674 1503304 1528997) (quad 1554747 1580548 1606394 1632280)) (n (quad 1658201 1684152 1710129 1736128) (quad 1762145 1788177 1814221 1840274))) (n (n (quad 1866334 1892399 1918467 1944537) (quad 1970608 1996679 2022750 2048821)) (n (quad 2074892 2100963 2127034 2153105) (quad 2179176 2205247 2231318 2257389)))))) (quadraticTree 7 2283460 26071 0)) (quadraticTree 8 5620548 26071 0)) (quadraticTree 9 12294724 26071 0))
def tailRank_58_28 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15399 17388)))) (n (n (n (quad 19561 21929 24501 27288) (quad 30299 33545 37035 40780)) (n (quad 44789 49073 53641 58504) (quad 63671 69153 74959 81100))) (n (n (quad 87585 94425 101629 109208) (quad 117171 125529 134291 143468)) (n (quad 153069 163105 173585 184520) (quad 195919 207793 220151 233004))))) (n (n (n (n (quad 246361 260233 274629 289560) (quad 305035 321065 337659 354828)) (n (quad 372581 390929 409881 429448) (quad 449639 470465 491935 514060))) (n (n (quad 536849 560313 584461 609304) (quad 634851 661113 688099 715820)) (n (quad 744285 773504 803487 834243) (quad 865781 898110 931238 965173)))) (n (n (n (quad 999923 1035495 1071896 1109133) (quad 1147212 1186139 1225920 1266560)) (n (quad 1308064 1350437 1393683 1437806) (quad 1482810 1528698 1575473 1623138))) (n (n (quad 1671695 1721146 1771493 1822737) (quad 1874879 1927920 1981860 2036699)) (n (quad 2092437 2149074 2206610 2265045) (quad 2324379 2384612 2445744 2507775)))))) (quadraticTree 7 2570705 63829 899)) (quadraticTree 8 18047889 178901 899)) (quadraticTree 9 93189905 409045 899))
theorem rank_eq_58_28 : buildWUTables 58 28 = (baseRank_58_28, tailRank_58_28) := by
  decide +kernel
private theorem baseStats_58_28 : tailBase 58 28 = (26071, 1053628, 868463, 46187024) := by decide +kernel
private theorem plateStats_58_28 : tailPlate 58 28 = (899, 34597) := by decide +kernel
theorem groupStats_151_58_28 : statsWU 151 58 28 = (110577, 9884505, 4120581, 1031231213) :=
  statsWU_of_cached (by decide) baseStats_58_28 plateStats_58_28 (by decide +kernel)
theorem groupStats_152_58_28 : statsWU 152 58 28 = (111476, 10021153, 4155178, 1052001709) :=
  statsWU_of_cached (by decide) baseStats_58_28 plateStats_58_28 (by decide +kernel)
theorem groupStats_153_58_28 : statsWU 153 58 28 = (112375, 10158700, 4189775, 1073046400) :=
  statsWU_of_cached (by decide) baseStats_58_28 plateStats_58_28 (by decide +kernel)
theorem groupStats_154_58_28 : statsWU 154 58 28 = (113274, 10297146, 4224372, 1094367084) :=
  statsWU_of_cached (by decide) baseStats_58_28 plateStats_58_28 (by decide +kernel)
theorem groupStats_155_58_28 : statsWU 155 58 28 = (114173, 10436491, 4258969, 1115965559) :=
  statsWU_of_cached (by decide) baseStats_58_28 plateStats_58_28 (by decide +kernel)
theorem groupStats_156_58_28 : statsWU 156 58 28 = (115072, 10576735, 4293566, 1137843623) :=
  statsWU_of_cached (by decide) baseStats_58_28 plateStats_58_28 (by decide +kernel)
theorem groupStats_160_58_28 : statsWU 160 58 28 = (118668, 11146701, 4431954, 1228187729) :=
  statsWU_of_cached (by decide) baseStats_58_28 plateStats_58_28 (by decide +kernel)
theorem groupStats_161_58_28 : statsWU 161 58 28 = (119567, 11291440, 4466551, 1251490708) :=
  statsWU_of_cached (by decide) baseStats_58_28 plateStats_58_28 (by decide +kernel)
theorem groupStats_169_58_28 : statsWU 169 58 28 = (126759, 12481716, 4743327, 1448519144) :=
  statsWU_of_cached (by decide) baseStats_58_28 plateStats_58_28 (by decide +kernel)
theorem groupStats_170_58_28 : statsWU 170 58 28 = (127658, 12634546, 4777924, 1474500244) :=
  statsWU_of_cached (by decide) baseStats_58_28 plateStats_58_28 (by decide +kernel)
theorem groupStats_175_58_28 : statsWU 175 58 28 = (132153, 13412181, 4950909, 1609040089) :=
  statsWU_of_cached (by decide) baseStats_58_28 plateStats_58_28 (by decide +kernel)
theorem groupStats_176_58_28 : statsWU 176 58 28 = (133052, 13570405, 4985506, 1636887513) :=
  statsWU_of_cached (by decide) baseStats_58_28 plateStats_58_28 (by decide +kernel)
theorem groupStats_177_58_28 : statsWU 177 58 28 = (133951, 13729528, 5020103, 1665052284) :=
  statsWU_of_cached (by decide) baseStats_58_28 plateStats_58_28 (by decide +kernel)
theorem groupStats_178_58_28 : statsWU 178 58 28 = (134850, 13889550, 5054700, 1693536200) :=
  statsWU_of_cached (by decide) baseStats_58_28 plateStats_58_28 (by decide +kernel)
theorem groupStats_247_58_28 : statsWU 247 58 28 = (196881, 27102153, 7441893, 4532426269) :=
  statsWU_of_cached (by decide) baseStats_58_28 plateStats_58_28 (by decide +kernel)
theorem groupStats_248_58_28 : statsWU 248 58 28 = (197780, 27325105, 7476490, 4587718365) :=
  statsWU_of_cached (by decide) baseStats_58_28 plateStats_58_28 (by decide +kernel)
theorem groupStats_249_58_28 : statsWU 249 58 28 = (198679, 27548956, 7511087, 4643457264) :=
  statsWU_of_cached (by decide) baseStats_58_28 plateStats_58_28 (by decide +kernel)
theorem groupStats_250_58_28 : statsWU 250 58 28 = (199578, 27773706, 7545684, 4699644764) :=
  statsWU_of_cached (by decide) baseStats_58_28 plateStats_58_28 (by decide +kernel)

def baseRank_59_31 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 929 1886 2871) (quad 4781 6744 8760 11694)) (n (quad 14703 17787 21779 25865) (quad 30045 35120 40305 45600))) (n (n (quad 51774 58071 64491 71771) (quad 79184 86730 95114 103638)) (n (quad 112302 121779 131400 141165) (quad 151715 162410 173250 184845)))) (n (n (n (quad 196584 208469 221078 233831) (quad 246730 260323 274059 287942)) (n (quad 302488 317177 332013 347482) (quad 363093 378852 395213 411716))) (n (n (quad 428367 445590 462954 480467) (quad 498521 516716 535060 553915)) (n (quad 572910 592055 611680 631445) (quad 651360 671725 692229 712884))))) (n (n (n (n (quad 733958 755171 776535 798288) (quad 820179 842222 864623 887162)) (n (quad 909853 932872 956028 979337) (quad 1002943 1026686 1050582 1074745))) (n (n (quad 1099044 1123497 1148186 1173011) (quad 1197990 1223175 1248495 1273970)) (n (quad 1299620 1325405 1351345 1377430) (quad 1403650 1429996 1456459 1483030)))) (n (n (n (quad 1509701 1536464 1563311 1590235) (quad 1617229 1644286 1671400 1698565)) (n (quad 1725775 1753025 1780310 1807625) (quad 1834966 1862329 1889710 1917106))) (n (n (quad 1944514 1971931 1999355 2026784) (quad 2054216 2081650 2109085 2136520)) (n (quad 2163955 2191390 2218825 2246260) (quad 2273695 2301130 2328565 2356000)))))) (quadraticTree 7 2383435 27435 0)) (quadraticTree 8 5895115 27435 0)) (quadraticTree 9 12918475 27435 0))
def tailRank_59_31 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17390)))) (n (n (n (quad 19566 21937 24514 27307) (quad 30326 33581 37083 40841)) (n (quad 44866 49168 53757 58643) (quad 63837 69348 75187 81364))) (n (n (quad 87889 94772 102024 109654) (quad 117673 126091 134918 144164)) (n (quad 153840 163955 174520 185545) (quad 197040 209015 221481 234447))))) (n (n (n (n (quad 247924 261922 276451 291521) (quad 307143 323326 340081 357418)) (n (quad 375347 393878 413022 432788) (quad 453187 474229 495924 518282))) (n (n (quad 541314 565029 589438 614551) (quad 640378 666929 694215 722245)) (n (quad 751030 780580 810905 842015) (quad 873920 906629 940151 974495)))) (n (n (n (quad 1009669 1045681 1082539 1120250) (quad 1158821 1198259 1238570 1279760)) (n (quad 1321835 1364800 1408660 1453420) (quad 1499084 1545656 1593140 1641539))) (n (n (quad 1690856 1741094 1792255 1844341) (quad 1897354 1951295 2006165 2061965)) (n (quad 2118695 2176355 2234945 2294465) (quad 2354915 2416295 2478605 2541845)))))) (quadraticTree 7 2606015 65100 930)) (quadraticTree 8 18497855 184140 930)) (quadraticTree 9 95992895 422220 930))
theorem rank_eq_59_31 : buildWUTables 59 31 = (baseRank_59_31, tailRank_59_31) := by
  decide +kernel
private theorem baseStats_59_31 : tailBase 59 31 = (27435, 1128245, 930465, 50321525) := by decide +kernel
private theorem plateStats_59_31 : tailPlate 59 31 = (930, 36425) := by decide +kernel
theorem groupStats_141_59_31 : statsWU 141 59 31 = (104625, 8847245, 3953740, 866528585) :=
  statsWU_of_cached (by decide) baseStats_59_31 plateStats_59_31 (by decide +kernel)
theorem groupStats_142_59_31 : statsWU 142 59 31 = (105555, 8979305, 3990165, 885281105) :=
  statsWU_of_cached (by decide) baseStats_59_31 plateStats_59_31 (by decide +kernel)
theorem groupStats_143_59_31 : statsWU 143 59 31 = (106485, 9112295, 4026590, 904298675) :=
  statsWU_of_cached (by decide) baseStats_59_31 plateStats_59_31 (by decide +kernel)
theorem groupStats_144_59_31 : statsWU 144 59 31 = (107415, 9246215, 4063015, 923583155) :=
  statsWU_of_cached (by decide) baseStats_59_31 plateStats_59_31 (by decide +kernel)
theorem groupStats_189_59_31 : statsWU 189 59 31 = (149265, 16235165, 5702140, 2097796505) :=
  statsWU_of_cached (by decide) baseStats_59_31 plateStats_59_31 (by decide +kernel)
theorem groupStats_190_59_31 : statsWU 190 59 31 = (150195, 16411865, 5738565, 2131369505) :=
  statsWU_of_cached (by decide) baseStats_59_31 plateStats_59_31 (by decide +kernel)
theorem groupStats_191_59_31 : statsWU 191 59 31 = (151125, 16589495, 5774990, 2165296835) :=
  statsWU_of_cached (by decide) baseStats_59_31 plateStats_59_31 (by decide +kernel)
theorem groupStats_192_59_31 : statsWU 192 59 31 = (152055, 16768055, 5811415, 2199580355) :=
  statsWU_of_cached (by decide) baseStats_59_31 plateStats_59_31 (by decide +kernel)
theorem groupStats_193_59_31 : statsWU 193 59 31 = (152985, 16947545, 5847840, 2234221925) :=
  statsWU_of_cached (by decide) baseStats_59_31 plateStats_59_31 (by decide +kernel)
theorem groupStats_239_59_31 : statsWU 239 59 31 = (195765, 26209415, 7523390, 4246956755) :=
  statsWU_of_cached (by decide) baseStats_59_31 plateStats_59_31 (by decide +kernel)
theorem groupStats_240_59_31 : statsWU 240 59 31 = (196695, 26432615, 7559815, 4300524755) :=
  statsWU_of_cached (by decide) baseStats_59_31 plateStats_59_31 (by decide +kernel)
theorem groupStats_241_59_31 : statsWU 241 59 31 = (197625, 26656745, 7596240, 4354540085) :=
  statsWU_of_cached (by decide) baseStats_59_31 plateStats_59_31 (by decide +kernel)
theorem groupStats_242_59_31 : statsWU 242 59 31 = (198555, 26881805, 7632665, 4409004605) :=
  statsWU_of_cached (by decide) baseStats_59_31 plateStats_59_31 (by decide +kernel)
theorem groupStats_243_59_31 : statsWU 243 59 31 = (199485, 27107795, 7669090, 4463920175) :=
  statsWU_of_cached (by decide) baseStats_59_31 plateStats_59_31 (by decide +kernel)
theorem groupStats_244_59_31 : statsWU 244 59 31 = (200415, 27334715, 7705515, 4519288655) :=
  statsWU_of_cached (by decide) baseStats_59_31 plateStats_59_31 (by decide +kernel)
theorem groupStats_247_59_31 : statsWU 247 59 31 = (203205, 28021055, 7814790, 4688130155) :=
  statsWU_of_cached (by decide) baseStats_59_31 plateStats_59_31 (by decide +kernel)

def baseRank_77_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1553 3141 4768) (quad 7940 11183 14498 19350)) (n (quad 24304 29362 35945 42659) (quad 49506 57863 66377 75050))) (n (n (quad 85215 95560 106087 118085) (quad 130283 142683 156530 170594)) (n (quad 184877 200580 216514 232681) (quad 250238 268037 286080 305480)))) (n (n (n (quad 325130 345032 366255 387733) (quad 409468 432485 455760 479295)) (n (quad 504073 529110 554411 580913) (quad 607677 634705 662895 691345))) (n (n (quad 720063 749899 779998 810364) (quad 841809 873515 905492 938504)) (n (quad 971780 1005326 1039868 1074672) (quad 1109750 1145780 1182075 1218643))))) (n (n (n (n (quad 1256124 1293868 1331889 1370779) (quad 1409935 1449367 1489629 1530155)) (n (quad 1570961 1612553 1654412 1696550) (quad 1739435 1782585 1826018 1870154))) (n (n (quad 1914558 1959244 2004594 2050210) (quad 2096112 2142634 2189425 2236501)) (n (quad 2284158 2332082 2380295 2429045) (quad 2478065 2527373 2577179 2627253)))) (n (n (n (quad 2677619 2728439 2779530 2830912) (quad 2882709 2934775 2987136 3039868)) (n (quad 3092872 3146170 3199800 3253700) (quad 3307898 3362384 3417143 3472199))) (n (n (quad 3527504 3583081 3638917 3695001) (quad 3751319 3807896 3864683 3921704)) (n (quad 3978947 4036400 4094051 4151889) (quad 4209903 4268082 4326416 4384895)))))) (n (n (n (n (n (quad 4443509 4502249 4561106 4620071) (quad 4679136 4738293 4797534 4856852)) (n (quad 4916240 4975691 5035199 5094758) (quad 5154362 5214006 5273685 5333394))) (n (n (quad 5393129 5452886 5512661 5572451) (quad 5632253 5692064 5751882 5811705)) (n (quad 5871531 5931359 5991188 6051017) (quad 6110846 6170675 6230504 6290333)))) (quadraticTree 5 6350162 59829 0)) (quadraticTree 6 8264690 59829 0))) (quadraticTree 8 12093746 59829 0)) (quadraticTree 9 27409970 59829 0))
def tailRank_77_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37218 41038)) (n (quad 45142 49544 54255 59290) (quad 64660 70380 76461 82919))) (n (n (quad 89764 97012 104674 112765) (quad 121296 130283 139736 149671)) (n (quad 160099 171035 182490 194480) (quad 207015 220111 233779 248034))))) (n (n (n (n (quad 262887 278354 294445 311176) (quad 328558 346606 365331 384749)) (n (quad 404870 425710 447280 469595) (quad 492666 516509 541134 566557))) (n (n (quad 592789 619845 647736 676478) (quad 706081 736561 767929 800200)) (n (quad 833385 867500 902555 938566) (quad 975544 1013504 1052457 1092419)))) (n (n (n (quad 1133400 1175416 1218478 1262601) (quad 1307796 1354079 1401460 1449955)) (n (quad 1499575 1550335 1602246 1655324) (quad 1709579 1765027 1821679 1879550))) (n (n (quad 1938651 1998997 2060599 2123471) (quad 2187625 2253074 2319830 2387906)) (n (quad 2457314 2528066 2600174 2673649) (quad 2748502 2824744 2902385 2981435)))))) (n (n (n (n (n (quad 3061904 3143801 3227135 3311915) (quad 3398149 3485845 3575011 3665654)) (n (quad 3757781 3851399 3946514 4043132) (quad 4141259 4240900 4342060 4444744))) (n (n (quad 4548956 4654700 4761980 4870799) (quad 4981160 5093066 5206519 5321521)) (n (quad 5438074 5556179 5675837 5797049) (quad 5919815 6044135 6170009 6297437)))) (quadraticTree 5 6426419 130536 1554)) (quadraticTree 6 11374355 180264 1554))) (quadraticTree 8 26044115 279720 1554)) (quadraticTree 9 148374995 677544 1554))
theorem rank_eq_77_36 : buildWUTables 77 36 = (baseRank_77_36, tailRank_77_36) := by
  decide +kernel
private theorem baseStats_77_36 : tailBase 77 36 = (59829, 3222478, 2650088, 188070778) := by decide +kernel
private theorem plateStats_77_36 : tailPlate 77 36 = (1554, 79365) := by decide +kernel
theorem groupStats_200_77_36 : statsWU 200 77 36 = (252525, 29910874, 12491348, 4131305374) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_201_77_36 : statsWU 201 77 36 = (254079, 30223228, 12570713, 4194088528) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_202_77_36 : statsWU 202 77 36 = (255633, 30537136, 12650078, 4257497944) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_203_77_36 : statsWU 203 77 36 = (257187, 30852598, 12729443, 4321536730) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_204_77_36 : statsWU 204 77 36 = (258741, 31169614, 12808808, 4386207994) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_205_77_36 : statsWU 205 77 36 = (260295, 31488184, 12888173, 4451514844) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_206_77_36 : statsWU 206 77 36 = (261849, 31808308, 12967538, 4517460388) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_207_77_36 : statsWU 207 77 36 = (263403, 32129986, 13046903, 4584047734) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_208_77_36 : statsWU 208 77 36 = (264957, 32453218, 13126268, 4651279990) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_242_77_36 : statsWU 242 77 36 = (317793, 44367736, 15824678, 7343089264) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_244_77_36 : statsWU 244 77 36 = (320901, 45124534, 15983408, 7527370354) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_246_77_36 : statsWU 246 77 36 = (324009, 45887548, 16142138, 7714691068) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_248_77_36 : statsWU 248 77 36 = (327117, 46656778, 16300868, 7905076270) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_252_77_36 : statsWU 252 77 36 = (333333, 48213886, 16618328, 8295139594) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_254_77_36 : statsWU 254 77 36 = (336441, 49001764, 16777058, 8494867444) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_255_77_36 : statsWU 255 77 36 = (337995, 49398034, 16856423, 8595916294) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_282_77_36 : statsWU 282 77 36 = (379953, 60684736, 18999278, 11634584584) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_283_77_36 : statsWU 283 77 36 = (381507, 61124518, 19078643, 11759042890) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_284_77_36 : statsWU 284 77 36 = (383061, 61565854, 19158008, 11884382314) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_285_77_36 : statsWU 285 77 36 = (384615, 62008744, 19237373, 12010605964) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_286_77_36 : statsWU 286 77 36 = (386169, 62453188, 19316738, 12137716948) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_291_77_36 : statsWU 291 77 36 = (393939, 64698718, 19713563, 12786690658) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)

def baseRank_78_39 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1599 3236 4910) (quad 8179 11521 14934 19935)) (n (quad 25041 30249 37035 43955) (quad 51005 59620 68395 77325))) (n (n (quad 87804 98466 109305 121674) (quad 134246 147014 161290 175786)) (n (quad 190494 206685 223110 239760) (quad 257865 276215 294800 314809)))) (n (n (n (quad 335071 355575 377469 399621) (quad 422019 445770 469781 494039)) (n (quad 519610 545441 571519 598870) (quad 626481 654339 683430 712781))) (n (n (quad 742379 773170 804221 835519) (quad 867970 900681 933639 967710)) (n (quad 1002041 1036619 1072270 1108181) (quad 1144339 1181530 1218981 1256679))))) (n (n (n (n (quad 1295370 1334321 1373519 1413670) (quad 1454081 1494739 1536310 1578141)) (n (quad 1620219 1663170 1706381 1749839) (quad 1794130 1838681 1883479 1929070))) (n (n (quad 1974921 2021019 2067870 2114981) (quad 2162339 2210410 2258741 2307319)) (n (quad 2356570 2406081 2455839 2506230) (quad 2556881 2607779 2659270 2711021)))) (n (n (n (quad 2763019 2815570 2868381 2921439) (quad 2975010 3028841 3082919 3137470)) (n (quad 3192281 3247339 3302830 3358581) (quad 3414579 3470970 3527621 3584519))) (n (n (quad 3641770 3699281 3757039 3815110) (quad 3873441 3932019 3990870 4049981)) (n (quad 4109339 4168931 4228745 4288769) (quad 4348991 4409400 4469985 4530735)))))) (n (n (n (n (n (quad 4591640 4652690 4713875 4775186) (quad 4836614 4898150 4959786 5021514)) (n (quad 5083326 5145215 5207174 5269196) (quad 5331275 5393405 5455580 5517795))) (n (n (quad 5580045 5642325 5704631 5766959) (quad 5829305 5891666 5954039 6016421)) (n (quad 6078810 6141204 6203601 6266000) (quad 6328400 6390800 6453200 6515600)))) (quadraticTree 5 6578000 62400 0)) (quadraticTree 6 8574800 62400 0))) (quadraticTree 8 12568400 62400 0)) (quadraticTree 9 28542800 62400 0))
def tailRank_78_39 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49559 54281 59330) (quad 64719 70461 76570 83059))) (n (n (quad 89941 97230 104939 113081) (quad 121670 130719 140241 150250)) (n (quad 160759 171781 183330 195419) (quad 208061 221270 235059 249441))))) (n (n (n (n (quad 264430 280039 296281 313170) (quad 330719 348941 367850 387459)) (n (quad 407781 428830 450619 473161) (quad 496470 520559 545441 571130))) (n (n (quad 597639 624981 653170 682219) (quad 712141 742950 774659 807281)) (n (quad 840830 875319 910761 947170) (quad 984559 1022941 1062330 1102739)))) (n (n (n (quad 1144181 1186670 1230219 1274841) (quad 1320550 1367359 1415281 1464330)) (n (quad 1514519 1565861 1618370 1672059) (quad 1726941 1783030 1840339 1898881))) (n (n (quad 1958670 2019719 2082041 2145650) (quad 2210559 2276781 2344330 2413219)) (n (quad 2483461 2555069 2628055 2702431) (quad 2778209 2855400 2934015 3014065)))))) (n (n (n (n (n (quad 3095560 3178510 3262925 3348814) (quad 3436186 3525050 3615414 3707286)) (n (quad 3800674 3895585 3992026 4090004) (quad 4189525 4290595 4393220 4497405))) (n (n (quad 4603155 4710475 4819369 4929841) (quad 5041895 5155534 5270761 5387579)) (n (quad 5505990 5625996 5747599 5870800) (quad 5995600 6122000 6250000 6379600)))) (quadraticTree 5 6510800 132800 1600)) (quadraticTree 6 11554000 184000 1600))) (quadraticTree 8 26555600 286400 1600)) (quadraticTree 9 152098000 696000 1600))
theorem rank_eq_78_39 : buildWUTables 78 39 = (baseRank_78_39, tailRank_78_39) := by
  decide +kernel
private theorem baseStats_78_39 : tailBase 78 39 = (62400, 3406000, 2808260, 201401200) := by decide +kernel
private theorem plateStats_78_39 : tailPlate 78 39 = (1600, 82940) := by decide +kernel
theorem groupStats_204_78_39 : statsWU 204 78 39 = (265600, 32057200, 13341640, 4514321200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_243_78_39 : statsWU 243 78 39 = (328000, 46034800, 16576300, 7653207600) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_244_78_39 : statsWU 244 78 39 = (329600, 46425200, 16659240, 7748465200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_245_78_39 : statsWU 245 78 39 = (331200, 46817200, 16742180, 7844505200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_246_78_39 : statsWU 246 78 39 = (332800, 47210800, 16825120, 7941330800) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_247_78_39 : statsWU 247 78 39 = (334400, 47606000, 16908060, 8038945200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_248_78_39 : statsWU 248 78 39 = (336000, 48002800, 16991000, 8137351600) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_249_78_39 : statsWU 249 78 39 = (337600, 48401200, 17073940, 8236553200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_250_78_39 : statsWU 250 78 39 = (339200, 48801200, 17156880, 8336553200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_251_78_39 : statsWU 251 78 39 = (340800, 49202800, 17239820, 8437354800) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_252_78_39 : statsWU 252 78 39 = (342400, 49606000, 17322760, 8538961200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_253_78_39 : statsWU 253 78 39 = (344000, 50010800, 17405700, 8641375600) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_254_78_39 : statsWU 254 78 39 = (345600, 50417200, 17488640, 8744601200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_255_78_39 : statsWU 255 78 39 = (347200, 50825200, 17571580, 8848641200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_256_78_39 : statsWU 256 78 39 = (348800, 51234800, 17654520, 8953498800) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_257_78_39 : statsWU 257 78 39 = (350400, 51646000, 17737460, 9059177200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_258_78_39 : statsWU 258 78 39 = (352000, 52058800, 17820400, 9165679600) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_259_78_39 : statsWU 259 78 39 = (353600, 52473200, 17903340, 9273009200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_260_78_39 : statsWU 260 78 39 = (355200, 52889200, 17986280, 9381169200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_261_78_39 : statsWU 261 78 39 = (356800, 53306800, 18069220, 9490162800) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_262_78_39 : statsWU 262 78 39 = (358400, 53726000, 18152160, 9599993200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_265_78_39 : statsWU 265 78 39 = (363200, 54993200, 18400980, 9934537200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_266_78_39 : statsWU 266 78 39 = (364800, 55418800, 18483920, 10047746800) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_267_78_39 : statsWU 267 78 39 = (366400, 55846000, 18566860, 10161809200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_268_78_39 : statsWU 268 78 39 = (368000, 56274800, 18649800, 10276727600) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_269_78_39 : statsWU 269 78 39 = (369600, 56705200, 18732740, 10392505200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_270_78_39 : statsWU 270 78 39 = (371200, 57137200, 18815680, 10509145200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_271_78_39 : statsWU 271 78 39 = (372800, 57570800, 18898620, 10626650800) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_272_78_39 : statsWU 272 78 39 = (374400, 58006000, 18981560, 10745025200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_273_78_39 : statsWU 273 78 39 = (376000, 58442800, 19064500, 10864271600) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_274_78_39 : statsWU 274 78 39 = (377600, 58881200, 19147440, 10984393200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_275_78_39 : statsWU 275 78 39 = (379200, 59321200, 19230380, 11105393200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_276_78_39 : statsWU 276 78 39 = (380800, 59762800, 19313320, 11227274800) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_277_78_39 : statsWU 277 78 39 = (382400, 60206000, 19396260, 11350041200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_278_78_39 : statsWU 278 78 39 = (384000, 60650800, 19479200, 11473695600) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_279_78_39 : statsWU 279 78 39 = (385600, 61097200, 19562140, 11598241200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_280_78_39 : statsWU 280 78 39 = (387200, 61545200, 19645080, 11723681200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_281_78_39 : statsWU 281 78 39 = (388800, 61994800, 19728020, 11850018800) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_282_78_39 : statsWU 282 78 39 = (390400, 62446000, 19810960, 11977257200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_283_78_39 : statsWU 283 78 39 = (392000, 62898800, 19893900, 12105399600) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_284_78_39 : statsWU 284 78 39 = (393600, 63353200, 19976840, 12234449200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_285_78_39 : statsWU 285 78 39 = (395200, 63809200, 20059780, 12364409200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_286_78_39 : statsWU 286 78 39 = (396800, 64266800, 20142720, 12495282800) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_287_78_39 : statsWU 287 78 39 = (398400, 64726000, 20225660, 12627073200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)

def baseRank_79_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1639 3316 5031) (quad 8381 11804 15300 20424)) (n (quad 25653 30987 37939 45025) (quad 52245 61070 70055 79200))) (n (n (quad 89934 100851 111951 124621) (quad 137494 150570 165194 180038)) (n (quad 195102 211689 228510 245565) (quad 264115 282910 301950 322454)))) (n (n (n (quad 343211 364221 386661 409359) (quad 432315 456664 481273 506142)) (n (quad 532364 558846 585588 613643) (quad 641957 670532 700379 730485))) (n (n (quad 760852 792451 824308 856427) (quad 889737 923305 957135 992116)) (n (quad 1027354 1062855 1099466 1136334) (quad 1173465 1211666 1250123 1288844))))) (n (n (n (n (quad 1328594 1368600 1408870 1450129) (quad 1491643 1533422 1576149 1619131)) (n (quad 1662378 1706533 1750942 1795617) (quad 1841159 1886955 1933017 1979906))) (n (n (quad 2027048 2074457 2122652 2171100) (quad 2219815 2269276 2318989 2368970)) (n (quad 2419656 2470594 2521800 2573671) (quad 2625793 2678184 2731199 2784465)))) (n (n (n (quad 2838000 2892119 2946488 3001127) (quad 3056309 3111741 3167443 3223648)) (n (quad 3280102 3336827 3394014 3451450) (quad 3509157 3567286 3625663 3684312))) (n (n (quad 3743342 3802620 3862170 3922061) (quad 3982199 4042610 4103321 4164279)) (n (quad 4225510 4287001 4348739 4410711) (quad 4472905 4535309 4597911 4660700)))))) (n (n (n (n (n (quad 4723665 4786795 4850080 4913510) (quad 4977075 5040766 5104574 5168490)) (n (quad 5232506 5296614 5360806 5425075) (quad 5489414 5553816 5618275 5682785))) (n (n (quad 5747340 5811935 5876565 5941225) (quad 6005911 6070619 6135345 6200086)) (n (quad 6264839 6329601 6394370 6459144) (quad 6523921 6588700 6653480 6718260)))) (quadraticTree 5 6783040 64780 0)) (quadraticTree 6 8856000 64780 0))) (quadraticTree 8 13001920 64780 0)) (quadraticTree 9 29585600 64780 0))
def tailRank_79_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49559 54282 59332) (quad 64723 70468 76581 83075))) (n (n (quad 89964 97261 104980 113134) (quad 121737 130802 140343 150373)) (n (quad 160906 171955 183534 195656) (quad 208335 221584 235417 249847))))) (n (n (n (n (quad 264888 280553 296856 313810) (quad 331429 349726 368715 388409)) (n (quad 408822 429967 451858 474508) (quad 497931 522140 547149 572971))) (n (n (quad 599620 627109 655452 684662) (quad 714753 745738 777631 810445)) (n (quad 844194 878891 914550 951184) (quad 988807 1027432 1067073 1107743)))) (n (n (n (quad 1149456 1192225 1236064 1280986) (quad 1327005 1374134 1422387 1471777)) (n (quad 1522318 1574023 1626906 1680980) (quad 1736259 1792756 1850485 1909459))) (n (n (quad 1969692 2031197 2093988 2158078) (quad 2223481 2290210 2358279 2427701)) (n (quad 2498490 2570659 2644221 2719189) (quad 2795575 2873391 2952649 3033360)))))) (n (n (n (n (n (quad 3115535 3199185 3284320 3370950) (quad 3459085 3548734 3639906 3732610)) (n (quad 3826854 3922646 4019994 4118905) (quad 4219386 4321444 4425085 4530315))) (n (n (quad 4637140 4745565 4855595 4967235) (quad 5080489 5195361 5311855 5429974)) (n (quad 5549721 5671099 5794110 5918756) (quad 6045039 6172960 6302520 6433720)))) (quadraticTree 5 6566560 134480 1640)) (quadraticTree 6 11683360 186960 1640))) (quadraticTree 8 26955040 291920 1640)) (quadraticTree 9 155216160 711760 1640))
theorem rank_eq_79_42 : buildWUTables 79 42 = (baseRank_79_42, tailRank_79_42) := by
  decide +kernel
private theorem baseStats_79_42 : tailBase 79 42 = (64780, 3581760, 2952820, 214532500) := by decide +kernel
private theorem plateStats_79_42 : tailPlate 79 42 = (1640, 86100) := by decide +kernel
theorem groupStats_241_79_42 : statsWU 241 79 42 = (332100, 46352960, 16987120, 7649770980) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_242_79_42 : statsWU 242 79 42 = (333740, 46749840, 17073220, 7745815940) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_243_79_42 : statsWU 243 79 42 = (335380, 47148360, 17159320, 7842656300) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_244_79_42 : statsWU 244 79 42 = (337020, 47548520, 17245420, 7940295340) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_245_79_42 : statsWU 245 79 42 = (338660, 47950320, 17331520, 8038736340) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_246_79_42 : statsWU 246 79 42 = (340300, 48353760, 17417620, 8137982580) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_247_79_42 : statsWU 247 79 42 = (341940, 48758840, 17503720, 8238037340) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_248_79_42 : statsWU 248 79 42 = (343580, 49165560, 17589820, 8338903900) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_249_79_42 : statsWU 249 79 42 = (345220, 49573920, 17675920, 8440585540) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_250_79_42 : statsWU 250 79 42 = (346860, 49983920, 17762020, 8543085540) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_251_79_42 : statsWU 251 79 42 = (348500, 50395560, 17848120, 8646407180) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_252_79_42 : statsWU 252 79 42 = (350140, 50808840, 17934220, 8750553740) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_253_79_42 : statsWU 253 79 42 = (351780, 51223760, 18020320, 8855528500) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_254_79_42 : statsWU 254 79 42 = (353420, 51640320, 18106420, 8961334740) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_255_79_42 : statsWU 255 79 42 = (355060, 52058520, 18192520, 9067975740) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_256_79_42 : statsWU 256 79 42 = (356700, 52478360, 18278620, 9175454780) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_257_79_42 : statsWU 257 79 42 = (358340, 52899840, 18364720, 9283775140) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_258_79_42 : statsWU 258 79 42 = (359980, 53322960, 18450820, 9392940100) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_259_79_42 : statsWU 259 79 42 = (361620, 53747720, 18536920, 9502952940) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_260_79_42 : statsWU 260 79 42 = (363260, 54174120, 18623020, 9613816940) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_261_79_42 : statsWU 261 79 42 = (364900, 54602160, 18709120, 9725535380) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_262_79_42 : statsWU 262 79 42 = (366540, 55031840, 18795220, 9838111540) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_263_79_42 : statsWU 263 79 42 = (368180, 55463160, 18881320, 9951548700) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_264_79_42 : statsWU 264 79 42 = (369820, 55896120, 18967420, 10065850140) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_265_79_42 : statsWU 265 79 42 = (371460, 56330720, 19053520, 10181019140) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_266_79_42 : statsWU 266 79 42 = (373100, 56766960, 19139620, 10297058980) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_267_79_42 : statsWU 267 79 42 = (374740, 57204840, 19225720, 10413972940) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_268_79_42 : statsWU 268 79 42 = (376380, 57644360, 19311820, 10531764300) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_269_79_42 : statsWU 269 79 42 = (378020, 58085520, 19397920, 10650436340) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_270_79_42 : statsWU 270 79 42 = (379660, 58528320, 19484020, 10769992340) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_271_79_42 : statsWU 271 79 42 = (381300, 58972760, 19570120, 10890435580) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_272_79_42 : statsWU 272 79 42 = (382940, 59418840, 19656220, 11011769340) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_273_79_42 : statsWU 273 79 42 = (384580, 59866560, 19742320, 11133996900) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_274_79_42 : statsWU 274 79 42 = (386220, 60315920, 19828420, 11257121540) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_275_79_42 : statsWU 275 79 42 = (387860, 60766920, 19914520, 11381146540) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_276_79_42 : statsWU 276 79 42 = (389500, 61219560, 20000620, 11506075180) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_277_79_42 : statsWU 277 79 42 = (391140, 61673840, 20086720, 11631910740) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_278_79_42 : statsWU 278 79 42 = (392780, 62129760, 20172820, 11758656500) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_279_79_42 : statsWU 279 79 42 = (394420, 62587320, 20258920, 11886315740) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_280_79_42 : statsWU 280 79 42 = (396060, 63046520, 20345020, 12014891740) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)

def baseRank_96_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2384 4811 7288) (quad 12138 17078 22109 29505)) (n (quad 37030 44689 54698 64876) (quad 75225 87909 100797 113892))) (n (n (quad 129303 144951 160839 179021) (quad 197470 216189 237177 258459)) (n (quad 280038 303858 327996 352455) (quad 379124 406132 433482 463008)))) (n (n (n (quad 492891 523134 555516 588270) (quad 621399 656627 692239 728238)) (n (quad 766293 804741 843585 884439) (quad 925692 967347 1010964 1054984))) (n (n (quad 1099412 1145752 1192500 1239659) (quad 1288682 1338114 1387963 1439623)) (n (quad 1491697 1544188 1598442 1653108) (quad 1708197 1764993 1822206 1879840))))) (n (n (n (n (quad 1939133 1998840 2058974 2120711) (quad 2182867 2245448 2309584 2374136)) (n (quad 2439119 2505601 2572504 2639836) (quad 2708619 2777820 2847456 2918487))) (n (n (quad 2989941 3061828 3135062 3208716) (quad 3282809 3358193 3434002 3510248)) (n (quad 3587737 3665648 3744002 3823543) (quad 3903511 3983920 4065468 4147440)))) (n (n (n (quad 4229859 4313361 4397292 4481668) (quad 4567079 4652916 4739204 4826471)) (n (quad 4914169 5002316 5091394 5180900) (quad 5270861 5361697 5452966 5544688))) (n (n (quad 5637237 5730216 5823654 5917863) (quad 6012507 6107608 6203432 6299688)) (n (quad 6396407 6493793 6591616 6689900) (quad 6788803 6888140 6987944 7088311)))))) (n (n (n (n (n (quad 7189117 7290388 7392174 7494396) (quad 7597089 7700241 7803834 7907896)) (n (quad 8012369 8117281 8222615 8328358) (quad 8434493 8541049 8647967 8755276))) (n (n (quad 8862960 8971005 9079395 9188160) (quad 9297240 9406665 9516420 9626490)) (n (quad 9736861 9847519 9958450 10069641) (quad 10181079 10292751 10404645 10516749)))) (n (n (n (quad 10629051 10741540 10854205 10967035) (quad 11080020 11193150 11306415 11419806)) (n (quad 11533314 11646930 11760646 11874454) (quad 11988346 12102315 12216354 12330456))) (n (n (quad 12444615 12558825 12673080 12787375) (quad 12901705 13016065 13130451 13244859)) (n (quad 13359285 13473726 13588179 13702641) (quad 13817110 13931584 14046061 14160540))))) (quadraticTree 6 14275020 114480 0))) (quadraticTree 8 21601740 114480 0)) (quadraticTree 9 50908620 114480 0))
def tailRank_96_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76635 83161))) (n (n (quad 90092 97445 105234 113476) (quad 122185 131379 141071 151280)) (n (quad 162019 173307 185157 197589) (quad 210615 224256 238524 253439))))) (n (n (n (n (quad 269014 285269 302216 319876) (quad 338261 357391 377279 397945)) (n (quad 419401 441668 464758 488691) (quad 513480 539145 565698 593160))) (n (n (quad 621543 650867 681145 712397) (quad 744635 777880 812144 847447)) (n (quad 883802 921229 959740 999356) (quad 1040089 1081959 1124979 1169169)))) (n (n (n (quad 1214541 1261116 1308906 1357931) (quad 1408204 1459745 1512566 1566688)) (n (quad 1622123 1678891 1737005 1796485) (quad 1857343 1919600 1983268 2048367))) (n (n (quad 2114910 2182917 2252400 2323380) (quad 2395869 2469887 2545447 2622569)) (n (quad 2701265 2781556 2863454 2946979) (quad 3032144 3118969 3207466 3297656)))))) (n (n (n (n (n (quad 3389551 3483171 3578529 3675645) (quad 3774531 3875208 3977688 4081991)) (n (quad 4188130 4296124 4405986 4517735) (quad 4631384 4746951 4864450 4983898))) (n (n (quad 5105309 5228700 5354085 5481480) (quad 5610900 5742360 5875875 6011460)) (n (quad 6149129 6288896 6430775 6574779) (quad 6720921 6869214 7019670 7172301)))) (n (n (n (quad 7327119 7484135 7643360 7804805) (quad 7968480 8134395 8302560 8472984)) (n (quad 8645676 8820645 8997899 9177446) (quad 9359294 9543450 9729921 9918714))) (n (n (quad 10109835 10303290 10499085 10697225) (quad 10897715 11100560 11305764 11513331)) (n (quad 11723265 11935569 12150246 12367299) (quad 12586730 12808541 13032734 13259310))))) (quadraticTree 6 13488270 231345 2385))) (quadraticTree 8 33102510 383985 2385)) (quadraticTree 9 209249070 994545 2385))
theorem rank_eq_96_44 : buildWUTables 96 44 = (baseRank_96_44, tailRank_96_44) := by
  decide +kernel
private theorem baseStats_96_44 : tailBase 96 44 = (114480, 7705140, 6324600, 561603900) := by decide +kernel
private theorem plateStats_96_44 : tailPlate 96 44 = (2385, 151770) := by decide +kernel
theorem groupStats_253_96_44 : statsWU 253 96 44 = (491310, 73461975, 30304260, 12820072215) :=
  statsWU_of_cached (by decide) baseStats_96_44 plateStats_96_44 (by decide +kernel)

def baseRank_97_47 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2447 4940 7481) (quad 12463 17536 22701 30299)) (n (quad 38030 45894 56180 66638) (quad 77267 90304 103549 117000))) (n (n (quad 132842 148925 165246 183938) (quad 202901 222131 243709 265585)) (n (quad 287754 312245 337058 362187) (quad 389609 417374 445475 475837)))) (n (n (n (quad 506560 537636 570938 604616) (quad 638661 674894 711515 748514)) (n (quad 787660 827203 867132 909164) (quad 951599 994425 1039307 1084595))) (n (n (quad 1130276 1177964 1226059 1274549) (quad 1324995 1375850 1427099 1480255)) (n (quad 1533819 1587779 1643594 1699819) (quad 1756439 1814865 1873700 1932932))))) (n (n (n (n (quad 1993918 2055315 2117108 2180606) (quad 2244514 2308820 2374779 2441150)) (n (quad 2507918 2576290 2645073 2714255) (quad 2784989 2856136 2927681 3000729))) (n (n (quad 3074189 3148049 3223360 3299085) (quad 3375209 3452735 3530674 3609014)) (n (quad 3688704 3768809 3849314 3931120) (quad 4013340 4095962 4179833 4264120)))) (n (n (n (quad 4348808 4434696 4520999 4607705) (quad 4695559 4783830 4872503 4962275)) (n (quad 5052463 5143055 5234694 5326751) (quad 5419211 5512669 5606544 5700824))) (n (n (quad 5796050 5891695 5987744 6084690) (quad 6182054 6279824 6378439 6477474)) (n (quad 6576914 6677150 6777805 6878867) (quad 6980673 7082900 7185533 7288861)))))) (n (n (n (n (n (quad 7392609 7496765 7601564 7706785) (quad 7812413 7918635 8025278 8132330)) (n (quad 8239924 8347941 8456366 8565284) (quad 8674624 8784374 8894565 9005180))) (n (n (quad 9116204 9227620 9339460 9451660) (quad 9564252 9677220 9790548 9904221)) (n (quad 10018224 10132542 10247161 10362067) (quad 10477246 10592685 10708371 10824291)))) (n (n (n (quad 10940433 11056785 11173335 11290072) (quad 11406985 11524063 11641296 11758674)) (n (quad 11876187 11993826 12111582 12229446) (quad 12347410 12465466 12583606 12701823))) (n (n (quad 12820110 12938460 13056867 13175325) (quad 13293828 13412371 13530949 13649557)) (n (quad 13768191 13886847 14005521 14124210) (quad 14242911 14361621 14480338 14599060))))) (n (n (n (n (quad 14717785 14836512 14955240 15073968) (quad 15192696 15311424 15430152 15548880)) (n (quad 15667608 15786336 15905064 16023792) (quad 16142520 16261248 16379976 16498704))) (quadraticTree 4 16617432 118728 0)) (quadraticTree 5 18517080 118728 0)))) (quadraticTree 8 22316376 118728 0)) (quadraticTree 9 52710744 118728 0))
def tailRank_97_47 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97460 105261 113518) (quad 122249 131469 141196 151445)) (n (quad 162234 173578 185495 198000) (quad 211111 224843 239214 254239))))) (n (n (n (n (quad 269936 286320 303409 321218) (quad 339765 359065 379136 399993)) (n (quad 421654 444134 467451 491620) (quad 516659 542583 569410 597155))) (n (n (quad 625836 655468 686069 717654) (quad 750241 783845 818484 854173)) (n (quad 890930 928770 967711 1007768) (quad 1048959 1091299 1134806 1179495)))) (n (n (n (quad 1225384 1272488 1320825 1370410) (quad 1421261 1473393 1526824 1581569)) (n (quad 1637646 1695070 1753859 1814028) (quad 1875595 1938575 2002986 2068843))) (n (n (quad 2136164 2204964 2275261 2347070) (quad 2420409 2495293 2571740 2649765)) (n (quad 2729386 2810618 2893479 2977984) (quad 3064151 3151995 3241534 3332783)))))) (n (n (n (n (n (quad 3425760 3520480 3616961 3715218) (quad 3815269 3917129 4020816 4126345)) (n (quad 4233734 4342998 4454155 4567220) (quad 4682211 4799143 4918034 5038899))) (n (n (quad 5161756 5286620 5413508 5542436) (quad 5673420 5806476 5941620 6078867)) (n (quad 6218232 6359730 6503375 6649181) (quad 6797162 6947331 7099701 7254285)))) (n (n (n (quad 7411095 7570143 7731441 7895000) (quad 8060831 8228945 8399352 8572062)) (n (quad 8747085 8924430 9104106 9286122) (quad 9470486 9657206 9846290 10037745))) (n (n (quad 10231578 10427796 10626405 10827411) (quad 11030820 11236637 11444867 11655515)) (n (quad 11868585 12084081 12302007 12522366) (quad 12745161 12970395 13198070 13428188))))) (n (n (n (n (quad 13660751 13895760 14133216 14373120) (quad 14615472 14860272 15107520 15357216)) (n (quad 15609360 15863952 16120992 16380480) (quad 16642416 16906800 17173632 17442912))) (quadraticTree 4 17714640 274176 2448)) (quadraticTree 5 22395216 313344 2448)))) (quadraticTree 8 33636432 391680 2448)) (quadraticTree 9 213809232 1018368 2448))
theorem rank_eq_97_47 : buildWUTables 97 47 = (baseRank_97_47, tailRank_97_47) := by
  decide +kernel
private theorem baseStats_97_47 : tailBase 97 47 = (118728, 8077992, 6654640, 595020672) := by decide +kernel
private theorem plateStats_97_47 : tailPlate 97 47 = (2448, 157832) := by decide +kernel
theorem groupStats_243_97_47 : statsWU 243 97 47 = (478584, 69253512, 29855944, 11642839776) :=
  statsWU_of_cached (by decide) baseStats_97_47 plateStats_97_47 (by decide +kernel)
theorem groupStats_248_97_47 : statsWU 248 97 47 = (490824, 72264552, 30645104, 12383580096) :=
  statsWU_of_cached (by decide) baseStats_97_47 plateStats_97_47 (by decide +kernel)
theorem groupStats_301_97_47 : statsWU 301 97 47 = (620568, 107944152, 39010200, 22225830192) :=
  statsWU_of_cached (by decide) baseStats_97_47 plateStats_97_47 (by decide +kernel)
theorem groupStats_315_97_47 : statsWU 315 97 47 = (654840, 118517064, 41219848, 25488130464) :=
  statsWU_of_cached (by decide) baseStats_97_47 plateStats_97_47 (by decide +kernel)

def baseRank_116_55 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3471 6996 10580) (quad 17626 24782 32049 42770)) (n (quad 53651 64695 79180 93874) (quad 108779 127110 145696 164538))) (n (n (quad 186788 209336 232182 258415) (quad 284986 311894 342165 372811)) (n (quad 403830 438185 472949 508119) (quad 546595 585511 624863 667488)))) (n (n (n (quad 710581 754137 800930 848216) (quad 895989 946960 998446 1050440)) (n (quad 1105590 1161274 1217484 1276805) (quad 1336676 1397088 1460563 1524601))) (n (n (quad 1589192 1656795 1724971 1793709) (quad 1865405 1937681 2010525 2086270)) (n (quad 2162599 2239500 2319243 2399574) (quad 2480479 2564168 2648446 2733302))))) (n (n (n (n (quad 2820880 2909051 2997799 3089211) (quad 3181214 3273798 3368982 3464761)) (n (quad 3561119 3660019 3759512 3859588) (quad 3962142 4065293 4169025 4275177))) (n (n (quad 4381924 4489256 4598944 4709231) (quad 4820101 4933269 5047034 5161386)) (n (quad 5277972 5395159 5512931 5632879) (quad 5753426 5874562 5997810 6121661)))) (n (n (n (quad 6246099 6372591 6499684 6627368) (quad 6757042 6887321 7018189 7150989)) (n (quad 7284392 7418388 7554252 7690723) (quad 7827785 7966657 8106134 8246206))) (n (n (quad 8388024 8530451 8673471 8818179) (quad 8963494 9109406 9256942 9405089)) (n (quad 9553831 9704139 9855056 10006572) (quad 10159590 10313221 10467449 10623121)))))) (n (n (n (n (n (quad 10779404 10936288 11094552 11253431) (quad 11412909 11573709 11735122 11897138)) (n (quad 12060412 12224303 12388795 12554487) (quad 12720794 12887706 13055754 13224421))) (n (n (quad 13393691 13564039 13735004 13906576) (quad 14079162 14252369 14426181 14600949)) (n (quad 14776336 14952332 15129220 15306731) (quad 15484849 15663801 15843374 16023558)))) (n (n (n (quad 16204512 16386091 16568279 16751179) (quad 16934702 17118838 17303622 17489033)) (n (quad 17675055 17861667 18048905 18236696) (quad 18425076 18614025 18803526 18993559))) (n (n (quad 19184161 19375258 19566887 19759029) (quad 19951666 20144780 20338353 20532368)) (n (quad 20726808 20921656 21116896 21312512) (quad 21508488 21704809 21901460 22098426))))) (n (n (n (n (quad 22295693 22493247 22691074 22889161) (quad 23087495 23286063 23484853 23683853)) (n (quad 23883051 24082436 24281997 24481723) (quad 24681604 24881630 25081791 25282078))) (n (n (quad 25482482 25682994 25883606 26084310) (quad 26285098 26485963 26686898 26887896)) (n (quad 27088951 27290057 27491208 27692399) (quad 27893625 28094881 28296163 28497467)))) (n (n (n (quad 28698789 28900126 29101475 29302833) (quad 29504198 29705568 29906941 30108316)) (n (quad 30309692 30511068 30712444 30913820) (quad 31115196 31316572 31517948 31719324))) (quadraticTree 4 31920700 201376 0))))) (quadraticTree 8 35142716 201376 0)) (quadraticTree 9 86694972 201376 0))
def tailRank_116_55 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173754 185742 198337) (quad 211559 225426 239959 255175))))) (n (n (n (n (quad 271096 287739 305126 323274) (quad 342206 361938 382493 403888)) (n (quad 426145 449281 473319 498275) (quad 524172 551027 578862 607694))) (n (n (quad 637546 668434 700381 733404) (quad 767525 802761 839135 876663)) (n (quad 915368 955267 996382 1038730) (quad 1082334 1127210 1173381 1220864)))) (n (n (n (quad 1269681 1319849 1371391 1424323) (quad 1478668 1534443 1591670 1650366)) (n (quad 1710554 1772250 1835477 1900252) (quad 1966597 2034529 2104071 2175239))) (n (n (quad 2248056 2322539 2398710 2476586) (quad 2556190 2637538 2720653 2805552)) (n (quad 2892257 2980785 3071159 3163395) (quad 3257516 3353539 3451486 3551374)))))) (n (n (n (n (n (quad 3653226 3757058 3862893 3970748) (quad 4080645 4192601 4306639 4422775)) (n (quad 4541032 4661427 4783982 4908714) (quad 5035646 5164794 5296181 5429824))) (n (n (quad 5565745 5703961 5844495 5987363) (quad 6132588 6280187 6430182 6582590)) (n (quad 6737434 6894730 7054501 7216764) (quad 7381541 7548849 7718711 7891143)))) (n (n (n (quad 8066168 8243803 8424070 8606986) (quad 8792574 8980850 9171837 9365552)) (n (quad 9562017 9761249 9963270 10168097) (quad 10375751 10586250 10799614 11015861))) (n (n (quad 11235011 11457082 11682093 11910063) (quad 12141010 12374952 12611907 12851892)) (n (quad 13094924 13341020 13590196 13842468) (quad 14097852 14356363 14618016 14882826))))) (n (n (n (n (quad 15150807 15421973 15696338 15973915) (quad 16254717 16538757 16826047 17116599)) (n (quad 17410425 17707536 18007943 18311657) (quad 18618688 18929046 19242741 19559782))) (n (n (quad 19880178 20203938 20531070 20861582) (quad 21195482 21532777 21873474 22217580)) (n (quad 22565101 22916043 23270412 23628213) (quad 23989451 24354131 24722257 25093833)))) (n (n (n (quad 25468863 25847350 26229297 26614707) (quad 27003582 27395924 27791735 28191016)) (n (quad 28593768 28999992 29409688 29822856) (quad 30239496 30659608 31083192 31510248))) (quadraticTree 4 31940776 434000 3472))))) (quadraticTree 8 39301416 489552 3472)) (quadraticTree 9 277952808 1378384 3472))
theorem rank_eq_116_55 : buildWUTables 116 55 = (baseRank_116_55, tailRank_116_55) := by
  decide +kernel
private theorem baseStats_116_55 : tailBase 116 55 = (201376, 16409540, 13501600, 1447090540) := by decide +kernel
private theorem plateStats_116_55 : tailPlate 116 55 = (3472, 267596) := by decide +kernel
theorem groupStats_374_116_55 : statsWU 374 116 55 = (1100624, 236725300, 82808964, 60451248060) :=
  statsWU_of_cached (by decide) baseStats_116_55 plateStats_116_55 (by decide +kernel)
theorem groupStats_405_116_55 : statsWU 405 116 55 = (1208256, 278701780, 91104440, 76830685820) :=
  statsWU_of_cached (by decide) baseStats_116_55 plateStats_116_55 (by decide +kernel)

def baseRank_117_58 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3539 7135 10788) (quad 17976 25275 32685 43623)) (n (quad 54723 65985 80765 95755) (quad 110955 129660 148620 167835))) (n (n (quad 190539 213540 236838 263606) (quad 290710 318150 349038 380298)) (n (quad 411930 446985 482445 518310) (quad 557570 597265 637395 680889)))) (n (n (n (quad 724845 769263 817011 865245) (quad 913965 965978 1018498 1071525)) (n (quad 1127805 1184610 1241940 1302480) (quad 1363560 1425180 1489964 1555300))) (n (n (quad 1621188 1690191 1759755 1829880) (quad 1903068 1976823 2051145 2128475)) (n (quad 2206375 2284845 2366265 2448255) (quad 2530816 2616267 2702288 2788880))))) (n (n (n (n (quad 2878303 2968295 3058859 3152194) (quad 3246098 3340574 3437762 3535518)) (n (quad 3633847 3734828 3836377 3938499) (quad 4043214 4148496 4254352 4362741))) (n (n (quad 4471697 4581227 4693231 4805801) (quad 4918946 5034505 5150630 5267330)) (n (quad 5386385 5506005 5626201 5748692) (quad 5871748 5995380 6121248 6247680)))) (n (n (n (quad 6374689 6503874 6633623 6763949) (quad 6896392 7029398 7162982 7298623)) (n (quad 7434827 7571609 7710389 7849731) (quad 7989652 8131511 8273932 8416932))) (n (n (quad 8561811 8707251 8853271 9001110) (quad 9149510 9298490 9449230 9600530)) (n (quad 9752411 9905992 10060133 10214855) (quad 10371218 10528140 10685644 10844729)))))) (n (n (n (n (n (quad 11004373 11164599 11326347 11488653) (quad 11651542 11815893 11980802 12146294)) (n (quad 12313189 12480641 12648677 12818056) (quad 12987992 13158512 13330316 13502676))) (n (n (quad 13675621 13849790 14024515 14199825) (quad 14376300 14553330 14730946 14909667)) (n (quad 15088943 15268805 15449713 15631175) (quad 15813224 15996259 16179848 16364024)))) (n (n (n (quad 16549127 16734783 16921027 17108138) (quad 17295802 17484054 17673114 17862726)) (n (quad 18052927 18243876 18435377 18627467) (quad 18820246 19013576 19207496 19402045))) (n (n (quad 19597145 19792835 19989095 20185906) (quad 20383249 20581105 20779456 20978284)) (n (quad 21177571 21377300 21577454 21778016) (quad 21978970 22180300 22381990 22584025))))) (n (n (n (n (quad 22786390 22989070 23192051 23395319) (quad 23598860 23802661 24006709 24210991)) (n (quad 24415495 24620209 24825121 25030220) (quad 25235495 25440935 25646530 25852270))) (n (n (quad 26058145 26264146 26470264 26676490) (quad 26882816 27089234 27295736 27502315)) (n (quad 27708964 27915676 28122445 28329265) (quad 28536130 28743035 28949975 29156945)))) (n (n (n (quad 29363941 29570959 29777995 29985046) (quad 30192109 30399181 30606260 30813344)) (n (quad 31020431 31227520 31434610 31641700) (quad 31848790 32055880 32262970 32470060))) (quadraticTree 4 32677150 207090 0))))) (quadraticTree 8 35990590 207090 0)) (quadraticTree 9 89005630 207090 0))
def tailRank_117_58 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211574 225453 240001 255238))))) (n (n (n (n (quad 271184 287859 305282 323474) (quad 342454 362242 382858 404322)) (n (quad 426653 449872 473998 499051) (quad 525051 552018 579971 608931))) (n (n (quad 638917 669949 702047 735231) (quad 769520 804935 841495 879220)) (n (quad 918130 958245 999584 1042168) (quad 1086016 1131148 1177584 1225344)))) (n (n (n (quad 1274447 1324914 1376764 1430017) (quad 1484693 1540812 1598393 1657457)) (n (quad 1718023 1780111 1843741 1908933) (quad 1975706 2044081 2114077 2185714))) (n (n (quad 2259012 2333991 2410670 2489070) (quad 2569210 2651110 2734790 2820270)) (n (quad 2907569 2996708 3087706 3180583) (quad 3275359 3372054 3470687 3571279)))))) (n (n (n (n (n (quad 3673849 3778417 3885003 3993627) (quad 4104308 4217067 4331923 4448896)) (n (quad 4568006 4689273 4812716 4938356) (quad 5066212 5196304 5328652 5463276))) (n (n (quad 5600195 5739430 5881000 6024925) (quad 6171225 6319920 6471029 6624573)) (n (quad 6780571 6939043 7100009 7263489) (quad 7429502 7598069 7769209 7942942)))) (n (n (n (quad 8119288 8298267 8479898 8664202) (quad 8851198 9040906 9233346 9428538)) (n (quad 9626501 9827256 10030822 10237219) (quad 10446467 10658586 10873595 11091515))) (n (n (quad 11312365 11536165 11762935 11992694) (quad 12225461 12461255 12700094 12941996)) (n (quad 13186979 13435060 13686256 13940584) (quad 14198060 14458700 14722520 14989535))))) (n (n (n (n (quad 15259760 15533210 15809899 16089841) (quad 16373050 16659539 16949321 17242409)) (n (quad 17538815 17838551 18141629 18448060) (quad 18757855 19071025 19387580 19707530))) (n (n (quad 20030885 20357654 20687846 21021470) (quad 21358534 21699046 22043014 22390445)) (n (quad 22741346 23095724 23453585 23814935) (quad 24179780 24548125 24919975 25295335)))) (n (n (n (quad 25674209 26056601 26442515 26831954) (quad 27224921 27621419 28021450 28425016)) (n (quad 28832119 29242760 29656940 30074660) (quad 30495920 30920720 31349060 31780940))) (quadraticTree 4 32216360 438960 3540))))) (quadraticTree 8 39664520 495600 3540)) (quadraticTree 9 282083720 1401840 3540))
theorem rank_eq_117_58 : buildWUTables 117 58 = (baseRank_117_58, tailRank_117_58) := by
  decide +kernel
private theorem baseStats_117_58 : tailBase 117 58 = (207090, 17024450, 14030200, 1514406100) := by decide +kernel
private theorem plateStats_117_58 : tailPlate 117 58 = (3540, 275530) := by decide +kernel
theorem groupStats_415_117_58 : statsWU 415 117 58 = (1265550, 298574810, 96413670, 84292328860) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)

def baseRank_137_69 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4829 9725 14688) (quad 24476 34395 44445 59313)) (n (quad 74373 89625 109685 129995) (quad 150555 175910 201570 227535))) (n (n (quad 258279 289380 320838 357056) (quad 393680 430710 472478 514698)) (n (quad 557370 604755 652635 701010) (quad 754070 807665 861795 920579)))) (n (n (n (quad 979935 1039863 1104411 1169565) (quad 1235325 1305668 1376648 1448265)) (n (quad 1524425 1601250 1678740 1760730) (quad 1843410 1926780 2014604 2103140))) (n (n (quad 2192388 2286041 2380425 2475540) (quad 2575008 2675223 2776185 2881445)) (n (quad 2987465 3094245 3205265 3317055) (quad 3429615 3546354 3663870 3782163))))) (n (n (n (n (quad 3904571 4027760 4151730 4279748) (quad 4408548 4538130 4671691 4806033)) (n (quad 4941158 5080192 5220007 5360605) (quad 5505043 5650261 5796263 5946035))) (n (n (quad 6096587 6247923 6402960 6558776) (quad 6715377 6875609 7036620 7198416)) (n (quad 7363774 7529910 7696832 7867246) (quad 8038438 8210416 8385817 8561995)))) (n (n (n (quad 8738960 8919278 9100373 9282255) (quad 9467421 9653363 9840093 10030037)) (n (quad 10220757 10412265 10606918 10802346) (quad 10998563 11197855 11397922 11598778))) (n (n (quad 11802640 12007276 12212702 12421064) (quad 12630200 12840126 13052919 13266485)) (n (quad 13480842 13697996 13915923 14134641) (quad 14356087 14578305 14801315 15026983)))))) (n (n (n (n (n (quad 15253423 15480655 15710476 15941068) (quad 16172453 16406357 16641032 16876500)) (n (quad 17114418 17353106 17592588 17834450) (quad 18077082 18320508 18566245 18812751))) (n (n (quad 19060052 19309594 19559905 19811011) (quad 20064289 20318335 20573177 20830121)) (n (quad 21087833 21346341 21606882 21868190) (quad 22130295 22394363 22659198 22924830)))) (n (n (n (quad 23192356 23460648 23729738 24000652) (quad 24272332 24544810 24819043 25094041)) (n (quad 25369838 25647320 25925567 26204613) (quad 26485275 26766701 27048927 27332699))) (n (n (quad 27617235 27902571 28189384 28476960) (quad 28765337 29055121 29345668 29637016)) (n (quad 29929702 30223150 30517400 30812918) (quad 31109198 31406280 31704561 32003603))))) (n (n (n (n (quad 32303448 32604422 32906157 33208695) (quad 33512293 33816651 34121813 34427965)) (n (quad 34734877 35042593 35351230 35660626) (quad 35970827 36281879 36593690 36906306))) (n (n (quad 37219704 37533861 37848755 38164364) (quad 38480666 38797640 39115265 39433520)) (n (quad 39752385 40071840 40391865 40712441) (quad 41033549 41355170 41677286 41999879)))) (n (n (n (quad 42322931 42646425 42970344 43294671) (quad 43619390 43944485 44269940 44595740)) (n (quad 44921870 45248315 45575061 45902094) (quad 46229400 46556966 46884779 47212826))) (n (n (quad 47541095 47869574 48198251 48527115) (quad 48856155 49185360 49514720 49844225)) (n (quad 50173865 50503631 50833514 51163505) (quad 51493596 51823779 52154046 52484390))))))) (n (n (n (n (n (n (quad 52814804 53145281 53475815 53806400) (quad 54137030 54467700 54798405 55129140)) (n (quad 55459901 55790684 56121485 56452301) (quad 56783129 57113966 57444810 57775659))) (n (n (quad 58106511 58437365 58768220 59099075) (quad 59429930 59760785 60091640 60422495)) (n (quad 60753350 61084205 61415060 61745915) (quad 62076770 62407625 62738480 63069335)))) (quadraticTree 5 63400190 330855 0)) (quadraticTree 6 73987550 330855 0)) (quadraticTree 7 95162270 330855 0))) (quadraticTree 9 137511710 330855 0))
def tailRank_137_69 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287914 305371 323610) (quad 342654 362526 383249 404847)) (n (quad 427342 450758 475118 500445) (quad 526762 554093 582460 611887))) (n (n (quad 642397 674013 706758 740656) (quad 775729 812001 849495 888234)) (n (quad 928241 969540 1012153 1056104) (quad 1101416 1148112 1196215 1245749)))) (n (n (n (quad 1296736 1349200 1403164 1458651) (quad 1515684 1574287 1634482 1696293)) (n (quad 1759743 1824855 1891652 1960158) (quad 2030395 2102387 2176157 2251728))) (n (n (quad 2329123 2408366 2489479 2572486) (quad 2657410 2744274 2833101 2923915)) (n (quad 3016738 3111594 3208506 3307497) (quad 3408590 3511809 3617176 3724715)))))) (n (n (n (n (n (quad 3834449 3946401 4060594 4177052) (quad 4295797 4416853 4540243 4665990)) (n (quad 4794117 4924648 5057605 5193012) (quad 5330892 5471268 5614163 5759601))) (n (n (quad 5907604 6058196 6211400 6367239) (quad 6525736 6686915 6850798 7017409)) (n (quad 7186771 7358907 7533840 7711594) (quad 7892191 8075655 8262009 8451276)))) (n (n (n (quad 8643479 8838642 9036787 9237938) (quad 9442118 9649350 9859657 10073063)) (n (quad 10289590 10509262 10732102 10958133) (quad 11187378 11419861 11655604 11894631))) (n (n (quad 12136965 12382629 12631646 12884040) (quad 13139833 13399049 13661711 13927842)) (n (quad 14197465 14470604 14747281 15027520) (quad 15311344 15598776 15889839 16184557))))) (n (n (n (n (quad 16482952 16785048 17090868 17400435) (quad 17713772 18030903 18351850 18676637)) (n (quad 19005287 19337823 19674268 20014646) (quad 20358979 20707291 21059605 21415944))) (n (n (quad 21776331 22140789 22509340 22882006) (quad 23258809 23639770 24024910 24414250)) (n (quad 24807810 25205610 25607670 26014009) (quad 26424646 26839600 27258889 27682531)))) (n (n (n (quad 28110544 28542945 28979751 29420979) (quad 29866645 30316765 30771355 31230430)) (n (quad 31694005 32162095 32634714 33111876) (quad 33593595 34079884 34570756 35066224))) (n (n (quad 35566300 36070996 36580324 37094295) (quad 37612920 38136210 38664175 39196825)) (n (quad 39734170 40276219 40822981 41374465) (quad 41930679 42491631 43057329 43627780))))))) (n (n (n (n (n (n (quad 44202991 44782969 45367720 45957250) (quad 46551565 47150670 47754570 48363270)) (n (quad 48976774 49595086 50218210 50846149) (quad 51478906 52116484 52758885 53406111))) (n (n (quad 54058164 54715045 55376755 56043295) (quad 56714665 57390865 58071895 58757755)) (n (quad 59448445 60143965 60844315 61549495) (quad 62259505 62974345 63694015 64418515)))) (quadraticTree 5 65147845 734160 4830)) (quadraticTree 6 91036645 888720 4830)) (quadraticTree 7 157652005 1197840 4830))) (quadraticTree 9 350233765 1816080 4830))
theorem rank_eq_137_69 : buildWUTables 137 69 = (baseRank_137_69, tailRank_137_69) := by
  decide +kernel
private theorem baseStats_137_69 : tailBase 137 69 = (330855, 31886050, 26275200, 3324086500) := by decide +kernel
private theorem plateStats_137_69 : tailPlate 137 69 = (4830, 440335) := by decide +kernel
theorem groupStats_420_137_69 : statsWU 420 137 69 = (1702575, 413910070, 151330340, 118937449120) :=
  statsWU_of_cached (by decide) baseStats_137_69 plateStats_137_69 (by decide +kernel)

end Koala7000.Anchor25QCert
